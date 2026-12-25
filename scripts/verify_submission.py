#!/usr/bin/env python3
"""Automated AFTS verification gate for submissions in `papers.yml` (Tier 2 papers) and
`notes.yml` (Tier 3 notes).

Checks for each new/modified entry:
  1. Schema & metadata completeness.
  2. Git clone at pinned commit (or local checkout in dry-run mode).
  3. Dependency on the canonical `TimeScales` Lake package.
  4. Clean `lake exe cache get && lake build`.
  5. Zero `sorry`, zero `admit`, zero custom `axiom` declarations, and standard axioms only.
  6. Papers: `blueprint_url` responds with HTTP 200.
     Notes: `pdf_path` is a PDF file at the pinned commit (and `blueprint_url`, if given,
     responds with HTTP 200).
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from typing import Any

import yaml

from audit_repo import ALLOWED_AXIOMS, run_axiom_audit, scan_forbidden_tokens

REQUIRED_FIELDS = [
    "id",
    "title",
    "authors",
    "status",
    "paper_url",
    "repo_url",
    "commit",
    "blueprint_url",
    "code_license",
    "text_license",
    "notes",
]

REQUIRED_NOTE_FIELDS = [
    "id",
    "title",
    "authors",
    "kind",
    "bp_reference",
    "status",
    "repo_url",
    "commit",
    "pdf_path",
    "code_license",
    "text_license",
    "abstract",
    "notes",
]

NOTE_KINDS = {"gap", "correction", "extension"}
DOI_RE = re.compile(r"^10\.\d{4,}/\S+$")
ARXIV_RE = re.compile(
    r"^((?:arXiv:)?(?:\d{4}\.\d{4,5}|[a-z\-]+(?:\.[A-Z]{2})?/\d{7})(?:v\d+)?|https?://arxiv\.org/abs/\S+)$"
)
PAPER_PLACEHOLDER_DOIS = {"pending", "tbd", "10.5281/zenodo.pending"}

CANONICAL_TS_REPO = "timescales-lean/TimeScales"

# Registry kind -> (top-level YAML key, file name)
REGISTRIES = {"papers": ("papers", "papers.yml"), "notes": ("notes", "notes.yml")}


def load_entries(path: pathlib.Path, registry: str = "papers") -> list[dict[str, Any]]:
    key, _ = REGISTRIES[registry]
    data = yaml.safe_load(path.read_text(encoding="utf-8")) or {}
    entries = data.get(key, [])
    if not isinstance(entries, list):
        raise ValueError(f"`{key}` must be a list in {path.name}")
    return entries


def load_papers(path: pathlib.Path) -> list[dict[str, Any]]:
    return load_entries(path, "papers")


# Bookkeeping fields written by the DOI bot; changing only these does not trigger re-verification.
BOT_FIELDS = {"doi", "zenodo_id", "doi_commit", "posted"}


def diff_entries(
    head_entries: list[dict[str, Any]],
    base_ref: str | None,
    registry: str = "papers",
    path: pathlib.Path | None = None,
) -> list[dict[str, Any]]:
    if not base_ref:
        return head_entries
    key, default_name = REGISTRIES[registry]
    file_name = path.as_posix() if path is not None else default_name
    proc = subprocess.run(
        ["git", "show", f"{base_ref}:{file_name}"],
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        return head_entries
    base_data = yaml.safe_load(proc.stdout) or {}
    base_map = {p["id"]: p for p in base_data.get(key, []) if "id" in p}

    def strip(e: dict[str, Any]) -> dict[str, Any]:
        return {k: v for k, v in e.items() if k not in BOT_FIELDS}

    changed: list[dict[str, Any]] = []
    for p in head_entries:
        pid = p.get("id")
        if pid not in base_map or strip(base_map[pid]) != strip(p):
            changed.append(p)
    return changed


def validate_metadata(entry: dict[str, Any], registry: str = "papers") -> list[str]:
    errors: list[str] = []
    required = REQUIRED_FIELDS if registry == "papers" else REQUIRED_NOTE_FIELDS
    for field in required:
        if field not in entry or entry[field] in (None, "", []):
            errors.append(f"Missing required field `{field}`.")
    pid = str(entry.get("id", ""))
    if registry == "papers":
        if not re.match(r"^AFTS-\d{4}-\d{3,}$", pid):
            errors.append(f"Invalid `id` format `{pid}` (expected `AFTS-YYYY-NNN`).")
    elif not re.match(r"^AFTS-N-\d{4}-\d{3,}$", pid):
        errors.append(f"Invalid `id` format `{pid}` (expected `AFTS-N-YYYY-NNN`).")
    commit = str(entry.get("commit", ""))
    commit_pattern = r"^[0-9a-fA-F]{7,40}$" if registry == "papers" else r"^[0-9a-fA-F]{40}$"
    if not re.match(commit_pattern, commit):
        expected = "a 7–40" if registry == "papers" else "a full 40-character"
        errors.append(f"Invalid `commit` `{commit}` (expected {expected} hex Git commit SHA).")
    url_fields = ("paper_url", "repo_url", "blueprint_url") if registry == "papers" else ("repo_url",)
    for url_field in url_fields:
        val = str(entry.get(url_field, ""))
        if not val.startswith(("http://", "https://")):
            errors.append(f"Field `{url_field}` must be an HTTP(S) URL.")
    opt_in_raw = entry.get("zenodo_opt_in")
    if opt_in_raw is not None and not isinstance(opt_in_raw, bool):
        errors.append("Field `zenodo_opt_in` must be a boolean (`true` or `false`).")
    zenodo_opt_in = opt_in_raw is True

    ai_disclosure_raw = entry.get("ai_disclosure")
    if ai_disclosure_raw is not None:
        if not isinstance(ai_disclosure_raw, str) or len(ai_disclosure_raw.strip()) < 4:
            errors.append(
                "Field `ai_disclosure` must be a non-empty string (at least 4 characters; "
                "use `'None'` if no AI/LLM tools were used, or describe AI assistance and human review)."
            )
    elif zenodo_opt_in:
        errors.append(
            "Field `ai_disclosure` is required whenever `zenodo_opt_in: true` "
            "(state `'None'` if no AI/LLM tools were used, or describe AI assistance and human review)."
        )

    arxiv_raw = entry.get("arxiv")
    if arxiv_raw not in (None, ""):
        arxiv = str(arxiv_raw).strip()
        if not ARXIV_RE.match(arxiv):
            errors.append(
                f"Field `arxiv` (`{arxiv}`) must be an arXiv ID (e.g. `2601.12345`) or `https://arxiv.org/abs/...` URL."
            )

    if registry == "papers":
        doi_raw = entry.get("doi")
        if doi_raw not in (None, ""):
            doi = str(doi_raw).strip()
            if doi.lower() not in PAPER_PLACEHOLDER_DOIS and not DOI_RE.match(doi):
                errors.append(
                    "Field `doi` must be a valid DOI (`10.xxxx/...`), a legacy placeholder (`pending`/`TBD`), or omitted."
                )
        if entry.get("corrected_paper_url"):
            curl = str(entry["corrected_paper_url"]).strip()
            if not curl.startswith(("http://", "https://")):
                errors.append("Field `corrected_paper_url` must be an HTTP(S) URL.")
        if entry.get("corrected_pdf_path"):
            if not str(entry["corrected_pdf_path"]).lower().endswith(".pdf"):
                errors.append("Field `corrected_pdf_path` must name a `.pdf` file in the repository.")
    if registry == "notes":
        if entry.get("kind") not in NOTE_KINDS:
            errors.append(f"Field `kind` must be one of {sorted(NOTE_KINDS)}.")
        if not str(entry.get("pdf_path", "")).lower().endswith(".pdf"):
            errors.append("Field `pdf_path` must name a `.pdf` file in the repository.")
        doi_raw = entry.get("doi")
        if doi_raw not in (None, ""):
            doi = str(doi_raw).strip()
            if doi != "pending" and not DOI_RE.match(doi):
                errors.append(
                    "Field `doi` must be a valid DOI (`10.xxxx/...`), legacy `pending`, or omitted."
                )
    return errors


def check_pdf(repo_dir: pathlib.Path, pdf_path: str) -> tuple[bool, str]:
    target = (repo_dir / pdf_path).resolve()
    try:
        target.relative_to(repo_dir.resolve())
    except ValueError:
        return False, f"`pdf_path` `{pdf_path}` points outside the repository."
    if not target.is_file():
        return False, f"No file at `{pdf_path}` in the pinned commit."
    with target.open("rb") as fh:
        magic = fh.read(5)
    if magic != b"%PDF-":
        return False, f"`{pdf_path}` is not a PDF file."
    size_kb = target.stat().st_size / 1024
    return True, f"`{pdf_path}` is a PDF ({size_kb:.0f} KB)."


def check_timescales_dependency(repo_dir: pathlib.Path, allow_local_path: bool) -> tuple[bool, str]:
    lake_toml = repo_dir / "lakefile.toml"
    lake_lean = repo_dir / "lakefile.lean"
    manifest = repo_dir / "lake-manifest.json"
    lake_text = ""
    if lake_toml.exists():
        lake_text = lake_toml.read_text(encoding="utf-8")
    elif lake_lean.exists():
        lake_text = lake_lean.read_text(encoding="utf-8")
    else:
        return False, "No `lakefile.toml` or `lakefile.lean` found."

    if "TimeScales" not in lake_text:
        return False, "Lake configuration does not declare a `TimeScales` dependency."

    if not allow_local_path:
        manifest_text = manifest.read_text(encoding="utf-8") if manifest.exists() else ""
        combined = lake_text + "\n" + manifest_text
        if CANONICAL_TS_REPO.lower() not in combined.lower():
            return (
                False,
                f"`TimeScales` dependency does not reference canonical `{CANONICAL_TS_REPO}`.",
            )
    return True, "Depends on canonical `TimeScales` package."


def check_http_200(url: str) -> tuple[bool, str]:
    req = urllib.request.Request(
        url,
        headers={"User-Agent": "AFTS-Verification-Bot/1.0"},
        method="GET",
    )
    try:
        with urllib.request.urlopen(req, timeout=20) as resp:
            code = getattr(resp, "status", resp.getcode())
            if code == 200:
                return True, f"HTTP 200 OK ({url})"
            return False, f"Expected HTTP 200, got HTTP {code} ({url})"
    except urllib.error.HTTPError as exc:
        return False, f"HTTP {exc.code} ({url})"
    except Exception as exc:  # noqa: BLE001
        return False, f"Request failed: {exc} ({url})"


def discover_lean_sources(repo_dir: pathlib.Path) -> list[pathlib.Path]:
    """Return top-level Lean files and library directories (excluding `.lake`, `docbuild`, etc.)."""
    skip_dirs = {".lake", ".git", "docbuild", "blueprint", "scripts", "examples", "template", "template-note"}
    sources: list[pathlib.Path] = []
    for item in sorted(repo_dir.iterdir()):
        if item.name in skip_dirs:
            continue
        if item.is_file() and item.suffix == ".lean" and item.name != "lakefile.lean":
            sources.append(item)
        elif item.is_dir() and any(item.rglob("*.lean")):
            sources.append(item)
    return sources


def verify_entry(
    entry: dict[str, Any],
    *,
    registry: str = "papers",
    local_repo: pathlib.Path | None = None,
    skip_http: bool = False,
    skip_cache: bool = False,
) -> tuple[bool, list[tuple[str, bool, str]]]:
    checks: list[tuple[str, bool, str]] = []

    meta_errors = validate_metadata(entry, registry)
    if local_repo is not None:
        # Allow placeholder commit SHA only in local dry-run mode
        meta_errors = [e for e in meta_errors if not e.startswith("Invalid `commit`")]
    checks.append(
        (
            "Metadata & Schema",
            len(meta_errors) == 0,
            "All required fields valid." if not meta_errors else "; ".join(meta_errors),
        )
    )

    tmp_dir: pathlib.Path | None = None
    repo_dir: pathlib.Path
    if local_repo is not None:
        repo_dir = local_repo.resolve()
        checks.append(("Repository Checkout", True, f"Using local repo `{repo_dir}`"))
    else:
        tmp_dir = pathlib.Path(tempfile.mkdtemp(prefix="afts-verify-"))
        repo_dir = tmp_dir / "repo"
        clone = subprocess.run(
            ["git", "clone", entry["repo_url"], str(repo_dir)],
            capture_output=True,
            text=True,
        )
        if clone.returncode != 0:
            checks.append(("Repository Checkout", False, clone.stderr.strip()[:400]))
            return False, checks
        checkout = subprocess.run(
            ["git", "checkout", "--detach", str(entry["commit"])],
            cwd=repo_dir,
            capture_output=True,
            text=True,
        )
        if checkout.returncode != 0:
            checks.append(("Repository Checkout", False, checkout.stderr.strip()[:400]))
            shutil.rmtree(tmp_dir, ignore_errors=True)
            return False, checks
        checks.append(("Repository Checkout", True, f"Checked out `{entry['commit']}`."))

    try:
        dep_ok, dep_msg = check_timescales_dependency(
            repo_dir, allow_local_path=(local_repo is not None)
        )
        checks.append(("Canonical `TimeScales` Dependency", dep_ok, dep_msg))

        if not skip_cache:
            subprocess.run(["lake", "exe", "cache", "get"], cwd=repo_dir, check=False)

        build = subprocess.run(
            ["lake", "build"],
            cwd=repo_dir,
            capture_output=True,
            text=True,
        )
        if build.returncode == 0:
            checks.append(("`lake build`", True, "Built cleanly with exit code 0."))
        else:
            tail = ((build.stdout or "") + "\n" + (build.stderr or "")).strip()[-600:]
            checks.append(("`lake build`", False, f"Build failed:\n```\n{tail}\n```"))

        sources = discover_lean_sources(repo_dir)
        token_issues = scan_forbidden_tokens(sources)
        checks.append(
            (
                "Zero `sorry` / `admit` / Custom `axiom`",
                len(token_issues) == 0,
                f"Scanned {len(sources)} Lean source roots cleanly."
                if not token_issues
                else "; ".join(token_issues[:10]),
            )
        )

        audit_file = repo_dir / "scripts" / "audit_axioms.lean"
        if audit_file.exists():
            axiom_issues = run_axiom_audit(audit_file, repo_dir)
            checks.append(
                (
                    "Standard Axioms Audit",
                    len(axiom_issues) == 0,
                    f"Only `{sorted(ALLOWED_AXIOMS)}` used."
                    if not axiom_issues
                    else "; ".join(axiom_issues[:5]),
                )
            )
        else:
            checks.append(
                (
                    "Standard Axioms Audit",
                    True,
                    "No `scripts/audit_axioms.lean` present; source scan confirmed 0 custom axioms.",
                )
            )

        if registry == "notes":
            pdf_ok, pdf_msg = check_pdf(repo_dir, str(entry.get("pdf_path", "")))
            checks.append(("Human-Readable PDF", pdf_ok, pdf_msg))
        if registry == "papers" and entry.get("corrected_pdf_path"):
            cpdf_ok, cpdf_msg = check_pdf(repo_dir, str(entry["corrected_pdf_path"]))
            checks.append(("Blue-Text Companion PDF", cpdf_ok, cpdf_msg))
        if registry == "notes" and not entry.get("blueprint_url"):
            pass
        elif skip_http:
            checks.append(("Blueprint URL Reachability", True, "Skipped (`--skip-http`)."))
        else:
            bp_ok, bp_msg = check_http_200(str(entry["blueprint_url"]))
            checks.append(("Blueprint URL Reachability", bp_ok, bp_msg))
        if registry == "papers" and entry.get("corrected_paper_url"):
            if skip_http:
                checks.append(("Blue-Text Edition URL Reachability", True, "Skipped (`--skip-http`)."))
            else:
                cu_ok, cu_msg = check_http_200(str(entry["corrected_paper_url"]))
                checks.append(("Blue-Text Edition URL Reachability", cu_ok, cu_msg))
    finally:
        if tmp_dir is not None:
            shutil.rmtree(tmp_dir, ignore_errors=True)

    overall = all(ok for _, ok, _ in checks)
    return overall, checks


def format_report(
    results: list[tuple[dict[str, Any], bool, list[tuple[str, bool, str]]]],
    registry: str = "papers",
) -> str:
    _, file_name = REGISTRIES[registry]
    lines = [f"## AFTS Automated Verification Report (`{file_name}`)", ""]
    if not results:
        lines.append(f"No new or modified entries detected in `{file_name}`.")
        return "\n".join(lines)
    for entry, ok, checks in results:
        badge = "PASS" if ok else "FAIL"
        lines.append(f"### `{entry.get('id', 'UNKNOWN')}` — {entry.get('title', '')} ({badge})")
        lines.append("")
        lines.append("| Check | Result | Details |")
        lines.append("| --- | :---: | --- |")
        for name, passed, detail in checks:
            icon = "✅ Pass" if passed else "❌ Fail"
            clean_detail = detail.replace("\n", " ").replace("|", "\\|")
            lines.append(f"| {name} | {icon} | {clean_detail} |")
        lines.append("")
    lines.append(
        "> *Scope reminder: AFTS verification certifies clean Lean compilation (`0 sorry`s, "
        "standard axioms only) at the pinned commit. It does not constitute mathematical peer "
        "review or endorsement; compare the formal statements against the prose claims.*"
    )
    lines.append("")
    lines.append(
        "> *Listing vs. Zenodo DOI: Merging this PR publishes the verified AFTS listing and "
        "records its `posted` date; it does **not** automatically mint a Zenodo DOI. Zenodo "
        "archival is opt-in (`zenodo_opt_in: true` + `ai_disclosure`) and triggered manually by "
        "a maintainer after reviewing consent, human semantic alignment, references, and Zenodo's "
        "content policy.*"
    )
    return "\n".join(lines)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry", choices=sorted(REGISTRIES), default="papers")
    parser.add_argument(
        "--papers",
        type=pathlib.Path,
        default=None,
        help="Registry file (defaults to papers.yml or notes.yml, per --registry).",
    )
    parser.add_argument("--base-ref", type=str, default=None)
    parser.add_argument("--paper-id", type=str, default=None)
    parser.add_argument("--local-repo", type=pathlib.Path, default=None)
    parser.add_argument("--skip-http", action="store_true")
    parser.add_argument("--skip-cache", action="store_true")
    parser.add_argument("--report-out", type=pathlib.Path, default=None)
    args = parser.parse_args()

    registry_path = args.papers or pathlib.Path(REGISTRIES[args.registry][1])
    all_papers = load_entries(registry_path, args.registry)
    if args.paper_id:
        targets = [p for p in all_papers if p.get("id") == args.paper_id]
    else:
        targets = diff_entries(all_papers, args.base_ref, args.registry, registry_path)

    results = []
    all_ok = True
    for entry in targets:
        ok, checks = verify_entry(
            entry,
            registry=args.registry,
            local_repo=args.local_repo,
            skip_http=args.skip_http,
            skip_cache=args.skip_cache,
        )
        results.append((entry, ok, checks))
        all_ok = all_ok and ok

    report = format_report(results, args.registry)
    print(report)
    if args.report_out:
        args.report_out.write_text(report, encoding="utf-8")

    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
