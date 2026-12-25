#!/usr/bin/env python3
"""Opt-in, maintainer-triggered Zenodo depositor for a single AFTS Tier 2 paper (`papers.yml`).

Given an explicit `--paper-id` (e.g., `AFTS-2026-010`), this script runs fail-fast
preflight checks before touching the Zenodo API:

  1. The entry exists in `papers.yml`.
  2. `zenodo_opt_in` is explicitly `true`.
  3. `doi` is not already populated (non-placeholder).
  4. `ai_disclosure` is present and non-empty (required for all Zenodo deposits).
  5. The pinned GitHub commit source tarball is reachable, and if `corrected_pdf_path`
     is specified, that PDF exists at the pinned commit and starts with `%PDF-`.

In `--dry-run` mode, all preflight checks run and the exact Zenodo JSON metadata payload
is printed to stdout without reading `ZENODO_TOKEN` or calling any Zenodo API endpoint.
In live mode, the pinned commit tarball (plus optional `blueprint.pdf` and `corrected_pdf_path`)
is deposited on Zenodo and `doi`, `zenodo_id`, and `doi_commit` are written back to `papers.yml`.

Environment:
  ZENODO_TOKEN      Personal access token with scopes `deposit:write` and `deposit:actions`
                    (required in live mode; unused in `--dry-run`).
  ZENODO_ENV        `production` to mint real DOIs on zenodo.org; anything else (the default)
                    uses sandbox.zenodo.org, whose DOIs are test DOIs.
  ZENODO_COMMUNITY  Optional Zenodo community identifier to submit the record to.
                    Omitted cleanly from metadata when unset.

Published DOIs are permanent: Zenodo does not let a published record be deleted by its owner.
"""

from __future__ import annotations

import argparse
import datetime as dt
import html
import http.client
import json
import os
import pathlib
import re
import sys
import time
import urllib.error
import urllib.request
from typing import Any

import yaml

SITE_TIER2_URL = "https://timescales.org/tier2.html"
CORE_REPO_URL = "https://github.com/timescales-lean/TimeScales"
API = {
    "production": "https://zenodo.org/api",
    "sandbox": "https://sandbox.zenodo.org/api",
}
USER_AGENT = "AFTS-DOI-Bot/1.0 (+https://timescales.org)"
PENDING_DOIS = {"", "pending", "tbd", "10.5281/zenodo.pending"}
NO_AI_SHORTHANDS = {"none", "none.", "no ai", "no ai.", "no ai used", "no ai used.", "n/a"}
RETRYABLE_STATUSES = {429, 500, 502, 503, 504}
RETRY_DELAYS = (5, 15, 30, 60)


# --------------------------------------------------------------------------------------------
# HTTP helpers


def _retry_delay(attempt: int, retry_after: str | None = None) -> float:
    if retry_after:
        try:
            return max(1.0, min(120.0, float(retry_after)))
        except ValueError:
            pass
    return float(RETRY_DELAYS[min(attempt - 1, len(RETRY_DELAYS) - 1)])


def _request(
    method: str,
    url: str,
    token: str | None = None,
    data: bytes | None = None,
    content_type: str | None = None,
    *,
    max_attempts: int = 5,
) -> Any:
    headers = {"User-Agent": USER_AGENT, "Accept": "application/json"}
    if token:
        headers["Authorization"] = f"Bearer {token}"
    if content_type:
        headers["Content-Type"] = content_type
    for attempt in range(1, max_attempts + 1):
        req = urllib.request.Request(url, data=data, method=method, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=180) as resp:
                body = resp.read()
            break
        except urllib.error.HTTPError as exc:
            detail = exc.read().decode("utf-8", "replace")[:2000]
            if exc.code in RETRYABLE_STATUSES and attempt < max_attempts:
                delay = _retry_delay(attempt, exc.headers.get("Retry-After") if exc.headers else None)
                print(
                    f"Transient HTTP {exc.code} on {method} {url} "
                    f"(attempt {attempt}/{max_attempts}); retrying in {delay:.0f}s...",
                    file=sys.stderr,
                )
                time.sleep(delay)
                continue
            raise RuntimeError(f"{method} {url} failed with HTTP {exc.code}: {detail}") from exc
        except (urllib.error.URLError, TimeoutError, http.client.HTTPException, OSError) as exc:
            if attempt < max_attempts:
                delay = _retry_delay(attempt)
                print(
                    f"Transient network error on {method} {url}: {exc} "
                    f"(attempt {attempt}/{max_attempts}); retrying in {delay:.0f}s...",
                    file=sys.stderr,
                )
                time.sleep(delay)
                continue
            raise RuntimeError(f"{method} {url} failed after {max_attempts} attempts: {exc}") from exc
    if not body:
        return None
    try:
        return json.loads(body)
    except json.JSONDecodeError:
        return body


def api_json(method: str, url: str, token: str, payload: Any | None = None) -> Any:
    data = json.dumps(payload).encode("utf-8") if payload is not None else None
    return _request(method, url, token, data, "application/json" if data is not None else None)


def parse_github_repo(repo_url: str) -> tuple[str, str]:
    m = re.match(r"^https://github\.com/([^/]+)/([^/]+?)(?:\.git)?/?$", repo_url.strip())
    if not m:
        raise ValueError(f"Unsupported repo_url `{repo_url}`")
    return m.group(1), m.group(2)


def verify_source_tarball_reachable(repo_url: str, commit: str) -> str:
    owner, repo = parse_github_repo(repo_url)
    url = f"https://github.com/{owner}/{repo}/archive/{commit}.tar.gz"
    req = urllib.request.Request(url, method="HEAD", headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            code = getattr(resp, "status", resp.getcode())
            if code != 200:
                raise ValueError(f"Source tarball at {url} returned HTTP {code}")
    except urllib.error.HTTPError as exc:
        if exc.code == 405:
            # Fallback to tiny GET read if HEAD is disallowed.
            get_req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
            with urllib.request.urlopen(get_req, timeout=60) as resp:
                magic = resp.read(2)
            if magic != b"\x1f\x8b":
                raise ValueError(f"{url} did not return a valid gzip archive") from exc
        else:
            raise ValueError(f"Source tarball not found at {url} (HTTP {exc.code})") from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise ValueError(f"Failed to verify source tarball at {url}: {exc}") from exc
    return url


def fetch_source_tarball(repo_url: str, commit: str) -> tuple[str, bytes]:
    owner, repo = parse_github_repo(repo_url)
    url = f"https://github.com/{owner}/{repo}/archive/{commit}.tar.gz"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=180) as resp:
        blob = resp.read()
    if len(blob) < 2 or blob[:2] != b"\x1f\x8b":
        raise ValueError(f"{url} did not return a valid gzip archive")
    filename = f"{repo}-{commit[:7]}.tar.gz"
    return filename, blob


def fetch_repo_pdf(repo_url: str, commit: str, pdf_path: str) -> tuple[str, bytes]:
    owner, repo = parse_github_repo(repo_url)
    rel = pdf_path.strip().lstrip("/")
    url = f"https://raw.githubusercontent.com/{owner}/{repo}/{commit}/{rel}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=120) as resp:
            blob = resp.read()
    except urllib.error.HTTPError as exc:
        raise ValueError(f"PDF not found at {url} (HTTP {exc.code})") from exc
    except (urllib.error.URLError, TimeoutError, OSError) as exc:
        raise ValueError(f"Failed to fetch PDF at {url}: {exc}") from exc
    if not blob.startswith(b"%PDF-"):
        raise ValueError(f"{url} is not a valid PDF file")
    filename = pathlib.PurePosixPath(rel).name
    return filename, blob


def read_local_pdf(local_repo: pathlib.Path, pdf_path: str) -> tuple[str, bytes]:
    rel = pdf_path.strip().lstrip("/")
    root = local_repo.resolve()
    target = (root / rel).resolve()
    try:
        target.relative_to(root)
    except ValueError as exc:
        raise ValueError(f"`corrected_pdf_path` `{pdf_path}` points outside `{root}`") from exc
    if not target.is_file():
        raise ValueError(f"Referenced PDF `{pdf_path}` not found in `{root}`")
    blob = target.read_bytes()
    if not blob.startswith(b"%PDF-"):
        raise ValueError(f"`{target}` is not a valid PDF file")
    return pathlib.PurePosixPath(rel).name, blob


def fetch_optional_blueprint_pdf(blueprint_url: str) -> tuple[str, bytes] | None:
    base = blueprint_url.strip().rstrip("/")
    if not base:
        return None
    url = base if base.lower().endswith(".pdf") else f"{base}/blueprint.pdf"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=60) as resp:
            code = getattr(resp, "status", resp.getcode())
            if code != 200:
                return None
            blob = resp.read()
    except (urllib.error.HTTPError, urllib.error.URLError, TimeoutError) as exc:
        print(f"Optional blueprint PDF unavailable at {url} ({exc}); depositing source archive only.", file=sys.stderr)
        return None
    if not blob.startswith(b"%PDF-"):
        print(f"Optional blueprint URL {url} is not a PDF; depositing source archive only.", file=sys.stderr)
        return None
    return "blueprint.pdf", blob


# --------------------------------------------------------------------------------------------
# Preflight guards


def is_populated_doi(entry: dict[str, Any]) -> bool:
    doi = str(entry.get("doi") or "").strip()
    return bool(doi) and doi.lower() not in PENDING_DOIS


def format_ai_disclosure(raw: str) -> str:
    text = " ".join(raw.split())
    if text.lower() in NO_AI_SHORTHANDS:
        return (
            "No AI or LLM tools were used in the proof development, Lean formalization, "
            "or companion manuscript. The human author(s) take full scholarly responsibility "
            "for this record."
        )
    return text


def normalize_arxiv_id(raw: str) -> str:
    val = raw.strip()
    m = re.match(r"^https?://arxiv\.org/abs/(.+?)/?$", val, re.IGNORECASE)
    if m:
        val = m.group(1)
    if val.lower().startswith("arxiv:"):
        val = val[6:]
    return val.strip()


def preflight_check(
    entries: list[dict[str, Any]],
    paper_id: str,
    *,
    papers_path: pathlib.Path,
    local_repo: pathlib.Path | None = None,
) -> tuple[dict[str, Any], tuple[str, bytes] | None]:
    """Validate all opt-in, metadata, and artifact guards before touching Zenodo."""
    entry = next((e for e in entries if str(e.get("id", "")).strip() == paper_id), None)
    if entry is None:
        raise ValueError(f"AFTS ID `{paper_id}` was not found in `{papers_path}`.")

    if entry.get("zenodo_opt_in") is not True:
        raise ValueError(
            f"`{paper_id}` does not have `zenodo_opt_in: true` "
            "(Zenodo DOI minting is strictly opt-in)."
        )

    if is_populated_doi(entry):
        raise ValueError(
            f"`{paper_id}` already has a populated DOI (`{entry.get('doi')}`); "
            "refusing to mint a duplicate DOI."
        )

    ai_raw = entry.get("ai_disclosure")
    if not isinstance(ai_raw, str) or len(ai_raw.strip()) < 4:
        raise ValueError(
            f"`{paper_id}` is missing a non-empty `ai_disclosure` "
            "(required for all Zenodo deposits; state 'None' if no AI tools were used, "
            "or describe AI assistance and confirm human review)."
        )

    corrected_pdf: tuple[str, bytes] | None = None
    corrected_pdf_path = str(entry.get("corrected_pdf_path") or "").strip()
    if local_repo is not None:
        if not local_repo.is_dir():
            raise ValueError(f"Local repo `{local_repo}` does not exist.")
        if corrected_pdf_path:
            corrected_pdf = read_local_pdf(local_repo, corrected_pdf_path)
    else:
        verify_source_tarball_reachable(str(entry["repo_url"]), str(entry["commit"]))
        if corrected_pdf_path:
            corrected_pdf = fetch_repo_pdf(
                str(entry["repo_url"]), str(entry["commit"]), corrected_pdf_path
            )

    return entry, corrected_pdf


# --------------------------------------------------------------------------------------------
# Metadata


def creator_name(author: str) -> str:
    """`Jane Q. Doe` -> `Doe, Jane Q.`; names that already contain a comma are kept."""
    author = author.strip()
    if "," in author:
        return author
    parts = author.split()
    if len(parts) < 2:
        return author
    return f"{parts[-1]}, {' '.join(parts[:-1])}"


def zenodo_license(spdx: str) -> str:
    return spdx.strip().split()[0].lower()


def extract_paper_identifier(paper_url: str) -> str:
    """Turn `https://doi.org/10.xxxx/...` into a clean DOI when possible, else keep URL."""
    url = paper_url.strip()
    m = re.match(r"^https?://(?:dx\.)?doi\.org/(10\.\d{4,}/\S+)$", url, re.IGNORECASE)
    return m.group(1) if m else url


def build_metadata(entry: dict[str, Any], community: str | None) -> dict[str, Any]:
    orcids = entry.get("orcids") or {}
    creators = []
    for author in entry["authors"]:
        c: dict[str, Any] = {"name": creator_name(author)}
        if author in orcids:
            c["orcid"] = orcids[author]
        creators.append(c)

    repo_url = str(entry["repo_url"]).rstrip("/")
    commit = str(entry["commit"])
    paper_url = str(entry.get("paper_url", "")).strip()
    blueprint_url = str(entry.get("blueprint_url", "")).strip()
    docs_url = str(entry.get("docs_url", "")).strip()
    corrected_paper_url = str(entry.get("corrected_paper_url", "")).strip()
    venue = str(entry.get("venue", "")).strip()
    year = entry.get("year")

    summary_text = " ".join(str(entry.get("summary") or entry.get("notes") or "").split())
    summary_text = summary_text.replace(r"\icirc", r"\overset{\odot}{\imath}")
    parts: list[str] = []
    if summary_text:
        parts.append(f"<p>{html.escape(summary_text)}</p>")

    venue_clause = ""
    if venue and year:
        venue_clause = f" ({html.escape(venue)}, {html.escape(str(year))})"
    elif venue:
        venue_clause = f" ({html.escape(venue)})"
    elif year:
        venue_clause = f" ({html.escape(str(year))})"

    links = [
        f'<a href="{html.escape(repo_url)}/tree/{html.escape(commit)}">GitHub repository</a> '
        f"(commit <code>{html.escape(commit[:10])}</code>)"
    ]
    if blueprint_url:
        links.append(f'<a href="{html.escape(blueprint_url)}">interactive blueprint</a>')
    if docs_url:
        links.append(f'<a href="{html.escape(docs_url)}">API documentation</a>')
    if paper_url:
        links.append(f'<a href="{html.escape(paper_url)}">published paper</a>')
    if corrected_paper_url:
        links.append(f'<a href="{html.escape(corrected_paper_url)}">blue-text corrected edition</a>')

    parts.append(
        f"<p>Lean 4 formalization{venue_clause} built on the canonical "
        f'<a href="{CORE_REPO_URL}">TimeScales</a> library. '
        f"Resources: {', '.join(links)}.</p>"
    )
    parts.append(
        f'<p>Archived in the Archive of Formalized Time Scales as {html.escape(str(entry["id"]))} '
        f'(<a href="{SITE_TIER2_URL}#{html.escape(str(entry["id"]))}">'
        f"{SITE_TIER2_URL}#{html.escape(str(entry['id']))}</a>). "
        "AFTS certifies only that the Lean 4 code compiles with zero <code>sorry</code>s and "
        "standard axioms at the pinned commit; it does not constitute peer review.</p>"
    )
    ai_text = format_ai_disclosure(str(entry.get("ai_disclosure") or ""))
    parts.append(f"<p><strong>AI Assistance Disclosure:</strong> {html.escape(ai_text)}</p>")

    keywords = list(
        dict.fromkeys(
            list(entry.get("keywords") or []) + ["AFTS", "Lean 4", "time scales", "formalization"]
        )
    )

    related: list[dict[str, str]] = [
        {
            "identifier": f"{repo_url}/tree/{commit}",
            "relation": "isSupplementTo",
            "resource_type": "software",
        },
        {
            "identifier": CORE_REPO_URL,
            "relation": "requires",
            "resource_type": "software",
        },
    ]
    if paper_url:
        related.append(
            {
                "identifier": extract_paper_identifier(paper_url),
                "relation": "isSupplementTo",
                "resource_type": "publication-article",
            }
        )
    if entry.get("arxiv"):
        arxiv_id = normalize_arxiv_id(str(entry["arxiv"]))
        if arxiv_id:
            related.append(
                {
                    "identifier": f"arXiv:{arxiv_id}",
                    "relation": "isSupplementTo",
                    "resource_type": "publication-preprint",
                }
            )
    if blueprint_url:
        related.append(
            {
                "identifier": blueprint_url,
                "relation": "isDocumentedBy",
                "resource_type": "other",
            }
        )
    if corrected_paper_url:
        related.append(
            {
                "identifier": corrected_paper_url,
                "relation": "isDocumentedBy",
                "resource_type": "other",
            }
        )

    note_bits = [f"AFTS identifier {entry['id']}."]
    if entry.get("lean_version"):
        note_bits.append(f"Lean {entry['lean_version']}.")
    if entry.get("timescales_version"):
        note_bits.append(f"TimeScales v{entry['timescales_version']}.")

    metadata: dict[str, Any] = {
        "upload_type": "software",
        "title": f"{entry['title']} (Lean 4 Formalization)",
        "creators": creators,
        "description": "".join(parts),
        "access_right": "open",
        "license": zenodo_license(str(entry.get("code_license", "Apache-2.0"))),
        "keywords": keywords,
        "publication_date": dt.date.today().isoformat(),
        "version": commit[:7],
        "notes": " ".join(note_bits),
        "related_identifiers": related,
    }
    if community:
        metadata["communities"] = [{"identifier": community}]
    return metadata


# --------------------------------------------------------------------------------------------
# Zenodo deposit


def publish_draft(api: str, draft_id: int, token: str) -> Any:
    """Publish a Zenodo draft, checking submission state if a gateway timeout occurs."""
    url = f"{api}/deposit/depositions/{draft_id}/actions/publish"
    for attempt in range(1, 5):
        try:
            return _request("POST", url, token, max_attempts=1)
        except RuntimeError as exc:
            try:
                rec = api_json("GET", f"{api}/deposit/depositions/{draft_id}", token)
                if isinstance(rec, dict) and rec.get("submitted") and rec.get("doi"):
                    return rec
            except Exception:  # noqa: BLE001
                pass
            if attempt < 4 and any(f"HTTP {code}" in str(exc) for code in RETRYABLE_STATUSES):
                delay = _retry_delay(attempt)
                print(
                    f"Transient error publishing draft {draft_id} (attempt {attempt}/4); "
                    f"retrying in {delay:.0f}s...",
                    file=sys.stderr,
                )
                time.sleep(delay)
                continue
            raise


def deposit(
    entry: dict[str, Any],
    corrected_pdf: tuple[str, bytes] | None,
    api: str,
    token: str,
    community: str | None,
) -> tuple[str, int, list[str]]:
    tar_name, tar_blob = fetch_source_tarball(str(entry["repo_url"]), str(entry["commit"]))
    files: list[tuple[str, bytes]] = [(tar_name, tar_blob)]
    used_names = {tar_name}
    bp_pdf = fetch_optional_blueprint_pdf(str(entry.get("blueprint_url", "")))
    if bp_pdf is not None:
        files.append(bp_pdf)
        used_names.add(bp_pdf[0])
    if corrected_pdf is not None:
        cname, cblob = corrected_pdf
        if cname in used_names:
            cname = f"corrected-{cname}"
        files.append((cname, cblob))
        used_names.add(cname)

    draft = api_json("POST", f"{api}/deposit/depositions", token, {})
    draft_id = int(draft["id"])
    try:
        bucket = draft["links"]["bucket"]
        for filename, blob in files:
            print(f"{entry['id']}: uploading {filename} ({len(blob) / 1024:.0f} KB)...", file=sys.stderr)
            _request("PUT", f"{bucket}/{filename}", token, blob, "application/octet-stream")
        api_json(
            "PUT",
            f"{api}/deposit/depositions/{draft_id}",
            token,
            {"metadata": build_metadata(entry, community)},
        )
        published = publish_draft(api, draft_id, token)
    except Exception:
        try:
            _request("DELETE", f"{api}/deposit/depositions/{draft_id}", token, max_attempts=2)
        except Exception:  # noqa: BLE001
            pass
        raise
    return str(published["doi"]), int(published["id"]), [name for name, _ in files]


# --------------------------------------------------------------------------------------------
# papers.yml write-back (line-based, so comments and formatting are preserved)


def write_back(path: pathlib.Path, paper_id: str, doi: str, zenodo_id: int, commit: str) -> None:
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    start = next(
        (i for i, l in enumerate(lines) if re.match(rf"^\s*-\s+id:\s*\"?{re.escape(paper_id)}\"?\s*$", l)),
        None,
    )
    if start is None:
        raise ValueError(f"Entry {paper_id} not found in {path}")
    end = next(
        (i for i in range(start + 1, len(lines)) if re.match(r"^\s*-\s+id:", lines[i])),
        len(lines),
    )
    indent = re.match(r"^(\s*)-", lines[start]).group(1) + "  "  # type: ignore[union-attr]
    block = [l for l in lines[start:end] if not re.match(rf"^{indent}(zenodo_id|doi_commit):", l)]
    doi_idx = next((i for i, l in enumerate(block) if l.startswith(f"{indent}doi:")), None)
    new = [
        f'{indent}doi: "{doi}"\n',
        f"{indent}zenodo_id: {zenodo_id}\n",
        f'{indent}doi_commit: "{commit}"\n',
    ]
    if doi_idx is not None:
        block[doi_idx : doi_idx + 1] = new
    else:
        anchor = None
        for key in ("corrected_pdf_path:", "corrected_paper_url:", "docs_url:", "blueprint_url:", "commit:"):
            anchor = next((i for i, l in enumerate(block) if l.startswith(f"{indent}{key}")), None)
            if anchor is not None:
                break
        insert_at = anchor + 1 if anchor is not None else 1
        block[insert_at:insert_at] = new
    block = [
        re.sub(rf"^({indent}status:\s*)\"?in-review\"?\s*$", r"\1verified", l.rstrip("\n")) + "\n"
        if re.match(rf"^{indent}status:", l)
        else l
        for l in block
    ]
    lines[start:end] = block
    path.write_text("".join(lines), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--papers", type=pathlib.Path, default=pathlib.Path("papers.yml"))
    parser.add_argument("--paper-id", required=True, help="AFTS Tier 2 paper ID to process (e.g. AFTS-2026-010).")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate preflight guards and print exact Zenodo JSON metadata without calling Zenodo.",
    )
    parser.add_argument(
        "--local-repo",
        type=pathlib.Path,
        default=None,
        help="Optional local repository path for verifying artifacts offline.",
    )
    args = parser.parse_args()

    paper_id = args.paper_id.strip()
    env = "production" if os.environ.get("ZENODO_ENV", "").strip().lower() == "production" else "sandbox"
    api = API[env]
    data = yaml.safe_load(args.papers.read_text(encoding="utf-8")) or {}
    entries = data.get("papers", [])

    try:
        entry, corrected_pdf = preflight_check(
            entries, paper_id, papers_path=args.papers, local_repo=args.local_repo
        )
    except ValueError as exc:
        print(f"::error::Preflight failed: {exc}", file=sys.stderr)
        return 1

    community = os.environ.get("ZENODO_COMMUNITY", "").strip() or None
    payload = {"metadata": build_metadata(entry, community)}

    if args.dry_run:
        owner, repo = parse_github_repo(str(entry["repo_url"]))
        commit = str(entry["commit"])
        print(
            f"# DRY RUN: {paper_id} -> {api} | tarball: https://github.com/{owner}/{repo}/archive/{commit}.tar.gz "
            f"| community: {community or '(none)'}",
            file=sys.stderr,
        )
        if entry.get("blueprint_url"):
            print(
                f"#   optional blueprint PDF: {str(entry['blueprint_url']).rstrip('/')}/blueprint.pdf",
                file=sys.stderr,
            )
        if corrected_pdf is not None:
            print(
                f"#   blue-text PDF (verified): {corrected_pdf[0]} ({len(corrected_pdf[1]) / 1024:.0f} KB)",
                file=sys.stderr,
            )
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    token = os.environ.get("ZENODO_TOKEN", "").strip()
    if not token:
        print("::error::ZENODO_TOKEN is not set; refusing live Zenodo deposit.", file=sys.stderr)
        return 1

    try:
        doi, zid, uploaded = deposit(entry, corrected_pdf, api, token, community)
    except Exception as exc:  # noqa: BLE001
        print(f"::error::{paper_id}: {exc}", file=sys.stderr)
        return 1

    write_back(args.papers, paper_id, doi, zid, str(entry["commit"]))
    print(f"{paper_id}: minted {doi} (Zenodo {env} record {zid}; files: {', '.join(uploaded)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
