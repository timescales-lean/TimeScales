#!/usr/bin/env python3
"""Opt-in, maintainer-triggered Zenodo depositor for a single AFTS Tier 3 note (`notes.yml`).

Given an explicit `--note-id` (e.g., `AFTS-N-2026-013`), this script runs fail-fast
preflight checks before touching the Zenodo API:

  1. The entry exists in `notes.yml`.
  2. `zenodo_opt_in` is explicitly `true`.
  3. `doi` is not already populated (non-placeholder).
  4. `ai_disclosure` is present and non-empty (required for all Zenodo deposits).
  5. The referenced PDF (`pdf_path`) exists at the pinned `commit` and starts with `%PDF-`.

In `--dry-run` mode, all preflight checks run and the exact Zenodo JSON metadata payload
is printed to stdout without reading `ZENODO_TOKEN` or calling any Zenodo API endpoint.
In live mode, the PDF is uploaded and published on Zenodo and `doi`, `zenodo_id`, and
`doi_commit` are written back to `notes.yml`.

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

SITE_ARCHIVE_URL = "https://timescales.org/tier3.html"
BP_DOI = "10.1007/978-1-4612-0201-1"
API = {
    "production": "https://zenodo.org/api",
    "sandbox": "https://sandbox.zenodo.org/api",
}
USER_AGENT = "AFTS-DOI-Bot/1.0 (+https://timescales.org)"
PLACEHOLDER_DOIS = {"", "pending"}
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
            with urllib.request.urlopen(req, timeout=120) as resp:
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


def fetch_pdf(repo_url: str, commit: str, pdf_path: str) -> tuple[str, bytes]:
    m = re.match(r"^https://github\.com/([^/]+)/([^/]+?)(?:\.git)?/?$", repo_url.strip())
    if not m:
        raise ValueError(f"Unsupported repo_url `{repo_url}`")
    owner, repo = m.group(1), m.group(2)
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
    return pathlib.PurePosixPath(rel).name, blob


def read_local_pdf(local_repo: pathlib.Path, pdf_path: str) -> tuple[str, bytes]:
    rel = pdf_path.strip().lstrip("/")
    root = local_repo.resolve()
    target = (root / rel).resolve()
    try:
        target.relative_to(root)
    except ValueError as exc:
        raise ValueError(f"`pdf_path` `{pdf_path}` points outside `{root}`") from exc
    if not target.is_file():
        raise ValueError(f"Referenced PDF `{pdf_path}` not found in `{root}`")
    blob = target.read_bytes()
    if not blob.startswith(b"%PDF-"):
        raise ValueError(f"`{target}` is not a valid PDF file")
    return pathlib.PurePosixPath(rel).name, blob


# --------------------------------------------------------------------------------------------
# Preflight guards


def is_populated_doi(entry: dict[str, Any]) -> bool:
    doi = str(entry.get("doi") or "").strip()
    return bool(doi) and doi.lower() not in PLACEHOLDER_DOIS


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
    note_id: str,
    *,
    notes_path: pathlib.Path,
    local_repo: pathlib.Path | None = None,
) -> tuple[dict[str, Any], str, bytes]:
    """Validate all opt-in, metadata, and PDF guards before touching Zenodo."""
    entry = next((e for e in entries if str(e.get("id", "")).strip() == note_id), None)
    if entry is None:
        raise ValueError(f"AFTS ID `{note_id}` was not found in `{notes_path}`.")

    if entry.get("zenodo_opt_in") is not True:
        raise ValueError(
            f"`{note_id}` does not have `zenodo_opt_in: true` "
            "(Zenodo DOI minting is strictly opt-in)."
        )

    if is_populated_doi(entry):
        raise ValueError(
            f"`{note_id}` already has a populated DOI (`{entry.get('doi')}`); "
            "refusing to mint a duplicate DOI."
        )

    ai_raw = entry.get("ai_disclosure")
    if not isinstance(ai_raw, str) or len(ai_raw.strip()) < 4:
        raise ValueError(
            f"`{note_id}` is missing a non-empty `ai_disclosure` "
            "(required for all Zenodo deposits; state 'None' if no AI tools were used, "
            "or describe AI assistance and confirm human review)."
        )

    pdf_path = str(entry.get("pdf_path") or "").strip()
    if not pdf_path or not pdf_path.lower().endswith(".pdf"):
        raise ValueError(f"`{note_id}` is missing a valid `.pdf` `pdf_path`.")

    if local_repo is not None:
        filename, pdf_bytes = read_local_pdf(local_repo, pdf_path)
    else:
        filename, pdf_bytes = fetch_pdf(str(entry["repo_url"]), str(entry["commit"]), pdf_path)

    return entry, filename, pdf_bytes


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
    kind_label = {
        "gap": "fills a gap in",
        "correction": "corrects",
        "extension": "extends",
    }.get(str(entry.get("kind")), "relates to")
    ai_text = format_ai_disclosure(str(entry.get("ai_disclosure") or ""))
    description = (
        f"<p>{html.escape(' '.join(str(entry['abstract']).split()))}</p>"
        f"<p>This note {kind_label} Bohner &amp; Peterson, <em>Dynamic Equations on Time "
        f"Scales</em> (Birkhäuser, 2001), {html.escape(str(entry['bp_reference']))}. Its results are verified in "
        f'Lean 4 in <a href="{html.escape(repo_url)}/tree/{html.escape(commit)}">{html.escape(repo_url)}</a> at commit '
        f"<code>{html.escape(commit[:10])}</code>, on top of the TimeScales library.</p>"
        f'<p>Listed in the Archive of Formalized Time Scales as {html.escape(str(entry["id"]))} '
        f'(<a href="{SITE_ARCHIVE_URL}#{html.escape(str(entry["id"]))}">{SITE_ARCHIVE_URL}#{html.escape(str(entry["id"]))}</a>). '
        "AFTS certifies only that the Lean code compiles with no sorry and standard axioms; "
        "it is not peer review.</p>"
        f"<p><strong>AI Assistance Disclosure:</strong> {html.escape(ai_text)}</p>"
    )
    keywords = list(dict.fromkeys(list(entry.get("keywords") or []) + ["AFTS", "Lean 4", "time scales"]))
    related: list[dict[str, str]] = [
        {
            "identifier": f"{repo_url}/tree/{commit}",
            "relation": "isSupplementedBy",
            "resource_type": "software",
        },
        {"identifier": BP_DOI, "relation": "references", "resource_type": "publication-book"},
    ]
    if entry.get("arxiv"):
        arxiv_id = normalize_arxiv_id(str(entry["arxiv"]))
        if arxiv_id:
            related.append(
                {
                    "identifier": f"arXiv:{arxiv_id}",
                    "relation": "isIdenticalTo",
                    "resource_type": "publication-preprint",
                }
            )

    metadata: dict[str, Any] = {
        "upload_type": "publication",
        "publication_type": entry.get("publication_type", "technicalnote"),
        "title": entry["title"],
        "creators": creators,
        "description": description,
        "access_right": "open",
        "license": zenodo_license(str(entry.get("text_license", "CC-BY-4.0"))),
        "keywords": keywords,
        "publication_date": dt.date.today().isoformat(),
        "version": commit[:7],
        "notes": f"AFTS identifier {entry['id']}. Bohner & Peterson reference: {entry['bp_reference']}.",
        "related_identifiers": related,
    }
    if community:
        metadata["communities"] = [{"identifier": community}]
    return metadata


# --------------------------------------------------------------------------------------------
# Zenodo deposit


def deposit(
    entry: dict[str, Any],
    filename: str,
    pdf: bytes,
    api: str,
    token: str,
    community: str | None,
) -> tuple[str, int]:
    draft = api_json("POST", f"{api}/deposit/depositions", token, {})
    draft_id = int(draft["id"])
    try:
        bucket = draft["links"]["bucket"]
        _request("PUT", f"{bucket}/{filename}", token, pdf, "application/octet-stream")
        api_json(
            "PUT",
            f"{api}/deposit/depositions/{draft_id}",
            token,
            {"metadata": build_metadata(entry, community)},
        )
        published = api_json("POST", f"{api}/deposit/depositions/{draft_id}/actions/publish", token)
    except Exception:
        try:
            _request("DELETE", f"{api}/deposit/depositions/{draft_id}", token, max_attempts=2)
        except Exception:  # noqa: BLE001
            pass
        raise
    return str(published["doi"]), int(published["id"])


# --------------------------------------------------------------------------------------------
# notes.yml write-back (line-based, so comments and formatting are preserved)


def write_back(path: pathlib.Path, note_id: str, doi: str, zenodo_id: int, commit: str) -> None:
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    start = next(
        (i for i, l in enumerate(lines) if re.match(rf"^\s*-\s+id:\s*\"?{re.escape(note_id)}\"?\s*$", l)),
        None,
    )
    if start is None:
        raise ValueError(f"Entry {note_id} not found in {path}")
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
        anchor = next((i for i, l in enumerate(block) if l.startswith(f"{indent}pdf_path:")), None)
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
    parser.add_argument("--notes", type=pathlib.Path, default=pathlib.Path("notes.yml"))
    parser.add_argument("--note-id", required=True, help="AFTS Tier 3 note ID to process (e.g. AFTS-N-2026-013).")
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Validate preflight guards and print exact Zenodo JSON metadata without calling Zenodo.",
    )
    parser.add_argument(
        "--local-repo",
        type=pathlib.Path,
        default=None,
        help="Optional local repository path for verifying `pdf_path` offline.",
    )
    args = parser.parse_args()

    note_id = args.note_id.strip()
    env = "production" if os.environ.get("ZENODO_ENV", "").strip().lower() == "production" else "sandbox"
    api = API[env]
    data = yaml.safe_load(args.notes.read_text(encoding="utf-8")) or {}
    entries = data.get("notes", [])

    try:
        entry, filename, pdf_bytes = preflight_check(
            entries, note_id, notes_path=args.notes, local_repo=args.local_repo
        )
    except ValueError as exc:
        print(f"::error::Preflight failed: {exc}", file=sys.stderr)
        return 1

    community = os.environ.get("ZENODO_COMMUNITY", "").strip() or None
    payload = {"metadata": build_metadata(entry, community)}

    if args.dry_run:
        print(
            f"# DRY RUN: {note_id} -> {api} | PDF: {filename} ({len(pdf_bytes) / 1024:.0f} KB) "
            f"| community: {community or '(none)'}",
            file=sys.stderr,
        )
        print(json.dumps(payload, indent=2, ensure_ascii=False))
        return 0

    token = os.environ.get("ZENODO_TOKEN", "").strip()
    if not token:
        print("::error::ZENODO_TOKEN is not set; refusing live Zenodo deposit.", file=sys.stderr)
        return 1

    try:
        doi, zid = deposit(entry, filename, pdf_bytes, api, token, community)
    except Exception as exc:  # noqa: BLE001
        print(f"::error::{note_id}: {exc}", file=sys.stderr)
        return 1

    write_back(args.notes, note_id, doi, zid, str(entry["commit"]))
    print(f"{note_id}: minted {doi} (Zenodo {env} record {zid}; file: {filename})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
