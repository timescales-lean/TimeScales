#!/usr/bin/env python3
"""Deposit Tier 3 note PDFs on Zenodo and write the minted DOIs back to `notes.yml`.

For every entry of `notes.yml` that

* has `doi: pending`, or
* already has a `zenodo_id` but a `commit` different from its recorded `doi_commit`,

this script downloads the PDF at `pdf_path` from the note repository at the pinned `commit`,
creates a Zenodo deposition (or a new version of the existing one), uploads the PDF, sets the
metadata, publishes it, and records `doi`, `zenodo_id` and `doi_commit` in `notes.yml`.

Environment:
  ZENODO_TOKEN      Personal access token with scopes `deposit:write` and `deposit:actions`.
  ZENODO_ENV        `production` to mint real DOIs on zenodo.org; anything else (the default)
                    uses sandbox.zenodo.org, whose DOIs are test DOIs.
  ZENODO_COMMUNITY  Optional Zenodo community identifier to submit each record to.

`--dry-run` prints the metadata that would be sent and changes nothing.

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
SANDBOX_DOI_PREFIX = "10.5072/"  # DataCite test prefix used by sandbox.zenodo.org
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


def fetch_pdf(repo_url: str, commit: str, pdf_path: str) -> bytes:
    m = re.match(r"^https://github\.com/([^/]+)/([^/]+?)/?$", repo_url)
    if not m:
        raise ValueError(f"Unsupported repo_url `{repo_url}`")
    owner, repo = m.group(1), m.group(2)
    url = f"https://raw.githubusercontent.com/{owner}/{repo}/{commit}/{pdf_path}"
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT})
    with urllib.request.urlopen(req, timeout=120) as resp:
        blob = resp.read()
    if not blob.startswith(b"%PDF-"):
        raise ValueError(f"{url} is not a PDF")
    return blob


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
    description = (
        f"<p>{html.escape(' '.join(str(entry['abstract']).split()))}</p>"
        f"<p>This note {kind_label} Bohner &amp; Peterson, <em>Dynamic Equations on Time "
        f"Scales</em> (Birkhäuser, 2001), {html.escape(str(entry['bp_reference']))}. Its results are verified in "
        f'Lean 4 in <a href="{repo_url}/tree/{commit}">{repo_url}</a> at commit '
        f"<code>{commit[:10]}</code>, on top of the TimeScales library.</p>"
        f'<p>Listed in the Archive of Formalized Time Scales as {entry["id"]} '
        f'(<a href="{SITE_ARCHIVE_URL}#{entry["id"]}">{SITE_ARCHIVE_URL}#{entry["id"]}</a>). '
        "AFTS certifies only that the Lean code compiles with no sorry and standard axioms; "
        "it is not peer review.</p>"
    )
    keywords = list(dict.fromkeys(list(entry.get("keywords") or []) + ["AFTS", "Lean 4", "time scales"]))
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
        "related_identifiers": [
            {
                "identifier": f"{repo_url}/tree/{commit}",
                "relation": "isSupplementedBy",
                "resource_type": "software",
            },
            {"identifier": BP_DOI, "relation": "references", "resource_type": "publication-book"},
        ],
    }
    if community:
        metadata["communities"] = [{"identifier": community}]
    return metadata


# --------------------------------------------------------------------------------------------
# Zenodo deposit


def deposit(
    entry: dict[str, Any], api: str, token: str, community: str | None, new_record: bool
) -> tuple[str, int]:
    pdf = fetch_pdf(str(entry["repo_url"]), str(entry["commit"]), str(entry["pdf_path"]))
    filename = pathlib.PurePosixPath(str(entry["pdf_path"])).name

    if entry.get("zenodo_id") and not new_record:
        resp = api_json("POST", f"{api}/deposit/depositions/{entry['zenodo_id']}/actions/newversion", token)
        draft = api_json("GET", resp["links"]["latest_draft"], token)
        for f in draft.get("files", []):
            api_json("DELETE", f["links"]["self"], token)
    else:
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
    if doi_idx is None:
        block[1:1] = new
    else:
        block[doi_idx : doi_idx + 1] = new
    # A minted note has passed the verification gate and been merged, so it is no longer
    # "in review". Leave "archived" alone.
    block = [
        re.sub(rf"^({indent}status:\s*)\"?in-review\"?\s*$", r"\1verified", l.rstrip("\n")) + "\n"
        if re.match(rf"^{indent}status:", l)
        else l
        for l in block
    ]
    lines[start:end] = block
    path.write_text("".join(lines), encoding="utf-8")


def is_sandbox_doi(entry: dict[str, Any]) -> bool:
    return str(entry.get("doi", "")).startswith(SANDBOX_DOI_PREFIX)


def needs_deposit(entry: dict[str, Any], env: str = "sandbox") -> bool:
    if str(entry.get("doi", "")).strip() == "pending":
        return True
    if env == "production" and is_sandbox_doi(entry):
        # A test DOI from sandbox.zenodo.org: mint the real one.
        return True
    if env == "sandbox" and not is_sandbox_doi(entry):
        # Never touch a real DOI from the sandbox.
        return False
    return bool(entry.get("zenodo_id")) and str(entry.get("doi_commit", "")) != str(entry.get("commit", ""))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--notes", type=pathlib.Path, default=pathlib.Path("notes.yml"))
    parser.add_argument("--note-id", default=None, help="Only process this entry.")
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()

    env = "production" if os.environ.get("ZENODO_ENV", "").strip().lower() == "production" else "sandbox"
    api = API[env]
    data = yaml.safe_load(args.notes.read_text(encoding="utf-8")) or {}
    entries = [e for e in data.get("notes", []) if needs_deposit(e, env)]
    if args.note_id:
        entries = [e for e in entries if e.get("id") == args.note_id]
    if not entries:
        print("No notes need a DOI.")
        return 0
    community = os.environ.get("ZENODO_COMMUNITY", "").strip() or None
    token = os.environ.get("ZENODO_TOKEN", "").strip()

    if args.dry_run:
        for e in entries:
            new_record = not e.get("zenodo_id") or (env == "production" and is_sandbox_doi(e))
            print(f"# {e['id']} -> {api} ({'new record' if new_record else 'new version'})")
            print(json.dumps(build_metadata(e, community), indent=2, ensure_ascii=False))
        return 0
    if not token:
        print("ZENODO_TOKEN is not set; skipping DOI minting.", file=sys.stderr)
        return 0

    failures = 0
    for e in entries:
        try:
            new_record = not e.get("zenodo_id") or (env == "production" and is_sandbox_doi(e))
            doi, zid = deposit(e, api, token, community, new_record)
        except Exception as exc:  # noqa: BLE001
            failures += 1
            print(f"::error::{e['id']}: {exc}", file=sys.stderr)
            continue
        write_back(args.notes, str(e["id"]), doi, zid, str(e["commit"]))
        print(f"{e['id']}: minted {doi} (Zenodo {env} record {zid})")
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
