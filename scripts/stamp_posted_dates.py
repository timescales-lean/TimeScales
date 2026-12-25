#!/usr/bin/env python3
"""Record the date each AFTS entry was posted, in `papers.yml` (Tier 2) and `notes.yml` (Tier 3).

An entry is posted on AFTS when the pull request that adds it is merged into `main`. After every
such merge, `.github/workflows/stamp-posted-dates.yml` runs this script, which adds

    posted: "YYYY-MM-DD"

right after the `year:` line of every entry that has no `posted` field yet, using today's date
in America/Chicago. Entries that already have a `posted` date are left alone, so a later edit
to an entry never changes the date it was first posted.

`--backfill` instead takes each missing date from git history: the first commit on the
first-parent history of the current branch whose registry file contains the entry's ID, with the
commit date in America/Chicago. It was used once to date the entries posted before this script
existed.

The file is edited line by line so that comments and formatting are kept.
"""

from __future__ import annotations

import argparse
import datetime as dt
import pathlib
import re
import subprocess
import sys
from zoneinfo import ZoneInfo

AFTS_TZ = ZoneInfo("America/Chicago")
DEFAULT_FILES = ("papers.yml", "notes.yml")
ID_LINE = re.compile(r"^(\s*)-\s+id:\s*\"?([A-Za-z0-9-]+)\"?\s*$")


def entry_blocks(lines: list[str]) -> list[tuple[str, int, int, str]]:
    """Return (id, start, end, field indent) for every registry entry in the file."""
    starts = [(i, m) for i, l in enumerate(lines) if (m := ID_LINE.match(l))]
    blocks = []
    for k, (i, m) in enumerate(starts):
        end = starts[k + 1][0] if k + 1 < len(starts) else len(lines)
        # Stop at the first line that is not part of this entry (a top-level key or comment).
        for j in range(i + 1, end):
            if lines[j].strip() and not lines[j].startswith(m.group(1) + " "):
                end = j
                break
        blocks.append((m.group(2), i, end, m.group(1) + "  "))
    return blocks


def date_from_history(path: pathlib.Path, entry_id: str) -> str | None:
    """Date (America/Chicago) of the first first-parent commit whose `path` contains `entry_id`."""
    log = subprocess.run(
        ["git", "log", "--first-parent", "--reverse", "--format=%ct", f"-Sid: {entry_id}", "--", path.name],
        cwd=path.parent,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.split()
    if not log:
        return None
    return dt.datetime.fromtimestamp(int(log[0]), AFTS_TZ).date().isoformat()


def stamp(path: pathlib.Path, today: str, backfill: bool) -> list[str]:
    lines = path.read_text(encoding="utf-8").splitlines(keepends=True)
    stamped: list[str] = []
    # Work from the bottom up so that inserting a line keeps earlier indices valid.
    for entry_id, start, end, indent in reversed(entry_blocks(lines)):
        block = lines[start:end]
        if any(re.match(rf"^{indent}posted:", l) for l in block):
            continue
        date = date_from_history(path, entry_id) if backfill else today
        if date is None:
            print(f"{path.name}: {entry_id}: not found in git history; left without a date", file=sys.stderr)
            continue
        year_at = next((k for k, l in enumerate(block) if re.match(rf"^{indent}year:", l)), None)
        at = start + (year_at + 1 if year_at is not None else 1)
        lines.insert(at, f'{indent}posted: "{date}"\n')
        stamped.append(f"{entry_id} -> {date}")
    if stamped:
        path.write_text("".join(lines), encoding="utf-8")
    return list(reversed(stamped))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("files", nargs="*", default=list(DEFAULT_FILES))
    parser.add_argument("--backfill", action="store_true", help="take missing dates from git history")
    parser.add_argument("--today", help="override today's date (YYYY-MM-DD), for testing")
    args = parser.parse_args()

    today = args.today or dt.datetime.now(AFTS_TZ).date().isoformat()
    for name in args.files:
        path = pathlib.Path(name).resolve()
        if not path.exists():
            continue
        for line in stamp(path, today, args.backfill):
            print(f"{path.name}: posted {line}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
