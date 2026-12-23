# Verified Time Scales Note (AFTS Tier 3) — Starter Template

A Tier 3 note is a short, Lean-verified contribution that does not warrant a standalone research
paper: it proves a result that Bohner & Peterson state without proof, corrects a statement in
Chapters 1–8, or records a small extension. It lives in its own repository, depends on
[`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales), and is never merged
into it. Once verified, AFTS deposits the note's PDF on Zenodo and mints a citable DOI.

## Layout

| Path | Contents |
|---|---|
| `Note/` | Lean formalization (rename freely; update `lakefile.toml`) |
| `scripts/audit_axioms.lean` | `#print axioms` for every main theorem |
| `AGENTS.md` | Onboarding rules for coding agents (Antigravity, Claude Code, Codex) |
| `paper/note.tex`, `paper/note.pdf` | The human-readable note (amsart). Commit the compiled PDF. |

## Quickstart

1. Copy the contents of `template-note/` into a new public GitHub repository.
2. Replace `MyTimeScalesNote`, `MyNote`, `YOUR_GITHUB_USER` and `YOUR_REPO`.
3. Build and audit:
   ```bash
   lake exe cache get
   lake build
   lake env lean scripts/audit_axioms.lean
   ```
4. Write `paper/note.tex`, compile it, and commit `paper/note.pdf`.
5. Open a [Note Submission Issue](https://github.com/timescales-lean/TimeScales/issues/new?template=submit-note.yml)
   (or a PR adding an entry with `doi: pending` to `notes.yml`) with the full commit SHA.

After the entry is merged, AFTS deposits the PDF at that commit on Zenodo under your name and
chosen license and writes the DOI back to `notes.yml`. A DOI is permanent; to revise the note,
change the pinned commit and a new Zenodo version is published. You retain 100% copyright.
