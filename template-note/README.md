# Verified Time Scales Note (AFTS Tier 3) — Starter Template

A Tier 3 note is a short, Lean-verified contribution that does not warrant a standalone research
paper: it proves a result that Bohner & Peterson state without proof, corrects a statement in
Chapters 1–8, or records a small extension. It lives in its own repository, depends on
[`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales), and is never merged
into it. Once verified and merged, it is listed on AFTS; authors may link an existing DOI/arXiv
preprint or opt into a maintainer-triggered Zenodo DOI.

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
   (or a PR adding an entry to `notes.yml`) with the full 40-character commit SHA.

Listing on AFTS is separate from Zenodo archival. Supply an existing `doi` or `arxiv` ID if you
have one, omit both for AFTS listing only, or set `zenodo_opt_in: true` together with
`ai_disclosure` (state `"None"` if no AI tools were used) and complete the PR checklist to request
a maintainer-triggered Zenodo DOI under your name and chosen open license. You retain 100% copyright.
