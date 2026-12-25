# Formalized Time Scales Paper — Starter Template

Spin up a new Lean 4 paper formalization built on
[`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales)
in minutes.

## Quickstart

1. Copy the contents of `template/` into a new public GitHub repository.
2. Replace `MyTimeScalesPaper`, `YOUR_GITHUB_USER`, and `YOUR_REPO` in
   `lakefile.toml`, `docbuild/lakefile.toml`, and `blueprint/src/web.tex`.
3. Add the GitHub repository topic **`timescales-lean`** if you would like to opt into the
   **Active Community Projects** feed automatically.
4. Build locally:
   ```bash
   lake exe cache get
   lake build
   lake env lean scripts/audit_axioms.lean
   ```
5. Enable **Settings → Pages → Source: GitHub Actions** so pushes automatically deploy your
   `/blueprint/` and `/docs/`.
6. **Using an AI coding agent?** Open this repository in **Antigravity**, **Claude Code**
   (optionally run `ln -s AGENTS.md CLAUDE.md`), or **OpenAI Codex** — the bundled
   `AGENTS.md` gives the agent AFTS's exact build, reuse, and axiom-audit rules.
7. **Optional blue-text corrected edition:** if formalization uncovered typos or missing
   hypotheses, consider preparing an unformatted LaTeX edition with fixes marked in blue
   (link an author-hosted copy via `corrected_paper_url` for subscription journals, or set
   `corrected_pdf_path` to include an open-rights / standalone errata PDF in the Zenodo record;
   never commit a publisher-typeset PDF).
8. When ready to archive in the **Archive of Formalized Time Scales (AFTS)**, open a
   [Submission Issue](https://github.com/timescales-lean/TimeScales/issues/new?template=submit-paper.yml)
   (or PR adding an entry to `papers.yml`). Listing on AFTS is separate from Zenodo archival:
   you may supply an existing `doi` or `arxiv` ID, omit both, or set `zenodo_opt_in: true` and
   `ai_disclosure` (state `"None"` if no AI tools were used) and complete the PR checklist to
   request a maintainer-triggered Zenodo DOI after merge. You retain 100% copyright and face
   zero publication embargo.
