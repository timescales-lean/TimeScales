## Summary

<!-- Briefly describe your Tier 1 core library change, Tier 2 paper submission (`papers.yml`), or Tier 3 note submission (`notes.yml`). -->

- **Tier:** Tier 1 (Core) / Tier 2 (`papers.yml`) / Tier 3 (`notes.yml`)
- **AFTS ID (if Tier 2 / Tier 3):** `AFTS-...`

## Standard Verification Checklist

- [ ] Repository builds cleanly (`lake build`) at the pinned commit with `0 sorry`, `0 admit`, and `0` custom `axiom` declarations.
- [ ] Axiom audit (`scripts/audit_axioms.lean`) reports only `[propext, Classical.choice, Quot.sound]`.
- [ ] Only human authors are listed in `authors` (AI/LLM tools cannot be listed as authors or contributors).
- [ ] Tier 2: `blueprint_url` is live (HTTP 200). Tier 3: `pdf_path` points to a compiled PDF committed at the pinned commit.

## Optional Zenodo DOI Request

> **Listing on AFTS does not automatically mint a Zenodo DOI.**
> Leave this section unchecked if you already have a DOI or arXiv preprint, or if you prefer AFTS listing only without Zenodo archival.
>
> To request a maintainer-triggered Zenodo DOI, set `zenodo_opt_in: true` and provide `ai_disclosure` in `notes.yml` or `papers.yml` (omitting `doi`), and confirm **all** items below:

- [ ] **Author license & rights consent:** All listed author(s) consent to archival and publication on Zenodo under the open license specified in `notes.yml` / `papers.yml` (e.g., `CC-BY-4.0` for Tier 3 text, `Apache-2.0` for Tier 2 code), hold rights to archive every included file (never a publisher's typeset Version of Record), and understand published Zenodo DOIs are permanent.
- [ ] **Zenodo scholarly & AI policy compliance:** The submission is grounded in genuine scholarly research conducted by human authors (not an unreviewed or raw AI-generated paper/survey), no AI/LLM tool is listed as an author or contributor, and the human author(s) take full scholarly and legal responsibility for all deposited content.
- [ ] **Human semantic alignment review:** A human has verified semantic alignment between the Lean 4 declarations (definitions, hypotheses, and theorems) and the prose statements in the companion PDF / manuscript.
- [ ] **Bibliographic reference verification:** All bibliographic references and citations in the companion PDF have been checked by a human for accuracy.
- [ ] **Accurate AI/LLM disclosure:** Any AI/LLM assistance (or an explicit statement such as `"None"` if no AI tools were used) is accurately disclosed in `ai_disclosure` in `notes.yml` / `papers.yml`, and in the companion PDF whenever AI assistance was used.
