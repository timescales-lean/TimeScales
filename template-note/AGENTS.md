# Agent Instructions (AFTS Tier 3 Verified Note)

This repository is a **Tier 3** verified note for the
[Archive of Formalized Time Scales (AFTS)](https://timescales.org/tier3.html),
built on top of [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales).
Once verified and merged into `notes.yml`, the note is listed on AFTS; authors may optionally
opt into a maintainer-triggered Zenodo DOI (`zenodo_opt_in: true` + `ai_disclosure`).

## Rules for Coding Agents (Antigravity, Claude Code, Codex)

1. **Toolchain & Dependency:** Keep `lean-toolchain` aligned with `timescales-lean/TimeScales`
   (`v4.36.0`) and depend on canonical `timescales-lean/TimeScales` in `lakefile.toml`.
2. **Reuse Core `TimeScales` APIs:** Import definitions and theorems directly from
   `TimeScales` instead of redefining them.
3. **Statement-First Fidelity:** State theorems cleanly against the exact Bohner & Peterson
   reference being corrected, proved, or extended. Clearly distinguish in both the Lean
   docstrings and `paper/note.tex` what is proved in Lean versus any contextual remarks.
4. **Zero-Sorry & Standard Axioms Only:** Compile cleanly with zero `sorry`, zero `admit`,
   zero custom `axiom`s, and only `[propext, Classical.choice, Quot.sound]`.
5. **Audit & Compiled PDF:**
   - List every main theorem in `scripts/audit_axioms.lean`.
   - Recompile and commit `paper/note.pdf` whenever `paper/note.tex` changes, since CI
     verifies the committed PDF at the pinned 40-character commit SHA.

## Mandatory Verification Commands

```bash
lake exe cache get   # run once to fetch prebuilt Mathlib caches
lake build
lake env lean scripts/audit_axioms.lean
```
