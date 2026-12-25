# Agent Instructions (`timescales-lean/TimeScales`)

This repository hosts the **Tier 1** canonical Lean 4 / Mathlib formalization of
Bohner & Peterson's *Dynamic Equations on Time Scales* (Chapters 1–8 and Nabla
calculus) together with the **Archive of Formalized Time Scales (AFTS)** portal,
registries (`papers.yml`, `notes.yml`), verification scripts, and starter templates.

Before editing Tier 1 Lean modules, read the full contribution skill:
- `.claude/skills/contribute-timescales-core/SKILL.md`

## Core Rules

1. **Toolchain:** Match `lean-toolchain` (`v4.36.0`) and `lake-manifest.json`; do not
   bump Lean or Mathlib inside a mathematical or portal PR.
2. **Tier Boundaries:**
   - **Tier 1 (`TimeScales/`):** Reusable core textbook theory (Bohner & Peterson
     Ch. 1–8 + Nabla). Uses Lean 4's module system (`module`, `public import ...`,
     `@[expose] public section`) and topical `TimeScale.*` namespaces (no `BPCh*`).
   - **Tier 2 (`papers.yml`, `template/`):** Standalone research papers in external
     author-owned repos.
   - **Tier 3 (`notes.yml`, `template-note/`):** Short Lean-verified gap-fills,
     corrections, or extensions in external repos with a committed PDF (and optional
     maintainer-triggered Zenodo DOI).
3. **Mathematical Fidelity:** Scaffold theorem statements first and check them against
   the printed text before writing proofs. Never silently weaken a theorem. Record any
   corrected formulas, added hypotheses, or intentional omissions in
   `FORMALIZATION_NOTES.md`.
4. **Zero-Sorry & Standard Axioms:** Every Lean contribution must compile with 0
   `sorry`, 0 `admit`, 0 custom `axiom`s, and only `[propext, Classical.choice, Quot.sound]`.
5. **Integration Updates (Tier 1 PRs):** Export new modules in `TimeScales.lean`, add
   main theorems to `scripts/audit_axioms.lean`, update `blueprint/src/` and
   `blueprint/lean_decls`, and update `scripts/build_site.py` / `README.md` when adding
   modules or chapters.

## Mandatory Verification Commands

Always run `lake exe cache get` once before your first build so Mathlib `.olean`s are
fetched instead of compiled from source.

- For Lean changes:
  ```bash
  lake build
  lake env lean scripts/audit_axioms.lean
  python3 scripts/audit_repo.py
  ```
- For website / registry changes:
  ```bash
  python3 scripts/build_site.py --out _site
  ```
- For testing a Tier 2 or Tier 3 submission locally:
  ```bash
  python3 scripts/verify_submission.py --registry papers --paper-id AFTS-YYYY-NNN --local-repo /path/to/repo --skip-http
  python3 scripts/verify_submission.py --registry notes --paper-id AFTS-N-YYYY-NNN --local-repo /path/to/repo
  ```
