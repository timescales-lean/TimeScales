# Agent Instructions (AFTS Tier 2 Formalized Paper)

This repository is a **Tier 2** paper formalization for the
[Archive of Formalized Time Scales (AFTS)](https://timescales.org/tier2.html),
built on top of [`timescales-lean/TimeScales`](https://github.com/timescales-lean/TimeScales).

## Rules for Coding Agents (Antigravity, Claude Code, Codex)

1. **Toolchain & Dependency:** Keep `lean-toolchain` aligned with `timescales-lean/TimeScales`
   (`v4.36.0`) and keep the canonical Git dependency on `timescales-lean/TimeScales` in
   `lakefile.toml` before submitting to `papers.yml`.
2. **Reuse Core `TimeScales` APIs:** Always inspect existing modules in `TimeScales`
   (`TimeScale`, `T.σ`, `T.ρ`, `T.μ`, `T.kappa`, `T.HasDeltaDerivAt`, `T.IsRdContinuous`,
   `T.deltaIntegral`, `T.IsRegressive`, `T.deltaExp`, `TimeScale.HilgerPlane`, etc.)
   before defining new objects. Do not duplicate core definitions.
3. **Statement-First Workflow & Fidelity:** Scaffold exact theorem statements matching the
   source paper before writing proofs. Never silently weaken hypotheses to make a proof pass.
   If the paper contains a typo, missing hypothesis, or counterexample, state and prove the
   true mathematical result and document the exact discrepancy clearly.
4. **Zero-Sorry & Standard Axioms Only:** Every submitted commit must compile cleanly with
   zero `sorry`, zero `admit`, zero custom `axiom` declarations, and only
   `[propext, Classical.choice, Quot.sound]`.
5. **Audit, Blueprint & Blue-Text Hygiene:**
   - Add `#print axioms <Decl>` for every main theorem in `scripts/audit_axioms.lean`.
   - Keep `blueprint/src/` and `blueprint/lean_decls` synchronized with Lean declarations.
   - Never commit a publisher-typeset PDF (Version of Record) to the repository; if preparing
     an unformatted "blue-text" corrected edition, either host it on the author's website
     (`corrected_paper_url`) or commit only an unformatted open-rights / standalone errata
     companion (`corrected_pdf_path`).

## Mandatory Verification Commands

```bash
lake exe cache get   # run once to fetch prebuilt Mathlib caches
lake build
lake env lean scripts/audit_axioms.lean
```
