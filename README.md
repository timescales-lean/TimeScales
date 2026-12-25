# TimeScales & Archive of Formalized Time Scales (AFTS)

A canonical, versioned Lean 4 / Mathlib formalization of Martin Bohner and Allan Peterson's
*Dynamic Equations on Time Scales: An Introduction with Applications* (Birkhäuser, 2001),
covering **Chapters 1–8** with zero `sorry`s and standard axioms
only — paired with the **Archive of Formalized Time Scales (AFTS)** community portal.

- **Web Portal:** `https://timescales.org/`
- **Interactive Blueprint:** `https://timescales.org/blueprint/`
- **Searchable API Docs:** `https://timescales.org/docs/`
- **Flagship Tier-2 Formalized Paper (`AFTS-2026-001`):** [`drspoulsen/ergodic-plane-lean`](https://github.com/drspoulsen/ergodic-plane-lean)

## Three-Tier Ecosystem

1. **Tier 1 — Core Foundation (`TimeScales`, this repository):** Clean, versioned Lake package for
   Bohner & Peterson Chapters 1–8, plus the AFTS registries (`papers.yml`, `notes.yml`), automated
   verification CI gate, opt-in community project scraper (`timescales-lean`), starter templates
   (`template/`, `template-note/`), browser sandboxes (`examples/live/`), and static portal (`site/`).
2. **Tier 2 — Individual Formalized Papers:** Independent, author-owned repositories importing
   `TimeScales` via Lake and publishing their own `leanblueprint` dependency graphs — with **zero
   copyright claim** and **zero publication embargo**. Merging a verified PR lists the entry on AFTS
   and stamps its `posted` date (`.github/workflows/stamp-posted-dates.yml`). Zenodo archival and
   DOI minting are **opt-in and maintainer-triggered**: authors who want an AFTS-minted DOI set
   `zenodo_opt_in: true` and provide `ai_disclosure` (state `"None"` if no AI tools were used),
   after which a maintainer runs the manual `Mint Zenodo DOI (Manual)` workflow
   (`.github/workflows/mint-note-doi.yml` -> `scripts/mint_paper_doi.py`).
3. **Tier 3 — Verified Notes:** Short, author-owned repositories that fill a gap in Bohner & Peterson,
   correct existing material, or record a small extension, each with a human-readable PDF. They are
   listed in `notes.yml` and verified by the same CI gate. Listing on AFTS is separate from Zenodo
   archival: authors may link an existing `doi` or `arxiv` preprint, list without a DOI, or opt in
   (`zenodo_opt_in: true` + `ai_disclosure`) for a maintainer-triggered Zenodo DOI
   (`.github/workflows/mint-note-doi.yml` -> `scripts/mint_note_doi.py`). They are never merged into
   the core library.

## Core Library Structure (`TimeScales`)

| Module | Book Section | Key Contents |
| --- | --- | --- |
| `TimeScales/Basic.lean` | §1.1 | `TimeScale` (`SetLike TimeScale ℝ`), jump operators `σ` / `ρ`, graininess `μ`, point classifications, truncated set `T^κ`, countability of scattered points |
| `TimeScales/Induction.lean` | §1.1 (Thm. 1.7) | Time Scale Induction Principle (filter, `ε`-`δ`, interval `[a, b]`, and backward variants) |
| `TimeScales/DeltaDeriv.lean` | §1.2 (Thms. 1.16, 1.20) | `HasDeltaDerivAt` into arbitrary real normed spaces `E`, `σ`-shift identity, linearity, both symmetric product rules, quotient rule, Mean Value Inequality, Constant Function Theorem |
| `TimeScales/Examples.lean` | §1.3 | Concrete instances: `ℝ`, `[a, b]`, `ℤ`, `hℤ` (`h > 0`), `q^ℕ₀`, and `q^ℤ ∪ {0}` (`q > 1`) |
| `TimeScales/RdContinuous.lean` | §1.4 (Thms. 1.60, 1.65) | Regulated and rd-continuous functions (`C_rd`), rd-continuity of `σ` and `μ`, algebraic closure, boundedness on `[a, b] ∩ T`, Borel measurability |
| `TimeScales/DeltaIntegral.lean` | §1.4 (Thms. 1.74–1.77) | Lebesgue `Δ`-measure `μ_Δ`, `μ_Δ([a, b)) = b - a`, signed `Δ`-integral, FTC Parts I & II, integration by parts, specializations to `ℝ` and `ℤ` |
| `TimeScales/PreDifferentiable.lean` | §1.4 (Def. 1.62, Thms. 1.67, 1.70, Cor. 1.68, Def. 1.71), Thm. 8.13 | Pre-differentiable functions with a countable exceptional set, mean value theorem, countably many discontinuities and integrability of regulated functions, pre-antiderivatives and the Cauchy integral, unique pre-antiderivative with an initial value |
| `TimeScales/Limits.lean` | §1.7 (Thms. 1.115, 1.119–1.120) | Intermediate Value Theorem and L'Hôpital rules at finite left-dense points and `+∞` |
| `TimeScales/Leibniz.lean` | §1.7 (Thm. 1.117, Ex. 1.118) | Differentiating `∫_a^t f(t, r) Δr` and `∫_t^b f(t, r) Δr` in `t` (time scale Leibniz rule), with the printed hypotheses and a weaker form |
| `TimeScales/HilgerPlane.lean` | §2.1 | Hilger complex plane, real and alternating axes, imaginary circle, Hilger real and imaginary parts, pointwise circle operations, generalized square, inverse cylinder transformation |
| `TimeScales/Regressive.lean` | §2.2 (Thms. 2.26, 2.46) | Regressive functions `ℛ`, circle operations `⊕` / `⊖`, bundled `AddCommGroup (Regressive T 𝕂)`, positively regressive subgroup `ℛ^+` |
| `TimeScales/Exponential.lean` | §2.2 (Thms. 2.33, 2.36, 2.48) | Hilger cylinder transformation `ξ_h`, generalized exponential `e_p(t, t₀)`, IVP existence & uniqueness, algebraic identities, positivity on `ℛ^+` |
| `TimeScales/LinearEquations.lean` | §2.3–2.4, §6.1 (Thms. 2.74, 2.77, 6.4) | Variation of constants for `y^Δ = p y + f` and adjoint `y^Δ = -p y^σ + f`, Gronwall's inequality |
| `TimeScales/TaylorMonomials.lean` | §1.6 | Taylor monomials, bounds and continuity |
| `TimeScales/SecondOrder/` | §3.1–3.9 | Second-order equations, Wronskians, uniqueness for initial value problems (Theorem 3.4; existence not formalized), hyperbolic and trigonometric functions, reduction of order, factoring, variation of parameters and annihilators |
| `TimeScales/Laplace/` | §3.10 | Laplace transforms and convolution |
| `TimeScales/SelfAdjoint/` | §4.1–4.5 | Self-adjoint equations, oscillation, boundary value problems and Sturm–Liouville eigenvalues |
| `TimeScales/Systems/` | §5.1–5.5 | Linear systems, matrix exponentials, self-adjoint systems, asymptotics, and higher-order equations |
| `TimeScales/Inequalities/` | §6.1–6.6 | Comparison theorems, Bernoulli and Bihari inequalities, Hölder, Cauchy–Schwarz, Minkowski and Jensen inequalities, Opial and Wirtinger inequalities, Lyapunov's inequality (scalar and for linear Hamiltonian systems), upper and lower solutions and uniqueness for boundary value problems. Not formalized: Theorem 6.47 and the Schauder-based existence results of §6.6 |
| `TimeScales/Symplectic/` | §7.1–7.3 | Symplectic and Hamiltonian matrices and systems, Wronskian identity, conjoined bases, Riccati equations, Moore–Penrose inverse, focal points, transformations, reduction of order, and trigonometric systems. Reid's roundabout Theorem 7.43, stated without proof in the book, is formalized separately in [`John-M-Davis-Baylor/lean-reid-roundabout`](https://github.com/John-M-Davis-Baylor/lean-reid-roundabout) |
| `TimeScales/Extensions/` | §8.1–8.4 | Measure chains and their derivative (every time scale is a measure chain; Pospíšil's lexicographic chain); pre-differentiability, the mean value theorem and Theorem 8.12 on measure chains; local existence and uniqueness for `x^Δ = f(t, x)` by Picard iteration, regressivity and global uniqueness, maximal solutions and global existence under linear growth; alpha derivatives on generalized time scales; nabla derivative, ld-continuity and nabla integral via the dual time scale `-T`; mixed Leibniz rules; Cauchy functions and variation of constants for `[p x^Δ]^∇ + q x = h` |
| `TimeScales/Nabla/` | *Advances in Dynamic Equations on Time Scales* (2003), Ch. 3, §§2–11 | Nabla calculus via duality with `-T`: `∇`-derivative, ld-continuity, `∇`-integral, `ν`-regressive group, nabla exponential `ê_p`, first and second order linear equations, Abel's theorem, nabla hyperbolic/trigonometric functions, reduction of order, the nabla Riccati equation, `ν`-regressive matrices, nabla matrix exponential, Liouville's formula, generalized polynomials `ĥ_k` |

The Chapter 3–6 formalizations and blueprint prose were contributed by John M. Davis
([@John-M-Davis-Baylor](https://github.com/John-M-Davis-Baylor)). Chapters 3–5 were adapted from
[`BP-Ch3-lean` at `33c943b`](https://github.com/John-M-Davis-Baylor/BP-Ch3-lean/tree/33c943bf023aa3bede5d2c5c8134974e73c929a9),
[`BP-Ch4-lean` at `5e074cf`](https://github.com/John-M-Davis-Baylor/BP-Ch4-lean/tree/5e074cfd10bfbafde3b8eb17cd8ce1e930919dcd)
and [`BP-Ch5-lean` at `1a6c147`](https://github.com/John-M-Davis-Baylor/BP-Ch5-lean/tree/1a6c147b9a9e48828603bbdd232b1a80e0f40235);
Chapter 6 was developed directly in this repository, as were Chapters 7 and 8
(`TimeScales/Symplectic/`, `TimeScales/Extensions/`).
See [formalization notes](FORMALIZATION_NOTES.md) for corrections, assumptions, and omissions;
for example, Chapter 3's Theorem 3.4 establishes uniqueness, while its existence result is deferred,
and Chapter 6's Schauder-based existence results (Theorems 6.49–6.61) are not yet formalized.

## Building, Auditing & Local Portal Preview

```bash
lake exe cache get
lake build
python3 scripts/audit_repo.py
python3 scripts/build_site.py --out _site
python3 -m http.server -d _site 8000
```

## Importing `TimeScales` in Your Paper

Add to your `lakefile.toml` (or copy the ready-to-use [`template/`](template/)):

```toml
[[require]]
name = "TimeScales"
git = "https://github.com/timescales-lean/TimeScales.git"
rev = "main"
```

## Licensing & Governance

- Lean code: **Apache-2.0** (`LICENSE`).
- Blueprint prose: **CC-BY-4.0** (`blueprint/LICENSE`).
- AFTS claims **zero copyright** over archived papers and imposes **zero publication embargo**.
  Automated verification certifies only clean compilation (`0 sorry`s, standard axioms only) at the
  recorded commit and does not constitute peer review or mathematical endorsement.
