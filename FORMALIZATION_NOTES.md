# Formalization notes: Chapters 3–4

These notes are adapted from the Chapter 3 and Chapter 4 formalizations by John M. Davis ([@texasautiger](https://github.com/texasautiger)); see the source links in the README.

# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 3.
Each entry names the Lean declaration that carries the decision.

`TimeScale.IsCrdDelta` bundles delta differentiability on `T.kappa` with
pointwise rd-continuity of its derivative relative to `T` at points of `T.kappa`.
`TimeScale.IsCrdDelta2` repeats that condition for the first derivative on the
first truncated time scale. The latter is not closed under products in general:
on `T = [0, 1] ∪ [2, 3]`, the identity satisfies `IsCrdDelta2`, but the delta
derivative of its square jumps at `1` and is not delta differentiable there.

When checking a suspected literature erratum, prefer a counterexample satisfying all
the theorem's hypotheses simultaneously; a counterexample to one conclusion in isolation
may fail another standing hypothesis.

## Corrections and reconstructions (agreed with John M. Davis, 2026-12-03)

1. **Rebuilt formulas.** The text extract of the book used for the scaffold lost several
   displayed formulas. They were rebuilt from the surrounding proofs and should be compared
   with the printed page when convenient:
   - Lemma 3.9 (i)–(iii): `W = y₁^σ y₂^Δ - y₁^Δ y₂^σ`, `W^Δ = y₁^σ y₂^ΔΔ - y₁^ΔΔ y₂^σ`,
     `W^Δ = (-p + μq) W` (`TimeScale.SecondOrder.wronskian_eq_sigma`, `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian`,
     `TimeScale.SecondOrder.hasDeltaDerivAt_wronskian_of_isSolution`).
   - Equation (3.6): `x^ΔΔ + p x^{Δσ} + q x^σ = 0` (`TimeScale.SecondOrder.IsSolutionSigma`).
   - Equation (3.29) and `z^⟨2⟩ = z²/(1 + μz)` (`TimeScale.SecondOrder.angleSq`,
     `TimeScale.SecondOrder.isSolutionSigma_deltaExp_of_riccati`).
   - Equations (3.30)/(3.31) and Lemma 3.52 (iii): `(p ± q)^⟨2⟩ = q² - p²`
     (`TimeScale.SecondOrder.Cond331`, `TimeScale.SecondOrder.pospisil_lemma`).
   - The solution formulas of Theorems 3.16, 3.24 and the four parts of Theorem 3.99
     (`TimeScale.SecondOrder.fundamental_deltaExp`, `TimeScale.SecondOrder.fundamental_coshΔ_mul_deltaExp`, `TimeScale.Laplace.shifting`).

2. **Theorem 3.34, Wronskian.** The text gives the Wronskian of `e_p` and
   `e_p ∫ 1/(1 + pμ)` as `e_{μα²/4}(·, t₀)`. By Abel's theorem (Theorem 3.10) it is
   `e_{μβ-α}(·, t₀) = e_{μα²/4-α}(·, t₀)`; on `T = ℝ` the printed form gives `1` instead of
   `e^{-α(t-t₀)}`. Lean states the Abel form (`TimeScale.SecondOrder.fundamental_reductionOfOrder`).

3. **Theorem 3.112 hypotheses.** Parts (vi)–(viii) divide by `α² - β²`, so the hypothesis
   `α ≠ β` is strengthened to `α² ≠ β²` (`TimeScale.Laplace.conv_sinΔ_sinΔ`, `TimeScale.Laplace.conv_cosΔ_cosΔ`,
   `TimeScale.Laplace.conv_sinΔ_cosΔ`). Parts (ix)–(x) are wrong as printed off `T = ℝ`: see item 9.
   Parts (xi)–(xii) were transcribed from the printed page (p. 132, supplied by John
   2026-12-03); they hold as printed (`TimeScale.Laplace.conv_sinΔ_taylorMono`,
   `TimeScale.Laplace.conv_cosΔ_taylorMono`). The two parity cases share one sum, since the book's upper
   limits are `k/2` and `(k+1)/2 - 1` in natural-number division (`TimeScale.Laplace.sinTaylorRHS`,
   `TimeScale.Laplace.cosTaylorRHS`).

4. **Initial point in `T^κ` for the IVP formulas (agreed 2026-12-03).** Theorems 3.24, 3.32
   and 3.34 state `t₀ ∈ T`, but the initial condition `y^Δ(t₀) = y₀'` only makes sense where
   `y^Δ(t₀)` is determined, i.e. `t₀ ∈ T^κ` (at a left-scattered maximum every value is a
   `Δ`-derivative). Lean takes `t₀ ∈ T^κ` in these theorems, as the book already does in
   Theorem 3.16 (`TimeScale.SecondOrder.fundamental_coshΔ_mul_deltaExp`, `TimeScale.SecondOrder.fundamental_cosΔ_mul_deltaExp`,
   `TimeScale.SecondOrder.fundamental_reductionOfOrder`). For the same reason the Wronskian formula in
   Theorem 3.16 is stated on `T^κ` (`TimeScale.SecondOrder.fundamental_deltaExp`).

5. **`p ∈ C_rd` in Lemmas 3.18 and 3.26.** The book's standing hypothesis `p ∈ C_rd`
   (Definition 3.17) is an explicit argument of `TimeScale.SecondOrder.hasDeltaDerivAt_coshΔ`,
   `TimeScale.SecondOrder.coshΔ_sq_sub_sinhΔ_sq`, `TimeScale.SecondOrder.hasDeltaDerivAt_cosΔ`, `TimeScale.SecondOrder.cosΔ_sq_add_sinΔ_sq`;
   it does not follow from `∓μp² ∈ ℛ`.

6. **Theorem 3.63.** The regressivity condition (3.36) is kept as a hypothesis (`_hreg`) to
   match the book, but the proof does not use it: the hypotheses `λᵢ/t ∈ ℛ` are what is needed
   (`TimeScale.SecondOrder.eulerCauchy_fundamental`).

7. **Theorem 3.73, rd-continuity of the integrand.** The book differentiates
   `∫_{t₀}^t (y₁^σ y₂(t) - y₂^σ y₁(t)) g / W^σ Δτ` without comment. In Lean the integrand must
   be rd-continuous before the integral can be differentiated, and `1/W^σ` is not obviously so.
   The proof replaces `W(σ(τ))` on `T^{κ²}` by its Abel form `e_{-p+μq}(σ(τ), b) W(b)`
   (Theorem 3.10) and notes that values outside `T^{κ²}` do not affect rd-continuity
   (`TimeScale.SecondOrder.isRdContinuous_div_wronskian_sigma`). The theorem takes `t₀ ∈ T^κ`, as in the book
   (`TimeScale.SecondOrder.variationOfParameters`).

8. **§3.10, limits along `T`.** The improper integral and all limits "as `t → ∞`" are taken
   along `t ∈ T` (`TimeScale.Laplace.atTopT`), since values off `T` are meaningless. Theorem 3.84 takes
   `T` to be a `T₀` (`TimeScale.Laplace.HasLaplace.linear`). Parts (iii)–(iv) of the Shifting Theorem 3.99
   assume `α ± β ∈ ℛ`, which is equivalent to `-μr² ∈ ℛ` for `r = β/(1 + μα)`, i.e. to
   `sinh_r`, `cosh_r` being defined (`TimeScale.Laplace.shifting`).

9. **Theorem 3.112 (ix)–(x) corrected (found 2026-12-03).** The printed
   `(sin_α * sin_α)(t) = sin_α(t, 0)/(2α) - (t/2) cos_α(t, 0)` and
   `(cos_α * cos_α)(t) = sin_α(t, 0)/(2α) + (t/2) cos_α(t, 0)` hold on `T = ℝ` only (on `ℤ`
   they already fail at `t = 2`). The correct general forms replace `t cos_α(t, 0)/2` by
   `(e_{iα}(t, 0) ∫₀^t 1/(1 + iαμ) Δs + e_{-iα}(t, 0) ∫₀^t 1/(1 - iαμ) Δs)/4`, which follows
   from Theorem 3.112 (ii) (`TimeScale.Laplace.conv_sinΔ_self`, `TimeScale.Laplace.conv_cosΔ_self`).

10. **Theorem 3.106 and Corollary 3.110: hypotheses and the `h_k` cases.** Both are proved for
   every kernel `e_α, cosh_α, sinh_α, cos_α, sin_α, h_k` (`TimeScale.Laplace.hasLaplace_conv`,
   `TimeScale.Laplace.conv_comm`). For each exponent `λ` of an exponential-type kernel the convolution
   theorem assumes `e_λ e_{⊖z} → 0` and `(e_λ * g) e_{⊖z} → 0`, which is what the book's proof
   uses through Theorem 3.87 and Example 3.91; for `h_k` it assumes `h_j e_{⊖z} → 0` and
   `(h_j * g) e_{⊖z} → 0` for `j ≤ k` (Theorems 3.89, 3.90). The `h_k` cases were first deferred
   (2026-12-03) and then completed after Theorem 1.117 was formalized (item 11). The book's
   proofs of these cases use Chapter 5 (the variation of constants formula, Theorem 5.119, and
   uniqueness for higher-order IVPs). We use instead:
   - `(h_{k+1} * g)^Δ = h_k * g` and `(h_0 * g)(t) = ∫₀^t g`, from Theorem 1.117
     (`TimeScale.Laplace.hasDeltaDerivAt_conv_taylorMono_succ`, `TimeScale.Laplace.conv_taylorMono_succ_eq`), so
     `ℒ{h_k * g} = ℒ{g}/z^{k+1}` follows from Theorem 3.89 (`TimeScale.Laplace.hasLaplace_conv_taylorMono`);
   - `h_m * h_n = h_{m+n+1}` (`TimeScale.Laplace.conv_taylorMono_taylorMono`), which is symmetric in `m, n`;
   - `h_k * e_α = e_α * h_k`, both being the right-hand side of Theorem 3.112 (iii) for `α ≠ 0`
     and `h_{k+1}` for `α = 0` (`TimeScale.Laplace.conv_taylorMono_deltaExp`).

11. **Theorem 1.117: hypotheses.** `TimeScales/Leibniz.lean` proves Theorem 1.117 (i) and (ii)
   (`TimeScale.hasDeltaDerivAt_deltaIntegral_param`,
   `TimeScale.hasDeltaDerivAt_deltaIntegral_param_left`) under weaker hypotheses than printed,
   and the printed form as a corollary (`..._of_continuousWithinAt`). Continuity of `f` at
   `(t, t)` is only assumed when `σ(t) = t`; at a right-scattered `t`, boundedness of `f` near
   `(t, t)` suffices. This matters for the book's own application: for
   `f(t, s) = h_k(t, σ(s)) g(s)` with `g` rd-continuous, `f` is not continuous at `(t, t)` when
   `t` is right-scattered and left-dense (`σ(s) → t ≠ σ(t)` as `s → t⁻`), so the printed
   hypothesis fails there although the conclusion holds. The uniform estimate is assumed for
   `r ∈ [a, t)` (the book: `[a, σ(t)]`), and the integrability of `f(s, ·)`, implicit in the
   book, is assumed as rd-continuity. The proof splits `∫_a^s f(s, ·) = ∫_a^t f(s, ·) +
   ∫_t^s f(s, ·)` instead of following the printed estimate. The supporting facts about `h_k`
   (`|h_k(t, s)| ≤ |t - s|^k` and local Lipschitz bounds in each variable, hence continuity
   of `h_k(t, ·)`) are in `TimeScales/TaylorMonomials.lean`.

12. **Theorems 1.119–1.120, neighborhood-local hypotheses and `liminf`/`limsup`.**
    `TimeScales/Limits.lean` formalizes both Theorem 1.119 (zero-over-zero, including the
    explicit `EReal` `liminf`/`limsup` sandwich `TimeScale.lhopital_zero_zero_liminf_limsup_leftLimit`
    and `TimeScale.lhopital_zero_zero_liminf_limsup_atTop` for either sign `g' < 0` or `0 < g'`)
    and Theorem 1.120 (infinity form) under neighborhood-local hypotheses: `Δ`-differentiability
    of `f, g`, pointwise rd-continuity (`TimeScale.IsRdContinuousAt`) of `f', g'`, and the sign
    condition on `g'` are assumed only eventually along `T.leftLimitFilter t₀` (i.e., on some
    left neighborhood `L_ε(t₀)`) or along `T.atTopFilter` (i.e., on some `T ∩ Ioi M`). The
    interval estimates use interval-local FTC and monotonicity helpers
    (`TimeScale.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on`, `TimeScale.deltaIntegral_mono_on`,
    `TimeScale.monotoneOn_Icc_of_deltaDeriv_nonneg`) on compact subintervals `[s, t] ∩ T`, and
    positivity `g > 0` in Theorem 1.119 (for `g' < 0`) is deduced automatically from `g → 0`
    and `g' < 0` rather than assumed separately.

13. **Pre-differentiability (Definition 1.62 through Theorem 1.74).**
    `TimeScales/PreDifferentiable.lean`. `TimeScale.HasPreDeltaDeriv T f f' D` is Definition 1.62
    with the derivative named: `f'` is the derivative on `D`, and its values off `D` are
    irrelevant. The mean value theorem (Theorem 1.67) is `TimeScale.norm_sub_le_of_countable`, in a
    local form that only asks for the hypotheses on `[r, s]`, and `TimeScale.HasPreDeltaDeriv.norm_sub_le`
    as printed. The proof follows the book's induction, but the weight `∑_{t_n < t} 2^{-n}` is
    replaced by any bounded nondecreasing `φ` that jumps after each exceptional point
    (`TimeScale.exists_weight_of_countable`). Corollary 1.68 (i) is stated with a bound `M` on
    `D ∩ [r, s)` instead of a supremum over `U^κ ∩ D`, which is equivalent. In (iii) the two
    functions may have different regions of differentiation. Theorem 1.70 is not proved by the
    construction of Theorem 8.13: the pre-antiderivative is the Lebesgue `Δ`-integral
    (`TimeScale.hasPreDeltaDeriv_deltaIntegral`). This needs two facts the book does not state:
    a regulated function is continuous within `T` off a countable set
    (`TimeScale.IsRegulated.countable_not_continuousWithinAt`) and is `μ_Δ`-integrable on every
    `[a, b)` (`TimeScale.IsRegulated.integrableOn_Ico`, for values in a second-countable Banach
    space). The region of differentiation is `TimeScale.regulatedDiffSet`, the right-scattered
    points of `T^κ` and the points of continuity of `f`. Definition 1.71 is
    `TimeScale.IsPreAntiderivative`; the Cauchy integral `F(s) - F(r)` equals
    `TimeScale.deltaIntegral f r s` for every pre-antiderivative
    (`TimeScale.IsPreAntiderivative.sub_eq_deltaIntegral`). The proof of Theorem 1.74 in the book
    (a pre-antiderivative of an rd-continuous function is an antiderivative) is
    `TimeScale.IsPreAntiderivative.hasDeltaDerivAt`; Theorem 1.74 itself was already proved
    directly (`TimeScale.hasDeltaDerivAt_deltaIntegral`), which now goes through the more general
    `TimeScale.hasDeltaDerivAt_deltaIntegral_of_integrableOn`. Not formalized: Example 1.63 and
    Exercise 1.64 (routine examples).

## Other formalization choices

- **Theorem 3.45** is stated in `TimeScales/SecondOrder/NonconstantCoeff.lean` (not with §3.4) because it is
  proved from Theorems 3.49 and 3.50 (`z = q` solves the Riccati equation (3.29)). The second
  half (every solution is a combination) is proved on `T^κ` via Theorems 3.12 and 3.7.
- **Proof notes.** Theorem 3.7 also covers the degenerate case `T^{κ²} = ∅` (then
  `T^κ` has at most one point). Theorems 3.24 and 3.32 are proved by writing
  `cosh_{q/(1+μp)} e_p`, `sinh_{q/(1+μp)} e_p` (and the trigonometric analogues) as combinations
  of `e_{p±q}` (`e_{p±iq}`), using `p ⊕ ±q/(1+μp) = p ± q`, and then reusing Theorem 3.16.
- **`T^{κ²}` vs. `TimeScale.kappaN T 2` (Definition 1.27).** Bohner & Peterson's inductive
  truncation `T^{κ^{n+1}} = (T^{κ^n})^κ` is formalized in `TimeScales/Taylor.lean` via the
  set-level truncation operator `TimeScale.truncate` as `TimeScale.kappaN T n`, with higher
  derivatives `TimeScale.iterDeltaDeriv` taken on the restricted time scales `T^{κ^k}`
  (`TimeScale.kappaScale`). In Chapters 3–4, second derivatives in `IsTwiceDeltaDiff`, `IsInD`,
  `L2`, `L`, `IsSolutionSigma`, and boundary operators (`endBC`) are evaluated on `T` itself
  (and involve `x^Δ(σ(t))` or `x(σ(t))`), so Chapters 3–4 retain the strict shift set
  `TimeScale.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}` (`TimeScale.SecondOrder.kappa2`). Always
  `kappa2 T ⊆ kappaN T 2` (`TimeScale.kappa2_subset_kappaN_two`), and equality holds if and
  only if `T` has no left-dense point whose forward jump leaves `T^κ`
  (`TimeScale.kappa2_eq_kappaN_two_iff`, e.g. whenever `T^κ = T` or `ρ(max T)` is not
  left-dense). On a mixed scale such as `T = [0, 1] ∪ {2}`, `1 ∈ kappaN T 2 = [0, 1]` while
  `1 ∉ kappa2 T = [0, 1)`: at `t = 1`, `σ_T(1) = 2 ∉ T^κ`, and evaluating `L x(1) =
  (p x^Δ)^{Δ_{T^κ}}(1) + q(1) x(σ_T(1)) = 0` would contradict global IVP existence (Theorem 4.5,
  e.g. `x'' + x = 0`, `x(0) = 1`, `x'(0) = 0`), while `endBC` evaluates `x^Δ(σ_T(1)) = x^Δ(2)`
  outside `T^κ`. For `T` unbounded above, `kappa2 T = kappaN T 2 = T^κ = T`. At a point of
  `T^κ ∖ kappa2 T` the Chapters 3–4 equations place no constraint on `y^Δ`, so Theorem 3.4 and
  Abel's theorems (3.10, 3.13, 3.14) take `t₀ ∈ kappa2 T` rather than the book's `t₀ ∈ T^κ`.
- **Theorem 3.4** is proved in its uniqueness form only (`TimeScale.SecondOrder.IsSolution.eq_of_initial`).
  The book derives it from Corollary 5.90 (Chapter 5); existence is deferred.
- **Scalars.** All functions are `ℂ`-valued, as in TimeScales' `deltaExp`; the book's real
  hypotheses appear where needed (Theorems 3.24, 3.31, 3.32, 3.66, 3.99, 3.112).
- **Euler–Cauchy (§3.7)** equations are divided by `tσ(t) > 0` and stated as `L₂ y = 0` with
  `p = a/σ`, `q = b/(tσ)`.
- **Laplace transform (§3.10).** Inputs are assumed rd-continuous (the book: regulated). The
  book's "suitable assumptions" (3.52), (3.54), (3.55) are explicit limit hypotheses; for
  Theorem 3.90 the hypothesis is the limit for every `h_i`, `i ≤ k`, which is what the proof
  uses. Theorem 3.99 assumes `ShiftHyp` (the transform exists and `x e_{⊖z}`,
  `x^Δ e_{⊖z}` tend to `0`); it is proved, as in the book, by transforming the second order
  equation that `e_α sin_r` etc. satisfy.
- **Definition 3.77** (`TimeScale.SecondOrder.CanBeAnnihilated`) quantifies over the inductive
  truncated domain `t ∈ TimeScale.kappaN T n` matching Bohner & Peterson Definition 1.27.
- **Taylor monomials** `h_k` (§1.6) are defined for complex-valued functions in
  `TimeScale.taylorMono`; `TimeScale.hPoly` gives the real-valued version.

---

# Formalization notes

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 4.
Each entry names the Lean declaration that carries the decision.

The scaffold was written from a text extract of the book in which many displayed formulas are
lost or garbled; reconstructed formulas are marked as such and should be compared with the
printed page.

## Setting

1. **Real-valued functions.** Chapter 4 is about real equations (orderings, positivity,
   oscillation), so all functions are `ℝ → ℝ` (Chapter 3 used `ℂ`). The Wronskian and the
   Lagrange bracket are new real-valued definitions (`TimeScale.SelfAdjoint.wronskian`,
   `TimeScale.SelfAdjoint.lagrangeBracket`).

2. **The domain `𝔻` (§4.1).** The book asks that `x^Δ` be continuous on `T^κ`. With `p` only
   rd-continuous this contradicts Theorem 4.5: where `p` jumps, continuity of both `x^Δ` and
   `p x^Δ` forces `x^Δ = 0` for every solution, so the initial value problem with `x^Δ(t₀) ≠ 0`
   has no solution (e.g. `T = [0, 1] ∪ {2, 3}`, `p = 1` on `[0, 1)`, `p(1) = 2`). We ask instead
   that the quasi-derivative `p x^Δ` be continuous on `T^κ` (`TimeScale.SelfAdjoint.IsInD`); for continuous `p`
   the two definitions agree.

3. **`T^{κ²}`** is `TimeScale.SecondOrder.kappa2 T = {t ∈ T^κ | σ(t) ∈ T^κ}` as in Chapter 3; `Lx = f` is
   required on `T^{κ²}`.

4. **Theorem 4.5** (`TimeScale.SelfAdjoint.exists_isSolution`, `TimeScale.SelfAdjoint.IsSolution.eq_of_initial`). The book
   cites Corollary 7.12 / Theorem 8.20; it is proved here directly for the system
   `x^Δ = y/p`, `y^Δ = -q x - (qμ/p) y + f` with `y = p x^Δ` (uniqueness by local estimates and
   induction on `T`, forward existence by Picard iteration in the norm `sup |X(t)|/e_{2K}(t, a)`,
   backward existence from forward existence and uniqueness by linear algebra; see
   `TimeScales/SelfAdjoint/Picard.lean`). The system matrix satisfies `det(I + μA) = 1`, which gives backward
   uniqueness. See also item 28. The initial point is taken in `T^κ` (the book: `T`), as in
   Chapter 3: at a left-scattered maximum `x^Δ(t₀)` is not determined by `x`.

28. **`1/p` must be rd-continuous** (found while proving Theorem 4.5). The book assumes only
    `p ∈ C_rd` and `p(t) ≠ 0`. At a left-dense, right-scattered point `p` may jump, and its left
    limit may be `0`; then Theorem 4.5 fails. Example: `T = [-1, 0] ∪ {1}`, `p(t) = -t` for
    `t < 0`, `p(0) = 1`, `q = 0`. Every solution of `(p x^Δ)^Δ = 0` on `[-1, 0)` has
    `p x^Δ = c`, so `x(t) = -c log|t| + d`, which is unbounded near `0` unless `c = 0`; the
    initial value problem with `x^Δ(-1/2) ≠ 0` has no solution. Corollary 7.12, which the book
    cites, needs the coefficient matrix (which contains `1/p`) to be rd-continuous. We add
    `1/p ∈ C_rd` to the standing hypotheses (`TimeScale.SelfAdjoint.SelfAdjointHyp.rdContinuous_inv_p`); it
    holds whenever `p` is continuous, or bounded away from `0`.

## §4.1

5. **Exercise 4.10 and Example 4.11** are not formalized: the definitions of `p` and `q` in
   Exercise 4.10 are lost in the text extract and could not be reconstructed reliably.

6. **Theorems 4.12 and 4.17** are stated as identities `Lx = e_α^σ (x^ΔΔ + a x^Δ + b x)` and
   `Lx = e_α (x^ΔΔ + α x^{Δσ} + b x^σ)` on `T^{κ²}` (`TimeScale.SelfAdjoint.selfAdjoint_form`,
   `TimeScale.SelfAdjoint.selfAdjoint_form_sigma`), which is what "can be written in self-adjoint form" means.
   (4.3) is assumed on `T` (at a maximum `μ = 0`, so this is the same as on `T^κ`).

7. **Theorem 4.19 (Prüfer).** (4.11) and (4.12) were rebuilt from (4.13), (4.14) of the proof.
   Since `φ` need not be continuous, the theorem is stated for `S = x/ϱ = sin φ` and
   `C = p x^Δ/ϱ = cos φ`, and asserts their `Δ`-differentiability, implicit in the book
   (`TimeScale.SelfAdjoint.prufer`).

8. **Cauchy function (Definition 4.21).** Defined for `s ∈ T^κ` (the book: `T^{κ²}`), with
   `x^Δ(σ(s), s) = 1/p(σ(s))` required only when `σ(s) ∈ T^κ`. In the variation of constants
   formula `∫_a^t x(t, s) f(s) Δs` with `t = max T` left-scattered, `s = ρ(t) ∉ T^{κ²}` contributes
   `μ(ρ(t)) x(t, ρ(t)) f(ρ(t))`, so `x(σ(s), s) = 0` is needed there too
   (`TimeScale.SelfAdjoint.IsCauchyFunction`).

9. **Theorem 4.24** is proved from Theorem 4.33 (variation of parameters) instead of the
   Leibniz rule (Theorem 1.117), which avoids regularity questions for `x(t, s)` in `s`
   (`TimeScale.SelfAdjoint.variationOfConstants`).

## §4.2

10. **Generalized zeros in `[a, b]`** (Definition 4.35): `x(t) = 0` with `t ∈ [a, b]`, or a sign
    change between `ρ(t)` and `t` with `a < t ≤ b` (`TimeScale.SelfAdjoint.IsGenZeroIn`).

11. **(4.19) needs `p > 0`.** (4.17) gives `p + μz = p x^σ/x`, which is `p(t)` at a right-dense
    `t`; Theorems 4.36 and 4.43 claim `p + μz > 0` without a sign condition on `p` (false on
    `T = ℝ` for `p = -1`, `q = 0`, `x = 1`). The Riccati equation is stated for `p ≠ 0`, the
    inequality for `p > 0` (`TimeScale.SelfAdjoint.riccati_of_no_genZero`,
    `TimeScale.SelfAdjoint.p_add_mu_mul_pos_of_no_genZero`). The same applies to `ρ₂ = p u u^σ > 0` in
    Theorem 4.59 (`TimeScale.SelfAdjoint.polya_factorization_pos`), and to the remark after Definition 4.35
    that the principal solution satisfies `p x x^σ > 0` (on `T = ℝ` with `p = -1`, `q = 0` the
    principal solution at `a` is `x(t) = a - t` and `p x x^σ = -(t - a)² < 0`); `p > 0` was
    added to `TimeScale.SelfAdjoint.principal_solution_pos` while proving it.

12. **(4.23) rebuilt** from the proof of Theorem 4.46 and Corollaries 4.47, 4.50:
    `∫_{a₀}^{b₀} q Δt ≥ p(a₀)/μ(a₀) + p(b₀)/μ(b₀)` (`TimeScale.SelfAdjoint.oscillatory_of_integral_ge`).

13. **Theorem 4.51.** (4.28) is stated as a lower bound for the lower limit of
    `∫_{t₁}^{t_k} q Δt` (allowing `+∞`). The book's proof that `z(t_k) → 0` treats only
    `z(t_k) ≥ 0` (`TimeScale.SelfAdjoint.oscillatory_of_seq_mu`).

14. **Definition 4.44** is formalized for `sup T = ∞`, the only case used (`TimeScale.SelfAdjoint.IsOscillatory`).

## §4.3

15. **The class `𝒜`.** `C¹_prd` functions are given with their derivative, via a finite
    partition into `C¹_rd` pieces (`TimeScale.SelfAdjoint.IsPiecewiseC1rd`, `TimeScale.SelfAdjoint.IsAdmissible`). The
    partition points are only required to be nondecreasing: a piece `[τ, τ]` of length zero says
    nothing about `u'`, so the class is the same, and the cut-off functions in the proof of
    Theorem 4.57 can use one fixed partition `a ≤ c ≤ σ(c) ≤ d ≤ σ(d) ≤ σ²(b)`.

16. **Theorem 4.56.** The cut-off function (`0` on `[a, c]`, `x` on `[σ(c), d]`, `0` on
    `[σ(d), σ²(b)]`) and the constants `C`, `D` were rebuilt from the proof
    (`TimeScale.SelfAdjoint.quadFunctional_cutoff`). The proof also covers `σ(c) = d` with `c < d`
    (`TimeScale.SelfAdjoint.quadFunctional_cutoff_aux`), which the proof of Theorem 4.57 needs: two consecutive
    right-scattered points `t₁ < σ(t₁)` with `x(t₁) = 0` and a sign change between `σ(t₁)` and
    `σ²(t₁)` give `c = t₁`, `d = σ(t₁)`, and the book's "`σ(c) < d`" cannot be arranged.

17. **Theorems 4.60, 4.61** are stated for both `ω = ∞` and `ω < ∞` with `ρ(ω) = ω`, limits
    along `T` (`TimeScale.SelfAdjoint.endFilter`).
    They also assume `a < ω` (`TimeScale.SelfAdjoint.BeforeEnd T a`), not only `a ∈ T`: for `a = ω < ∞` the
    interval `[a, ω)` is empty, and `∫_a^t Δs / γ₂(s) → 0` as `t → ω⁻`, so (4.29) fails for
    every choice of `γ₂` (`TimeScale.SelfAdjoint.trench_factorization`, `TimeScale.SelfAdjoint.exists_recessive`). The recessive
    solution is built as in the book's Theorem 4.61: if `∫_a^ω Δs / (p u u^σ) = L < ∞`, it is
    `u (L - ∫_a^t Δs / (p u u^σ))`, obtained as a global solution `L u - w` with `w(a) = 0`,
    `{u; w} = 1`; Trench's factorization is Pólya's factorization with the recessive solution.

29. **Theorem 4.53, converse.** "A positive solution on a subinterval `I` gives disconjugacy on
    `I`" needs the left end `c` of `I = [c, d]` to be a point of `T` (`TimeScale.SelfAdjoint.disconjugate_of_pos`):
    a generalized zero at `t > c` may come from a sign change between `ρ(t) < c` and `t`, where
    the positive solution is not controlled. For Exercise 4.58 the solution `x = 1` is positive on
    all of `T` and no such hypothesis is needed (`TimeScale.SelfAdjoint.disconjugate_q_zero`).

30. **Theorem 4.64 (Leighton–Wintner)** is proved without recessive solutions: if `x > 0` on
    `[t₀, ∞)`, the Riccati inequality gives `x^Δ < 0` on some `[T₁, ∞)`; at a minimum `m ≥ T₁` of
    `Q(t) = ∫_a^t q`, the function `p x^Δ + (∫_m^t q) x` is nonincreasing, so
    `x(t) ≤ x(m) + p(m) x^Δ(m) ∫_m^t Δs/p → -∞` (`TimeScale.SelfAdjoint.leighton_wintner`).

31. **Theorem 4.57 (Jacobi's condition).** In the converse direction, the cut-off function of
    Theorem 4.56 is admissible only after changing `u^Δ(c)` to `x^Δ(c)` when `μ(c) = 0` (the
    forward quotient `0/0 = 0` would not match the piece `x` at `c`); this changes `ℱ(u)` by
    nothing, since the right-dense point `c` has `Δ`-measure `0`. In the direct direction the
    book extends the Riccati solution `z` to `[a, σ²(b)]` "by making appropriate definitions";
    instead, the last step `[σ(b), σ²(b))` is computed directly:
    `z(σ(b)) u²(σ(b)) + μ(σ(b)) p(σ(b)) (u^Δ(σ(b)))² = u²(σ(b)) (p + μz)(σ(b)) / μ(σ(b)) ≥ 0`.
    The equality case uses that an rd-continuous function vanishing `Δ`-almost everywhere
    vanishes on `T`, and that `(u/x)^Δ = 0` on each piece, instead of Theorem 2.71
    (`TimeScale.SelfAdjoint.posDefOn_of_pos_solution`, `TimeScale.SelfAdjoint.disconjugate_of_posDefOn`).

## §4.4

18. **Boundary value problems** are posed for solutions on `[a, b]` (`TimeScale.SelfAdjoint.IsSolutionOn`,
    with `b ∈ T^{κ²}`); uniqueness is on `[a, σ²(b)]`.

19. **Theorem 4.73, symmetry.** The text extract reads `G(t, σ(s)) = G(σ(s), t)`, which fails on
    `T = ℤ`; (4.39) gives `G(σ(t), s) = G(σ(s), t)` (`TimeScale.SelfAdjoint.green_symm`).

20. **Theorem 4.80.** `G(t, s) < 0` fails when `σ(s) = σ²(b)` (e.g. `T = {0, 1} ∪ [2, 3]`,
    `a = 0`, `b = 2`, `s = 1`, `x^ΔΔ = 0`: `G(1, 1) = 0` by Corollary 4.76). We prove `G ≤ 0` on
    `[a, σ²(b)] × [a, b]` and `G < 0` under the extra hypothesis `σ(s) < σ²(b)`
    (`TimeScale.SelfAdjoint.greenFun_conjugate_neg`). The theorem also needs `a < σ²(b)` (found while proving
    it): for `a = σ²(b)` the equation is vacuously disconjugate on `[a, a]`, but the conjugate
    problem `x(a) = x(σ²(b)) = 0` has the nontrivial solution with `x(a) = 0`, `x^Δ(a) = 1`.
    Theorem 4.81 holds without it (for `a = σ²(b)` it only says `u(a) ≥ v(a)`).

21. **Theorem 4.81 and Corollary 4.86**: inequalities as in the text extract of Corollary 4.86
    (`Lu ≤ Lv`, `u ≥ v` at the boundary ⇒ `u ≥ v`). **Definition 4.85**: a generalized zero of
    `x^Δ` is `x^Δ(t) = 0` or a sign change of `x^Δ` between `ρ(t)` and `t`; the second zero
    `t₂ ∈ [a, σ(b)]` follows the first (`t₁ ≤ t₂`). The book omits the proof of Corollary 4.86.
    Our proof: the solution `ψ` with `ψ(σ(b)) = 1`, `ψ^Δ(σ(b)) = 0` has no generalized zero in
    `[a, σ²(b)]` (a zero `t₁ ≤ σ(b)` is followed by the zero `σ(b)` of `ψ^Δ`; at `σ²(b)` we have
    `ψ(σ²(b)) = ψ(σ(b)) = 1`), hence `ψ > 0` there; the solution `φ` with `φ(a) = 0`,
    `φ^Δ(a) = 1` satisfies `φ/ψ = p(a) ψ(a) ∫_a^t Δs / (p ψ ψ^σ) > 0` on `(a, σ²(b)]`, and
    `φ^Δ(σ(b)) > 0` because `p W(φ, ψ)` is constant. Green's function (4.39) built from `φ`, `ψ`
    is then `≤ 0`, and the proof of Theorem 4.81 applies.

32. **Green's functions (Definition before Theorem 4.70).** The book's `x(t) = ∫_a^{σ(b)}
    G(t, s) h(s) Δs` is a function on `[a, σ²(b)]`. Read as a function on all of `T`, it is in
    general not a solution near the end points: for `T = ℝ` it solves `Lx = 0` for `t > b`, so
    `(p x')'` jumps by `h(b)` at `b`. `TimeScale.SelfAdjoint.IsGreenFunction` therefore asks that `x` agree on
    `[a, σ²(b)]` with a solution of `Lx = h` on `T` satisfying the boundary conditions (the
    scaffold asked that `x` itself solve `Lx = h` on `[a, b]`, which is false). The proof of
    Theorem 4.70 avoids differentiating under the integral: with the fundamental system `u`, `v`
    at `a`, `U(·, s) = U(a, s) u + U^Δ(a, s) v`, where Cramer's rule expresses `U(a, s)`,
    `U^Δ(a, s)` through `u(σ(s))`, `v(σ(s))`, and `x` is `u ∫ ⋯ + v ∫ ⋯` plus the variation of
    constants solution. Exercise 4.72 is stated without the boundary conditions, which do not
    enter it.

22. **Periodic problems (Theorems 4.88, 4.89)** are stated with `a = 0`: the book's boundary
    points `a + σ²(T)`, `a + σ(T)` and the integral over `[a, σ(T))` agree only for `a = 0`
    (`TimeScale.SelfAdjoint.periodic_existsUnique`, `TimeScale.SelfAdjoint.isGreenFunction_periodic`).

## §4.5

23. **Problem (4.51)** was rebuilt as `x^ΔΔ + q x^σ + λx^σ = 0`,
    `R_a(x) = αx(ρ(a)) + βx^Δ(ρ(a)) = 0`, `R_b(x) = γx(b) + δx^Δ(b) = 0`, which matches
    `A(λ) = x(b, λ){γ + δ x^Δ(b, λ)/x(b, λ)}` and the count in Theorem 4.105. (4.53) rebuilt as
    `β - αμ(ρ(a)) > 0` if nonzero, `α = -1` otherwise; `δ > 0` if nonzero, `γ = 1` otherwise
    (`TimeScale.SelfAdjoint.SLProblem`).

24. **(4.55)** is lost; from its use it makes `x(t, λ)` differentiable in `λ`. It is not needed
    as an assumption: differentiability in `λ` is proved from variation of constants and a
    Lipschitz bound (`TimeScale.SelfAdjoint.SLProblem.sol_lipschitz`, `TimeScale.SelfAdjoint.SLProblem.hasDerivAt_sol`).

25. **`n(λ)`** counts generalized zeros in the open interval `(a, b)`, as the book says: zeros
    `t` with `a < t < b`, and sign changes between `ρ(t)` and `t` with `a < t ≤ b`
    (`TimeScale.SelfAdjoint.SLProblem.zeroCount`). (An earlier version used `(ρ(a), b)`, following Example 4.110's
    "`(0, N)`". That reading is right only when `β ≥ 0` and `β ≠ αμ(ρ(a))`: for `β < 0` the sign
    change between `ρ(a)` and `a` is there for every `λ`, and when `β = αμ(ρ(a))` we have
    `x(a, λ) = 0` for every `λ`. Theorems 4.100 and 4.103 need `(a, b)`.)

33. **Theorem 4.100 has an exception.** If `β = αμ(ρ(a))`, `δ = 0` and `σ(a) = b`, then
    `A(λ) = x(b, λ) = μ(a) > 0` for every `λ`, so `A(λ) → ∞` fails (e.g. `T = ℤ`, `a = 1`,
    `b = 2`, `α = β = -1`). `TimeScale.SelfAdjoint.SLProblem.charFun_atBot` assumes we are not in this case and
    `TimeScale.SelfAdjoint.SLProblem.charFun_eq_mu` covers it; `charFun_pos_atBot` (`A(λ) > 0` for `λ` near `-∞`)
    holds in all cases.

34. **Lemma 4.99 (vi).** The book's proof takes `κ = min x²(·, λ*)` on a set where it can be
    `0` (e.g. when `β = 0`). Theorem 4.100 is proved directly instead: for all sufficiently
    negative `ν` there is a point `t₂` with `x(·, ν) ≥ 0`, `x^Δ(·, ν) ≥ 0` from `t₂` on and no
    generalized zeros in `(a, t₂]` (cases: the exceptional case, `ρ(a) < a`, `a` right-dense with
    `α ≤ 0`, and `a` right-dense with `α > 0`); then Lemma 4.99 (iv) gives the growth. Lemma
    4.99 (vi) follows from Theorem 4.100.

35. **Lemma 4.97** (Exercise 4.98) is proved by induction along `[a, b]`: for every `s`, and all
    `ν` near `λ`, `x(·, ν)` has at most as many generalized zeros in `(a, s]` (a zero at `s`
    counted) as `x(·, λ)`, and one fewer if `x(s, λ) = 0` and `x(·, ν)` has not yet crossed zero
    at `s`. The tools are uniform convergence of `x(·, ν)` and `x^Δ(·, ν)` on `[ρ(a), b]`
    and strict monotonicity near zeros.

36. **(4.54) gives `σ(ρ(a)) = a`**, used throughout (`TimeScale.SelfAdjoint.SLProblem.sigma_rho_a`).

26. **Theorem 4.102**: the boundary term `𝒯 = X x† W(X, x) + W(x̂, y)` was rebuilt from the proof.
    The integrand `(x x^σ)† W²(X, x)` jumps where `x` vanishes, and the book does not say why it
    can be integrated. `TimeScale.SelfAdjoint.SLProblem.extended_picone` assumes it agrees with an rd-continuous
    function on `[ρ(a), b)`. `TimeScale.SelfAdjoint.SLProblem.extended_picone_le` needs no such assumption: if
    `W(X, x) = 0` at the nodes of `x` (the points `t` with `x(t) x(σ(t)) < 0`), the integrand
    is `≥ 0` and the identity becomes `-⟨L(y) + λy^σ, y^σ⟩ ≥ ∑ β_ν² (λ - ρ_ν) + 𝒯(b) - 𝒯(ρ(a))`.
    This is all that the proofs of Theorems 4.103–4.108 use (they choose `β_ν` so that
    `W(X, x) = 0` at the nodes).

37. **Theorem 4.101** is stated at `t ∈ T^{κ²}` (the book: `t ∈ [ρ(a), ρ(b)]`). This contains
    `[ρ(a), b)`, which is all that Theorem 4.102 uses. At `t = b = ρ(b)` the second
    derivatives need not exist. The book's L'Hôpital step at a right-dense common zero
    writes `W(y, x)(t)` where `W(y, x)^Δ(t)` is meant; both are `0` there.

27. **Eigenvalue numbering.** `λ_{k+1}` is "the eigenvalue with exactly `k` eigenvalues below it"
    (`TimeScale.SelfAdjoint.SLProblem.IsKthEigenvalue`); Theorem 4.103 is stated as
    `n(λ) = #{λ* eigenvalue of (4.52) : λ* < λ}`.

38. **Theorem 4.103** is proved without the matrix `Z*`. A twin of the induction in Lemma 4.97
    shows that `n` is constant near every `λ` with `x(b, λ) ≠ 0`, and that at a zero `λ` of
    `x(b, ·)` it is constant on the left and one larger on the right (Theorem 4.96 gives the
    sign of `x(b, ν) x^Δ(b, λ)` as the sign of `ν - λ`). The number of eigenvalues of (4.52)
    below `λ` jumps in the same way, and both are `0` for very negative `λ` (Theorem 4.100), so
    they agree everywhere (a real induction, `TimeScale.SelfAdjoint.SLProblem.eq_of_local`). The invertibility
    of `Z*` is used, and proved, only inside `TimeScale.SelfAdjoint.SLProblem.picone_bound` (Theorems 4.104 and
    4.108). There its rows are the zeros and nodes of `x(·, λ)` in `(a, b)`. The book also
    imposes conditions at `ρ(a)`, `a` and `b`; the boundary conditions make those hold
    automatically.

39. **The remark after Theorem 4.103** (`λ₁ ≤ λ*₁`, `λ*_k < λ_{k+1}` via `sgn A(λ_{k+1})`) is
    replaced by an exact interlacing statement for `δ ≠ 0`
    (`TimeScale.SelfAdjoint.SLProblem.eigCount_eq_add_jump`):
    `#{λ_k < λ} = #{λ*_k < λ} + j(λ)`, where `j(λ) = 1` if `x(b, λ) = 0` or
    `A(λ) x(b, λ) < 0`, and `j(λ) = 0` otherwise. So `λ₁ < λ*₁ < λ₂ < λ*₂ < ⋯`. For `δ = 0` the
    two problems coincide. Theorem 4.107 follows, and for `δ = 0` it holds with `λ_k = λ*_k`.

40. **Theorem 4.106.** The book proves `n(λ_{k+1}) ≥ k` with Theorem 4.102 "as in Theorem 4.103".
    Here it follows from Theorem 4.103 and the interlacing (note 39): at an eigenvalue of (4.51),
    the two counts agree.

41. **Theorem 4.104.** The book's proof takes `λ ∈ (λ*_k, λ*_{k+1}]`, which presupposes that
    `λ*_{k+1}` exists. The formal proof shows `λ ≤ R(y)` for every `λ` with exactly `k`
    eigenvalues of (4.52) below it. Since these `λ` are bounded by `R(y)`, a `(k+1)`-st eigenvalue
    exists. The admissible `y` satisfy `R_a(y) = 0` and `y(b) = 0` (the book writes
    `y(ρ(a)) R_a(y) = y(b) R_b(y) = 0`, which is garbled in the extract).

42. **Theorem 4.108** is proved the same way, with the boundary conditions at `b` from
    `(γ, δ)`. The minimum is attained at `x_{k+1}` because `R(x_{k+1}) = λ_{k+1}`.

43. **Theorem 4.105** is stated without a proof that survives in the extract (the blueprint
    sketch mentions a polynomial recursion in `λ` for finite `[a, b]`). The formal proof
    (`TimeScales/SelfAdjoint/Eigenvalue/Count.lean`) works for finite and infinite `[a, b]` alike. It first counts
    the eigenvalues of the Dirichlet problem (4.52): `|E| + 1 + def(β - αμ(ρ(a))) = |[a, b]|`.
    The upper bound comes from Theorem 4.103: an eigenfunction for `λ*_{k+1}` has `k`
    generalized zeros in `(a, b)`, and none at `σ(a)` when `β = αμ(ρ(a))`.

44. **Test functions for Theorem 4.105.** The lower bound applies Theorem 4.104 to combinations
    of `x(·, 0)` (only when `β ≠ αμ(ρ(a))`) and functions `Y_p` with `L(Y_p) = ℓ_p` and
    `Y_p = Y_p^Δ = 0` at `ρ(a)`, where `ℓ_p` are the Lagrange basis polynomials of finitely many
    points `p` of `[ρ(a), b)` with `σ(p) < b` or `σ(p) = p`. A combination with `y^σ = 0` on
    `[ρ(a), b)` has all coefficients `0`, so enough independent test functions exist.

45. **Theorem 4.105 for `δ ≠ 0`.** Above all eigenvalues the interlacing gives
    `|F| = |E| + j(λ)` with `j(λ) ∈ {0, 1}`. To rule out `j(λ) = 0`, `picone_bound` was
    generalized to allow `x(b, λ) ≠ 0` with `x(b, λ)A(λ)δ ≥ 0`, so that every large `λ` would be
    at most `R(y)` for a fixed admissible `y`. The point `ρ(b)` may then be used too, because
    `R_b(y) = 0` and `y(b) = 0` give `y^Δ(b) = 0`. For infinite `[a, b]`, `|F| ≥ |E| = ∞`
    by the interlacing.

## Not formalized

Numerical examples and computational exercises: Examples 4.6–4.8, 4.13–4.15, 4.37, 4.38, 4.48,
4.49, 4.52, 4.62, 4.77, 4.90, 4.109, 4.110 and Exercises 4.3, 4.4, 4.9, 4.16, 4.18, 4.25,
4.39–4.41, 4.63, 4.65, 4.66, 4.78, 4.79, 4.91, 4.98 (Exercise 4.98 is Lemma 4.97, which is
formalized). Exercise 4.10 and Example 4.11 (item 5).


## Chapter 5 — Formalization notes

Adapted from John M. Davis ([@texasautiger](https://github.com/texasautiger)), pinned at [`BP-Ch5-lean` commit `1a6c147`](https://github.com/texasautiger/BP-Ch5-lean/tree/1a6c147b9a9e48828603bbdd232b1a80e0f40235).

Places where the Lean statements deliberately differ from, or had to be reconstructed for,
the text of Bohner & Peterson, *Dynamic Equations on Time Scales* (2001), Chapter 5.
Each entry names the Lean declaration that carries the decision. These notes will feed the
`notes` field of the AFTS entry.

The scaffold was written from a text extract of the book in which many displayed formulas are
lost or garbled; reconstructed formulas should be compared with the printed page.

The notes cover Sections 5.1–5.5, including the asymptotic behavior and higher-order equations
formalized in the pinned Chapter 5 source.

## Setting

1. **Scalars.** Matrices have entries in any `RCLike` field `𝕂` (`ℝ` or `ℂ`); `A*` is the
   conjugate transpose `Aᴴ`. Chapter 3 used `ℂ` and Chapter 4 used `ℝ`; Chapter 5 needs both
   (complex eigenvalues in §5.2, real systems in Theorem 5.32).

2. **Matrix derivatives (Definition 5.1).** `TimeScale.Systems.HasMDerivAt` is the entrywise
   `Δ`-derivative, so it does not depend on a choice of matrix norm. `TimeScale.Systems.hasMDerivAt_iff`
   identifies it with the `Δ`-derivative of `TimeScales` for the entrywise sup norm
   (`open scoped Matrix.Norms.Elementwise`), which is used wherever integrals of matrix-valued
   functions appear.

3. **Theorem 5.8** (`TimeScale.Systems.existsUnique_vSolution`, `TimeScale.Systems.existsUnique_mSolution`). The book
   cites Theorem 8.20. It is proved here directly, as in Chapter 4, for `y^Δ = A(t) y + f(t)`
   with values in a finite-dimensional normed space `E` and `A(t)` a continuous linear operator
   with `I + μ(t) A(t)` injective on `T^κ` (`TimeScale.Systems.existsUnique_isSolution`): forward and
   backward uniqueness by local estimates and induction on `T`, forward existence by Picard
   iteration with the weight `e_{2K}(t, a)`, backward existence by linear algebra (an injective
   linear map of a finite-dimensional space is onto), then gluing. The vector and matrix
   equations are the cases `E = n → 𝕂` and `E = Matrix n m 𝕂`.

4. **Initial points.** Solutions are required to satisfy the equation on `T^κ` and the
   initial point may be any `t₀ ∈ T` (Chapter 4 needed `t₀ ∈ T^κ` because the second order
   equation has a derivative condition at `t₀`; Theorem 5.8 does not).

## Section 5.1

5. **Theorem 5.3 (iv), (v)** (`TimeScale.Systems.HasMDerivAt.inv`, `.inv'`, `.mul_inv`, `.mul_inv'`).
   The book states these "if `A A^σ` is invertible" and treats differentiability of `A⁻¹` as
   given. We prove it from `A⁻¹ = (det A)⁻¹ adj A` (entries of `adj A` and `det A` are
   polynomials in the entries of `A`), and derive the formulas from the product rule and
   uniqueness of the `Δ`-derivative, so they are stated at points of `T^κ`.

6. **Exercise 5.7** is formalized for `2 × 2` matrices (`TimeScale.Systems.isMRegressive_fin_two_iff`) and
   for `n × n` matrices (`TimeScale.Systems.isMRegressive_iff_liouvilleCoeff`, note 82).

7. **`A ⊖ B` (Exercise 5.15).** `A ⊖ B = (A - B)(I + μB)⁻¹` needs `I + μ(t) B(t)` invertible
   (`TimeScale.Systems.mCircleSub_eq`); this holds on `T^κ` for regressive `B` and wherever `μ(t) = 0`.
   We also prove `⊖(A ⊕ B) = (⊖B) ⊕ (⊖A)` (`TimeScale.Systems.mCircleMinus_mCirclePlus`); the order
   matters because `⊕` is not commutative for matrices.

8. **Exercise 5.17 (iii) is false as printed.** The book asks to show `A* ⊕ B* = (A ⊕ B)*`.
   Since `(A ⊕ B)* = A* + B* + μ B* A*`, the correct identity is `A* ⊕ B* = (B ⊕ A)*`
   (`TimeScale.Systems.mCirclePlus_conjTranspose`). Counterexample to the printed version: `T = ℤ`,
   `A = E₁₂`, `B = E₂₁` (constant), where `A* B* = E₂₂` but `B* A* = E₁₁`. Parts (i) and (ii)
   are `TimeScale.Systems.IsMRegressive.conjTranspose` and `TimeScale.Systems.mCircleMinus_conjTranspose`.

9. **Definition 5.18** (`TimeScale.Systems.mExp`). `e_A(t, s)` is the solution of `Y^Δ = A(t) Y`,
   `Y(s) = I` chosen by `Classical.choose`, and `0` if no solution exists; all theorems assume
   `A` regressive and `s ∈ T`, where it is the unique solution.

10. **Invertibility of `e_A`** (`TimeScale.Systems.isUnit_mExp`). The proof of Theorem 5.21 (iii) in the
    book uses that `e_A(t, s)` is invertible without proving it. We prove (v) first, by
    uniqueness at `s`, and get `e_A(t, s) e_A(s, t) = I` from it; (iii) and (iv) then follow.

11. **Theorem 5.24 and Theorem 5.27** are split into existence (the formula solves the
    problem) and uniqueness (every solution is given by the formula). For Theorem 5.27 the
    adjoint equation `x^Δ = -A*(t) x^σ + f(t)` is rewritten pointwise as
    `x^Δ = (⊖A*)(t) x + (I + μ A*)⁻¹ f(t)` (`TimeScale.Systems.isAdjSolution_iff`), and the integral in
    (5.9) is matched to (5.6) by `e_{⊖A*}(t, σ(τ)) (I + μ(τ) A*(τ))⁻¹ = e_{⊖A*}(t, τ)`
    (`TimeScale.Systems.adjointVOC_eq`).

12. **Theorem 5.28 (Liouville's formula)** is formalized for `2 × 2` matrices, as stated in
    the book, in a complex version (`TimeScale.Systems.liouville`, using `TimeScale.deltaExp`) and a real
    version (`TimeScale.Systems.liouville_real`, using `TimeScale.deltaExpReal`). Exercise 5.29 (the
    `n × n` case) is note 81.

## Section 5.2

13. **Theorem 5.30** (`TimeScale.Systems.eigen_isVSolution`) is stated for complex matrices, with the
    regressivity of the eigenvalue `λ₀` proved from that of `A` (`TimeScale.Systems.isRegressive_of_eigen`,
    via Exercise 5.6).

14. **Theorem 5.32** (`TimeScale.Systems.IsVSolution.re`, `.im`) is stated for homogeneous systems
    `x^Δ = A(t) x` with `A` real and `x` complex, as in the book.

15. **Theorem 5.35 (Putzer)** (`TimeScale.Systems.putzer`). The eigenvalues are given as `l : Fin n → ℂ`
    with `charpoly A = ∏ (X - lᵢ)`, and indices start at `0`: `P₀ = I`,
    `P_{k+1} = (A - l_k I) P_k` (`TimeScale.Systems.putzerP`), and `e_A(t, t₀) = ∑ᵢ rᵢ(t) Pᵢ`. That
    `P_n = 0` is the Cayley–Hamilton theorem (`TimeScale.Systems.putzerP_N`). We also prove that the
    initial value problem (5.15) for `r` has a solution (`TimeScale.Systems.exists_putzer_r`): its
    coefficient matrix is lower triangular, so it is regressive when the `lᵢ` are.

16. **Examples and exercises of §5.1–5.2.** Examples 5.9, 5.19 and Exercise 5.20 are note 82;
    Examples 5.31, 5.33, 5.36 and Exercises 5.34, 5.37 are note 83.

## Section 5.3 (through Theorem 5.50)

17. **Standing hypotheses** (`TimeScale.Systems.SAHyp`). `P` and `Q` are rd-continuous and Hermitian on `T`,
    `P(t)` is invertible on `T`, and `P⁻¹` is rd-continuous. The book leaves the last condition
    implicit; it is needed for the matrix `S` of (5.18) to be rd-continuous (as in Chapter 4,
    note 28). Solutions may be `n × m`-matrix-valued for any `m` (`m = 1` is the vector
    equation).

18. **Definition 5.38** (`TimeScale.Systems.IsInMD`, `TimeScale.Systems.IsSASolution`). As in Chapter 4, `𝔻` asks that
    the quasi-derivative `P X^Δ` be continuous on `T^κ`, and that `(P X^Δ)^Δ` exist on `T^{κ²}`
    and agree there with an rd-continuous function. `X^Δ` is the entrywise derivative
    `TimeScale.Systems.mDeriv`, with junk value `0` where it does not exist.

19. **The system (5.18) and existence and uniqueness** (`TimeScale.Systems.isSASolution_of_isMSolution`,
    `TimeScale.Systems.IsSASolution.isMSolution_lift`, `TimeScale.Systems.existsUnique_isSASolution`). The book states
    the equivalence of (5.17) and (5.18) without proof and uses it implicitly for initial value
    problems. We prove that `S` is regressive (`det(I + μS) = 1`, `TimeScale.Systems.det_one_add_smul_saSystem`),
    that the first block row of a solution of (5.18) solves (5.17), and conversely that a solution
    of (5.17) gives a solution of (5.18) after redefining `P X^Δ` at a left-scattered maximum of
    `T` (`TimeScale.Systems.liftY`), where `X^Δ` is not determined. Initial conditions are given at
    `a ∈ T^κ`.

20. **Definition 5.39** (`TimeScale.Systems.principalSol`, `TimeScale.Systems.associatedSol`). Chosen by
    `Classical.choose`, as for `e_A` (note 9).

21. **Theorem 5.44** (`TimeScale.Systems.isPrepared_tfae`) assumes `T^κ ≠ ∅` for (ii) ⇒ (iii). The direction
    (iii) ⇒ (i) is `TimeScale.Systems.isPrepared_of_isHermitian` and needs no extra hypothesis.

22. **Exercise 5.45** (`TimeScale.Systems.IsPrepared.smul`). We also prove that `X C` is a (prepared)
    solution for every constant matrix `C` (`TimeScale.Systems.IsSASolution.mul_const`,
    `TimeScale.Systems.IsPrepared.mul_const`). Exercise 5.46 is not formalized.

23. **Lemma 5.48** (`TimeScale.Systems.posDef_tfae`). "`> 0`" is Mathlib's `Matrix.PosDef`, which includes
    being Hermitian. With this reading the lemma holds for every `X`, prepared or not, so the
    hypothesis is dropped. In (i) ⇒ (iii) the invertibility of `X(σ(t))`, needed for
    `X⁻¹(σ(t))` to make sense, follows from (i).

24. **Riccati solutions** (`TimeScale.Systems.IsRiccatiSol`). The book does not spell out what a solution of
    (5.21) on `T^κ` is. We ask: `Z(t)` Hermitian and `P(t) + μ(t) Z(t)` invertible for
    `t ∈ T^κ` (the latter is needed for (5.21) to make sense), `Z` continuous on `T^κ`, and
    `Z^Δ` exists and `RZ = 0` on `T^{κ²}`.

25. **Theorem 5.49** (`TimeScale.Systems.IsPrepared.isRiccatiSol`, `TimeScale.Systems.exists_isPrepared_of_isRiccatiSol`).
    The first part only needs `X(t)` and `X(σ(t))` invertible for `t ∈ T^κ`. In the converse,
    `X = e_{P⁻¹Z}(·, t₀)` is defined on all of `T`, so no extension step is needed. It is
    prepared because `X* P X^Δ = X* Z X` is Hermitian at every point of `T^κ`. The key step
    `(P X^Δ)^Δ = -Q X^σ` uses `(P + μZ) P⁻¹ Z X = Z X^σ`.

26. **Theorem 5.50** (`TimeScale.Systems.exists_isPrepared_posDef_iff`) follows from (5.23)
    `P + μ P X^Δ X⁻¹ = P X^σ X⁻¹` (`TimeScale.Systems.IsInMD.add_smul_quasi_mul_inv`) and Lemma 5.48.

## Section 5.3 (Theorem 5.51 and Lemma 5.53)

27. **Theorem 5.51 (Picone's identity)** (`TimeScale.Systems.picone`). The book takes `α ∈ ℝⁿ`, `u : T → ℝⁿ`
    and the term `2 α* X⁻¹ u`. Over `𝕂 = ℂ` this term must be `α* X⁻¹ u + u* (X⁻¹)* α` (twice the
    real part), which is what we use; for real data the two agree. The identity holds for
    `n × m`-matrix-valued `u` and `α`. It is stated at `t ∈ T^{κ²}` (the book says `T^κ`), since
    `Z^Δ` needs `(P X^Δ)^Δ`, and it only uses that `X` is prepared, `Y ∈ 𝔻`, `W(X, Y)(t) = I`
    and `X(t)`, `X(σ(t))` are invertible (the book assumes normalized conjoined bases with `X`
    invertible on `T^κ`). The proof is organized around `D = (P + μZ)⁻¹` (by (5.23)) and the
    identity `P u^Δ - Z u = (P + μZ) u^Δ - Z u^σ` (`TimeScale.Systems.picone_alg`), instead of the book's
    term-by-term computation.

28. **Lemma 5.53** is formalized in pointwise form,
    `(u* P u^Δ)^Δ = (u^Δ)* P u^Δ - (u^σ)* Q u^σ` on `T^{κ²}`
    (`TimeScale.Systems.IsSASolution.hasMDerivAt_conjTranspose_mul_quasi`). The integral form is
    `TimeScale.Systems.deltaIntegral_quad_solution` (note 31).

## Section 5.3 (Definition 5.52 through Theorem 5.60)

29. **Definition 5.52** (`TimeScale.Systems.IsPiecewiseC1rdM`, `TimeScale.Systems.IsAdmissibleM`, `TimeScale.Systems.quadFunctionalM`,
    `TimeScale.Systems.IsPosDefFunctional`). As in Chapter 4, `u ∈ C¹_prd` means: there is a partition
    `a = τ₀ ≤ … ≤ τ_N = c` of points of `T` and `C¹_rd` functions `vᵢ` with `u = vᵢ` on
    `[τᵢ, τᵢ₊₁]`; the function `u'` that enters `ℱ` is a chosen derivative with `u' = vᵢ^Δ` on
    `[τᵢ, τᵢ₊₁)`. The integrand is the real part of the `1 × 1` matrix
    `(u^Δ)* P u^Δ - (u^σ)* Q u^σ` (for Hermitian `P`, `Q` it is already real).
    "`ℱ > 0`" is stated as `ℱ(u) ≥ 0` for admissible `u`, with equality only if `u = 0` on
    `[a, b]`; this is equivalent to the book's `ℱ(u) > 0` for `u ≠ 0`.

30. **Picone's identity, integrated** (`TimeScale.Systems.picone_integral`, `TimeScale.Systems.picone_rem_zero`). For
    `u ∈ C¹_prd([c, e])` with `X` invertible on `[c, e]`,
    `ℱ_c^e(u) = G(e) - G(c) + ∫_c^e z* D z Δt`; and if `D ≥ 0` and the remainder vanishes
    a.e., then `X⁻¹ u` is constant on `[c, e]`. The latter replaces the book's appeal to
    Theorem 5.8 for `u^Δ = X^Δ X⁻¹ u` in the equality cases.

31. **Lemma 5.53** (`TimeScale.Systems.deltaIntegral_quad_solution`):
    `∫_c^e {(x^Δ)* P x^Δ - (x^σ)* Q x^σ} Δt = x* P x^Δ |_c^e` for a solution `x`, `e ∈ T^κ`.

32. **Definition 5.54** (`TimeScale.Systems.HasNoFocalPoints`). We ask `D = X (X^σ)⁻¹ P⁻¹ ≥ 0` on `[a, b)`
    instead of `[a, b]^κ`; the value at `b` never enters `ℱ`. The book replaces `X⁻¹(a)` by the
    Moore–Penrose inverse when `a` is right-dense and `X(a)` is singular. We use Lean's inverse,
    which is `0` there; then `D(a) = 0`, so the condition at `a` is automatic. Our condition is
    therefore implied by the book's, and Theorem 5.55 is at least as strong as stated.

33. **Theorem 5.55** (`TimeScale.Systems.isPosDefFunctional_of_noFocalPoints`) assumes `a < b` and
    `b ∈ T^κ`. In the right-dense case the book takes sequences `a_m ↓ a` and uses uniform
    convergence. We use the filter `𝓝[T ∩ (a, ∞)] a`. The parameter `α(c) = -(P X^Δ)*(c) u(c)`
    keeps the boundary term bounded: `G(c) = -u* (P X^Δ)(P Y^Δ)* u` at `c`
    (`TimeScale.Systems.piconeG_neg_quasi`), which uses the second symplectic identity
    `X (P Y^Δ)* - Y (P X^Δ)* = I` (`TimeScale.Systems.mul_conjTranspose_sub_eq_one`, proved by a
    block-matrix inverse argument). In the equality case we avoid uniform convergence by
    comparing Picone's identity for `α(c)` and for `α = 0` on `[d, b]`:
    `∫_d^b z₀* D z₀ Δt ≤ ℱ_c^b(u) + G_{α(c)}(c) - G_{α(c)}(d) + G₀(d) → 0` as `c → a⁺`.

34. **Definition 5.56** (`TimeScale.Systems.IsDisconjugateM`). We ask `D > 0` on `(a, b)` instead of
    `(a, b]^κ`. When `b` is left-dense and right-scattered, `D(b)` depends on `P(b)` and
    `X(σ(b))`, which `ℱ` does not see, and the book's version of Jacobi's condition fails. Example:
    `T = [0, 1] ∪ {2}`, `n = 1`, `Q = 0`, `P = 1` on `[0, 1)`, `P(1) = -2`, `a = 0`, `b = 1`.
    Then `ℱ(u) = ∫_0^1 (u^Δ)² Δt > 0`, but the principal solution has `x(1) = 1`,
    `x(2) = 1/2`, so `D(1) = x(1)/(x(2) P(1)) = -1 < 0`. When `b` is left-scattered,
    `(a, b]^κ = (a, ρ(b)] = (a, b)`, so the two conditions agree.

35. **Theorem 5.57** (`TimeScale.Systems.jacobi`), assuming `a < b`, `b ∈ T^κ`. The sufficiency half uses that
    the principal and associated solutions are normalized conjoined bases
    (`TimeScale.Systems.isNormalizedConjoinedBases_principalSol`). For necessity:
    * Case I: instead of the first singular point we cut off at any singular point `t₁`
      (`TimeScale.Systems.exists_cutoff_zero`). Then `ℱ(u) = 0` forces `X d = 0` on `[a, t₁]`, hence
      `P⁻¹(a) d = X^Δ(a) d = 0` (`TimeScale.Systems.HasMDerivAt.eq_zero_of_eq_zero_right`), so `d = 0`.
    * Case II, `t₀` right-scattered: as in the book (`TimeScale.Systems.exists_cutoff_jump`).
    * Case II, `t₀` right-dense: then `D(t₀) = P⁻¹(t₀)`, and we prove Legendre's condition
      `P(t₀) > 0` (`TimeScale.Systems.IsPosDefFunctional.posDef_P`) with one tent function supported in
      `[t₀, e]` to the right of `t₀`, instead of the book's three sequences of test functions
      (which depend on whether `t₀` is left-dense). The estimate is
      `ℱ(u) ≤ (c - t₀)(-ν/2 + M (c - t₀)(e - t₀)) < 0` for `t₀ < c < e` close to `t₀`. A
      direction with `d* P(t₀) d < 0` comes from an eigenvector (`TimeScale.Systems.exists_re_quad_neg`).
    Test functions are assembled from pieces with `TimeScale.Systems.IsPiecewiseC1rdM.single`, `.append`
    and `.zero`.

36. **Definition 5.58** (`TimeScale.Systems.IsBasisAt`) is stated with `Matrix.rank` of the stacked matrix
    `[X(a); P X^Δ(a)]`. A conjoined basis is a prepared `X` with `IsBasisAt`. In
    **Theorem 5.59** (`TimeScale.Systems.isDisconjugateM_of_conjoinedBasis`), `K = X*X + (P X^Δ)*(P X^Δ)` at
    `a` is invertible because `rank (M* M) = rank M`; `Y` is constructed as in the book.

37. **Theorem 5.60** (`TimeScale.Systems.sturm_comparison`). "`P̃ ≤ P`" and "`Q̃ ≥ Q`" mean that `P - P̃` and
    `Q̃ - Q` are positive semidefinite on `T`. The comparison of functionals is
    `TimeScale.Systems.IsPosDefFunctional.mono`.

## Section 5.3 (oscillation, Definition 5.61 through Theorem 5.71)

Throughout, `sup T = ∞` is the hypothesis `hT : ∀ t, ∃ s ∈ T, t < s`, as in Chapter 4.

38. **Extreme eigenvalues** (`TimeScale.Systems.lamMax`, `TimeScale.Systems.lamMin`, file `TimeScales/Systems/Matrix/Eigenvalues.lean`).
    They are defined for every square matrix as the extreme eigenvalues of the Hermitian part
    `(M + M*)/2` (`TimeScale.Systems.hermPart`), so `λ_max(∫ Q)` makes sense before one proves that `∫ Q` is
    Hermitian. For Hermitian `M` this is the usual definition (`TimeScale.Systems.hermPart_of_isHermitian`).
    Everything is proved through the Rayleigh bounds `λ_min |v|² ≤ Re v* M v ≤ λ_max |v|²` and
    the fact that they are attained at unit eigenvectors. The intermediate eigenvalues `λ_i` are
    not needed, and are not defined.

39. **Exercise 5.62 and Weyl's inequality (5.25).** Both displays are lost in the text extract.
    The book only uses the extreme cases, which are proved from the Rayleigh bounds (Weyl's
    inequality for every eigenvalue is note 85):
    `λ_max(A) + λ_min(B) ≤ λ_max(A + B) ≤ λ_max(A) + λ_max(B)`,
    `λ_min(A) + λ_min(B) ≤ λ_min(A + B) ≤ λ_min(A) + λ_max(B)` and
    `λ_min(A - B) ≤ λ_min(A) - λ_min(B)` (the form quoted in the proof of Corollary 5.69).

40. **Matrix integrals.** `∫_a^b A(t) Δt` is the entrywise integral `TimeScale.Systems.mIntegral`. The
    bridge to the scalar theory is `TimeScale.Systems.qf_mIntegral`:
    `Re v* (∫_a^b A Δt) v = ∫_a^b Re v* A v Δt` for rd-continuous `A` and `a ≤ b` in `T`.

41. **Definition 5.61** (`TimeScale.Systems.IsNonoscillatory`, `TimeScale.Systems.IsOscillatory`). `t₀` is taken in `T`.
    Nonoscillation gives `X*(σ(t)) P(t) X(t) > 0` only on `[t₀, ∞)`, while
    Theorem 5.50 (`TimeScale.Systems.exists_isPrepared_posDef_iff`) is stated on all of `T^κ`. The proofs
    therefore use its pointwise content, `TimeScale.Systems.riccatiZ_spec`: at such `t` the Riccati
    substitution `Z = P X^Δ X⁻¹` (`TimeScale.Systems.riccatiZ`) is Hermitian, `P + μ Z > 0`, and
    `Z^Δ = -Q - Z (P + μ Z)⁻¹ Z`.

42. **Integrating the Riccati equation.** The book integrates `Z^Δ = -Q - F` with
    `F = Z (P + μ Z)⁻¹ Z` (`TimeScale.Systems.riccatiF`). The rd-continuity of `F` is not available, so the
    integral of `F` is never formed. Instead, `v* Z v + ∫_{a₀}^t v* Q v Δs` has `Δ`-derivative
    `-v* F v ≤ 0` and is nonincreasing (`TimeScale.SelfAdjoint.le_of_hasDeltaDerivAt_nonpos`). This gives
    `TimeScale.Systems.qf_riccatiZ_add_integral_le`.
    The jump at `a₀` is handled by the identity
    `μ (Z - μ Z (P + μ Z)⁻¹ Z) = P - P (P + μ Z)⁻¹ P` (`TimeScale.Systems.qf_jump_lt`). It replaces the
    diagonalization in (5.29) and the use of Lemma 5.48 in Theorem 5.66, and it works for
    general `P`. So Theorem 5.63, Exercise 5.67 and Theorem 5.66 all follow from one estimate,
    `TimeScale.Systems.posDef_of_posDef_riccati`:
    `P(a₀)/μ(a₀) + P(b₀)/μ(b₀) - ∫_{a₀}^{b₀} Q Δt > 0`.

43. **Theorem 5.63** (`TimeScale.Systems.oscillatory_of_lamMax_ge`). The case `P = I` is written
    `SAHyp T 1 Q`. Condition (5.27) is `λ_max(∫_{a₀}^{b₀} Q Δt) ≥ 1/μ(a₀) + 1/μ(b₀)`.

44. **Example 5.64** (`TimeScale.Systems.oscillatory_of_diagonal`). The time scale of the example (intervals
    `[k, k + 1/2]`) is not in the libraries, so the example is stated abstractly: `Q` is
    diagonal, and for each `t₀` there are `a₀ < b₀` with `μ(a₀) = μ(b₀) = 1/2` and
    `∫_{a₀}^{b₀} q_i Δt ≥ 4`. The book's evaluation of that integral as the left side of (5.30)
    is not formalized. The step used from the book is `λ_max(∫ Q) ≥ ∫ q_i`.

45. **Corollary 5.65** (`TimeScale.Systems.oscillatory_of_limsup_lamMax`). (5.31),
    `limsup λ_max(∫_a^{t_k} Q) = +∞`, is stated as: for all `M` and `N` there is `k ≥ N` with
    `λ_max(∫_a^{t_k} Q) ≥ M`. We assume `a ∈ T`, since the proof splits integrals at `a`.

46. **Theorem 5.66** (`TimeScale.Systems.oscillatory_of_seq_lamMin`) does not need `t_k` to be increasing.
    It only needs `t_k → ∞`. **Corollary 5.68** (`TimeScale.Systems.posDef_of_isNonoscillatory`) does need
    it. "`D_k > 0`" is positive definiteness.

47. **Corollary 5.69** (`TimeScale.Systems.oscillatory_of_seq_split`). `∫_{t_k}^{s_k} Q ≥ P(t_k)/μ(t_k)`
    is the Loewner order (the difference is positive semidefinite). The book assumes
    `σ(τ_k) > τ_k ≥ σ(s_k) > s_k ≥ σ(t_k)`. The proof only needs
    `σ(τ_k) > τ_k ≥ s_k ≥ σ(t_k)`, and the corollary is stated with this weaker hypothesis.
    This matters for Corollary 5.70.

48. **Corollary 5.70** (`TimeScale.Systems.oscillatory_of_lamMin_tendsto`). (5.32) is stated for a fixed
    `t₁ ∈ T`: for all `M` there is `R` with `λ_min(∫_{t₁}^t Q) ≥ M` for `t ∈ T`, `t ≥ R`.
    (5.33) is stated for `T₀ ∈ T`. The book's proof begins with "a strictly increasing sequence
    `t_k → ∞` with `μ(t_k) > 0`", whose existence is not among the hypotheses. It then takes
    `τ_k` from (5.33), which may equal `s_k`. The Lean proof avoids sequences: given `t₀`, it
    takes `t ≥ t₀` with `μ(t) > 0` from (5.33), then `s > max(R, σ(t))` from (5.32), then
    `τ ≥ s` from (5.33). It finishes with the pointwise version, Exercise 5.67
    (`TimeScale.Systems.oscillatory_of_lamMin_nonpos`), and the estimate of Corollary 5.69
    (`TimeScale.Systems.lamMin_le_zero_of_split`).

49. **Theorem 5.71** (`TimeScale.Systems.oscillatory_of_trace_bound`).
    * **Hypotheses.** The trace hypothesis is lost in the text extract. It is rebuilt from the
      proof as `Re tr(∫_{t₁}^{t_k} Q) ≥ M` for all `k`. The limit hypothesis is stated as a
      lower limit, `liminf λ_max(∫_{t₁}^{t_k} Q) ≥ 1/μ(t₁)` (as in Theorem 4.51). Lean indexes
      the sequence from `0`.
    * **Unused hypotheses.** The upper bound `μ(t_k) ≤ K₂` and `t_k → ∞` are not needed and are
      dropped.
    * **Bounding `Σ_j μ(t_j) tr F(t_j)`.** The book bounds this sum through (5.39), (5.40) and
      the integral of `tr F`. The Lean proof sums the one-step Riccati inequality over
      `[t_j, t_{j+1}]` (`TimeScale.Systems.qf_riccatiZ_chain`) and over the coordinate vectors. With
      `tr Z(t_k) ≥ -n/K` (from `I + μ Z > 0`) and the trace bound, this gives
      `Σ_j μ(t_j) tr F(t_j) ≤ tr Z(t₁) + n/K - M`.
    * **Limit of `Z(t_k)`.** Only `liminf λ_min(Z(t_k)) ≥ 0` is needed, not
      `λ_i(Z(t_k)) → 0`. For a unit eigenvector `v` of `Z(t_k)` with eigenvalue `d < 0`,
      `d² ≤ d²/(1 + μ d) = v* F v ≤ tr F(t_k) → 0`
      (`Matrix.PosSemidef.re_dotProduct_le_trace`).

## §5.4 Asymptotic behavior of solutions

50. **Setting.** `sup T = ∞` is `¬BddAbove T`. `∫_t^∞ g(τ) Δτ` is the Bochner integral over
    `[t, ∞)` with respect to the `Δ`-measure (`TimeScale.deltaIntegralIci`), and "`< ∞`" in
    (5.45), (5.46) and (5.60) is integrability on `[t₀, ∞)`. Norms on `𝕂ⁿ` are sup norms, and the
    matrix bounds of (5.47) are operator bounds `|M v| ≤ K |v|`. The perturbation `f` is
    rd-continuous in the sense that `t ↦ f(t, x(t))` is rd-continuous for every `x` continuous on
    `T`. The Lipschitz bound (5.46) is assumed for `τ ≥ t₀` with `γ ≥ 0`.

51. **Condition (5.47)** (`TimeScale.Systems.IsDichotomy`) is assumed for `s = t` too:
    `|e_A(t) P₁ e_A⁻¹(s)| ≤ K` for `t₀ ≤ s ≤ t` and `|e_A(t) P₂ e_A⁻¹(s)| ≤ K` for
    `t₀ ≤ t ≤ s`. The estimates in the proof of Theorem 5.73 use `s = σ(τ)`, which equals `t`
    when `τ < t` with `σ(τ) = t`, or when `τ = t` is right-dense; the book's half-open ranges
    `s ∈ [t₀, t)` and `t ∈ [t₀, s)` miss these cases. Of the relations (5.56), only
    `P₁ + P₂ = I` is used. Remark 5.74 is `TimeScale.Systems.supplementary_of_idempotent`.

52. **The operator (5.48)** (`TimeScale.Systems.dichOp`) evaluates `x` at `max(τ, t₁)`, so `T x` depends
    only on `x` on `[t₁, ∞)`. Lemma 5.72 (`TimeScale.Systems.hasDeltaDerivAt_dichOp`) then holds at every
    `t ∈ T` with right side `f(t, x(max(t, t₁)))`, which is `f(t, x(t))` for `t ≥ t₁`. Only
    boundedness and continuity of `x` on `[t₁, ∞)` are needed.

53. **Theorem 5.73** is proved on `[t₁, ∞)`, where `θ = K ∫_{t₁}^∞ γ < 1`
    (`TimeScale.Systems.PerturbationHyp.exists_t₁` finds such `t₁`). A bounded solution on `[t₁, ∞)` is a
    function that satisfies the equation at every `t ∈ T` with `t ≥ t₁` and is bounded there
    (`TimeScale.Systems.IsSolFrom`, `TimeScale.Systems.IsBddFrom`). The correspondence `y = x - T x` is split into:
    * `TimeScale.Systems.isSolFrom_sub_dichOp`: from (5.43) to (5.42);
    * `TimeScale.Systems.exists_isSolFrom_add_dichOp`: from (5.42) to (5.43), by the contraction mapping
      theorem on bounded continuous functions on `T ∩ [t₁, ∞)`;
    * `TimeScale.Systems.eqOn_of_eq_add_dichOp`: injectivity;
    * `TimeScale.Systems.norm_sub_le_of_sub_dichOp`, `TimeScale.Systems.norm_sub_dichOp_le`: bicontinuity, as the
      bounds `(1 + θ)⁻¹ ‖y₁ - y₂‖ ≤ ‖x₁ - x₂‖ ≤ (1 - θ)⁻¹ ‖y₁ - y₂‖` with sup norms on
      `[t₁, ∞)`;
    * `TimeScale.Systems.tendsto_dichOp`: if `e_A(t) P₁ → 0` (along `t ∈ T`), then `x(t) - y(t) → 0`.
    The book then extends the correspondence to `[t₀, t₁]` "using (5.41)". For the linear
    equation (5.42) this works, since regressivity lets solutions be continued backwards. For
    the nonlinear equation (5.43) it needs `x ↦ x + μ(t) [A(t) x + b(t) + f(t, x)]` to be
    invertible at right-scattered points, which is not assumed, so the extension is not
    formalized.

54. **Scalar exponentials.** Chapter 2's exponential is complex-valued, while Chapter 5 works
    over a general `RCLike` field `𝕂`. `TimeScale.Systems.sExp` defines `e_p(t, s)` for `p : ℝ → 𝕂` as the
    `1 × 1` matrix exponential, and `TimeScale.Systems.mExp_diagonal` shows that the matrix exponential of a
    diagonal matrix function is diagonal with these entries.

55. **Condition (5.61)** (`TimeScale.Systems.LevinsonDichotomy`). The inequalities are lost in the text
    extract and are reconstructed from the proof (which bounds the `P₁` entries by `1/m` and the
    `P₂` entries by `K`) and from Benzaid and Lutz: each pair `i ≠ j` satisfies either
    (a) `w_ij(t) → 0` and `|w_ij(s) / w_ij(t)| ≥ m` for `t₀ ≤ s ≤ t`, or
    (b) `|w_ij(s) / w_ij(t)| ≤ K` for `t₀ ≤ s ≤ t`. The growth condition (5.60)
    (`TimeScale.Systems.GrowthCondition`) is stated entrywise, which is equivalent for any matrix norm.

56. **Theorem 5.76** (`TimeScale.Systems.levinson`). The conclusion is a matrix `X = V e_Λ(·, t₀)` with
    `V(t) → I` that solves `X^Δ = [Λ(t) + R(t)] X` and is invertible for all large `t ∈ T`.
    The book calls `X` a fundamental matrix on all of `T`, but `Λ + R` is not assumed
    regressive, so solutions need not continue backwards to `t₀`.
    The dichotomy constant used in Theorem 5.73 is `max(K, 1/m, 1)`: the diagonal entry
    `w_ii = 1` needs `K ≥ 1`.

57. **Remark 5.77** (`TimeScale.Systems.levinson_column`) assumes all `λ_k` regressive (needed for
    `w_ij = e_{λ_j ⊖ λ_i}` and for `Λ_i` to be regressive), the `i`-th part of (5.60), and
    (5.61) for the pairs `(i, j)`.

58. **Lemma 5.79** (`TimeScale.Systems.exists_asymp_of_transform`). The book writes
    `P = Λ + R̃` in (5.68) with `R̃` satisfying the growth condition. The inverse
    `(I + Q^σ)⁻¹` exists only for large `t`, so the Lean statement asks instead for a matrix
    `S` with `(I + Q^σ) Λ + S = B (I + Q) - Q^Δ` for large `t`, where `S = (I + Q^σ) R̃` there,
    and for the growth condition on `S`; since `Q^σ → 0`, the two growth conditions are
    equivalent. The system matrix `B` is general (the book takes `B = Λ + V`). In the proof the
    inverse is replaced by `TimeScale.Systems.clampInv`, which is continuous on all matrices and equals
    `(I + M)⁻¹` when the entries of `M` are small, and Levinson's lemma is applied from a large
    base point `t₁` (`TimeScale.Systems.LevinsonDichotomy.mono`). The solution is therefore asserted only for
    large `t`, as in note 56.

59. **Theorem 5.80** (`TimeScale.Systems.exists_asymp_of_integral`). `Q(t) = -∫_t^∞ V(τ) Δτ` is taken
    entrywise (`TimeScale.Systems.tailInt`), and the integrability of `V` on `[t₀, ∞)` is an explicit
    hypothesis. The book's growth condition on `ΛQ - Q^σ Λ + VQ` is assumed as stated.

60. **Theorem 5.81** (`TimeScale.Systems.exists_asymp_of_diagonalizing`) is formalized in the form of
    Remark 5.82: `Q` is a hypothesis, with `Q → 0` and `(A + V)(I + Q) = (I + Q) Λ` for large `t`.
    The book's hypotheses (`V^Δ (I + μΛ)` satisfies the growth condition and `Q^Δ = O(|V^Δ|)`)
    serve only to show that `Q^Δ (I + μΛ)` satisfies the growth condition, so that is assumed
    directly.

61. **Theorem 5.83** is split into two parts.
    * `TimeScale.Systems.exists_asymp_of_holder` is the reduction to Lemma 5.79: any `Q` with `Q → 0` that
      solves (5.74), `Q^Δ = V - diag V + ΛQ - Q^σ Λ`, gives a solution
      `X(t) = [I + o(1)] e_{Λ + diag V}(t, t₀)` of `X^Δ = (Λ + V + R) X`, using
      `S = VQ - Q^σ diag V` in Lemma 5.79.
    * `TimeScale.Systems.tendsto_holder_Ico` and `TimeScale.Systems.tendsto_holder_Ici` are the Hölder estimates
      (Theorem 6.13, from Mathlib) that give `q_ij → 0` under (5.70) with (5.71), resp. (5.72),
      for a general kernel `K(t, τ)` in place of `w_ji(t) / w_ji(σ(τ))`.
    The product-rule computation showing that the explicit `q_ij` solve (5.74) is
    `TimeScale.Systems.hasMDerivAt_qMat`, and the full theorem with the book's explicit `Q` is
    `TimeScale.Systems.hartmanWintner` (note 77). In case (5.72) the book's estimate also uses
    a bound on `∫_t^∞ |w_ji(t) / w_ji(σ(τ))|^q Δτ` that is uniform in `t`; (5.72) only says each of
    these integrals is finite, so `tendsto_holder_Ici` assumes a uniform bound `C`.

62. **Examples 5.85 and 5.86** are formalized in a form that covers every time scale (note 76).
    **Example 5.87** is note 86.

## §5.5 Higher order linear dynamic equations

63. **Conventions.** The coefficients are over a general `RCLike` field `𝕂`, not just `ℝ`, and
    are indexed by the order of the derivative they multiply: `a_j = p_{n-j}` in (5.85) and
    `b_j = q_{n-j}` in (5.89). A function is carried together with its derivatives as a sequence
    `D : ℕ → ℝ → 𝕂` with `D (k+1) = (D k)^Δ` (`TimeScale.Systems.IsDeltaChain`). Each derivative and the
    equation are required on `T^κ`, where the book uses `T^{κ^k}`; the two agree unless `T` has a
    left-scattered maximum. Theorems 5.97, 5.99, 5.108–5.110 are stated for order `n + 1 ≥ 1`.

64. **Theorem 5.91** (`TimeScale.Systems.det_one_add_smul_companion`) proves the determinant formula
    `det(I + μA) = 1 + ∑_{i=1}^n (-μ)^i p_i` from the proof. With rd-continuous coefficients this
    gives an "iff" (`TimeScale.Systems.isHRegressive_iff`), not just the "if" stated in the book.

65. **Theorem 5.99** (`TimeScale.Systems.qOfP`) writes `∑_{i=k}^n (-μ)^{i-k} p_i` through the recursion
    `B_0 = a_0`, `B_{j+1} = a_{j+1} - μ B_j` (`TimeScale.Systems.bRec`), and the identity
    `1 + ∑_{i=1}^n (-μ)^i p_i = 1 - μ B_{n-1}` (`TimeScale.Systems.regSum_eq_bRec`).

66. **Fundamental systems.** Theorem 5.103, Definition 5.104 and Corollary 5.111 use base points
    `t₀ ∈ T` (the book uses `T^{κ^{n-1}}`). Corollary 5.111 is proved from
    `V(t) = e_A(t, t₀) V(t₀)` for the Wronski matrix rather than from Abel's formula, so it does not
    need the form (5.89).

67. **Abel's formula.** Theorem 5.109 (`TimeScale.Systems.abel_qform`) proves `W^Δ = (⊖q₁) W` and
    `W(t) = e_{⊖q₁}(t, t₀) W(t₀)` on `T` (the book writes `W(t₀) e_{⊖q₁}(t, t₀)`).
    Corollary 5.110 (`TimeScale.Systems.abel`) gives `W^Δ = -(∑_{i=1}^n (-μ)^{i-1} p_i) W`; the exponent is
    regressive because `1 + μ` times it is (5.87).

68. **§5.5 is fully formalized.** Exercise 5.106 is note 87 and Lemma 5.124 is note 84.
    Exercises 5.93 (iv) and 5.113 are formalized under our reading of their garbled equations
    (note 78); see also notes 72–80.

69. **Theorem 5.95** (`TimeScale.Systems.IsHRegressive.deriv`) is stated for the monic equation (5.85). The
    coefficients of `(L y)^Δ` are `â_k = a_k^Δ + a_{k-1}^σ` (`TimeScale.Systems.derivCoeff`), and the
    computation `1 + ∑ (-μ)^k â_k = 1 + ∑ (-μ)^k a_k` is `TimeScale.Systems.regSum_derivCoeff`.

70. **Cauchy function.** `TimeScale.Systems.cauchyChain` defines `y(t, s)` (with its `t`-derivatives) as the
    last column of `e_A(t, σ(s))`, so it exists for every `s ∈ T` without choice.
    Theorem 5.116 (`TimeScale.Systems.cauchyChain_eq`) is proved for every derivative order: the formula is a
    linear combination of the `y_j` with the right initial values at `σ(s)`.
    Theorem 5.119 (`TimeScale.Systems.variationOfConstants_higher`) is derived from the variation of constants
    formula for systems (Theorem 5.24) with forcing `(0, …, 0, f)`, rather than by
    differentiating under the integral.

71. **Generalized zeros** (`TimeScale.Systems.HasGZ`) are for real-valued functions. Lemma 5.122 and
    Exercise 5.123 together are `TimeScale.Systems.gz_rho_iff`; the case `ρ(t) = t` is handled separately (both
    conditions then fail, except when `k = 1`, where they coincide).

72. **Rolle's theorem** (`TimeScale.Systems.rolle`).
    * *Counting.* Remark 5.126 is made precise as a list `[(t₁, k₁), …, (t_r, k_r)]` with GZs of
      order at least `k_i ≥ 1` at `t_i ∈ T` and `σ^{k_i - 1}(t_i) < t_{i+1}`
      (`TimeScale.Systems.IsGZList`); `y` has at least `N` GZs on `[a, b]` if such a list with points in
      `[a, b]` has `k₁ + ⋯ + k_r ≥ N` (`TimeScale.Systems.HasGZsOn`). The orders are bounded by the number `n`
      of derivatives available, and `T` is any time scale containing the points (the book takes
      `T = [a, b]`).
    * *Hypotheses.* We assume `y` is twice `Δ`-differentiable (`n ≥ 2`), so that `y^Δ` is
      continuous. The book's proof uses that `y^Δ` has constant sign on an interval without GZs
      of `y^Δ` (`TimeScale.Systems.pos_mul_of_not_hasGZ`, proved by the induction principle), which needs this.
    * *A gap in step (ii).* The book reduces step (ii) to steps (iii) and (iv) on `[r, s)` with
      `r = σ^{m-1}(t)`. When `σ^{m-2}(t)` is right-dense, `r = σ^{m-2}(t)`, so a GZ of `y^Δ` found
      at `r` would repeat the order `m - 1` GZ of `y^Δ` at `t` (for example, `T = ℝ`, `m = 2`:
      the book's argument allows the zero of `y'` to be `t` itself). We prove instead that if
      `y(L) = 0`, `σ(L) < s` and `y` has a GZ at `s`, then `y^Δ` has a GZ in the open interval
      `(L, s)` (`TimeScale.Systems.exists_gz_deriv_of_zero`), applied with `L = σ^{m-2}(t)`; this uses only
      `y(σ^{m-2}(t)) = 0` from Lemma 5.124 (`TimeScale.Systems.chain_iterate_sigma_eq_zero`). For `m = 1`,
      steps (iii) and (iv) give a GZ of `y^Δ` in `[t, s)` (`TimeScale.Systems.exists_gz_deriv_of_gz_one`);
      the book's condition `r < ρ(s)` is not needed.

73. **Definition 5.94** (`TimeScale.Systems.IsPRegressive`) requires the leading coefficient `p₀ ≠ 0` on all of
    `T` (the book says `T^κ`), so that the leading coefficient `p₀^σ` of `(L y)^Δ` is nonzero on
    `T` as well. Theorem 5.95 is proved for equations with a leading coefficient
    (`TimeScale.Systems.IsPRegressive.deriv`); the book's proof only treats `p₀ = 1`. The key identity is
    `∑_{k=0}^{n+1} (-μ)^{n+1-k} ĉ_k = ∑_{j=0}^n (-μ)^{n-j} c_j` (`TimeScale.Systems.pSum_derivCoeff`).
    Corollary 5.96 (`TimeScale.Systems.isPRegressive_iterate`) only needs `u_i ≠ 0` on `T`; multiplying an
    equation by a nonvanishing function does not change regressivity, whatever its regularity.

74. **Exercises with explicit answers.** Exercise 5.93: (i) `y^{ΔΔ} = y` is not regressive on `ℤ`
    (`1 + (-1)^2 (-1) = 0`); (ii) `y^{ΔΔ} = y^σ` is regressive on every time scale (the
    expression in (5.87) equals `1`); (iii) on `2^ℕ₀`, `∑_{k=0}^n t^k y^{Δ^{n-k}} = 0` is
    regressive iff `n` is even (at `t = 1`, (5.87) is `∑_{i=0}^n (-1)^i`). Exercise 5.102 (i) is
    proved for any number `m` of exponentials, `W = ∏ e_{λ_k} ∏_{i<j} (λ_j - λ_i)`; (ii)
    `W(h₀, …, h_{m-1}) = 1`. Example 5.115 and Exercise 5.120 (i) are proved for every order.
    These use complex-valued functions, like `e_λ` and `h_k` in the Chapter 3 core modules.

75. **Lemma 5.124.** The forward direction used by Rolle's theorem is
    `TimeScale.Systems.chain_iterate_sigma_eq_zero`. The full lemma is note 84.

76. **Examples 5.85 and 5.86.** `TimeScale.Systems.levinsonDichotomy_of_sep` proves that the separation
    condition (5.75), with `f_k = ξ_μ(λ_k)` the cylinder transformation, implies the dichotomy
    condition (5.61) on every time scale. This covers `ℝ` (`f_k = λ_k`), `ℤ` (`f_k = log(1 + λ_k)`)
    and isolated time scales (`f_k = log(1 + μ λ_k) / μ`) at once. The separation constant may
    depend on the pair `(i, j)`. The key facts are `|e_p(t, s)| = exp ∫_s^t Re ξ_μ(p)`
    (`TimeScale.Systems.norm_deltaExp`) and `Re ξ_μ(p ⊖ q) = Re ξ_μ(p) - Re ξ_μ(q)`. Condition (5.76) is
    proved on `ℤ` (`TimeScale.Systems.exists_levinsonDichotomy_integers_of_tendsto`); since (5.76) is a
    statement about limits, it gives (5.61) only from some `t₁ ≥ t₀` on. We do not formalize
    (5.76) on general isolated time scales: there the separation `(log|a_i| - log|a_j|) / μ` can
    tend to `0` if `μ` is unbounded, so an extra bound on `μ` would be needed.

77. **Theorem 5.83 in full** (`TimeScale.Systems.hartmanWintner`). The pairs satisfying (5.71) are given by a
    predicate `A`. For pairs satisfying (5.72), we assume that `g_ij` is integrable on `[t₀, ∞)`, so
    that `q_ij(t) = -w_ji(t) ∫_t^∞ g_ij` is defined. We also keep the uniform bound of note 61.

78. **Garbled exercises, reconstructed.** Exercise 5.93 (iv) reads in our copy roughly as
    "`y^{Δ³} - ?y^{Δ²} + ?y^Δ - y = 0`"; we take it to be `y^{Δ³} - 3y^{Δ²} + 3y^Δ - y = 0`, which
    is regressive on every time scale since (5.87) is `(1 + μ)³` (`TimeScale.Systems.isHRegressive_ex93_iv`).
    Exercise 5.113 we read as `h² / (2 (cosh h - 1)) y^{ΔΔ} = y + h y^Δ` on `hℤ`. This is the
    equation that `cosh` and `sinh` actually satisfy there, since
    `f(t + 2h) + f(t) = 2 cosh h · f(t + h)` for both. The Wronskian of `{cosh, sinh}` is
    `sinh h / h` (`TimeScale.Systems.isFundamentalSystem_ex113`). If John's copy shows a different equation,
    these two results should be revisited.

79. **Exercises 5.118 (ii) and 5.120 (ii).** `y^{ΔΔΔ} - y^Δ = 0` is regressive iff `μ ≠ 1` on
    `T^κ` ((5.87) is `1 - μ²`), and the same condition makes `-1` regressive, so `e₋₁` exists. We
    assume it. Then the Cauchy function is `y(t, s) = cosh₁(t, σ(s)) - 1`
    (`TimeScale.Systems.cauchyChain_ex118_ii_apply`), and the solution of `y^{ΔΔΔ} - y^Δ = 2` with zero initial
    values is `2 sinh₁(t, t₀) - 2(t - t₀)` (`TimeScale.Systems.eq_sinhChain_of_isHSolutionF`). We prove these
    by checking the candidates and using uniqueness, not by evaluating the integral in
    Theorem 5.119. On `ℤ` (`μ = 1`) the equation is not regressive.

80. **Exercise 5.112.** On `ℝ` we take the coefficients complex-valued, so the solution of
    `W' = -p₁ W` can be written with `Complex.exp` (`TimeScale.Systems.abel_reals`). On `ℤ`,
    `W(t + 1) = (1 + ∑_{i=1}^n (-1)^i p_i(t)) W(t)` holds for any `RCLike` field
    (`TimeScale.Systems.abel_integers`, `TimeScale.Systems.abel_integers_prod`); the factor is the regressivity expression
    (5.87) at `μ = 1`.

81. **Exercise 5.29 (Liouville's formula for `n × n`)** (`TimeScale.Systems.liouville_n`,
    `TimeScale.Systems.liouville_n_complex`). The book asks for `n = 3, 4` and then general `n` by
    induction; we prove general `n` directly. For a solution of `X^Δ = A(t) X`,
    `(det X)^Δ = p det X` with `p = ∑_k det M_k`, where `M_k` has rows `i < k` from `I + μA`,
    row `k` from `A`, and rows `i > k` from `I`. This follows from Theorem 5.105: the `k`-th matrix
    there is `M_k X`, because `X^σ = (I + μA) X` (`TimeScale.Systems.hasDeltaDerivAt_det_of_isMSolution`).
    Telescoping over the rows gives `1 + μ p = det(I + μA)`, so `p` is regressive when `A` is,
    `p = tr A` where `μ = 0`, and `p = (det(I + μA) - 1)/μ` where `μ > 0`. Since `p` is a sum of
    determinants of rd-continuous matrices, it is rd-continuous, so no case split on `μ` is
    needed. For `n = 2`, `p = tr A + μ det A` (`TimeScale.Systems.liouvilleCoeff_fin_two`), which is
    Theorem 5.28.

82. **§5.1 examples** (`TimeScales/Systems/Matrix/RegressiveExamples.lean`).
    * *Exercise 5.7, `n × n`.* An rd-continuous `A` is regressive iff the scalar function `p` of
      Liouville's formula (note 81) is regressive, because `1 + μ p = det(I + μ A)`. The book asks
      for characterizations case by case; `p = ∑_k det M_k` gives all of them at once, and for
      `n = 2` it is `tr A + μ det A`.
    * *Example 5.9.* On `ℤ` the condition is stated as "`A(t) v = -v` implies `v = 0`", which is
      "`-1` is not an eigenvalue". We also prove that every function is rd-continuous on `ℤ`.
    * *Example 5.19.* On `ℝ`, `e_A(t, t₀) = exp(A (t - t₀))` with Mathlib's `NormedSpace.exp`. The
      derivative of `exp` is taken in the `L^∞` operator norm, then read off entrywise. On `ℤ`,
      `e_A(t₀ + k, t₀) = (I + A)^k` for `k ∈ ℕ`.
    * *Exercise 5.20.* We prove it for any `q > 1` (the book has `q = 2`):
      `e_A(q^k, 1) = (I + (q - 1) q^{k-1} A) ⋯ (I + (q - 1) A)` (`TimeScale.Systems.qProdMat`), with the
      factors in this order. They commute, since all are polynomials in `A`.

83. **§5.2 examples** (`TimeScales/Systems/ConstantCoeffExamples.lean`).
    * *Tools.* Putzer's algorithm for `2 × 2` matrices, stated for any `n` whenever
      `(A - λ₁)(A - λ₂) = 0` (`TimeScale.Systems.mExp_of_distinct`) or `(A - λ)² = 0`
      (`TimeScale.Systems.mExp_of_double`), and "independent eigenvectors give all solutions"
      (`TimeScale.Systems.eq_sum_eigen`).
    * *Regressivity.* Each example assumes exactly what the book's argument needs: for a negative
      real eigenvalue `λ`, that `λ` is regressive (`1 + λμ ≠ 0`). Nonnegative and purely
      imaginary eigenvalues are regressive on every time scale.
    * *Reconstructed matrices.* The matrices of (5.13) and (5.16) are lost in our copy. We use
      `(3, 1; -13, -3)` for (5.13), which has eigenvalues `±2i` and eigenvector `(1, -3 + 2i)`, and
      `(2, 1; -1, 4)` for (5.16), which has `A - 3I = (-1, 1; -1, 1)`. Both match the eigendata the
      text gives.
    * *Example 5.33* is stated for real solutions, with `cos₂ = Re e_{2i}(·, t₀)` and
      `sin₂ = Im e_{2i}(·, t₀)`. In Example 5.31 and Exercise 5.34 the solutions are complex,
      which covers the real ones.
    * *Example 5.36* on `ℝ` and `ℤ`: `f(t, t₀) = t - t₀` (`TimeScale.Systems.putzerF_reals`) and
      `f(t, t₀) = (t - t₀)/4` (`TimeScale.Systems.putzerF_integers`). Exercise 5.37 is proved on any time scale
      and then on `ℝ` (`e_λ(t, t₀) = exp(λ(t - t₀))`) and `ℤ` (`e_λ(t, t₀) = (1 + λ)^{t - t₀}`,
      `f(t, t₀) = (t - t₀)/(1 + λ)`), for example `TimeScale.Systems.ex537_ii_integers`; so is (5.16)
      (`TimeScale.Systems.ex536_reals`, `TimeScale.Systems.ex536_integers`).

84. **Lemma 5.124** (`TimeScales/Systems/Higher/RolleLemma.lean`). The second condition is garbled in our copy.
    An earlier reading ("`y(σ^i(t)) = 0` for `i ≤ j`") makes the converse false at right-dense
    points. We read it as the anti-diagonal `y^{Δ^{j-i}}(σ^i(t)) = 0` for `0 ≤ i ≤ j`, which fits
    the product formula the book states "in this case". With this reading both directions hold at
    every point of `T` (`TimeScale.Systems.chain_eq_zero_iff_antidiag`), and so does the product formula
    `y^{Δ^{j+1-l}}(σ^l(t)) = ∏_{i<l} μ(σ^i(t)) y^{Δ^{j+1}}(t)`
    (`TimeScale.Systems.chain_iterate_sigma_eq_prod`).
    We state it for `t ∈ T` rather than `T^{κ^j}`. At the maximum of `T`, `σ(t) = t` and `μ(t) = 0`,
    and `f(σ(t)) = f(t) + μ(t) f^Δ(t)` still holds (`TimeScale.Systems.chain_sigma_eq`).

85. **Weyl's inequality (5.25)** (`TimeScales/Systems/Matrix/Weyl.lean`). Weyl's theorem is not in Mathlib.
    We read (5.25) as the cited [Horn–Johnson, Theorem 4.3.1]:
    `λ_k(A) + λ_min(B) ≤ λ_k(A + B) ≤ λ_k(A) + λ_max(B)` (`TimeScale.Systems.lamK_add_lamMin_le`,
    `TimeScale.Systems.lamK_add_le_lamMax`). We also prove the general form
    `λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)` (`TimeScale.Systems.lamK_add_le_add`). Here `λ_k(M)` (`TimeScale.Systems.lamK`) is
    the `k`-th largest eigenvalue of the Hermitian part of `M`, counted from `0`, using Mathlib's
    sorted `Matrix.IsHermitian.eigenvalues₀`. It agrees with `λ_max` and `λ_min` at the ends
    (`TimeScale.Systems.lamK_zero`, `TimeScale.Systems.lamK_last`). The proofs replace Courant–Fischer with one dimension
    count: fewer than `n` linear conditions on `v ∈ 𝕂ⁿ` have a nonzero solution.

86. **Example 5.87** (`TimeScales/Systems/Asymptotic/QDifference.lean`), read from page images of the book.
    All the computations of the example are checked: `x = q/t`, the second order equation,
    (5.81), `P⁻¹ Ã P = A*`, `A = Λ + V`, `h^Δ` for `h = 1/t²`, the scalar equations of
    `w^Δ = Λ w`, `w₁`, and `w̃` with (5.83).
    For (5.84) we do not go through Theorems 5.81 and 5.76 (which need the growth condition on
    `V^Δ(I + μΛ̂)` and `o(1)` bookkeeping for `W`). Instead we use the recursion
    `y(qt) = (1 + y(t))/t`: every solution is bounded, then tends to `0`, so
    `(t/q) y(t) = 1 + y(t/q) → 1` (`TimeScale.Systems.ex87_asymptotic`). This proves more than the book:
    *every* solution of (5.80) satisfies (5.84), not only some solution. The asymptotics of `w₂`
    are an intermediate step of the book's route and are not stated separately.

87. **Exercise 5.106** (`TimeScales/Systems/Higher/DetExamples.lean`), read from page images of the book. The
    matrices are `(y₁, y₂; y₁^{ΔΔ}, y₂^{ΔΔ})`, `V(y₁, y₂)`, `(1, t, t²; t, 1, t; t², t, 1)` and
    `V(y₁, y₂, y₃)`. The first two are done both by Theorem 5.105 (Corollary 5.107) and by the
    product rule. The third has determinant `(1 - t²)²` and `Δ`-derivative
    `(t + σ(t))(t² + σ(t)² - 2)` on any time scale. The fourth is Corollary 5.107 with `m = 3`.

## Chapter 6 — Formalization notes

Places where the Lean statements of Chapter 6 (*Dynamic Inequalities*,
`TimeScales/Inequalities/`) deliberately differ from, or had to be reconstructed for, the text of
Bohner & Peterson. Each entry names the Lean declaration that carries the decision.
Gronwall's inequality (Theorem 6.4) and Corollary 6.7 were already formalized as
`TimeScale.gronwall` and `TimeScale.gronwall_const` and are reused.

### Setting

1. **Real-valued functions, `C¹_rd` on `T`.** All functions are `ℝ → ℝ`. Where the book says
   "`x` differentiable on `[a, b]`" but integrates `|x^Δ|` or `(x^Δ)²` (Opial, Wirtinger,
   Lyapunov), we assume `x ∈ C¹_rd` on `T`: `x^Δ = x'` on `T^κ` with `x'` rd-continuous on `T`.
   This matches the conventions of Chapters 1–2 (global rd-continuity); the inequalities only
   involve values on `[a, b]`.

2. **General left endpoint.** §6.4 assumes `0 ∈ T` and works on `[0, h]`. The Lean statements
   are for any `a ≤ b` in `T` (the book's case is `a = 0`, `b = h`).

### §6.1

3. **Conclusions for `t ≥ t₀`** (`TimeScale.Inequalities.comparison`). Theorem 6.1 states its
   conclusion "for all `t ∈ T`"; the proof and the result hold for `t ≥ t₀`. The hypothesis
   `y^Δ ≤ p y + f` is only needed on `T^κ ∩ [t₀, ∞)`. This is what makes the proof of
   Theorem 6.2 work for `α < 0` (`α y ≥ 0` fails for `t < s`). The local form
   `TimeScale.Inequalities.comparison_Icc` needs the hypothesis only on `[t₀, t₁)` and concludes
   on `[t₀, t₁]`; Example 6.26 uses it.

4. **Theorem 6.9** (`TimeScale.Inequalities.comparison_nonlinear`). The text has the hypotheses
   on `T^κ \ {t₀}`, but step II of the proof uses them at right-scattered `t ≥ t₀`, including
   `t₀`; we assume them on `T^κ ∩ [t₀, ∞)`, and monotonicity of `g(t, ·)` only there. The
   left-dense step uses the monotonicity lemma `TimeScale.SelfAdjoint.le_of_hasDeltaDerivAt_nonpos`,
   which needs no rd-continuity of the derivatives.

5. **Example 6.3 on `ℤ`** (`TimeScale.Inequalities.bernoulli_integers`) is derived from
   Theorem 6.2 and `e_α(n, 0) = (1 + α)^n` (Example 2.35). **Example 6.5**
   (`TimeScale.Inequalities.gronwall_discrete`) is stated for sequences: the point `t = kh` of
   `hℕ₀` is indexed by `k`, and with `c = γ h` the hypothesis reads `y_k ≤ f_k + c ∑_{r<k} y_r`.
   The extracted text drops the factor `h` in front of the sums; with the `Δ`-integral on `hℕ₀`
   it is `γ h`, which is what the exponent `(1 + γ h)^{k-1-r}` of the conclusion requires.

### §6.2–6.3

6. **Hölder's inequality** (`TimeScale.Inequalities.holder`) is stated for conjugate exponents
   `p.HolderConjugate q` (equivalently `p > 1`, `q = p/(p - 1)`) and proved from Mathlib's
   Hölder inequality for the finite measure `μ_Δ` restricted to `[a, b)`, rather than by the
   book's normalization argument. The book's case split "without loss of generality the
   integrals are nonzero" is then unnecessary.

7. **Jensen's inequality** (`TimeScale.Inequalities.jensen`). The book takes `F : (c, d) → ℝ`
   continuous and convex and concludes that `F ∘ g` is rd-continuous. This can fail: if `g` has a
   left-sided limit equal to `c` at a left-dense point, `F ∘ g` may have no left-sided limit, and
   `∫ F(g)` need not exist. We assume `F ∘ g ∈ C_rd` instead of continuity of `F`. The interval
   may be any open interval (an open convex `I ⊆ ℝ`), so that Example 6.19 (`(0, ∞)`) is covered;
   `g(t) ∈ I` is only required on `[a, b)`. That the mean lies in `I`
   (`TimeScale.Inequalities.mean_mem`) is proved, not assumed.

8. **Example 6.19** is stated on an arbitrary time scale (`TimeScale.Inequalities.jensen_log`);
   **Example 6.20** is `TimeScale.Inequalities.amgm_integers`. **Example 6.21 and Exercise 6.22**
   are `TimeScale.Inequalities.amgm_geometric`, stated for `q^ℕ₀` with `q > 1` (Example 6.21 is
   `q = 2`) and written with the sums that the `Δ`-integral becomes there,
   `∫_1^{q^N} g Δt = ∑_{k<N} (q - 1) q^k g(q^k)` (`TimeScale.Inequalities.qNumbers_deltaIntegral_eq_sum`).
   It is proved from Mathlib's weighted AM-GM inequality rather than from Jensen.

### §6.4

9. **The constant `α` of (6.6)** (`TimeScale.Inequalities.opialConst`). Display (6.6) is lost in
   the text extract. From the last lines of the proof of Theorem 6.27,
   `α = min {max {u - a, b - u} : u ∈ [a, b] ∩ T}`, which we write as
   `(b - a)/2 + dist((a + b)/2, T)` using the function `dist(x, T)` the book introduces just
   before the theorem; `TimeScale.Inequalities.exists_opialConst` shows that the minimum is
   attained and equals this value. Please compare with the printed page.

10. **Theorem 6.29** (`TimeScale.Inequalities.opial_weighted`). "`p, q` positive and continuous
    on `[0, h]`, `∫ Δt/p < ∞`" is taken as: `p, q` rd-continuous on `T`, positive on `[a, b]`, and
    `1/p` rd-continuous (which makes `∫ 1/p` exist); `q` nonincreasing on `[a, b] ∩ T`.

11. **Theorems 6.30 and 6.31** (`TimeScale.Inequalities.opial_higher`,
    `TimeScale.Inequalities.opial_higher_two`). The derivatives `x, x^Δ, …, x^{Δⁿ}` are a family
    `D : ℕ → ℝ → ℝ` with `D (k + 1)` the `Δ`-derivative of `D k` on `T^κ` for `k < n` and `D n`
    rd-continuous. The left-hand side carries absolute values, which is stronger than the book's
    `∫ {∑ x^k (x^σ)^{l-k}} x^{Δⁿ}`. The proof replaces the book's iterated integral `y` by the
    bound `|x^{Δ^{n-1-j}}(t)| ≤ (b - a)^j ∫_a^t |x^{Δⁿ}|`, proved by induction on `j`.
    **Theorem 6.32** (`n = 1`, `TimeScale.Inequalities.opial_pow`) is proved directly, with
    `l ≥ 1`; the display of 6.32 is lost in the text extract and was rebuilt from Theorem 6.30
    with `n = 1`: `∫ |(∑_{k=0}^{l} x^k (x^σ)^{l-k}) x^Δ| ≤ h^l ∫ |x^Δ|^{l+1}`. Theorem 6.23 is
    the case `l = 1`. Exercise 1.23, the power rule `(y^{l+1})^Δ = (∑ y^k (y^σ)^{l-k}) y^Δ`,
    is `TimeScale.Inequalities.hasDeltaDerivAt_pow_succ`.

12. **Theorem 6.33 (Wirtinger)** (`TimeScale.Inequalities.wirtinger`). The display of `ψ` was
    rebuilt from the proof: `ψ = (√K₁ + √(K₁ + K₂))²` with `K₁ = sup M/M^σ`,
    `K₂ = sup μ|M^Δ|/M^σ`. We take `K₁, K₂` to be any upper bounds on `[a, b)`. The book's
    "`M` positive and strictly monotone" does not give `M^Δ ≠ 0` (e.g. `t³` at `0` on `ℝ`), yet
    the proof divides by `|M^Δ|` after assuming "without loss of generality" that `M^Δ` has one
    sign. We assume what the proof uses: `M > 0` on `[a, b]`, `M^Δ` nonzero of one sign on
    `[a, b)`, and `1/M^Δ ∈ C_rd`. The Cauchy–Schwarz step is replaced by a pointwise weighted
    AM-GM bound with the optimal weight, which gives the same `ψ`.

13. **Exercise 6.25** is `TimeScale.Inequalities.opial_reals` (with `|2 x x'|`),
    `opial_integers`, `opial_hIntegers` (the step `h` cancels) and `opial_qNumbers`, each written
    with ordinary integrals or sums.

    **Example 6.26** (`TimeScale.Inequalities.le_id_of_opial_ivp`). The equation is assumed on
    `[0, 1) ∩ T`, where the proof needs it; at `t = 0` it is read with Lean's `y(0)²/0 = 0`,
    i.e. `y^Δ(0) = 1`, which the proof uses as `|y^Δ(0)| ≤ R(0) = 1`. Only `0 ∈ T` is assumed.
    The step `R ≤ 1` uses the local comparison theorem `comparison_Icc` with
    `p = max(R, 0) + 1`, which equals `R + 1` on `[0, 1)`, instead of the quotient rule.

    **Example 6.34** (`TimeScale.Inequalities.wirtinger_inv`). The text's "`M(t) = t`" is
    garbled; the proof computes `M^Δ = -1/(t σ(t))`, so `M(t) = 1/t`, and
    `M/M^σ = σ/t`, `μ|M^Δ|/M^σ = μ/t`, `M M^σ/|M^Δ| = 1`. Because Theorem 6.33 needs `M` to be
    `Δ`-differentiable on all of `T^κ`, we assume `T ⊆ (0, ∞)`. The suprema `K₁, K₂` are replaced
    by upper bounds, as in item 12.

    **Theorem 6.35** (`TimeScale.Inequalities.genZero_subsingleton_of_wirtinger`,
    `TimeScale.Inequalities.not_isOscillatory_of_wirtinger`). Assumptions: `T ⊆ (0, ∞)`,
    unbounded above, and `N ∈ T` with bounds `σ(t)/t ≤ K₁`, `μ(t)/t ≤ K₂` on `[N, ∞)` such that
    `λ (√K₁ + √(K₁ + K₂))² < 1`. The book's hypothesis `0 < limsup Φ_N = Φ < ∞`, `λ < 1/Φ` is
    used in the proof only through such an `N` (`Φ_N` is nonincreasing in `N`), so we assume it
    in that form. The conclusion "nonoscillatory" is proved as: every nontrivial solution has at
    most one generalized zero in `[N, ∞)`, and the equation is not oscillatory in the sense of
    Definition 4.44 (`TimeScale.SelfAdjoint.IsOscillatory`). The proof is the book's route made
    explicit: Theorem 6.33 for piecewise `C¹_rd` functions
    (`TimeScale.Inequalities.wirtinger_piecewise`, integration by parts on each piece with
    telescoping boundary terms) gives positive definiteness of the quadratic functional on every
    `[N, σ²(b)]`, and Jacobi's condition (Theorem 4.57) gives disconjugacy there.

### §6.5

14. **Solutions of (6.8)** (`TimeScale.Inequalities.IsSLSolution`): `x^Δ = x'` and
    `x'^Δ = -q x^σ` on `T^κ`. "Nontrivial" in Theorem 6.38 is taken on `[a, b]`
    (`x(t) ≠ 0` for some `t ∈ [a, b] ∩ T`), which is what the proof uses.

15. **The point `d` in Theorem 6.38** (`TimeScale.Inequalities.lyapunov`). The display defining `d`
    is lost; following Example 6.39, `d ∈ T` minimizes `|(a + b)/2 - d|`
    (`TimeScale.Inequalities.exists_lyapunov_point`), and the proof only uses that `f(d)` is the
    maximum of `f(t) = (t - a)(b - t)` on `[a, b] ∩ T`
    (`TimeScale.Inequalities.lyapunov_point_max`).

16. **Lemma 6.37** (`TimeScale.Inequalities.sq_sub_div_le_deltaIntegral`) is proved from the
    fundamental theorem of calculus and Cauchy–Schwarz rather than from Lemma 6.36.
    Lemma 6.36 itself is `TimeScale.Inequalities.lyapunovFunctional_sub`.

17. **Example 6.39** is covered on `ℝ` by Remark 6.41 (`TimeScale.Inequalities.lyapunov_four_div`).
    The `ℤ` case is `TimeScale.Inequalities.lyapunov_integers`: `∑_{t=a}^{b-1} q(t) ≥ 4/(b - a)`
    if `a + b` is even and `≥ 4(b - a)/((b - a)² - 1)` if `a + b` is odd (the extracted display
    is garbled; this is `(b - a)/f(d)` with `d = (a + b - 1)/2`).

18. **Theorem 6.40** (`TimeScale.Inequalities.disconjugate_of_deltaIntegral_lt`). The proof goes
    through Jacobi's condition (Theorem 4.57), which Chapter 4 states on `[a, σ²(b₀)]` for
    piecewise `C¹_rd` admissible functions, so the right endpoint is written `b = σ²(b₀)` with
    `b₀ ∈ T^{κ²}`. We assume `q ≥ 0` on `[a, b)` (§6.5 assumes `q > 0` throughout). Lemma 6.37 is
    extended to piecewise `C¹_rd` functions
    (`TimeScale.Inequalities.sq_sub_le_mul_deltaIntegral_of_piecewise`) by splitting along the
    partition and using the finite Cauchy–Schwarz inequality.

19. **Linear Hamiltonian systems (6.12)** (`TimeScales/Inequalities/Hamiltonian.lean`). The
    standing hypotheses are `TimeScale.Inequalities.HamHyp` (`B`, `G` positive semidefinite on
    `T`, `I - μA` invertible on `T^κ`). Matrix integrals are entrywise
    (`TimeScale.Inequalities.mInt`), and `F` carries the base point of `W` as a separate argument:
    `hamF T A B p r s = ∫_r^s W*(t, p) B W(t, p) Δt`, so the book's `F(s, r)` is
    `hamF T A B r r s`. Squared norms `‖v‖²` are written `Re (v* v)`.

20. **Lemma 6.43** (`TimeScale.Inequalities.HamHyp.qf_inv_le_hamFunctional_B`) is proved directly,
    not by constructing the solution `(x, u)` of the book's proof: with `w = W* y`,
    `w^Δ = W* B v`, so `2 Re η*(w(s) - w(r)) ≤ η* F η + ∫ v* B v` for every `η`
    (`TimeScale.Inequalities.HamHyp.two_re_le_qf_hamF_add`), and `η = F⁻¹ (w(s) - w(r))` gives the
    claim. The general form `TimeScale.Inequalities.HamHyp.qf_inv_le_deltaIntegral_of_base` allows
    any base point of `W` and is what Theorems 6.45 and 6.48 use (base point `c`), so the book's
    change of base appears only in the invertibility hypothesis
    (`TimeScale.Inequalities.HamHyp.isUnit_hamF_iff`). Remark 6.44 is
    `TimeScale.Inequalities.HamHyp.isUnit_hamF_of_posDef` (positive definiteness of `B` is needed
    only on `[r, s)`).

21. **Theorems 6.45 and 6.48** (`TimeScale.Inequalities.HamHyp.ham_lyapunov`,
    `TimeScale.Inequalities.HamHyp.ham_lyapunov_rightFocal`). "Nontrivial" is taken on `[a, b]`.
    The maximum point `c` (over `[a, b)` in Theorem 6.45, `[a, b]` in Theorem 6.48) is a
    hypothesis. The inequality `M⁻¹ + N⁻¹ ≥ 4 (M + N)⁻¹`, cited from the literature in the book, is
    proved for the quadratic forms at one vector (`TimeScale.Inequalities.four_qf_add_inv_le`), as
    is the step `(M + N)⁻¹ ≤ M⁻¹` of Theorem 6.48 (`TimeScale.Inequalities.qf_inv_add_le`). For
    `∫ ν` to be meaningful we prove that `λ_max` is continuous
    (`TimeScale.Inequalities.continuous_lamMax`), so `ν = λ_max ∘ G` is rd-continuous. Remark 6.46
    is `TimeScale.Inequalities.hamF_of_A_eq_zero` and `..._of_B_eq_one`.

    **Theorem 6.47** (`TimeScale.Inequalities.HamHyp.isDisconjugate`, in
    `TimeScales/Symplectic/HamiltonianDisconj.lean`). As the book indicates, the proof goes
    through positive definiteness of the functional (`TimeScale.Inequalities.HamHyp.isPosDefSymp`)
    and the implication (i) ⇒ (ii) of Theorem 7.43 (Ch. 7 note 97). Choices:
    - "Disconjugate" is Definition 7.39 for (6.12) written as the symplectic system with
      `S = (ΛA ΛB; -GΛ, -μGΛB - A*)`, `Λ = (I - μA)⁻¹` (Example 7.21).
    - The book's hypothesis refers to "the notation from Theorem 6.45", whose `λ` depends on the
      maximum point `c` of a solution. Lean asks, for every `c ∈ (a, b)`, that `F(b, c)` and
      `F(c, a)` be invertible and `∫_a^b ν < 4 / λ_c` with `λ_c` the largest eigenvalue of
      `∫_a^b W*(t, c) B W(t, c) Δt`.
    - Theorem 7.43 assumes dense normality, and the book's Theorem 6.47 states none. Lean asks
      that (6.12) be dense normal on `[a, s]` for every dense or right-dense `s ∈ (a, b]`, the
      hypothesis of `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal` (Ch. 7
      note 97).
    - Lemma 6.43 is reproved for the piecewise admissible pairs of Definition 7.41
      (`TimeScale.Inequalities.HamHyp.qf_inv_le_of_admissible`).

### §6.6

22. **Existence results.** Theorems 6.50, 6.54, the existence half of 6.57, Corollary 6.52,
    Example 6.56 and Theorem 6.59 rest on the Schauder–Tychonov fixed point theorem
    (Theorem 6.49), which is not in Mathlib. Theorem 6.61 assumes continuous dependence of
    initial value problems and uses the Cauchy function of Chapter 4. These, and Exercises 6.51,
    6.55 and 6.60, are not formalized.

23. **Uniqueness** (`TimeScale.Inequalities.bvp_unique`). The book proves uniqueness in
    Theorem 6.57 for `f(t, ·)` strictly increasing by a four-case maximum principle. We prove it
    for `f(t, ·)` nondecreasing by an energy argument (`(z z^Δ)^Δ ≥ (z^Δ)²` for the difference
    `z` of two solutions, then Lemma 6.37). Continuity of `f` is not needed. Consequently
    Example 6.58 (`TimeScale.Inequalities.bvp_unique_cubic`) needs only `c, d ≥ 0`, not
    `c + d > 0`. Solutions are `C²_rd` on `T` (`TimeScale.Inequalities.IsC2rd`) and satisfy the
    equation on `[a, b] ∩ T` (`TimeScale.Inequalities.IsBVPSolution`).

24. **Blueprint.** The former `ch06_roadmap.tex` listed Chapter 8 nabla calculus under
    "Ch. 6–8"; it is now `ch07_roadmap.tex` ("Ch. 7–8"), and Chapter 6 has its own blueprint
    chapter `ch06_inequalities.tex`.

## Chapter 7: Linear symplectic dynamic systems

Lean sources: `TimeScales/Symplectic/`. Throughout, `𝒥 = (0 I; -I 0)` is `TimeScale.Symplectic.Jmat`
(Mathlib's `Matrix.J` has a different sign convention) and `ℳ = (0 0; I 0)` is
`TimeScale.Symplectic.Mmat`.

86. **Rebuilt formulas.** Our text extract lost several displayed formulas of Chapter 7. They were
    rebuilt from the surrounding text and proofs: `ℳ = (0 0; I 0)` from Remark 7.16
    (`TimeScale.Symplectic.Mmat`); the Riccati equation (7.11), used in the form
    `Q^Δ = C + DQ - Q^σ(A + BQ)` with `A + BQ` regressive, as in (7.12)–(7.13)
    (`TimeScale.Symplectic.IsRiccatiSol`); the matrices in Remark 7.49.

87. **Condition (7.1) on `T^κ`.** Definition 7.7 asks `S^*𝒥 + 𝒥S + μS^*𝒥S = 0` on `T`. Lean asks it on
    `T^κ` (`TimeScale.Symplectic.IsSymplecticSys`), which is where solutions see `S` and where
    the transformed coefficient of Theorem 7.44 is determined (the derivative `R^Δ` only exists
    on `T^κ`).

88. **Moore–Penrose inverse.** The book quotes existence and uniqueness of `M†` (Definition 7.36)
    from the literature. Lean proves both (`TimeScale.Symplectic.exists_isMoorePenroseInv` via
    the spectral theorem for `M^*M`, `TimeScale.Symplectic.IsMoorePenroseInv.unique`).

89. **Definition 7.39.** The interval in the kernel and positivity conditions was lost in our
    copy. We read it as the points `t ∈ T` with `a < t < b`, while invertibility of `X` is asked at
    the dense points of `(a, b]` (`TimeScale.Symplectic.HasNoFocalPoints`). Theorem 7.47 is proved
    pointwise, so it holds for any such reading. A dense point is left-dense and right-dense
    (`TimeScale.IsDense`, Definition 1.1); for Theorem 7.43 (ii) ⇒ (i) see note 97.

90. **Theorem 7.32** is stated for the whole time scale (`I = T`):
    `TimeScale.Symplectic.isRiccatiSol_of_conjoinedBasis`,
    `TimeScale.Symplectic.exists_conjoinedBasis_of_isRiccatiSol`.

91. **Erratum: Theorem 7.47.** The proof claims "if `μ(t) = 0`, then `t` is dense, so `X(t)` is
    invertible". A point with `μ(t) = 0` is right-dense but may be left-scattered, and then
    Definition 7.39 does not make `X(t)` invertible. The conclusion can fail there.
    Counterexample: `T = {0} ∪ [1, 2]`, `n = 2`, `S(0) = 0`, `S(t) = (0 I; 0 0)` on `[1, 2]`
    (so `B = I`), and the conjoined basis with `U = diag(0, 1)`, `X(t) = diag(1, t - 1)` on
    `[1, 2]` and `X(0) = X(1)`. It has no focal points in `(0, 2]`, but at the right-dense,
    left-scattered point `t = 1` the matrix `X(1) = diag(1, 0)` is singular. Transform with the constant
    symplectic `R = (H 0; 0 H^{*-1})`, `H⁻¹ = G = (1 0; 1 1)`. Then at `t = 1`,
    `X̃ = GX = (1 0; 1 0)`, `B̃ = G B G^* = (1 1; 1 2)`, and `X̃ X̃† B̃ = (1 3/2; 1 3/2)`, which is not
    Hermitian, so not positive semidefinite. Lean adds the hypothesis that `X(t)` be invertible at
    the right-dense points `t ∈ (a, b)` (`TimeScale.Symplectic.HasNoFocalPoints.transform`,
    `TimeScale.Symplectic.IsConjoinedBasis.transform_hasNoFocalPoints`). The pointwise core is
    `TimeScale.Symplectic.posSemidef_transform`.

92. **Corollary 7.46.** The printed first formula reads `Ã = (H^σ)⁻¹(AH - BK - H^Δ)`; from (7.16)
    with `M = 0`, `N = H^{*-1}` it is `Ã = (H^σ)⁻¹(AH + BK - H^Δ)`. Lean formalizes the parts used
    later: `B̃ = (H^σ)⁻¹ B H^{*-1}` (`TimeScale.Symplectic.transformSys_toBlocks₁₂`) and `x̃ = H⁻¹x`
    (`TimeScale.Symplectic.transform_toRows₁`). Remark 7.45 (general block formulas (7.16)) is not
    formalized separately.

93. **Transformation matrices.** `TimeScale.Symplectic.IsTransformation` records that `R` is
    symplectic on `T`, has delta derivative `R'` on `T^κ`, and that `R` and `R'` are rd-continuous.
    Rd-continuity of `R` follows from differentiability but is kept as a field.

94. **Theorem 7.48** (`TimeScale.Symplectic.reductionOfOrder`) assumes `X` invertible on all of `T`
    (the book says on `[a, b]`; restrict the time scale for that version). The proof checks (7.19)
    directly instead of going through Corollary 7.46. Remark 7.49 is not formalized.

95. **Lemma 7.51.** The equivalence of (7.23) with `M^* + M + μM^*M = 0` for `M = P + iQ` separates
    real and imaginary parts, so it needs `P` and `Q` real; Lean states it for real matrices
    (`TimeScale.Symplectic.trig_eq_zero_iff_complex`).

96. **Theorem 7.52** (`TimeScale.Symplectic.isTrigonometric_transform`). The book takes "any matrix
    `H` with `HH^* = XX^* + X̃X̃^*`" without discussing its existence or smoothness. Lean takes such an
    `H`, invertible on `T`, as a hypothesis, together with the differentiability of the resulting
    `R = (H 0; K H^{*-1})`. It proves that `R` is symplectic, that the transformed system is
    symplectic, and that it is trigonometric. The proof shows that the fundamental matrix
    `R⁻¹(Z Z̃)` commutes with `𝒥`, instead of using the unitary matrix `V = H⁻¹(X + iX̃)`.

97. **Reid's roundabout theorem (Definitions 7.41–7.42, Theorem 7.43).** The book quotes
    Theorem 7.43 without proof and refers to Hilscher. Lean proves (iii) ⇔ (iv) ⇒ (i)
    (`TimeScale.Symplectic.reid_iii_iff_iv`, `TimeScale.Symplectic.isPosDefSymp_of_conjoinedBasis`,
    `TimeScale.Symplectic.isPosDefSymp_of_isRiccatiSolOn`, in `TimeScales/Symplectic/Roundabout.lean`
    and `RoundaboutPicone.lean`), by Picone's identity as in the proof of Theorem 5.57. Choices:
    - **Intervals.** The intervals in (iii) and (iv) are garbled in our copy. Lean reads (iii) as:
      a conjoined basis `(X; U)` with `X` invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`
      (`TimeScale.Symplectic.HasNoFocalPointsIcc`). This implies "no focal points in `(a, b]`" in
      the sense of Definition 7.39 (`TimeScale.Symplectic.HasNoFocalPointsIcc.hasNoFocalPoints`).
      Lean reads (iv) as: `Q` Hermitian on `[a, b]`, continuous on `T ∩ [a, b]`, `I + μ (A + B Q)`
      invertible and `(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`
      (`TimeScale.Symplectic.IsRiccatiSolOn`).
    - **Derivative of `Q` at `a`.** `IsRiccatiSolOn` asks for the `Δ`-derivative of `Q` in `T` at
      each `t ∈ [a, b)`. At a left-dense `a` this also involves `Q` to the left of `a`. The
      `Q = U X⁻¹` built from (iii) has this property, so (iii) ⇔ (iv) holds as stated.
    - **Admissible pairs.** `TimeScale.Symplectic.IsAdmissibleSymp` takes the derivative `x'` of
      `x` as an argument and uses one common partition of `[a, b]` for `x ∈ C¹_prd` and
      `u ∈ C_prd`. The book's `ℳ z ≢ 0` is "`x(t) ≠ 0` for some `t ∈ T ∩ [a, b]`".
    - **Proof of (iv) ⇒ (iii).** `A + B Q` is regressive only on `[a, b)`, so Lean solves
      `X^Δ = (A + B Q) X` on the time scale `T ∩ [a, b]` (where `μ(b) = 0`), using an
      rd-continuous version of `A + B Q` there. For this, `TimeScale.exists_isRdContinuous_restrictIcc`
      in `TimeScales/DeltaIntegral.lean` is now public.
    - **(i) ⇒ (ii)** (`TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp`, in
      `TimeScales/Symplectic/RoundaboutDisconj.lean`). Lean proves the three conditions of
      Definition 7.39 for the principal solution at `a` with test pairs built from it:
      invertibility at dense points (using dense normality,
      `TimeScale.Symplectic.IsDenseNormal`, Definition 7.42), the kernel condition, and
      `X̂ X̂†(σ) B ≥ 0` at right-scattered points. At right-dense points of `(a, b)` this theorem
      takes `X̂ X̂† B ≥ 0` as a hypothesis (`hLeg`).
    - **Legendre condition** (`TimeScale.Symplectic.posSemidef_B_of_isPosDefSymp`, in
      `TimeScales/Symplectic/RoundaboutLegendre.lean`): if `ℱ > 0`, `(X; U)` is a conjoined basis
      and `X(t)` is invertible at a right-dense `t ∈ [a, b)`, then `B(t) ≥ 0`. Hilscher cites
      this from Došlý and Hilscher (2001, Remark 12), whose proof uses polynomial test functions.
      Lean uses a different proof: piecewise constant `w = c_k (det X^σ) d` on `n + 1` short
      intervals to the right of `t`, with `c` chosen so that `x = X ∫ (X^σ)⁻¹ B w` returns to `0`,
      and Picone's identity. The adjugate in `(det X^σ)(X^σ)⁻¹ = adj X^σ` keeps the test
      functions rd-continuous on all of `T`.
    - **(i) ⇒ (ii) under normality**
      (`TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal`). Lean asks that (7.2) be
      dense normal on `[a, s]` for every `s ∈ (a, b]` that is dense **or right-dense**. At a
      right-dense `t` this makes `X̂(t)` invertible, so `hLeg` reduces to `B(t) ≥ 0`, which the
      Legendre condition supplies. Hilscher's "dense point" means left-dense or right-dense, so
      this hypothesis is weaker than the paper's dense normality.
    - **(i) ⇒ (iii)** (`TimeScale.Symplectic.exists_conjoinedBasis_of_isPosDefSymp`, with
      `TimeScale.Symplectic.reid_i_iff_iii`, in `TimeScales/Symplectic/RoundaboutPerturb.lean`).
      Hilscher proves (ii) ⇒ (iii) with the conjoined basis `X(a) = ε I`, `U(a) = I` and
      positivity results for general boundary conditions that rest on the extended Picone
      identity with Moore–Penrose inverses. Lean starts from (i) instead and needs neither that
      identity nor normality: a Wronskian argument shows every reachable `x(a)` (with `x(b) = 0`)
      lies in `Im X̌(a)` for the principal solution `Ž` at `b`, and subtracting `Ž c` gives
      `ℱ(z) + |x(a)|² / ε > 0` for small `ε`. The cutoff and jump test pairs of (i) ⇒ (ii)
      (`TimeScale.Symplectic.exists_jump_solution`, for any solution) and the Legendre condition
      then show that `X` is invertible on `[a, b]` with `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`.
    - **(ii) ⇒ (i)** (`TimeScale.Symplectic.isPosDefSymp_of_isDisconjugate`, in
      `TimeScales/Symplectic/RoundaboutJacobi.lean`). Lean asks, in addition to disconjugacy, that
      the principal solution `X̂(t)` at `a` be invertible at every `t ∈ (a, b]` that is left-dense
      **or** right-dense. Definition 7.39 (note 89) asks this only at points that are both, and
      with that alone the implication is false. Counterexample: `T = [0, 1] ∪ {2}`, `a = 0`,
      `b = 2`, and the Sturm–Liouville equation `x^ΔΔ + π² x^σ = 0` written as (7.2). On `[0, 1]`
      the principal solution is `X̂(t) = -sin(πt)/π`, which vanishes only at the left-dense,
      right-scattered point `1`. It has no focal points in `(0, 2]` in Lean's sense (the kernel
      and positivity conditions hold at `1` because `X̂(1) = 0`), but the pair `x = sin(πt)` on
      `[0, 1]`, `x(2) = 0`, `u = π cos(πt)` on `[0, 1)`, `u(1) = 0` is admissible with `ℱ = 0`.
      Hilscher (2001) and Došlý and Hilscher (2001) read "dense" as left-dense or right-dense,
      and then the extra hypothesis is part of disconjugacy. Under dense normality at the
      left-dense points and at the points with `σ(s) = s`, the extra hypothesis follows from (i),
      and Lean proves (i) ⇔ (ii) in that form (`TimeScale.Symplectic.reid_i_iff_ii`).
      The proof avoids Došlý and Hilscher's extended Picone identity: a Picone identity with
      Moore–Penrose inverses at right-scattered points (`TimeScale.Symplectic.picone_scattered`)
      and the induction principle give `x* U X† x |_α^t ≤ ∫_α^t z* W z` whenever
      `x(α) ∈ Im X(α)` (`TimeScale.Symplectic.piconeP_le_deltaIntegral`). At a right-dense `a`,
      Lean subtracts the solution `Z̃ d` of the associated basis that matches `x` at `α > a` and
      lets `α → a` (`TimeScale.Symplectic.piconeP_le_of_noFocal`).

    **Other items not formalized in Chapter 7:** Exercise 7.22 (the higher order Sturm–Liouville
    difference equation as a Hamiltonian system; its matrices are garbled in our copy);
    Exercise 7.30 (the Riccati equation (5.21) as a special case of (7.11)); Exercise 7.31 (the
    formula in (7.12) was lost in our copy). Example 7.19 is the case `n = 1` of Example 7.20
    (`TimeScale.Symplectic.isSymplecticSys_saSystem_unit`).

## Chapter 8: Extensions

Lean sources: `TimeScales/Extensions/`.

98. **Alpha derivatives on arbitrary sets.** Section 8.3 works with a generalized time scale
    `(T, α)` (Definition 8.25, `TimeScale.Alpha.GenTimeScale`). No result of §8.3 uses that `T` is
    closed or that `α` maps `T` into `T`, so `TimeScale.Alpha.HasAlphaDerivAt` takes any `T : Set ℝ`
    and `α : ℝ → ℝ`. This is what makes Theorem 8.37 work as stated (note 99). Definition 8.26
    asks for the derivative only at points of `T^α` and builds uniqueness into "the" derivative;
    Lean defines `HasAlphaDerivAt` at every point and proves uniqueness on `T^α`
    (`TimeScale.Alpha.alphaInterior`) as Lemma 8.30 (`TimeScale.Alpha.HasAlphaDerivAt.unique`).
    Off `T^α` every vector is a derivative (Remark 8.29,
    `TimeScale.Alpha.hasAlphaDerivAt_of_not_mem_alphaInterior`).

99. **Theorem 8.37.** The induced pair `(g(T), α̃)` need not be a time scale: `g(T)` can fail to be
    closed (for example `g = arctan` on `T = ℝ`). Since §8.3 never uses closedness, Lean states the
    result for sets (`TimeScale.Alpha.HasAlphaDerivAt.of_leftInverse`): if `f ∘ g = id` on `T`,
    `g` maps `T` into `T₂`, `g ∘ α = α̃ ∘ g`, and both derivatives exist, then `g^α(t) ≠ 0` and
    `f^α̃(g(t)) = 1/g^α(t)`. Strict monotonicity is only needed to define `f`, so it is not a
    hypothesis. The chain rule (Theorem 8.35, `TimeScale.Alpha.HasAlphaDerivAt.comp`) is stated
    the same way.

100. **Nabla calculus by duality.** The nabla derivative is the alpha derivative with `α = ρ`
    (`TimeScale.HasNablaDerivAt`), as in the book. Most nabla results are transported from
    Chapter 1 through the dual time scale `T* = -T` (`TimeScale.dual`), on which `σ*(x) = -ρ(-x)`
    and `(T*)^κ = -T_κ` (`TimeScale.hasNablaDerivAt_iff_dual`, `TimeScale.mem_kappa_dual`). The
    nabla integral is defined by `∫_a^b f(t)∇t := ∫_{-b}^{-a} f(-x)Δx` on `T*`
    (`TimeScale.nablaIntegral`); Definition 8.42 (via a nabla antiderivative) is recovered as
    `TimeScale.nablaIntegral_eq_sub_of_hasNablaDerivAt`. `T_κ` is `TimeScale.kappaSub` and
    `T^κ_κ` is `TimeScale.kappaStar`.

101. **Ld-continuity (Definition 8.43).** As for rd-continuity in this repository, Lean asks for
    continuity at every point with `ρ(t) = t` (including a right-dense minimum of `T`) and for a
    finite right-sided limit at right-dense points (`TimeScale.IsLdContinuous`). This is exactly
    rd-continuity of `x ↦ f(-x)` on `T*` (`TimeScale.isLdContinuous_iff_dual`).

102. **Theorem 8.49.** Part (i) is `TimeScale.hasNablaDerivAt_of_hasDeltaDerivAt_of_continuousOn`
    (`f^Δ` continuous on `T^κ`) with the pointwise core `TimeScale.hasNablaDerivAt_of_hasDeltaDerivAt`;
    part (ii) is its dual. At left-dense points the proof uses the mean value inequality
    (Theorem 1.14).

103. **Theorem 8.50 (mixed Leibniz rules).** Part (i) is Theorem 1.117
    (`TimeScale.hasDeltaDerivAt_deltaIntegral_param`). For parts (ii)–(iv) the book assumes
    `f`, `f^Δ`, `f^∇` continuous; as in our Theorem 1.117, Lean instead assumes the uniform
    difference-quotient estimate for `r` between `a` and `t`, local boundedness of `f` near
    `(t, t)`, and continuity of `f` at `(t, t)` when `t` is dense on the relevant side
    (`TimeScale.hasNablaDerivAt_deltaIntegral_param`, `TimeScale.hasNablaDerivAt_nablaIntegral_param`,
    `TimeScale.hasDeltaDerivAt_nablaIntegral_param`). The common core is a Leibniz rule for
    alpha derivatives (`TimeScale.Alpha.hasAlphaDerivAt_deltaIntegral_fixed`,
    `TimeScale.Alpha.hasAlphaDerivAt_deltaIntegral_diag`).

104. **Definition 8.51 and Theorem 8.53.** `TimeScale.Nabla.IsCauchyFunction` records the defining
    properties of the Cauchy function but not the word "the": uniqueness of solutions of (8.11)
    is not proved. Theorem 8.53 (`TimeScale.Nabla.variation_of_constants`) additionally assumes
    `k(s, s) = 0` for all `s ∈ T` (the definition gives it only on `T^κ_κ`, but the derivative
    of `x` at `t` uses `k(t, t)`), `p ≠ 0` on `T`, and the hypotheses of Theorem 8.50 for the
    integrands `k(t, s)h(s)` and `p(t)k^Δ(t, s)h(s)`.

105. **Example 8.54.** The initial value problem was garbled in our copy. We read it as
    `(x^Δ)^∇ = t`, `x(0) = x^Δ(0) = 0` on `ℤ`, with solution `x(t) = (t + 1)t(t - 1)/3!`
    (`TimeScale.Nabla.example_8_54`).

106. **Exercises and Theorem 8.48 (ii) in §8.3–8.4.** Exercise 8.28 is
    `TimeScale.Alpha.exercise_8_28` (on `ℝ`, `α = id` gives the usual derivative and `α = (· + 1)`
    the forward difference). Exercise 8.55 is `TimeScale.Nabla.exercise_8_55`: on `ℤ` the solution
    is `x(n) = (n + 1) n (n - 1) / 6`. Theorem 8.48 (ii) is
    `TimeScale.nablaIntegral_eq_finsum_of_isolated`, with the delta analogue
    `TimeScale.deltaIntegral_eq_finsum_of_isolated`. Lean asks for every point of `[a, b] ∩ T` to
    be isolated, which gives a finite sum (`TimeScale.finite_inter_Icc_of_isolated`), and writes it
    as a `finsum`. Exercises 8.38 and 8.56 are routine and not formalized.

107. **Measure chains (Axioms 8.1–8.3).** `TimeScale.MeasureChain` is a class on a conditionally
    complete linear order `𝕋` carrying its order topology, which is the topology behind
    "neighborhood" in Definition 8.4 and "continuous" in Axiom 8.3 (iii). The jump operators are
    `TimeScale.MeasureChain.sigma` and `TimeScale.MeasureChain.rho`, and `𝕋^κ`
    (`TimeScale.MeasureChain.kappa`) removes a maximum that is not left-dense, as in the
    repository's `TimeScale.kappa`. With the book's reading (remove `(ρ(max), max]`), a one-point
    chain would have `𝕋^κ = 𝕋`, and Theorem 8.5 (i) would fail there.

108. **Example 8.7.** Lean proves that every time scale is a measure chain: the subtype is
    conditionally complete because `T` is closed
    (`TimeScale.MeasureChain.instConditionallyCompleteLinearOrder`), and its subspace topology is
    its order topology (`TimeScale.MeasureChain.instOrderTopology`). It also proves that the jump
    operator and the derivative agree with those of Chapter 1
    (`TimeScale.MeasureChain.coe_sigma_timeScale`,
    `TimeScale.MeasureChain.hasChainDerivAt_timeScale_iff`).

109. **Theorem 8.9.** The product rule is stated for functions with values in a normed
    `ℝ`-algebra, and the quotient rule for a normed field, instead of a general continuous
    bilinear map and "algebraically invertible" `g`.

110. **Induction, Corollary 8.11 and Theorem 8.12 on measure chains.**
    `TimeScale.MeasureChain.induction` is the induction principle (Theorem 1.7) on a measure
    chain. `TimeScale.MeasureChain.norm_sub_le_of_hasChainDerivAt` is the mean value inequality of
    Corollary 8.11 for functions differentiable on `[a, b)` and continuous at `b`. Lean does not
    allow a countable exceptional set (pre-differentiability), as in Chapter 1 of this repository.
    Theorem 8.12 is `uniformCauchySeqOn_of_hasChainDerivAt` (part (i), as uniform Cauchy
    convergence on `[c, d]`) and `hasChainDerivAt_of_tendstoUniformlyOn` (part (ii), on an
    order-connected set `U` at points `t` with `U ∈ 𝓝 t` and `σ(t) ∈ U`), again for differentiable
    rather than pre-differentiable functions. The pre-differentiable versions are in
    `TimeScales/Extensions/PreDifferentiableChain.lean` (note 119). Theorem 8.13 is formalized on
    a time scale (note 118).

111. **Theorem 8.16** (`TimeScale.Nonlinear.exists_unique_solution`). Lean states it for a time
    scale `S` with `|t - t₀| ≤ α` on `S`. In applications `S` is `T ∩ [c, d]`
    (`TimeScale.restrictIcc`) for points `c ≤ t₀ ≤ d` of `T`. The hypotheses are asked on
    `S × U_b`, and the book's `α = min{a, b/M, (1 - c)/L}` becomes the strict conditions
    `αM < b` and `αL < 1`. With equality, the closed interval `[t₀ - α, t₀ + α]` can leave
    `I_a`, and the iterates can reach the boundary of the open ball `U_b`, where `f` is not
    assumed to be defined. Uniqueness is among solutions with values in `U_b`, as in the
    book's fixed-point argument. Banach spaces are assumed separable (`SecondCountableTopology`)
    because the Δ-integral of Chapter 1 is a Bochner integral. The last claim of Theorem 8.16
    (for right-scattered `t₀` the solution extends to `σ(t₀)`) is the identity
    `x(σ(t₀)) = x₀ + μ(t₀) f(t₀, x₀)` (`TimeScale.HasDeltaDerivAt.apply_sigma`) and is not stated
    separately.

112. **Theorem 8.18** is formalized as the statement that regressivity at `ρ(t₀)` determines a
    solution's value there (`TimeScale.Nonlinear.eq_of_hasDeltaDerivAt_of_isRegressiveFnAt`,
    `TimeScale.Nonlinear.existsUnique_backward`).

113. **Theorem 8.20 (uniqueness).** Two solutions on a time scale that agree at one point agree
    everywhere, forward under the local Lipschitz condition and backward also under
    regressivity (`TimeScale.Nonlinear.eqOn_of_isSolution`; the backward half is Exercise
    8.21). The proof uses the induction principle and the mean value inequality, so it needs no
    rd-continuity. `TimeScale.Nonlinear.eq_of_isSolutionOn` extends it to solutions on two
    intervals that share a point.

114. **Solutions on intervals and maximal solutions (Definition 8.19, Theorem 8.20).**
    `TimeScale.Nonlinear.IsSolutionOn T f J x` says that `x` is a solution on the time scale
    `[c, d] ∩ T` for every `[c, d] ⊆ J` with `c, d ∈ T`. This is the book's notion read with the
    jump operators of `[c, d] ∩ T`, so the equation is asked at the right endpoint `d` as a left
    derivative when `d` is left-dense. `TimeScale.Nonlinear.IsMaximalSolution` is Definition 8.19,
    with `J ⊆ I_max` read as `J ∩ T ⊆ I_max`. `TimeScale.Nonlinear.exists_isMaximalSolution`
    proves existence from the uniqueness hypotheses alone (local Lipschitz and regressive): the
    maximal interval is the union of all intervals that carry a solution. The book's proof
    extends a local solution "until it is not possible to extend it further". Openness
    (`IsMaximalSolution.isOpen`) uses Theorem 8.16 at right-dense and left-dense points, and
    `IsMaximalSolution.sigma_mem` and `IsMaximalSolution.rho_mem` show that the maximal
    interval contains `σ(t)` and `ρ(t)` (the latter by regressivity, Theorem 8.18).

115. **Rd-continuity hypothesis for Theorem 8.20.** Lean asks `IsLocallyRdContinuousFn`:
    `t ↦ f(t, x(t))` is rd-continuous on every `[c, d] ∩ T` for every continuous `x`. The book
    asks rd-continuity on `T` only. The difference is at a left-dense, right-scattered point
    `d`. It is right-dense in `[c, d] ∩ T`, so rd-continuity there asks left continuity at `d`,
    and without it a solution on `T` restricted to `[c, d]` need not solve the equation at `d`.
    Continuous `f` satisfy the hypothesis (`isLocallyRdContinuousFn_of_continuousOn`). Lean also
    asks local boundedness (`IsLocallyBoundedFn`), which the book's statement includes ("such
    that `f` is bounded on `I_a × U_b`").

116. **Corollary 8.22 and Theorem 8.24.**
    `TimeScale.Nonlinear.IsMaximalSolution.forward_window`: if `‖f‖ ≤ M` on
    `[t₀, t₀ + α] × U_b(x₀)` with `αM < b`, the maximal solution exists on `[t₀, t₀ + α]` and
    stays in the ball (strict `αM < b` so that it stays in the open ball). No condition `αL < 1`
    is needed. The backward half `IsMaximalSolution.backward_window` asks in addition that
    every backward jump `w + μ(s) f(s, w) = z` from a point `z` of the window lands in `U_b(x₀)`.
    The book states Corollary 8.22 on `[t₀ - α, t₀ + α]` without this. Regressivity makes the
    jump solvable but does not keep `w` in the ball, and in an infinite-dimensional `X` a
    self-map of the ball need not have a fixed point there. Theorem 8.24 is
    `IsMaximalSolution.forall_mem`, with halves `forall_ge_mem` and `forall_le_mem`
    (Exercise 8.25), for `p, q` continuous (positivity is not used). Backward, near a
    right-dense point the graininess is small, so the linear growth bound keeps the backward
    jumps in the ball and `backward_window` applies. Exercise 8.23 is Corollary 8.22.

117. **Example 8.8 (Pospíšil's chain).** `TimeScale.Pospisil.example_8_8`. Lean does not build
    an order topology on the lexicographic chain directly. It shows that
    `(k, τ) ↦ τ + D_k`, `D_k = d_1 + ⋯ + d_k`, is an order isomorphism from the lexicographic
    chain onto the time scale `⋃ₖ [a_k + D_k, a_{k+1} + D_k]` that turns the book's `ν` into
    `ν(r, s) = r - s`. The chain is therefore the measure chain of that time scale (Example 8.7),
    and `σ` and `μ` follow (`sigma_embed`, `mu_embed`). Lean asks `a_k → ∞`, so that the image is
    closed. If `a_k` converges, the image misses its supremum and the lexicographic chain is
    still conditionally complete, but it is no longer a time scale.

118. **Theorem 8.13 on a time scale.** `TimeScale.existsUnique_preAntiderivative` (with
    `TimeScale.exists_preAntiderivative_eq` and `TimeScale.IsPreAntiderivative.eqOn`). The book
    states the theorem on a measure chain and proves it by a transfinite construction of
    approximate pre-antiderivatives. The repository has no integral on a general measure chain,
    so Lean states it on a time scale, for regulated `f : ℝ → X` with `X` a second-countable
    Banach space. Existence is `F(t) = x₀ + ∫_{t₀}^t f(τ) Δτ` (Theorem 1.70, note 13 of the
    Chapter 1 notes). Uniqueness holds on `T` for any two pre-antiderivatives, even with different
    regions of differentiation (Corollary 1.68 (iii)).

119. **Exercise 8.10, Corollary 8.11 and Theorem 8.12 for pre-differentiable functions.**
    `TimeScale.MeasureChain.HasPreChainDeriv` is Definition 1.62 on a measure chain (with `f`
    continuous on all of `𝕋`). Theorem 1.67 on a measure chain is
    `TimeScale.MeasureChain.norm_sub_le_of_countable` (local, hypotheses on `[r, s]`) and
    `HasPreChainDeriv.norm_sub_le`. Corollary 8.11 is `HasPreChainDeriv.norm_sub_le_mul` and
    `HasPreChainDeriv.norm_sub_le_abs`, with a bound `M` in place of the supremum. In Theorem 8.12
    the book asks, for each `t ∈ 𝕋^κ`, a compact interval neighborhood `U(t)` on which `F_n^Δ`
    converges uniformly on `U(t) ∩ D`. Lean asks for this on `[c, d] ∩ D` for every compact
    interval `[c, d]`. Part (i) is `uniformCauchySeqOn_of_hasPreChainDeriv`. Part (ii) is
    `cauchySeq_of_hasPreChainDeriv`, which is part (i) on `[min t₀ t, max t₀ t]` (no induction is
    needed under the Lean hypothesis). Part (iii) is `hasPreChainDeriv_of_tendstoUniformlyOn`. The
    earlier everywhere-differentiable versions (note 110) are kept.

## Nabla dynamic equations — Formalization notes

Source: D. R. Anderson, J. Bullock, L. Erbe, A. Peterson, H. Tran, "Nabla dynamic equations",
Chapter 3 of M. Bohner and A. Peterson (eds.), *Advances in Dynamic Equations on Time Scales*
(Birkhäuser, 2003). Lean sources: `TimeScales/Nabla/`. Numbers below are the chapter's.

### Setting

1. **Duality.** The basic objects are those of Chapter 8 (`TimeScales/Extensions/`): the dual
   time scale `T.dual = -T`, `ν`, `T_κ` (`TimeScale.kappaSub`), `HasNablaDerivAt`, `nablaDeriv`,
   `IsLdContinuous` and `nablaIntegral`. Everything in `TimeScales/Nabla/` is transferred from the
   delta theory through `-T`, using `σ_dual(-t) = -ρ(t)`, `μ_dual(-t) = ν(t)` and
   `-t ∈ T.dual.kappa ↔ t ∈ T_κ` (`TimeScale.neg_mem_kappa_dual_iff`). On `T_κ` the nabla
   derivative is minus the dual delta derivative (`TimeScale.nablaDeriv_eq_neg_deltaDeriv_dual`).
   Second derivatives at `t ∈ T_{κ²}` only see values on `T_κ`, so they also match the dual ones
   (`TimeScale.Nabla.nablaDeriv_nablaDeriv_eq_dual`). The exponential `ê_p`, the polynomials `ĥ_k` and
   the matrix exponential are proved equal to, or defined through, their dual counterparts
   (`TimeScale.nablaExp_eq_dual`, `TimeScale.nablaTaylorMono_eq_dual`, `TimeScale.Nabla.nablaMExp`).
   The nabla exponential itself is defined with the chapter's formula `exp(∫ ξ̂_ν(p) ∇τ)`
   (`TimeScale.nablaExp`).
2. **`T_{κ²}`.** Second derivatives are taken on `kappaNabla2 T = {t ∈ T_κ | ρ(t) ∈ T_κ}`
   (`TimeScale.Nabla.kappaNabla2`), the dual of `TimeScale.kappa2`. Solutions of second order
   equations (`TimeScale.Nabla.IsSolutionL2`, `TimeScale.Nabla.IsSolutionRho`) are required to
   satisfy the equation there, as in the delta chapter.

### Corrections and strengthened hypotheses

3. **Theorem 7 (ii)** `1 - νp = p²/(p ⊘_ν²)` needs `p ≠ 0` (`TimeScale.one_sub_nu_mul_eq_div_nuSq`).
4. **Theorems 49 and 53.** The uniqueness part of Theorem 49 and Abel's theorem are stated with
   `t₀ ∈ T_{κ²}` (the chapter writes `T_κ`), matching the delta versions they are transferred from
   (`TimeScale.Nabla.IsSolutionL2.eq_of_initial`, `TimeScale.Nabla.abel`).
5. **Theorem 56** asks for "`p ∈ C¹_ld`"; only `p ∈ ℛ_ν` and `q ∈ C_ld` are used
   (`TimeScale.Nabla.IsRegressiveRhoEq`, `TimeScale.Nabla.abel_rho`).
6. **Theorem 59** is formalized for any two distinct roots `λ₁ ≠ λ₂` of `λ² + αλ + β = 0`
   (given by `λ₁ + λ₂ = -α`, `λ₁λ₂ = β`). Then `√(α² - 4β)` in the printed formulas is
   `λ₂ - λ₁` (`TimeScale.Nabla.constCoeff_wronskian`, `TimeScale.Nabla.constCoeff_ivp`).
   Exercise 58 is formalized in the direction "regressive equation ⇒ roots in `ℛ_ν`"
   (`TimeScale.Nabla.isNuRegressive_roots`).
7. **Theorems 65 and 70** are formalized through the identity
   `ê_p(t, t₀) ê_{q/(1-νp)}(t, t₀) = ê_{p+q}(t, t₀)` (`TimeScale.Nabla.nablaExp_mul_nablaExp_div`).
   This rewrites `ê_p cosh_{q/(1-νp)}` and `ê_p sinh_{q/(1-νp)}` as `(ê_{p+q} ± ê_{p-q})/2`, whose
   Wronskian is `TimeScale.Nabla.wronskian_expCosh_expSinh`.
8. **Theorem 72** writes `t₀ ∈ T`. The Wronskian formula is stated at points of `T_κ`, where `W`
   is defined (`TimeScale.Nabla.reductionOfOrder_wronskian`).
9. **Theorem 74** assumes `x ∈ C²_ld`; the factorization only needs `x` twice nabla differentiable
    and nonvanishing (`TimeScale.Nabla.riccati_factorization`). In Corollary 75 the proof writes
    `ê_z(·, 0)`; we use any `t₀ ∈ T` (`TimeScale.Nabla.isSolutionRho_nablaExp_of_riccati`).
10. **Theorem 20 (iv)**: the printed proof has index typos (for example `1 - ν(t_{i+1})p(t_{i+2})`).
    That part is not formalized (see below).

### Not formalized

12. Existence parts of Theorem 49 and Theorem 82, which the chapter quotes without proof. The
    uniqueness parts are formalized. The matrix exponential exists because the library's delta
    matrix exponential does.
13. Lemma 15, Theorem 16 (ii) and Theorem 20 (iv) (finer sign patterns of `ê_p`), and the
    examples and computational exercises of §4 (Exercises 21, 23, 27, 28 and Examples 22, 24–26,
    29), Example 33, Exercises 36, 38, 42 and 45.
14. In §10, Theorem 93 and the matrix variation of constants formulas (Theorems 94 and 97).
    Commutation (Theorem 95, Corollary 96) is proved directly from uniqueness, so it does not
    need Theorem 94.
15. In §11, the `n`-th order variation of constants formula (Theorem 103), Taylor's formula
    (Theorem 104), Corollary 106, and Examples 99, 100 and 107. The polynomials `ĥ_k` with (53)–(55)
    and `ĥ₁(t, s) = t - s` are formalized, and `ĥ_k(t, s) = (-1)^k h_k(-t, -s)` relates them to the
    delta polynomials of `-T`, which are what the delta Taylor formula (`TimeScale.taylor_via_hPoly`)
    uses.
