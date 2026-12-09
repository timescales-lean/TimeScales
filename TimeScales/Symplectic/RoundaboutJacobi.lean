/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.RoundaboutPerturb

/-!
# Reid's roundabout theorem: disconjugacy gives positivity (Bohner & Peterson, Theorem 7.43)

The implication (ii) ⇒ (i) of Reid's roundabout theorem (Theorem 7.43, Jacobi's condition): if
(7.2) is disconjugate on `[a, b]`, then the quadratic functional `ℱ` of Definition 7.41 is
positive definite. The book gives no proof; Došlý and Hilscher (2001, Theorem 6) prove it with
the extended Picone identity, which involves Moore–Penrose inverses and a "big" symplectic
system of dimension `4n`. We give a shorter argument.

* **Picone at a right-scattered point** (`picone_step`, `picone_scattered`). If `x = X c` and
  `x^σ = X^σ c'`, then `μ z* W z = (U^σ c')* x^σ - (U c)* x + w* X (c' - c)`, `w = u - U c`. With
  `Ker X^σ ⊆ Ker X` the last term is `μ w* X (X^σ)† B w ≥ 0`, and `x ∈ Im X` propagates to
  `x^σ ∈ Im X^σ` by Lemma 7.33.
* **Picone's inequality** (`piconeP_le_deltaIntegral`). By the induction principle, using the
  invertible Picone identity of `RoundaboutPicone.lean` near dense points,
  `x* U X† x |_α^t ≤ ∫_α^t z* W z` whenever `x(α) ∈ Im X(α)`.
* **The left end** (`piconeP_le_of_noFocal`). At a right-scattered `a` we start at `α = a`. At a
  right-dense `a` we subtract the solution `Z̃ d` (with `X̃(a)` invertible) that matches `x` at
  `α > a`, apply the inequality on `[α, s]`, split off `Z̃ d` with the bilinear identity, and let
  `α → a`.
* **Positivity** (`isPosDefSymp_of_noFocal`). The inequality gives `ℱ ≥ 0`. If `ℱ(z) = 0`, all
  Picone remainders vanish, and a backward induction from `b` gives `x ≡ 0`.

## The meaning of "dense"

Definition 7.39 asks `X̂(t)` to be invertible at the dense points of `(a, b]`, and in this
library a dense point is left-dense and right-dense (`TimeScale.IsDense`). Hilscher's papers read
"dense" as left-dense or right-dense. With the two-sided reading, (ii) ⇒ (i) is false (see
`FORMALIZATION_NOTES.md`), so `isPosDefSymp_of_isDisconjugate` assumes in addition that `X̂(t)` is
invertible at the left-dense and right-dense points of `(a, b]`. Under dense normality at those
points, this extra condition follows from (i), which gives `reid_i_iff_ii`.

## Main results

* `TimeScale.Symplectic.picone_scattered`
* `TimeScale.Symplectic.piconeP_le_deltaIntegral`
* `TimeScale.Symplectic.isPosDefSymp_of_noFocal`
* `TimeScale.Symplectic.isPosDefSymp_of_isDisconjugate`: Theorem 7.43, (ii) ⇒ (i)
* `TimeScale.Symplectic.reid_i_iff_ii`: Theorem 7.43, (i) ⇔ (ii) under normality
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {A B C D : ℝ → Matrix n n 𝕂}

/-! ### Picone's identity at a right-scattered point, with singular `X` -/

section Step

/-- The symplectic identity `(I + μ D)* X^σ - μ B* U^σ = X` for `X^σ = (I + μ A) X + μ B U`,
`U^σ = μ C X + (I + μ D) U`. -/
theorem symp_step_identity {μ : ℝ} {A B C D : Matrix n n 𝕂}
    (hS : IsSymplecticWrt μ (fromBlocks A B C D)) (X U : Matrix n n 𝕂) :
    (1 + μ • D)ᴴ * (X + μ • (A * X + B * U)) - μ • (Bᴴ * (U + μ • (C * X + D * U))) = X := by
  obtain ⟨h1, -, h3⟩ := (isSymplecticWrt_fromBlocks_iff μ A B C D).mp hS
  have h1' : (1 + μ • D)ᴴ * B = Bᴴ * (1 + μ • D) := by
    have := h1.eq; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have h3' := congrArg conjTranspose h3
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sub, conjTranspose_conjTranspose, star_trivial] at h3' h1' ⊢
  have e : (1 + μ • Dᴴ) * (X + μ • (A * X + B * U)) - μ • (Bᴴ * (U + μ • (C * X + D * U))) =
      X + μ • ((Dᴴ * (1 + μ • A) - (μ • (Bᴴ * C) - A)) * X) +
        μ • (((1 + μ • Dᴴ) * B - Bᴴ * (1 + μ • D)) * U) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub, smul_smul,
      Matrix.mul_assoc]
    module
  rw [e, h3', h1']
  simp

/-- **Picone's identity at a right-scattered point.** Let `S = (A B; C D)` be symplectic with
respect to `μ`, `(X; U)` and `(X^σ; U^σ) = (I + μ S)(X; U)` with `(X^σ)* U^σ` Hermitian. If
`x = X c` and `x + μ (A x + B u) = X^σ c'`, then
`μ z* W z = (U^σ c')* x^σ - (U c)* x + (u - U c)* X (c' - c)`, `z = (x; u)`. -/
theorem picone_step {μ : ℝ} {A B C D : Matrix n n 𝕂}
    (hS : IsSymplecticWrt μ (fromBlocks A B C D)) {X U : Matrix n n 𝕂}
    (hH : ((X + μ • (A * X + B * U))ᴴ * (U + μ • (C * X + D * U)))ᴴ =
      (X + μ • (A * X + B * U))ᴴ * (U + μ • (C * X + D * U)))
    (x u c c' : Matrix n Unit 𝕂) (hx : x = X * c)
    (hc' : x + μ • (A * x + B * u) = (X + μ • (A * X + B * U)) * c') :
    μ • ((fromRows x u)ᴴ * symW μ (fromBlocks A B C D) * fromRows x u) =
      ((U + μ • (C * X + D * U)) * c')ᴴ * (x + μ • (A * x + B * u)) - (U * c)ᴴ * x +
        (u - U * c)ᴴ * (X * (c' - c)) := by
  set Xs := X + μ • (A * X + B * U) with hXs
  set Us := U + μ • (C * X + D * U) with hUs
  set w := u - U * c with hw
  have hu : u = U * c + w := by rw [hw]; abel
  have hK := symp_step_identity hS X U
  rw [← hXs, ← hUs] at hK
  -- `X^σ (c' - c) = μ B w`
  have hd : Xs * (c' - c) = μ • (B * w) := by
    rw [Matrix.mul_sub, ← hc', hXs, hx, hu]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, smul_add,
      Matrix.mul_assoc]
    abel
  rw [fromRows_conjTranspose_symW_mul, hc']
  -- `μ (u* p + v* x^σ) = (u + μ v)* x^σ - u* x`
  have hp : μ • (A * x + B * u) = Xs * c' - x := by rw [← hc']; abel
  have e1 : μ • (uᴴ * (A * x + B * u) + (C * x + D * u)ᴴ * (Xs * c')) =
      (u + μ • (C * x + D * u))ᴴ * (Xs * c') - uᴴ * x := by
    rw [smul_add, ← Matrix.mul_smul, hp]
    simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_sub]
    abel
  have e2 : u + μ • (C * x + D * u) = Us * c + (1 + μ • D) * w := by
    rw [hUs, hx, hu]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, smul_add,
      Matrix.one_mul, Matrix.mul_assoc]
    abel
  have hUX : Usᴴ * Xs = Xsᴴ * Us := by
    rw [← hH, conjTranspose_mul, conjTranspose_conjTranspose]
  have e3 : (Us * c')ᴴ * (Xs * c') - (Us * c)ᴴ * (Xs * c') =
      μ • (wᴴ * (Bᴴ * (Us * c'))) := by
    calc (Us * c')ᴴ * (Xs * c') - (Us * c)ᴴ * (Xs * c')
        = (c' - c)ᴴ * (Usᴴ * Xs) * c' := by
          simp only [conjTranspose_mul, conjTranspose_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Xs * (c' - c))ᴴ * (Us * c') := by
          rw [hUX]; simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = μ • (wᴴ * (Bᴴ * (Us * c'))) := by
          rw [hd, conjTranspose_smul, star_trivial, conjTranspose_mul, Matrix.smul_mul,
            Matrix.mul_assoc]
  have e4 : ((1 + μ • D) * w)ᴴ * (Xs * c') - μ • (wᴴ * (Bᴴ * (Us * c'))) = wᴴ * (X * c') := by
    rw [← hK, conjTranspose_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  rw [e1, e2, hu]
  rw [← sub_eq_zero]
  have e5 : (Us * c + (1 + μ • D) * w)ᴴ * (Xs * c') - (U * c + w)ᴴ * x -
      ((Us * c')ᴴ * (Xs * c') - (U * c)ᴴ * x + wᴴ * (X * (c' - c))) =
      -((Us * c')ᴴ * (Xs * c') - (Us * c)ᴴ * (Xs * c')) +
        (((1 + μ • D) * w)ᴴ * (Xs * c')) - wᴴ * x - wᴴ * (X * (c' - c)) := by
    simp only [conjTranspose_add, Matrix.add_mul]
    abel
  rw [e5, e3, hx]
  have e6 : -μ • (wᴴ * (Bᴴ * (Us * c'))) + ((1 + μ • D) * w)ᴴ * (Xs * c') - wᴴ * (X * c) -
      wᴴ * (X * (c' - c)) = (((1 + μ • D) * w)ᴴ * (Xs * c') - μ • (wᴴ * (Bᴴ * (Us * c')))) -
        wᴴ * (X * c') := by
    simp only [Matrix.mul_sub, neg_smul]
    abel
  rw [← neg_smul, e6, e4, sub_self]

/-- The function `x* U X† x` (real part) of Picone's identity, with the Moore–Penrose inverse. -/
noncomputable def piconeP (X U : ℝ → Matrix n n 𝕂) (x : ℝ → Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((x t)ᴴ * (U t * (X t)† * x t)) () ())

variable (T) in
/-- The remainder `w* X (X^σ)† B w` (real part), `w = u - U X† x`. -/
noncomputable def piconeRem (B X U : ℝ → Matrix n n 𝕂) (x u : ℝ → Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((u t - U t * (X t)† * x t)ᴴ * (X t * (X (T.σ t))† * B t) *
    (u t - U t * (X t)† * x t)) () ())

omit [DecidableEq n] in
theorem re_col_comm (y z : Matrix n Unit 𝕂) :
    RCLike.re ((yᴴ * z) () ()) = RCLike.re ((zᴴ * y) () ()) := by
  have : yᴴ * z = (zᴴ * y)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [this, conjTranspose_apply, RCLike.star_def, RCLike.conj_re]

/-- For a conjoined basis, `X* U` is Hermitian. -/
theorem IsConjoinedBasis.conjTranspose_mul_herm {X U : ℝ → Matrix n n 𝕂}
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t))) {t : ℝ} (ht : t ∈ T) :
    ((X t)ᴴ * U t)ᴴ = (X t)ᴴ * U t := by
  have h := hZ.conjoined t ht
  rw [fromRows_conjTranspose_mul_Jmat_mul, sub_eq_zero] at h
  rw [conjTranspose_mul, conjTranspose_conjTranspose, h]

/-- **Picone's identity at a right-scattered point.** If `x(t) ∈ Im X(t)`, `Ker X^σ ⊆ Ker X`
and `x^σ = x + μ (A x + B u)` at a right-scattered `t`, then `x^σ ∈ Im X^σ` and
`μ z* W z = x^σ* U^σ (X^σ)† x^σ - x* U X† x + μ w* X (X^σ)† B w`. -/
theorem picone_scattered
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {X U : ℝ → Matrix n n 𝕂}
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t))) {t : ℝ} (ht : t ∈ T.kappa)
    (hker : ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0)
    {x u : ℝ → Matrix n Unit 𝕂} (hIm : X t * (X t)† * x t = x t)
    (hσ : x (T.σ t) = x t + T.μ t • (A t * x t + B t * u t)) :
    X (T.σ t) * (X (T.σ t))† * x (T.σ t) = x (T.σ t) ∧
    T.μ t * sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u t =
      piconeP X U x (T.σ t) - piconeP X U x t + T.μ t * piconeRem T B X U x u t ∧
    X t * ((X (T.σ t))† * x (T.σ t)) - x t =
      T.μ t • (X t * (X (T.σ t))† * B t * (u t - U t * (X t)† * x t)) := by
  have htT := T.kappa_subset ht
  obtain ⟨hX', hU'⟩ := isMSolution_fromRows_iff.mp hZ.isMSolution t ht
  have hXs := hX'.sigma htT
  have hUs := hU'.sigma htT
  set μ := T.μ t with hμ
  set Xs := X (T.σ t) with hXs_def
  set c := (X t)† * x t with hc
  set w := u t - U t * c with hw
  have hx : x t = X t * c := by rw [hc, ← Matrix.mul_assoc, hIm]
  -- `x^σ = X^σ c + μ B w`
  have hdec : x (T.σ t) = Xs * c + μ • (B t * w) := by
    rw [hσ, hXs, hx, hw]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_sub, smul_add, smul_sub,
      Matrix.mul_assoc]
    abel
  have hB : Xs * Xs† * (μ • B t) = μ • B t :=
    mul_pinv_mul_of_ker_conjTranspose_subset (ker_conjTranspose_sigma_subset hS hZ ht hker)
  have hIms : Xs * Xs† * x (T.σ t) = x (T.σ t) := by
    have e1 : Xs * Xs† * (Xs * c) = Xs * c := by rw [← Matrix.mul_assoc, mul_pinv_mul]
    have e2 : Xs * Xs† * (μ • (B t * w)) = μ • (B t * w) := by
      rw [← Matrix.smul_mul, ← Matrix.mul_assoc, hB]
    rw [hdec, Matrix.mul_add, e1, e2]
  set c' := Xs† * x (T.σ t) with hc'
  have hH := IsConjoinedBasis.conjTranspose_mul_herm hZ (T.sigma_mem htT)
  rw [← hXs_def, hXs, hUs] at hH
  have hstep := picone_step (hS.symplectic t ht) hH (x t) (u t) c c' hx
    (by rw [← hσ, ← hXs, hc', ← Matrix.mul_assoc, hIms])
  -- the remainder
  have hrem : X t * (c' - c) = μ • (X t * Xs† * B t * w) := by
    have h1 : Xs * (c' - c) = μ • (B t * w) := by
      rw [Matrix.mul_sub, hc', ← Matrix.mul_assoc, hIms, hdec]; abel
    calc X t * (c' - c) = X t * Xs† * Xs * (c' - c) := by
          rw [mul_pinv_mul_of_ker_subset hker]
      _ = X t * Xs† * (Xs * (c' - c)) := by rw [Matrix.mul_assoc]
      _ = μ • (X t * Xs† * B t * w) := by
          rw [h1, Matrix.mul_smul, Matrix.mul_assoc (X t * Xs†)]
  refine ⟨hIms, ?_, ?_⟩
  swap
  · rw [Matrix.mul_sub, ← hx] at hrem
    rw [hrem, hw, hc, Matrix.mul_assoc (U t)]
  rw [← hμ] at hstep
  rw [← hUs, hrem, ← hσ] at hstep
  have h2 := congrArg (fun M : Matrix Unit Unit 𝕂 ↦ RCLike.re (M () ())) hstep
  simp only [Matrix.smul_apply, RCLike.smul_re, Matrix.add_apply, Matrix.sub_apply, map_add,
    map_sub, Matrix.mul_smul] at h2
  simp only [sympIntegrand, piconeP, piconeRem]
  rw [h2, re_col_comm (U (T.σ t) * c'), re_col_comm (U t * c)]
  simp only [hc', hc, hw, Matrix.mul_assoc]
  rfl

end Step

/-! ### Monotonicity of `∫ ℱ-integrand - x* U X† x` -/

section Mono

variable {X U : ℝ → Matrix n n 𝕂}

/-- Picone's identity on a piece `[s, e]` where `X` is invertible, in terms of `piconeP`. -/
theorem piconeP_sub_add_eq_of_isUnit
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {s e : ℝ} (hs : s ∈ T) (he : e ∈ T) (hse : s ≤ e)
    (hX : ∀ r ∈ T, s ≤ r → r ≤ e → IsUnit (X r))
    (hpsd : ∀ r ∈ T, s ≤ r → r < e → (X r * (X (T.σ r))† * B r).PosSemidef)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B s e x x' u) :
    IntegrableOn (sympRem T B X U x u) (Ico s e) T.deltaMeasure ∧
    (0 ≤ᵐ[T.deltaMeasure.restrict (Ico s e)] sympRem T B X U x u) ∧
    piconeP X U x e - piconeP X U x s + T.deltaIntegral (sympRem T B X U x u) s e =
      sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) s e x u ∧
    0 ≤ T.deltaIntegral (sympRem T B X U x u) s e := by
  obtain ⟨-, iR, heq⟩ := sympPicone_integral hS hZ hs he hX hadm
  have hP : ∀ r ∈ T, s ≤ r → r ≤ e → piconeP X U x r = sympPiconeF X U x r := by
    intro r hr h1 h2
    simp only [piconeP, sympPiconeF, pinv_eq_inv (hX r hr h1 h2)]
  have hnn : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico s e)] sympRem T B X U x u := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
      with r hr hrI
    have hσ : IsUnit (X (T.σ r)) := hX _ (T.sigma_mem hr) (hrI.1.trans (T.le_sigma r))
      (T.sigma_le_of_lt he hrI.2)
    have := hpsd r hr hrI.1 hrI.2
    rw [pinv_eq_inv hσ] at this
    exact re_quad_nonneg this _
  refine ⟨iR, hnn, ?_, ?_⟩
  · rw [heq, hP e he hse le_rfl, hP s hs le_rfl hse]
  · rw [T.deltaIntegral_of_le _ hse]
    exact setIntegral_nonneg_of_ae_restrict hnn

/-- Invertibility of a continuous matrix function persists near a point of `T`. -/
theorem exists_isUnit_nhds {X : ℝ → Matrix n n 𝕂} (hXc : ContinuousOn X (T : Set ℝ)) {t : ℝ}
    (ht : t ∈ T) (hu : IsUnit (X t)) : ∃ δ > 0, ∀ s ∈ T, |s - t| < δ → IsUnit (X s) := by
  classical
  have hd : ContinuousWithinAt (fun s ↦ (X s).det) (T : Set ℝ) t :=
    (continuous_id.matrix_det).continuousAt.comp_continuousWithinAt (hXc t ht)
  have hne : (X t).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have hev := hd.eventually_ne hne
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, h⟩ := hev
  exact ⟨δ, hδ, fun s hs hst ↦ (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (h (by rwa [Real.dist_eq]) hs))⟩

theorem mul_pinv_mul_self_of_isUnit {M : Matrix n n 𝕂} (hM : IsUnit M) (y : Matrix n Unit 𝕂) :
    M * M† * y = y := by
  rw [pinv_eq_inv hM, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM),
    Matrix.one_mul]

/-- **Picone's inequality with singular `X`.** Let `(X; U)` be a conjoined basis with
`Ker X^σ ⊆ Ker X` and `X (X^σ)† B ≥ 0` on `[α, β)`, and `X` invertible at the points of `[α, β)`
with `σ(t) = t` and at the left-dense points of `(α, β]`. If `z = (x; u)` is admissible on
`[α, β]` with `x(α) ∈ Im X(α)`, then `x ∈ Im X` on `[α, β]` and
`x* U X† x |_α^t ≤ ∫_α^t z* W z Δs` for `t ∈ [α, β]`. -/
theorem piconeP_le_deltaIntegral
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {α β : ℝ} (hα : α ∈ T) (hβ : β ∈ T)
    (hker : ∀ t ∈ T, α ≤ t → t < β → ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0)
    (hpsd : ∀ t ∈ T, α ≤ t → t < β → (X t * (X (T.σ t))† * B t).PosSemidef)
    (hrd : ∀ t ∈ T, α ≤ t → t < β → T.σ t = t → IsUnit (X t))
    (hld : ∀ t ∈ T, α < t → t ≤ β → T.IsLeftDense t → IsUnit (X t))
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B α β x x' u)
    (hIm : X α * (X α)† * x α = x α) :
    ∀ t ∈ T, α ≤ t → t ≤ β → X t * (X t)† * x t = x t ∧
      piconeP X U x t - piconeP X U x α ≤
        T.deltaIntegral (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) α t := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have iF := hadm.integrableOn hS
  have hint : ∀ p q, α ≤ p → q ≤ β →
      IntegrableOn (sympIntegrand T S x u) (Ico p q) T.deltaMeasure :=
    fun p q hp hq ↦ iF.mono_set (Ico_subset_Ico hp hq)
  have hXc : ContinuousOn X (T : Set ℝ) := continuousOn_of_hasMDerivAt_kappa
    (fun s hs ↦ (isMSolution_fromRows_iff.mp hZ.isMSolution s hs).1)
  -- Picone on an invertible piece `[s, e] ⊆ [α, β]`
  have hpiece : ∀ s ∈ T, ∀ e ∈ T, α ≤ s → s ≤ e → e ≤ β →
      (∀ r ∈ T, s ≤ r → r ≤ e → IsUnit (X r)) →
      piconeP X U x e - piconeP X U x s ≤ T.deltaIntegral (sympIntegrand T S x u) s e := by
    intro s hs e he hαs hse heβ hX
    obtain ⟨-, -, heq, hnn⟩ := piconeP_sub_add_eq_of_isUnit hS hZ hs he hse hX
      (fun r hr h1 h2 ↦ hpsd r hr (hαs.trans h1) (h2.trans_le heβ))
      (hadm.restrict hs he hαs hse heβ)
    change _ = T.deltaIntegral (sympIntegrand T S x u) s e at heq
    linarith
  refine T.induction_Icc hα ⟨hIm, by simp⟩ ?_ ?_ ?_
  · -- right-scattered points
    intro t ht hαt htβ _ ⟨hImt, hle⟩
    have hκ := T.mem_kappa_of_lt ht hβ htβ
    have hσx : x (T.σ t) = x t + T.μ t • (A t * x t + B t * u t) := by
      rw [← hadm.add_smul_eq_sigma ht hαt htβ, hadm.2 t ht hαt htβ]
    obtain ⟨hImσ, hstep, -⟩ := picone_scattered hS hZ hκ (hker t ht hαt htβ) hImt hσx
    refine ⟨hImσ, ?_⟩
    have hσβ := T.sigma_le_of_lt hβ htβ
    have hadd := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hαt (T.le_sigma t)
      (hint α t le_rfl htβ.le) (hint t (T.σ t) hαt hσβ)).2
    rw [← hadd, T.deltaIntegral_sigma _ ht, smul_eq_mul]
    have hR := re_quad_nonneg (hpsd t ht hαt htβ)
      (u t - U t * (X t)† * x t)
    have hμ := T.mu_nonneg t
    have : 0 ≤ T.μ t * piconeRem T B X U x u t := mul_nonneg hμ (by
      simpa only [piconeRem] using hR)
    change T.μ t * sympIntegrand T S x u t = _ at hstep
    linarith
  · -- right-dense points
    intro t ht hαt htβ hrd' ⟨hImt, hle⟩
    obtain ⟨δ, hδ, hδX⟩ := exists_isUnit_nhds hXc ht (hrd t ht hαt htβ hrd'.sigma_eq)
    refine ⟨δ, hδ, fun s hs hts hsδ hsβ ↦ ⟨mul_pinv_mul_self_of_isUnit (hδX s hs (by
      rw [abs_lt]; constructor <;> linarith)) _, ?_⟩⟩
    have hX : ∀ r ∈ T, t ≤ r → r ≤ s → IsUnit (X r) := fun r hr h1 h2 ↦
      hδX r hr (by rw [abs_lt]; constructor <;> linarith)
    have h1 := hpiece t ht s hs hαt hts.le hsβ hX
    have hadd := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hαt hts.le
      (hint α t le_rfl htβ.le) (hint t s hαt hsβ)).2
    rw [← hadd]
    linarith
  · -- left-dense points
    intro t ht hαt htβ hld' hprev
    obtain ⟨δ, hδ, hδX⟩ := exists_isUnit_nhds hXc ht (hld t ht hαt htβ hld')
    obtain ⟨s, hs, hs1, hst⟩ := (T.isLeftDense_iff ht).mp hld' (min δ (t - α))
      (lt_min hδ (by linarith))
    have hαs : α < s := by linarith [min_le_right δ (t - α)]
    have hδs : t - δ < s := by linarith [min_le_left δ (t - α)]
    obtain ⟨-, hles⟩ := hprev s hs hαs.le hst
    have hX : ∀ r ∈ T, s ≤ r → r ≤ t → IsUnit (X r) := fun r hr h1 h2 ↦
      hδX r hr (by rw [abs_lt]; constructor <;> linarith)
    refine ⟨mul_pinv_mul_self_of_isUnit (hX t ht hst.le le_rfl) _, ?_⟩
    have h1 := hpiece s hs t ht hαs.le hst.le htβ hX
    have hadd := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hαs.le hst.le
      (hint α s le_rfl (hst.le.trans htβ)) (hint s t hαs.le htβ)).2
    rw [← hadd]
    linarith

end Mono

/-! ### Splitting off a solution -/

section Split

/-- `ℱ(z) = ℱ(z - ẑ) + Re û* x̂ |_p^q + 2 Re û* (x - x̂) |_p^q` for a solution `ẑ = (x̂; û)`. -/
theorem sympFunctional_split
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {xh uh : ℝ → Matrix n Unit 𝕂}
    (hy : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (xh t) (uh t)))
    {p q : ℝ} (hp : p ∈ T) (hq : q ∈ T) (hpq : p ≤ q)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B p q x x' u) :
    sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) p q x u =
      sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) p q
        (fun t ↦ x t - xh t) (fun t ↦ u t - uh t) +
      (RCLike.re (((uh q)ᴴ * xh q) () ()) - RCLike.re (((uh p)ᴴ * xh p) () ())) +
      2 * (RCLike.re (((uh q)ᴴ * (x q - xh q)) () ()) -
        RCLike.re (((uh p)ᴴ * (x p - xh p)) () ())) := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hadm₁ := hadm.sub_sol hy hA hB
  set x₁ : ℝ → Matrix n Unit 𝕂 := fun t ↦ x t - xh t with hx₁
  set u₁ : ℝ → Matrix n Unit 𝕂 := fun t ↦ u t - uh t with hu₁
  have hsplit : ∀ r ∈ T, p ≤ r → r < q → sympIntegrand T S x u r =
      sympIntegrand T S x₁ u₁ r + sympIntegrand T S xh uh r + 2 * sympBil T S xh uh x₁ u₁ r := by
    intro r hr _ h2
    have h := sympIntegrand_add hS (T.mem_kappa_of_lt hr hq h2) x₁ u₁ xh uh
    have ex : (fun s ↦ x₁ s + xh s) = x := funext fun s ↦ sub_add_cancel _ _
    have eu : (fun s ↦ u₁ s + uh s) = u := funext fun s ↦ sub_add_cancel _ _
    rw [ex, eu] at h
    exact h
  have i1 := hadm₁.integrableOn hS
  obtain ⟨hIh, hFh⟩ := deltaIntegral_sympIntegrand_of_isMSolution hS hy hp hq hpq
  have i2 := hIh.integrableOn_Ico hp hq
  obtain ⟨i3, hBI⟩ := deltaIntegral_sympBil hS hy hadm₁
  simp only [sympFunctional]
  rw [T.deltaIntegral_of_le _ hpq, T.deltaIntegral_of_le _ hpq]
  rw [setIntegral_congr_ae measurableSet_Ico (g := fun r ↦ sympIntegrand T S x₁ u₁ r +
    sympIntegrand T S xh uh r + 2 * sympBil T S xh uh x₁ u₁ r) (by
      filter_upwards [T.ae_mem_deltaMeasure] with r hr hrI
      exact hsplit r hr hrI.1 hrI.2)]
  have e1 := integral_add (μ := T.deltaMeasure.restrict (Ico p q)) (i1.add i2)
    (i3.const_mul 2)
  have e2 := integral_add (μ := T.deltaMeasure.restrict (Ico p q)) i1 i2
  simp only [Pi.add_apply] at e1 e2
  rw [e1, e2, integral_const_mul, ← T.deltaIntegral_of_le _ hpq, ← T.deltaIntegral_of_le _ hpq,
    ← T.deltaIntegral_of_le _ hpq, hBI, hFh]

end Split

/-! ### Picone's inequality from `a`, for a conjoined basis with `X(a) = 0` -/

section FromA

variable {X U Xt Ut : ℝ → Matrix n n 𝕂}

/-- **Picone's inequality from `a`.** Let `(X; U)` be a conjoined basis with `X(a) = 0`,
`Ker X^σ ⊆ Ker X` and `X (X^σ)† B ≥ 0` on `(a, b)`, and `X` invertible at the left-dense and
right-dense points of `(a, b]`, and let `(X̃; Ũ)` be a solution with `X̃(a)` invertible. If
`z = (x; u)` is admissible on `[a, b]` with `x(a) = 0`, then for `s ∈ (a, b]`, `x(s) ∈ Im X(s)`
and `x(s)* U(s) X(s)† x(s) ≤ ∫_a^s z* W z Δt`.

At a right-scattered `a` this is `piconeP_le_deltaIntegral` on `[a, s]`. At a right-dense `a`,
`z - Z̃ d` with `d = X̃(α)⁻¹ x(α)` vanishes at `α > a`, and we let `α → a`. -/
theorem piconeP_le_of_noFocal
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hZt : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (Xt t) (Ut t)))
    {a b : ℝ} (ha : a ∈ T) (hXa : X a = 0) (hXta : IsUnit (Xt a))
    (hker : ∀ t ∈ T, a < t → t < b → ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0)
    (hpsd : ∀ t ∈ T, a < t → t < b → (X t * (X (T.σ t))† * B t).PosSemidef)
    (hH : ∀ t ∈ T, a < t → t ≤ b → T.IsLeftDense t ∨ T.IsRightDense t → IsUnit (X t))
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) (hxa : x a = 0)
    {s : ℝ} (hs : s ∈ T) (has : a < s) (hsb : s ≤ b) :
    X s * (X s)† * x s = x s ∧
      piconeP X U x s ≤
        T.deltaIntegral (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) a s := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hab : a < b := has.trans_le hsb
  -- the hypotheses of `piconeP_le_deltaIntegral` on `[α, s]`, `a < α`
  have hyp1 : ∀ α, a < α → ∀ t ∈ T, α ≤ t → t < s → ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0 :=
    fun α hα t ht h1 h2 ↦ hker t ht (hα.trans_le h1) (h2.trans_le hsb)
  have hyp2 : ∀ α, a < α → ∀ t ∈ T, α ≤ t → t < s → (X t * (X (T.σ t))† * B t).PosSemidef :=
    fun α hα t ht h1 h2 ↦ hpsd t ht (hα.trans_le h1) (h2.trans_le hsb)
  have hyp3 : ∀ α, a < α → ∀ t ∈ T, α ≤ t → t < s → T.σ t = t → IsUnit (X t) :=
    fun α hα t ht h1 h2 hσ ↦ hH t ht (hα.trans_le h1) (h2.le.trans hsb)
      (Or.inr ⟨ht, hσ, s, hs, h2⟩)
  have hyp4 : ∀ α, a ≤ α → ∀ t ∈ T, α < t → t ≤ s → T.IsLeftDense t → IsUnit (X t) :=
    fun α hα t ht h1 h2 hld ↦ hH t ht (hα.trans_lt h1) (h2.trans hsb) (Or.inl hld)
  rcases (T.le_sigma a).lt_or_eq with hσa | hσa
  · -- `a` right-scattered: start at `a`
    have h := piconeP_le_deltaIntegral hS hZ ha hs
      (fun t ht hat hts c hc ↦ by
        rcases hat.lt_or_eq with h | h
        · exact hker t ht h (hts.trans_le hsb) c hc
        · subst h; rw [hXa]; simp)
      (fun t ht hat hts ↦ by
        rcases hat.lt_or_eq with h | h
        · exact hpsd t ht h (hts.trans_le hsb)
        · subst h; rw [hXa, Matrix.zero_mul, Matrix.zero_mul]; exact PosSemidef.zero)
      (fun t ht hat hts hσ ↦ by
        rcases hat.lt_or_eq with h | h
        · exact hyp3 t h t ht le_rfl hts hσ
        · subst h; exact absurd hσ hσa.ne')
      (hyp4 a le_rfl) (hadm.restrict ha hs le_rfl has.le hsb) (by rw [hxa, Matrix.mul_zero])
      s hs has.le le_rfl
    simpa [piconeP, hxa] using h
  · -- `a` right-dense: let `α → a`
    have hσa' : T.σ a = a := hσa.symm
    have hne : (𝓝[(T : Set ℝ) ∩ Ioi a] a).NeBot :=
      (T.isRightDense_iff_nhdsWithin_Ioi_neBot ha).mp ⟨ha, hσa', s, hs, has⟩
    obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, -⟩ := id hadm
    obtain ⟨i, hi, hi1, hi2⟩ := exists_piece_lt (τ := τ) (h0 ▸ le_rfl) (hN ▸ hab)
    obtain ⟨-, hd, hw, hxv, hxw⟩ := hp i hi
    have hvc : ContinuousOn (v i) (T : Set ℝ) := continuousOn_of_hasMDerivAt_kappa hd
    -- the integrand on the first piece
    set g := sympIntegrand T S (v i) (w i) with hg_def
    have hg : T.IsRdContinuous g := by
      have hW : T.IsRdContinuous (fun t ↦ symW (T.μ t) (S t)) := by
        have hSr := hS.rdContinuous
        exact ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).add
          ((isRdContinuous_const T _).matrix_mul hSr)).add (T.isRdContinuous_mu.smul
            ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).matrix_mul hSr))
      have hzr := isRdContinuous_fromRows (IsRdContinuous.of_continuousOn hvc) hw
      exact ((hzr.conjTranspose'.matrix_mul hW).matrix_mul hzr).reEntry
    have hfg : ∀ α ∈ T, a ≤ α → α ≤ τ (i + 1) →
        T.deltaIntegral (sympIntegrand T S x u) a α = T.deltaIntegral g a α := by
      intro α hα h1 h2
      refine (SelfAdjoint.deltaIntegral_congr_Ico_ae ha hα h1 hg measure_empty
        fun r hr r1 r2 _ ↦ ?_).2
      simp only [g, sympIntegrand]
      rw [hxv r hr (hi1.trans r1) (r2.le.trans h2), (hxw r hr (hi1.trans r1) (r2.trans_le h2)).2]
    have hxa' : v i a = 0 := by rw [← hxv a ha hi1 hi2.le, hxa]
    -- continuity of `X̃`, `Ũ`
    obtain ⟨hXt', hUt'⟩ := forall₂_and.mp fun t ht ↦ isMSolution_fromRows_iff.mp hZt t ht
    have hXtc : ContinuousOn Xt (T : Set ℝ) := continuousOn_of_hasMDerivAt_kappa hXt'
    have hUtc : ContinuousOn Ut (T : Set ℝ) := continuousOn_of_hasMDerivAt_kappa hUt'
    obtain ⟨δ, hδ, hδX⟩ := exists_isUnit_nhds hXtc ha hXta
    set Dv : ℝ → Matrix n Unit 𝕂 := fun α ↦ (Xt α)⁻¹ * v i α with hDv
    have hD : ContinuousWithinAt Dv (T : Set ℝ) a :=
      ((hXtc a ha).matrix_inv' hXta).matrix_mul' (hvc a ha)
    have hD0 : Dv a = 0 := by simp [Dv, hxa']
    have hre : ∀ {F : ℝ → Matrix Unit Unit 𝕂}, ContinuousWithinAt F (T : Set ℝ) a →
        ContinuousWithinAt (fun α ↦ RCLike.re (F α () ())) (T : Set ℝ) a :=
      fun h ↦ continuous_reEntry.continuousAt.comp_continuousWithinAt h
    set y : ℝ → Matrix n Unit 𝕂 := fun α ↦ x s - Xt s * Dv α with hy_def
    have hy : ContinuousWithinAt y (T : Set ℝ) a :=
      continuousWithinAt_const.sub (continuousWithinAt_const.matrix_mul' hD)
    have hUD : ContinuousWithinAt (fun α ↦ Ut s * Dv α) (T : Set ℝ) a :=
      continuousWithinAt_const.matrix_mul' hD
    have hUDα : ContinuousWithinAt (fun α ↦ Ut α * Dv α) (T : Set ℝ) a :=
      (hUtc a ha).matrix_mul' hD
    -- the lower bound, as a function of `α`
    set R : ℝ → ℝ := fun α ↦ T.deltaIntegral g a α +
      RCLike.re (((y α)ᴴ * (U s * (X s)† * y α)) () ()) +
      (RCLike.re (((Ut s * Dv α)ᴴ * (Xt s * Dv α)) () ()) -
        RCLike.re (((Ut α * Dv α)ᴴ * (Xt α * Dv α)) () ())) +
      2 * (RCLike.re (((Ut s * Dv α)ᴴ * y α) () ()) -
        RCLike.re (((Ut α * Dv α)ᴴ * (v i α - Xt α * Dv α)) () ())) with hR_def
    have hRc : ContinuousWithinAt R (T : Set ℝ) a := by
      refine (((((T.hasDeltaDerivAt_deltaIntegral hg ha ha).continuousWithinAt ha).add
        (hre (hy.conjTranspose'.matrix_mul' (continuousWithinAt_const.matrix_mul' hy)))).add
        ((hre (hUD.conjTranspose'.matrix_mul' (continuousWithinAt_const.matrix_mul' hD))).sub
          (hre (hUDα.conjTranspose'.matrix_mul' ((hXtc a ha).matrix_mul' hD))))).add
        (continuousWithinAt_const.mul ((hre (hUD.conjTranspose'.matrix_mul' hy)).sub
          (hre (hUDα.conjTranspose'.matrix_mul' ((hvc a ha).sub
            ((hXtc a ha).matrix_mul' hD)))))))
    have hRa : R a = piconeP X U x s := by
      simp [R, y, hD0, hxa', piconeP, Matrix.mul_assoc]
    set J : ℝ → Matrix n Unit 𝕂 := fun α ↦ X s * (X s)† * y α - y α with hJ_def
    have hJc : ContinuousWithinAt J (T : Set ℝ) a :=
      (continuousWithinAt_const.matrix_mul' hy).sub hy
    have hJa : J a = X s * (X s)† * x s - x s := by simp [J, y, hD0]
    have hL : 𝓝[(T : Set ℝ) ∩ Ioi a] a ≤ 𝓝[(T : Set ℝ)] a := nhdsWithin_mono _ inter_subset_left
    -- for `α` near `a`
    have hev : ∀ᶠ α in 𝓝[(T : Set ℝ) ∩ Ioi a] a, J α = 0 ∧
        R α ≤ T.deltaIntegral (sympIntegrand T S x u) a s := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hi2),
        nhdsWithin_le_nhds (Iio_mem_nhds has), nhdsWithin_le_nhds (Metric.ball_mem_nhds a hδ)]
        with α hα hατ hαs hαδ
      obtain ⟨hαT, haα⟩ := hα
      have hXtα := hδX α hαT (by rwa [Metric.mem_ball, Real.dist_eq] at hαδ)
      set d := Dv α with hd_def
      have hxα : x α = v i α := hxv α hαT (hi1.trans haα.le) hατ.le
      have hyα : x α - Xt α * d = 0 := by
        rw [hxα, hd_def, hDv, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hXtα), Matrix.one_mul,
          sub_self]
      have hsol := IsMSolution.fromRows_mul_col hZt d
      have hadmα := hadm.restrict hαT hs haα.le hαs.le hsb
      have hsplit := sympFunctional_split hS hsol hαT hs hαs.le hadmα
      obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
      have hadmy := hadmα.sub_sol hsol hA hB
      obtain ⟨hIm, hle⟩ := piconeP_le_deltaIntegral hS hZ hαT hs (hyp1 α haα) (hyp2 α haα)
        (hyp3 α haα) (hyp4 α haα.le) hadmy (by rw [hyα, Matrix.mul_zero]) s hs hαs.le le_rfl
      have hP0 : piconeP X U (fun t ↦ x t - Xt t * d) α = 0 := by
        simp only [piconeP, hyα, Matrix.mul_zero, conjTranspose_zero, Matrix.zero_apply,
          map_zero]
      have iF := hadm.integrableOn hS
      have hadd := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn haα.le hαs.le
        (iF.mono_set (Ico_subset_Ico le_rfl (hαs.le.trans hsb)))
        (iF.mono_set (Ico_subset_Ico haα.le hsb))).2
      refine ⟨by simp only [J, y]; rw [sub_eq_zero]; exact hIm, ?_⟩
      rw [← hadd, hfg α hαT haα.le hατ.le]
      change T.deltaIntegral (sympIntegrand T S x u) α s = _ at hsplit
      change _ ≤ T.deltaIntegral (sympIntegrand T S (fun t ↦ x t - Xt t * d)
        (fun t ↦ u t - Ut t * d)) α s at hle
      simp only [sympFunctional] at hsplit
      have eR : R α = T.deltaIntegral g a α + piconeP X U (fun t ↦ x t - Xt t * d) s +
          (RCLike.re (((Ut s * d)ᴴ * (Xt s * d)) () ()) -
            RCLike.re (((Ut α * d)ᴴ * (Xt α * d)) () ())) +
          2 * (RCLike.re (((Ut s * d)ᴴ * (x s - Xt s * d)) () ()) -
            RCLike.re (((Ut α * d)ᴴ * (x α - Xt α * d)) () ())) := by
        simp only [R, y, hxα]; rfl
      rw [eR]
      linarith
    constructor
    · have h1 : Tendsto J (𝓝[(T : Set ℝ) ∩ Ioi a] a) (𝓝 (J a)) := hJc.tendsto.mono_left hL
      have h2 : Tendsto J (𝓝[(T : Set ℝ) ∩ Ioi a] a) (𝓝 0) :=
        tendsto_const_nhds.congr' (hev.mono fun α h ↦ h.1.symm)
      have := tendsto_nhds_unique h1 h2
      rw [hJa, sub_eq_zero] at this
      exact this
    · rw [← hRa]
      exact le_of_tendsto (hRc.tendsto.mono_left hL) (hev.mono fun α h ↦ h.2)

end FromA

/-! ### Positivity -/

section Positivity

variable {X U Xt Ut : ℝ → Matrix n n 𝕂}

/-- **Jacobi's condition (sufficiency).** Let `(X; U)` be a conjoined basis with `X(a) = 0`,
`Ker X^σ ⊆ Ker X` and `X (X^σ)† B ≥ 0` on `(a, b)`, and `X` invertible at the left-dense and
right-dense points of `(a, b]`, and let `(X̃; Ũ)` be a solution with `X̃(a)` invertible. Then the
quadratic functional `ℱ` is positive definite on `[a, b]`. -/
theorem isPosDefSymp_of_noFocal
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hZt : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (Xt t) (Ut t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hXa : X a = 0) (hXta : IsUnit (Xt a))
    (hker : ∀ t ∈ T, a < t → t < b → ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0)
    (hpsd : ∀ t ∈ T, a < t → t < b → (X t * (X (T.σ t))† * B t).PosSemidef)
    (hH : ∀ t ∈ T, a < t → t ≤ b → T.IsLeftDense t ∨ T.IsRightDense t → IsUnit (X t)) :
    IsPosDefSymp T A B C D a b := by
  intro x x' u hadm hxa hxb hne
  obtain ⟨t0, ht0, h01, h02, hx0⟩ := hne
  have hab : a < b := by
    rcases (h01.trans h02).lt_or_eq with h | h
    · exact h
    · subst h; exact absurd (le_antisymm h02 h01 ▸ hxa) hx0
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  set f := sympIntegrand T S x u with hf_def
  have iF := hadm.integrableOn hS
  have hint : ∀ p q, a ≤ p → q ≤ b → IntegrableOn f (Ico p q) T.deltaMeasure :=
    fun p q hp hq ↦ iF.mono_set (Ico_subset_Ico hp hq)
  have hadd : ∀ p q r, a ≤ p → p ≤ q → q ≤ r → r ≤ b →
      T.deltaIntegral f p q + T.deltaIntegral f q r = T.deltaIntegral f p r :=
    fun p q r hp hpq hqr hr ↦ (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hpq hqr
      (hint p q hp (hqr.trans hr)) (hint q r (hp.trans hpq) hr)).2
  have hXc : ContinuousOn X (T : Set ℝ) := continuousOn_of_hasMDerivAt_kappa
    (fun s hs ↦ (isMSolution_fromRows_iff.mp hZ.isMSolution s hs).1)
  have hL := fun s (hs : s ∈ T) (has : a < s) (hsb : s ≤ b) ↦
    piconeP_le_of_noFocal hS hZ hZt ha hXa hXta hker hpsd hH hadm hxa hs has hsb
  have hmono : ∀ s ∈ T, a < s → s ≤ b →
      piconeP X U x b - piconeP X U x s ≤ T.deltaIntegral f s b := by
    intro s hs has hsb
    exact (piconeP_le_deltaIntegral hS hZ hs hb
      (fun t ht h1 h2 ↦ hker t ht (has.trans_le h1) h2)
      (fun t ht h1 h2 ↦ hpsd t ht (has.trans_le h1) h2)
      (fun t ht h1 h2 hσ ↦ hH t ht (has.trans_le h1) h2.le (Or.inr ⟨ht, hσ, b, hb, h2⟩))
      (fun t ht h1 h2 hld ↦ hH t ht (has.trans h1) h2 (Or.inl hld))
      (hadm.restrict hs hb has.le hsb le_rfl) (hL s hs has hsb).1 b hb hsb le_rfl).2
  have hPb : piconeP X U x b = 0 := by simp [piconeP, hxb]
  have hnonneg : 0 ≤ sympFunctional T S a b x u := by
    have := (hL b hb hab le_rfl).2
    rw [hPb] at this
    exact this
  refine lt_of_le_of_ne hnonneg fun h0 ↦ hx0 ?_
  have hF0 : T.deltaIntegral f a b = 0 := h0.symm
  -- `∫_a^s = x* U X† x` at every `s ∈ (a, b]`
  have hΦ : ∀ s ∈ T, a < s → s ≤ b → T.deltaIntegral f a s = piconeP X U x s := by
    intro s hs has hsb
    have h1 := (hL s hs has hsb).2
    have h2 := hmono s hs has hsb
    have h3 := hadd a s b le_rfl has.le hsb le_rfl
    linarith
  have hseg : ∀ p ∈ T, ∀ q ∈ T, a < p → p ≤ q → q ≤ b →
      T.deltaIntegral f p q = piconeP X U x q - piconeP X U x p := by
    intro p hp q hq hap hpq hqb
    have := hadd a p q le_rfl hap.le hpq hqb
    rw [hΦ p hp hap (hpq.trans hqb), hΦ q hq (hap.trans_le hpq) hqb] at this
    linarith
  -- on an invertible piece, `X⁻¹ x` is constant
  have hconst : ∀ p ∈ T, ∀ q ∈ T, a < p → p ≤ q → q ≤ b →
      (∀ r ∈ T, p ≤ r → r ≤ q → IsUnit (X r)) → (X q)⁻¹ * x q = (X p)⁻¹ * x p := by
    intro p hp q hq hap hpq hqb hX
    have hpsd' : ∀ r ∈ T, p ≤ r → r < q → (X r * (X (T.σ r))† * B r).PosSemidef :=
      fun r hr h1 h2 ↦ hpsd r hr (hap.trans_le h1) (h2.trans_le hqb)
    have hadmpq := hadm.restrict hp hq hap.le hpq hqb
    obtain ⟨iR, hnn, heq, -⟩ := piconeP_sub_add_eq_of_isUnit hS hZ hp hq hpq hX hpsd' hadmpq
    have hR0 : T.deltaIntegral (sympRem T B X U x u) p q = 0 := by
      have := hseg p hp q hq hap hpq hqb
      change _ = T.deltaIntegral f p q at heq
      linarith
    rw [T.deltaIntegral_of_le _ hpq] at hR0
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae hnn iR).mp hR0
    have hNF : HasNoFocalPointsIcc T B X p q :=
      ⟨hX, fun r hr h1 h2 ↦ by
        have h := hpsd' r hr h1 h2
        rwa [pinv_eq_inv (hX _ (T.sigma_mem hr) (h1.trans (T.le_sigma r))
          (T.sigma_le_of_lt hq h2))] at h⟩
    exact sympPicone_rem_zero hS hZ hp hq hNF hadmpq hae q hq hpq le_rfl
  have hinv0 : ∀ r, IsUnit (X r) → (X r)⁻¹ * x r = 0 → x r = 0 := fun r hu h ↦ by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
    rw [← Matrix.mul_nonsing_inv_cancel_left (X r) (x r) hd, h, Matrix.mul_zero]
  -- backward induction from `b`
  have key : ∀ t ∈ T, t ≤ b → a < t → x t = 0 := by
    refine T.induction_left hb (fun _ ↦ hxb) ?_ ?_ ?_
    · -- left-scattered `t`
      intro t ht htb hls hSt har
      set r := T.ρ t with hr_def
      have hr := T.rho_mem ht
      have hσr : T.σ r = t := T.sigma_rho_of_isLeftScattered hls
      have hrt : r < t := hls.rho_lt
      have hrb : r < b := hrt.trans_le htb
      have hxt : x t = 0 := hSt (har.trans hrt)
      have hκ := T.mem_kappa_of_lt hr hb hrb
      have hσx : x (T.σ r) = x r + T.μ r • (A r * x r + B r * u r) := by
        rw [← hadm.add_smul_eq_sigma hr har.le hrb, hadm.2 r hr har.le hrb]
      obtain ⟨-, hstep, hX3⟩ := picone_scattered hS hZ hκ (hker r hr har hrb)
        (hL r hr har hrb.le).1 hσx
      have hμ : 0 < T.μ r := by
        rw [T.mu_pos_iff]; rw [hσr]; exact hrt
      have hI := hseg r hr (T.σ r) (T.sigma_mem hr) har (T.le_sigma r) (hσr ▸ htb)
      rw [T.deltaIntegral_sigma _ hr, smul_eq_mul] at hI
      change T.μ r * f r = _ at hstep
      have hR : piconeRem T B X U x u r = 0 := by
        have : T.μ r * piconeRem T B X U x u r = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hμ.ne'
      have hPw := mul_eq_zero_of_re_quad_eq_zero (hpsd r hr har hrb) hR
      rw [hPw, smul_zero, hσr, hxt, Matrix.mul_zero, Matrix.mul_zero, zero_sub,
        neg_eq_zero] at hX3
      exact hX3
    · -- left-dense `t`
      intro t ht htb hld hSt
      by_cases hat : a < t
      · obtain ⟨δ, hδ, hδX⟩ := exists_isUnit_nhds hXc ht (hH t ht hat htb (Or.inl hld))
        refine ⟨min δ (t - a), lt_min hδ (by linarith), fun s hs h1 h2 has ↦ ?_⟩
        have hX : ∀ r ∈ T, s ≤ r → r ≤ t → IsUnit (X r) := fun r hr r1 r2 ↦
          hδX r hr (by rw [abs_lt]; constructor <;> linarith [min_le_left δ (t - a)])
        have hc := hconst s hs t ht has h2.le htb hX
        rw [hSt hat, Matrix.mul_zero] at hc
        exact hinv0 s (hX s hs le_rfl h2.le) hc.symm
      · exact ⟨1, one_pos, fun s _ _ h2 has ↦ absurd (has.trans h2) hat⟩
    · -- right-dense `t`
      intro t ht htb hrd hall har
      obtain ⟨δ, hδ, hδX⟩ := exists_isUnit_nhds hXc ht (hH t ht har htb.le (Or.inr hrd))
      obtain ⟨s, hs, hts, hsδ⟩ := exists_mem_Ioo_of_sigma_eq ht hrd.sigma_eq hb htb
        (lt_min (by linarith : t < t + δ) htb)
      have hsb : s ≤ b := hsδ.le.trans (min_le_right _ _)
      have hX : ∀ r ∈ T, t ≤ r → r ≤ s → IsUnit (X r) := fun r hr r1 r2 ↦
        hδX r hr (by rw [abs_lt]; constructor <;> linarith [min_le_left (t + δ) b])
      have hc := hconst t ht s hs har hts.le hsb hX
      rw [hall s hs hts hsb (har.trans hts), Matrix.mul_zero] at hc
      exact hinv0 t (hX t ht le_rfl hts.le) hc.symm
  rcases h01.lt_or_eq with h | h
  · exact key t0 ht0 h02 h
  · rw [← h]; exact hxa

end Positivity

/-! ### Theorem 7.43, (ii) ⇒ (i) -/

section Reid

variable {a b : ℝ}

/-- **Theorem 7.43, (ii) ⇒ (i).** If (7.2) is disconjugate on `[a, b]` and the principal solution
at `a` has `X̂(t)` invertible at every left-dense or right-dense `t ∈ (a, b]`, then `ℱ` is positive
definite on `[a, b]`. Definition 7.39 asks for invertibility only at points that are both
left-dense and right-dense; the extra hypothesis cannot be dropped (see
`FORMALIZATION_NOTES.md`). -/
theorem isPosDefSymp_of_isDisconjugate
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T)
    (hD : IsDisconjugate T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b)
    (hH : ∀ t ∈ T, a < t → t ≤ b → T.IsLeftDense t ∨ T.IsRightDense t →
      IsUnit (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁) :
    IsPosDefSymp T A B C D a b := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hZ : IsConjoinedBasis T S
      (fun s ↦ fromRows ((principalSol T S a s).toRows₁) ((principalSol T S a s).toRows₂)) := by
    have := (isNormalized_principalSol hS ha).left
    rwa [eq_fromRows (principalSol T S a)] at this
  have hZt : IsMSolution T S
      (fun s ↦ fromRows ((associatedSol T S a s).toRows₁) ((associatedSol T S a s).toRows₂)) := by
    have := isMSolution_associatedSol hS ha
    rwa [eq_fromRows (associatedSol T S a)] at this
  have hXa : (principalSol T S a a).toRows₁ = 0 := (principalSol_toRows_self hS ha).1
  have hXta : IsUnit (associatedSol T S a a).toRows₁ := by
    rw [(principalSol_self hS ha).2, toRows₁_fromRows]; exact isUnit_one
  refine isPosDefSymp_of_noFocal hS hZ hZt ha hb hXa hXta (fun t ht h1 h2 c hc ↦
    hD.ker_subset t ht h1 h2 c hc) (fun t ht h1 h2 ↦ ?_) hH
  have h := hD.posSemidef t ht h1 h2
  simpa only [S, toBlocks_fromBlocks₁₂] using h

/-- **Theorem 7.43, (i) ⇔ (ii)**, with normality. Suppose (7.2) is dense normal on `[a, s]` for
every `s ∈ (a, b]` that is left-dense or has `σ(s) = s`. Then `ℱ` is positive definite on `[a, b]`
if and only if (7.2) is disconjugate on `[a, b]` and the principal solution at `a` has `X̂(t)`
invertible at the left-dense and right-dense points `t ∈ (a, b]`. -/
theorem reid_i_iff_ii (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T)
    (hN : ∀ s ∈ T, a < s → s ≤ b → (T.IsLeftDense s ∨ T.σ s = s) →
      IsDenseNormal T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s) :
    IsPosDefSymp T A B C D a b ↔
      IsDisconjugate T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b ∧
      ∀ t ∈ T, a < t → t ≤ b → T.IsLeftDense t ∨ T.IsRightDense t →
        IsUnit (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ := by
  constructor
  · intro hF
    refine ⟨isDisconjugate_of_isPosDefSymp_of_normal hS ha hb hF fun s hs h1 h2 hd ↦
      hN s hs h1 h2 (hd.imp_left fun h ↦ h.1), fun t ht h1 h2 hd ↦
      isUnit_principalSol_of_isPosDefSymp hS ha hb hF ht h1.le h2
        (hN t ht h1 h2 (hd.imp_right fun h ↦ h.sigma_eq))⟩
  · rintro ⟨hD, hH⟩
    exact isPosDefSymp_of_isDisconjugate hS ha hb hD hH

end Reid

end TimeScale.Symplectic
