/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.FocalPoints

/-!
# Transformations of symplectic systems (Bohner & Peterson, §7.3)

A `2n × 2n`-matrix-valued function `R` that is symplectic and `C¹_rd` transforms the symplectic
system `z^Δ = S(t) z` (7.2) via `z = R z̃` (7.14) into the system
`z̃^Δ = S̃(t) z̃` (7.15) with `S̃ = (R^σ)⁻¹ (S R - R^Δ)`.

## Main definitions

* `TimeScale.Symplectic.IsTransformation T R R'`: `R` is symplectic on `T` and `C¹_rd` with
  delta derivative `R'`.
* `TimeScale.Symplectic.transformSys T S R R'`: the transformed coefficient `S̃` of (7.15).

## Main statements

* `TimeScale.Symplectic.isMSolution_transform`, `TimeScale.Symplectic.IsSymplecticSys.transform`
  (Theorem 7.44).
* `TimeScale.Symplectic.IsConjoinedBasis.transform`: conjoined bases are mapped to conjoined
  bases (part of Theorem 7.47).
* `TimeScale.Symplectic.transformSys_toBlocks₁₂`, `TimeScale.Symplectic.transform_toRows₁`
  (Corollary 7.46 for the entries needed in Theorem 7.47).
* `TimeScale.Symplectic.posSemidef_transform` (the pointwise core of Theorem 7.47) and
  `TimeScale.Symplectic.HasNoFocalPoints.transform` (Theorem 7.47).

## Implementation notes

* `R` is assumed rd-continuous along with `R^Δ`; this is implied by `R ∈ C¹_rd` but recorded
  as a field of `IsTransformation` to avoid re-deriving continuity from differentiability.
* The proof of Theorem 7.44 uses the identity `R^Δ* 𝒥 R + (R^σ)* 𝒥 R^Δ = 0`, obtained by
  differentiating the constant `R* 𝒥 R = 𝒥`, and the formula `(R^σ)⁻¹ = -𝒥 (R^σ)* 𝒥` of
  Lemma 7.5, which makes the rd-continuity of `S̃` immediate.
* **Theorem 7.47 needs an extra hypothesis.** The book argues that if `μ(t) = 0` then `t` is
  dense, so that `X(t)` is invertible. This fails at right-dense, left-scattered points, and the
  conclusion of Theorem 7.47 can fail there (see `FORMALIZATION_NOTES.md`). We assume, in
  addition, that `X(t)` is invertible at the right-dense points `t ∈ (a, b)`.
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}

/-! ### Theorem 7.44 -/

/-- A transformation matrix for (7.14): `R` is symplectic on `T` and `C¹_rd`, with delta
derivative `R'` on `T^κ`. -/
structure IsTransformation (T : TimeScale) (R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop where
  rdContinuous : T.IsRdContinuous R
  rdContinuous_deriv : T.IsRdContinuous R'
  deriv : ∀ t ∈ T.kappa, HasMDerivAt T R (R' t) t
  symplectic : ∀ t ∈ T, IsSymplectic (R t)

/-- **(7.15).** The coefficient `S̃ = (R^σ)⁻¹ (S R - R^Δ)` of the transformed system. -/
noncomputable def transformSys (T : TimeScale) (S R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  fun t ↦ (R (T.σ t))⁻¹ * (S t * R t - R' t)

/-- Differentiating `R* 𝒥 R = 𝒥` gives `R^Δ* 𝒥 R + (R^σ)* 𝒥 R^Δ = 0`. -/
theorem IsTransformation.deriv_conjTranspose_mul {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') {t : ℝ} (ht : t ∈ T.kappa) :
    (R' t)ᴴ * Jmat n 𝕂 * R t + (R (T.σ t))ᴴ * Jmat n 𝕂 * R' t = 0 := by
  have htT := T.kappa_subset ht
  have h₁ := (((hR.deriv t ht).conjTranspose).mul_const (Jmat n 𝕂) htT).mul (hR.deriv t ht) htT
  have h₂ : HasMDerivAt T (fun s ↦ (R s)ᴴ * Jmat n 𝕂 * R s) 0 t := by
    refine (hasMDerivAt_const (Jmat n 𝕂)).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hR.symplectic s hs).symm
    · exact (hR.symplectic _ (T.sigma_mem htT)).symm
  exact h₁.unique h₂ ht

/-- The algebraic core of **Theorem 7.44**. -/
theorem isSymplecticWrt_transform {μ : ℝ} {S R R' P : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hS : IsSymplecticWrt μ S) (hP : IsSymplectic P) (hPR : P = R + μ • R')
    (hkey : R'ᴴ * Jmat n 𝕂 * R + Pᴴ * Jmat n 𝕂 * R' = 0) :
    IsSymplecticWrt μ (P⁻¹ * (S * R - R')) := by
  have hd := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  generalize hX : S * R - R' = X
  have hPX : P * (P⁻¹ * X) = X := Matrix.mul_nonsing_inv_cancel_left _ _ hd
  generalize P⁻¹ * X = Y at hPX ⊢
  have hJ : Pᴴ * Jmat n 𝕂 * P = Jmat n 𝕂 := hP
  have e1 : Yᴴ * Jmat n 𝕂 = Xᴴ * Jmat n 𝕂 * P := by
    conv_lhs => rw [← hJ]
    rw [← hPX, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have e2 : Jmat n 𝕂 * Y = Pᴴ * Jmat n 𝕂 * X := by
    conv_lhs => rw [← hJ]
    rw [← hPX]; simp only [Matrix.mul_assoc]
  have e3 : Yᴴ * Jmat n 𝕂 * Y = Xᴴ * Jmat n 𝕂 * X := by
    rw [e1, ← hPX]; simp only [Matrix.mul_assoc]
  unfold IsSymplecticWrt at hS ⊢
  rw [e3, e1, e2, ← hX]
  calc (S * R - R')ᴴ * Jmat n 𝕂 * P + Pᴴ * Jmat n 𝕂 * (S * R - R') +
        μ • ((S * R - R')ᴴ * Jmat n 𝕂 * (S * R - R'))
      = Rᴴ * (Sᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S + μ • (Sᴴ * Jmat n 𝕂 * S)) * R -
          (R'ᴴ * Jmat n 𝕂 * R + Pᴴ * Jmat n 𝕂 * R') := by
        subst hPR
        simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul, conjTranspose_smul,
          star_trivial]
        noncomm_ring; module
    _ = 0 := by rw [hS, hkey]; simp

/-- **Theorem 7.44.** The transformation `z = R z̃` maps solutions of (7.2) to solutions of
(7.15). -/
theorem isMSolution_transform {m : Type*} [Fintype m] {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') {Z : ℝ → Matrix (n ⊕ n) m 𝕂} (hZ : IsMSolution T S Z) :
    IsMSolution T (transformSys T S R R') (fun t ↦ (R t)⁻¹ * Z t) := by
  intro t ht
  have htT := T.kappa_subset ht
  have hu := (hR.symplectic t htT).isUnit
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have h := ((hR.deriv t ht).inv ht hu (hR.symplectic _ (T.sigma_mem htT)).isUnit).mul
    (hZ t ht) htT
  convert h using 1
  simp only [transformSys, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ hd, Matrix.neg_mul]
  abel

/-- `t ↦ (R(σ(t)))⁻¹` is rd-continuous for a transformation matrix `R`. -/
theorem IsTransformation.isRdContinuous_inv_sigma {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') : T.IsRdContinuous (fun t ↦ (R (T.σ t))⁻¹) := by
  have h : T.IsRdContinuous (fun t ↦ -(Jmat n 𝕂 * (R (T.σ t))ᴴ * Jmat n 𝕂)) :=
    (((isRdContinuous_const T _).mul
      (hR.rdContinuous.sigmaComp.comp_continuous continuous_id.matrix_conjTranspose)).mul
      (isRdContinuous_const T _)).neg
  exact h.congr fun t ht ↦ ((hR.symplectic _ (T.sigma_mem ht)).inv_eq).symm

/-- **Theorem 7.44.** A symplectic transformation `z = R z̃` maps the symplectic system (7.2)
into the symplectic system (7.15). -/
theorem IsSymplecticSys.transform {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hS : IsSymplecticSys T S) (hR : IsTransformation T R R') :
    IsSymplecticSys T (transformSys T S R R') where
  rdContinuous :=
    hR.isRdContinuous_inv_sigma.mul ((hS.rdContinuous.mul hR.rdContinuous).sub
      hR.rdContinuous_deriv)
  symplectic t ht := by
    have htT := T.kappa_subset ht
    exact isSymplecticWrt_transform (hS.symplectic t ht) (hR.symplectic _ (T.sigma_mem htT))
      ((hR.deriv t ht).sigma htT) (hR.deriv_conjTranspose_mul ht)

/-- A symplectic transformation maps conjoined bases of (7.2) to conjoined bases of (7.15). -/
theorem IsConjoinedBasis.transform {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') {Z : ℝ → Matrix (n ⊕ n) n 𝕂} (hZ : IsConjoinedBasis T S Z) :
    IsConjoinedBasis T (transformSys T S R R') (fun t ↦ (R t)⁻¹ * Z t) where
  isMSolution := isMSolution_transform hR hZ.isMSolution
  conjoined t ht := by
    have h := (hR.symplectic t ht).inv
    unfold IsSymplectic at h
    calc ((R t)⁻¹ * Z t)ᴴ * Jmat n 𝕂 * ((R t)⁻¹ * Z t)
        = (Z t)ᴴ * (((R t)⁻¹)ᴴ * Jmat n 𝕂 * (R t)⁻¹) * Z t := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h]; exact hZ.conjoined t ht
  rank_eq t ht := by
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hR.symplectic t ht).isUnit
    rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ ((Matrix.isUnit_nonsing_inv_det_iff).mpr hd)]
    exact hZ.rank_eq t ht

/-! ### Transformations of the form (7.17) and Theorem 7.47 -/

/-- A `C¹_rd` function that vanishes on `T` has zero delta derivative. -/
theorem hasMDerivAt_eq_zero_of_forall_mem {m p : Type*} [Fintype m] [Fintype p]
    {F : ℝ → Matrix m p 𝕂}
    {F' : Matrix m p 𝕂} {t : ℝ} (h : HasMDerivAt T F F' t) (ht : t ∈ T.kappa)
    (hF : ∀ s ∈ T, F s = 0) : F' = 0 := by
  refine h.unique ((hasMDerivAt_const 0).congr_of_eventuallyEq ?_ ?_) ht
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hF s hs).symm
  · exact (hF _ (T.sigma_mem (T.kappa_subset ht))).symm

/-- The upper right block of a matrix, as a product with constant matrices. -/
theorem toBlocks₁₂_eq_mul (M : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    M.toBlocks₁₂ = fromCols (1 : Matrix n n 𝕂) 0 * M * fromRows (0 : Matrix n n 𝕂) 1 := by
  conv_rhs => rw [← fromBlocks_toBlocks M]
  rw [fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp

/-- For `R = (H 0; K H*⁻¹)` as in (7.17), the upper right block of `R^Δ` vanishes. -/
theorem IsTransformation.deriv_toBlocks₁₂ {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') (hR₁₂ : ∀ t ∈ T, (R t).toBlocks₁₂ = 0) {t : ℝ}
    (ht : t ∈ T.kappa) : (R' t).toBlocks₁₂ = 0 := by
  have htT := T.kappa_subset ht
  have h := (((hR.deriv t ht).const_mul (fromCols (1 : Matrix n n 𝕂) 0) htT).mul_const
    (fromRows (0 : Matrix n n 𝕂) 1) htT)
  rw [toBlocks₁₂_eq_mul]
  exact hasMDerivAt_eq_zero_of_forall_mem h ht fun s hs ↦ by
    rw [← toBlocks₁₂_eq_mul]; exact hR₁₂ s hs

omit [Fintype n] [DecidableEq n] in
theorem fromBlocks_sub_fromBlocks {A B C D A' B' C' D' : Matrix n n 𝕂} :
    fromBlocks A B C D - fromBlocks A' B' C' D' = fromBlocks (A - A') (B - B') (C - C') (D - D') :=
  by ext (i | i) (j | j) <;> rfl

/-- The inverse of a transformation matrix of the form (7.17). -/
theorem inv_fromBlocks_of_isSymplectic {H K N : Matrix n n 𝕂}
    (h : IsSymplectic (fromBlocks H 0 K N)) :
    (fromBlocks H 0 K N)⁻¹ = fromBlocks Nᴴ 0 (-Kᴴ) Hᴴ := by
  rw [h.fromBlocks_inv.2]; simp

/-- **Corollary 7.46.** For `R = (H 0; K H*⁻¹)` as in (7.17), the upper right block of the
transformed coefficient is `B̃ = (H^σ)⁻¹ B H*⁻¹`. -/
theorem transformSys_toBlocks₁₂ {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hR : IsTransformation T R R') {H K : ℝ → Matrix n n 𝕂}
    (hRH : ∀ t ∈ T, R t = fromBlocks (H t) 0 (K t) ((H t)ᴴ)⁻¹) {t : ℝ} (ht : t ∈ T.kappa) :
    (transformSys T S R R' t).toBlocks₁₂ = (H (T.σ t))⁻¹ * (S t).toBlocks₁₂ * ((H t)ᴴ)⁻¹ := by
  have htT := T.kappa_subset ht
  have hσT := T.sigma_mem htT
  have h₁₂ := hR.deriv_toBlocks₁₂ (fun s hs ↦ by rw [hRH s hs]; simp) ht
  have hinv := inv_fromBlocks_of_isSymplectic (hRH _ hσT ▸ hR.symplectic _ hσT)
  rw [transformSys, hRH _ hσT, hinv, hRH t htT, ← fromBlocks_toBlocks (S t),
    ← fromBlocks_toBlocks (R' t), h₁₂]
  simp [fromBlocks_multiply, fromBlocks_sub_fromBlocks, conjTranspose_nonsing_inv, Matrix.mul_assoc]

/-- **Corollary 7.46.** For `R = (H 0; K H*⁻¹)` as in (7.17), the first block row of
`z̃ = R⁻¹ z` is `x̃ = H⁻¹ x`. -/
theorem transform_toRows₁ {m : Type*} {H K : Matrix n n 𝕂}
    (h : IsSymplectic (fromBlocks H 0 K (Hᴴ)⁻¹)) (Z : Matrix (n ⊕ n) m 𝕂) :
    ((fromBlocks H 0 K (Hᴴ)⁻¹)⁻¹ * Z).toRows₁ = H⁻¹ * Z.toRows₁ := by
  rw [inv_fromBlocks_of_isSymplectic h, ← fromRows_toRows Z, fromBlocks_mul_fromRows]
  simp [conjTranspose_nonsing_inv]

/-- The pointwise core of **Theorem 7.47**: if `B = Y Y† B`, `X = X Y† Y` and `X Y† B ≥ 0`,
then `H⁻¹ X (G Y)† (G B H*⁻¹) ≥ 0` for invertible `G`. -/
theorem posSemidef_transform {X Y B G H : Matrix n n 𝕂} (hG : IsUnit G)
    (hXY : X * Y† * Y = X) (hYB : Y * Y† * B = B) (hpsd : (X * Y† * B).PosSemidef) :
    (H⁻¹ * X * (G * Y)† * (G * B * (Hᴴ)⁻¹)).PosSemidef := by
  have key : X * (G * Y)† * (G * B) = X * Y† * B :=
    calc X * (G * Y)† * (G * B) = X * (G * Y)† * (G * (Y * Y† * B)) := by rw [hYB]
      _ = X * Y† * Y * (G * Y)† * (G * Y) * Y† * B := by
          conv_lhs => rw [← hXY]
          simp only [Matrix.mul_assoc]
      _ = X * Y† * (Y * (G * Y)† * (G * Y)) * Y† * B := by simp only [Matrix.mul_assoc]
      _ = X * Y† * B := by rw [mul_pinv_mul_of_isUnit hG, hXY]
  have : H⁻¹ * X * (G * Y)† * (G * B * (Hᴴ)⁻¹) = H⁻¹ * (X * Y† * B) * (H⁻¹)ᴴ := by
    rw [← key, conjTranspose_nonsing_inv]; simp only [Matrix.mul_assoc]
  rw [this]
  exact hpsd.mul_mul_conjTranspose_same _

/-- **Theorem 7.47** (pointwise form, with the corrected hypothesis). If `(X; U)` has no focal
points in `(a, b]`, `Ker (X^σ)* ⊆ Ker (μ B)*` (Lemma 7.33) and `X` is invertible at the
right-dense points of `(a, b)`, then `X̃ = H⁻¹ X` has no focal points in `(a, b]` for
`B̃ = (H^σ)⁻¹ B H*⁻¹`. -/
theorem HasNoFocalPoints.transform {B X H : ℝ → Matrix n n 𝕂} {a b : ℝ}
    (hX : HasNoFocalPoints T B X a b) (hH : ∀ t ∈ T, IsUnit (H t))
    (hker : ∀ t ∈ T, a < t → t < b →
      ∀ c, (X (T.σ t))ᴴ *ᵥ c = 0 → (T.μ t • B t)ᴴ *ᵥ c = 0)
    (hrd : ∀ t ∈ T, a < t → t < b → T.σ t = t → IsUnit (X t)) :
    HasNoFocalPoints T (fun t ↦ (H (T.σ t))⁻¹ * B t * ((H t)ᴴ)⁻¹)
      (fun t ↦ (H t)⁻¹ * X t) a b where
  isUnit_of_isDense t ht hat htb hd :=
    ((Matrix.isUnit_nonsing_inv_det_iff).mpr ((Matrix.isUnit_iff_isUnit_det _).mp (hH t ht))
      |> (Matrix.isUnit_iff_isUnit_det _).mpr).mul (hX.isUnit_of_isDense t ht hat htb hd)
  ker_subset t ht hat htb c hc := by
    have hdσ := (Matrix.isUnit_iff_isUnit_det _).mp (hH _ (T.sigma_mem ht))
    have hc' : X (T.σ t) *ᵥ c = 0 := by
      have := congrArg (H (T.σ t) *ᵥ ·) hc
      simpa [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hdσ] using this
    simp [← mulVec_mulVec, hX.ker_subset t ht hat htb c hc']
  posSemidef t ht hat htb := by
    have hGu : IsUnit (H (T.σ t))⁻¹ := (Matrix.isUnit_iff_isUnit_det _).mpr
      ((Matrix.isUnit_nonsing_inv_det_iff).mpr
        ((Matrix.isUnit_iff_isUnit_det _).mp (hH _ (T.sigma_mem ht))))
    have hXY := mul_pinv_mul_of_ker_subset (hX.ker_subset t ht hat htb)
    have hYB : X (T.σ t) * (X (T.σ t))† * B t = B t := by
      rcases (T.mu_nonneg t).eq_or_lt with hμ | hμ
      · have hσ : T.σ t = t := (T.mu_eq_zero_iff t).mp hμ.symm
        have hu := hrd t ht hat htb hσ
        rw [hσ, pinv_eq_inv hu,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]
      · refine mul_pinv_mul_of_ker_conjTranspose_subset fun c hc ↦ ?_
        have h := hker t ht hat htb c hc
        rw [conjTranspose_smul, star_trivial, smul_mulVec, smul_eq_zero] at h
        exact h.resolve_left hμ.ne'
    have h := posSemidef_transform (H := H t) hGu hXY hYB (hX.posSemidef t ht hat htb)
    simpa only [Matrix.mul_assoc] using h

/-- The block `H` of a symplectic matrix `(H 0; K H*⁻¹)` is invertible. -/
theorem isUnit_of_isSymplectic_fromBlocks {H K : Matrix n n 𝕂}
    (h : IsSymplectic (fromBlocks H 0 K (Hᴴ)⁻¹)) : IsUnit H := by
  have h1 := (isSymplectic_fromBlocks_iff_inv _ _ _ _).mp h
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at h1
  have h2 : ((Hᴴ)⁻¹)ᴴ * H = 1 := by simpa using h1.1
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_left_inverse h2)

/-- `HasNoFocalPoints` only depends on the values on `T`. -/
theorem HasNoFocalPoints.congr {B B' X X' : ℝ → Matrix n n 𝕂} {a b : ℝ}
    (h : HasNoFocalPoints T B X a b) (hB : ∀ t ∈ T, a < t → t < b → B t = B' t)
    (hX : ∀ t ∈ T, X t = X' t) : HasNoFocalPoints T B' X' a b where
  isUnit_of_isDense t ht hat htb hd := hX t ht ▸ h.isUnit_of_isDense t ht hat htb hd
  ker_subset t ht hat htb c := by
    rw [← hX t ht, ← hX _ (T.sigma_mem ht)]; exact h.ker_subset t ht hat htb c
  posSemidef t ht hat htb := by
    rw [← hX t ht, ← hX _ (T.sigma_mem ht), ← hB t ht hat htb]; exact h.posSemidef t ht hat htb

/-- **Theorem 7.47** (with the corrected hypothesis). Let `R = (H 0; K H*⁻¹)` be a transformation
matrix as in (7.17) and `Z = (X; U)` a conjoined basis of (7.2) without focal points in `(a, b]`
such that, in addition, `X` is invertible at the right-dense points of `(a, b)`. Then
`Z̃ = R⁻¹ Z` is a conjoined basis of the transformed system (7.15) without focal points in
`(a, b]`. -/
theorem IsConjoinedBasis.transform_hasNoFocalPoints {A B C D X U : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {R R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂} (hR : IsTransformation T R R')
    {H K : ℝ → Matrix n n 𝕂} (hRH : ∀ t ∈ T, R t = fromBlocks (H t) 0 (K t) ((H t)ᴴ)⁻¹)
    {a b : ℝ} (hb : b ∈ T) (hX : HasNoFocalPoints T B X a b)
    (hrd : ∀ t ∈ T, a < t → t < b → T.σ t = t → IsUnit (X t)) :
    IsConjoinedBasis T (transformSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) R R')
        (fun t ↦ (R t)⁻¹ * fromRows (X t) (U t)) ∧
      HasNoFocalPoints T
        (fun t ↦ (transformSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) R R' t).toBlocks₁₂)
        (fun t ↦ ((R t)⁻¹ * fromRows (X t) (U t)).toRows₁) a b := by
  refine ⟨hZ.transform hR, ?_⟩
  have hH : ∀ t ∈ T, IsUnit (H t) := fun t ht ↦
    isUnit_of_isSymplectic_fromBlocks (hRH t ht ▸ hR.symplectic t ht)
  have hκ : ∀ t ∈ T, t < b → t ∈ T.kappa := fun t ht htb ↦ T.mem_kappa_of_lt ht hb htb
  refine (hX.transform hH (fun t ht hat htb ↦ ?_) hrd).congr (fun t ht hat htb ↦ ?_)
    (fun t ht ↦ ?_)
  · exact ker_conjTranspose_sigma_subset hS hZ (hκ t ht htb) (hX.ker_subset t ht hat htb)
  · rw [transformSys_toBlocks₁₂ hR hRH (hκ t ht htb), toBlocks_fromBlocks₁₂]
  · rw [hRH t ht, transform_toRows₁ (hRH t ht ▸ hR.symplectic t ht), toRows₁_fromRows]

end TimeScale.Symplectic
