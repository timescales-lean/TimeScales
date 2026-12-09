/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.ConjoinedBases
public import TimeScales.Systems.SelfAdjoint.Oscillation

/-!
# Reduction of order for symplectic systems (Bohner & Peterson, Theorem 7.48)

If `Z = (X; U)` is a conjoined basis of the symplectic system (7.2) with `X` invertible, then
`Z̃ = (X̃; Ũ)` given by (7.19),
`X̃(t) = X(t) ∫_a^t (X^σ)⁻¹ B X*⁻¹ Δτ`, `Ũ(t) = U(t) ∫_a^t (X^σ)⁻¹ B X*⁻¹ Δτ + X*⁻¹(t)`,
is another conjoined basis, and `Z` and `Z̃` are normalized.

## Main statements

* `TimeScale.Symplectic.reductionOfOrder` (Theorem 7.48).

## Implementation notes

The book derives (7.19) from Corollary 7.46 with `R = (X 0; U X*⁻¹)`. We verify directly that
`Z̃` solves (7.2), using the identity `U^σ (X^σ)⁻¹ B - (X^σ)*⁻¹ (X^Δ)* = D`, which follows from
(7.3); the conjoined and normalization identities then follow from the Wronskian identity
(Theorem 7.23) at `t = a`. We assume `X` invertible on all of `T`; the book states it on `[a, b]`
(restrict the time scale to `[a, b]` for that version).
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}

/-- The integral `∫_a^t (X^σ)⁻¹ B X*⁻¹ Δτ` of (7.19). -/
noncomputable def reductionIntegral (T : TimeScale) (X B : ℝ → Matrix n n 𝕂) (a t : ℝ) :
    Matrix n n 𝕂 :=
  mIntegral T (fun r ↦ (X (T.σ r))⁻¹ * B r * ((X r)ᴴ)⁻¹) a t

/-- The identity `U^σ (X^σ)⁻¹ B - (X^σ)*⁻¹ (A X + B U)* = D` behind Theorem 7.48. -/
theorem reduction_key {μ : ℝ} {A B C D X U Y V : Matrix n n 𝕂}
    (h1 : Bᴴ * (1 + μ • D) = (1 + μ • D)ᴴ * B)
    (h3 : (1 + μ • A)ᴴ * D = μ • (Cᴴ * B) - Aᴴ)
    (hY : Y = X + μ • (A * X + B * U)) (hV : V = U + μ • (C * X + D * U))
    (hYV : Yᴴ * V = Vᴴ * Y) (hYu : IsUnit Y) :
    V * Y⁻¹ * B - (Yᴴ)⁻¹ * (A * X + B * U)ᴴ = D := by
  have hYd := (Matrix.isUnit_iff_isUnit_det _).mp hYu
  have hYhd : IsUnit Yᴴ.det := by rw [det_conjTranspose]; exact hYd.star
  have e2 : Vᴴ * B - Yᴴ * D = (A * X + B * U)ᴴ := by
    calc Vᴴ * B - Yᴴ * D
        = Xᴴ * (μ • (Cᴴ * B) - (1 + μ • A)ᴴ * D) + Uᴴ * ((1 + μ • D)ᴴ * B - μ • (Bᴴ * D)) := by
          subst hY hV
          simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, conjTranspose_one,
            star_trivial]
          noncomm_ring; module
      _ = (A * X + B * U)ᴴ := by
          rw [h3, ← h1]
          simp only [conjTranspose_add, conjTranspose_mul]
          noncomm_ring
  calc V * Y⁻¹ * B - (Yᴴ)⁻¹ * (A * X + B * U)ᴴ
      = (Yᴴ)⁻¹ * (Yᴴ * V * Y⁻¹ * B - (A * X + B * U)ᴴ) := by
        simp only [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hYhd,
          Matrix.one_mul]
    _ = (Yᴴ)⁻¹ * (Vᴴ * B - (A * X + B * U)ᴴ) := by
        rw [hYV, Matrix.mul_assoc Vᴴ Y, Matrix.mul_nonsing_inv _ hYd, Matrix.mul_one]
    _ = D := by
        rw [← e2, sub_sub_cancel, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hYhd,
          Matrix.one_mul]

/-- **Theorem 7.48 (Reduction of order).** If `Z = (X; U)` is a conjoined basis of (7.2) with
`X` invertible on `T` and `a ∈ T`, then `Z̃ = (X̃; Ũ)` from (7.19) is also a conjoined basis of
(7.2), and `Z` and `Z̃` are normalized. -/
theorem reductionOfOrder {A B C D X U : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hX : ∀ t ∈ T, IsUnit (X t)) {a : ℝ} (ha : a ∈ T) :
    IsNormalized T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) (fun t ↦ fromRows (X t) (U t))
      (fun t ↦ fromRows (X t * reductionIntegral T X B a t)
        (U t * reductionIntegral T X B a t + ((X t)ᴴ)⁻¹)) := by
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  obtain ⟨-, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hsymp := (isSymplecticSys_fromBlocks_iff.mp hS).2
  have hXd : ∀ t ∈ T, IsUnit (X t).det := fun t ht ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hX t ht)
  have hXh : ∀ t ∈ T, IsUnit (X t)ᴴ := fun t ht ↦ (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [det_conjTranspose]; exact (hXd t ht).star)
  -- continuity of `X⁻¹` and rd-continuity of the integrand
  have hXic : ContinuousOn (fun s ↦ (X s)⁻¹) (T : Set ℝ) := by
    intro t ht
    refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
    refine (T.continuousOn_of_hasDeltaDerivAt
      (f' := fun s ↦ (-(X (T.σ s))⁻¹ * (A s * X s + B s * U s) * (X s)⁻¹) i j)
      (fun s hs ↦ ?_)) t ht
    have hsT := T.kappa_subset hs
    exact (hsol s hs).1.inv hs (hX s hsT) (hX _ (T.sigma_mem hsT)) i j
  have hXi := IsRdContinuous.of_continuousOn hXic
  have hW : T.IsRdContinuous (fun r ↦ (X (T.σ r))⁻¹ * B r * ((X r)ᴴ)⁻¹) := by
    have h := (hXi.sigmaComp.mul hB).mul (hXi.comp_continuous continuous_id.matrix_conjTranspose)
    simpa only [TimeScale.sigmaComp, id, conjTranspose_nonsing_inv] using h
  set F := fun t ↦ reductionIntegral T X B a t with hFdef
  have hF : ∀ t ∈ T, HasMDerivAt T F ((X (T.σ t))⁻¹ * B t * ((X t)ᴴ)⁻¹) t := fun t ht i j ↦
    T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_matrix_iff.mp hW i j) ha ht
  have hFa : F a = 0 := by
    ext i j
    simp [hFdef, reductionIntegral, mIntegral]
  -- `Z̃` solves (7.2)
  have hsol' : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t * F t) (U t * F t + ((X t)ᴴ)⁻¹)) := by
    rw [isMSolution_fromRows_iff]
    intro t ht
    have htT := T.kappa_subset ht
    have hσT := T.sigma_mem htT
    have hY := (hsol t ht).1.sigma htT
    have hV := (hsol t ht).2.sigma htT
    have hYV : (X (T.σ t))ᴴ * U (T.σ t) = (U (T.σ t))ᴴ * X (T.σ t) := by
      have := (isConjoined_fromRows_iff (X _) (U _)).mp (hZ.conjoined _ hσT)
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this.symm
    obtain ⟨h1, -, h3⟩ := hsymp t ht
    have key := reduction_key h1 h3 hY hV hYV (hX _ hσT)
    refine ⟨?_, ?_⟩
    · convert (hsol t ht).1.mul (hF t htT) htT using 1
      rw [← Matrix.mul_assoc (X (T.σ t)), ← Matrix.mul_assoc (X (T.σ t)),
        Matrix.mul_nonsing_inv _ (hXd _ hσT), Matrix.one_mul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
      abel
    · have hXhi := ((hsol t ht).1.conjTranspose).inv ht (hXh t htT) (hXh _ hσT)
      convert ((hsol t ht).2.mul (hF t htT) htT).add hXhi using 1
      generalize ((X t)ᴴ)⁻¹ = P at key ⊢
      rw [← key]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_assoc, Matrix.neg_mul]
      abel
  -- normalization and conjoinedness via the Wronskian identity
  have hnorm : ∀ t ∈ T, (fromRows (X t) (U t))ᴴ * Jmat n 𝕂 *
      fromRows (X t * F t) (U t * F t + ((X t)ᴴ)⁻¹) = 1 := by
    intro t ht
    rw [← wronskian_eq hS hZ.isMSolution hsol' ha ht, fromRows_conjTranspose_mul_Jmat_mul, hFa]
    simp [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hXh a ha))]
  refine ⟨hZ, ⟨⟨hsol', fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩, hnorm⟩
  · rw [← wronskian_eq hS hsol' hsol' ha ht, fromRows_conjTranspose_mul_Jmat_mul, hFa]
    simp
  · refine rank_eq_card_of_mul_eq_one (Z' := -fromRows (X t) (U t)) ?_
    have h := congrArg conjTranspose (hnorm t ht)
    rw [conjTranspose_one, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      Jmat_conjTranspose] at h
    rw [← h]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rfl

end TimeScale.Symplectic
