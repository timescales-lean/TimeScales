/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.ConjoinedBases
public import TimeScales.Symplectic.MoorePenrose

/-!
# Principal solutions, focal points and the quadratic functional (Bohner & Peterson, §7.2)

## Main definitions

* `TimeScale.Symplectic.principalSol`, `TimeScale.Symplectic.associatedSol` (Definition 7.34).
* `TimeScale.Symplectic.HasNoFocalPoints T B X a b` (Definition 7.39): `(X; U)` has no focal
  points in `(a, b]`.
* `TimeScale.Symplectic.IsDisconjugate T S a b` (Definition 7.39).

## Main statements

* `TimeScale.Symplectic.ker_conjTranspose_sigma_subset` (Lemma 7.33).
* `TimeScale.Symplectic.isNormalized_principalSol` (Remark 7.35).
* `TimeScale.Symplectic.deltaIntegral_quadratic_eq` (Theorem 7.40).

## Implementation notes

* Definition 7.39 asks that `X` be invertible at the dense points of `(a, b]`, and that
  `Ker X^σ ⊆ Ker X` and `X (X^σ)† B ≥ 0` hold on an interval whose closing symbol was lost in the
  text extract. We read it as the points `t ∈ T` with `a < t < b`. Theorem 7.47 is proved
  pointwise (`TimeScale.Symplectic.posSemidef_transform`), so it holds for any such choice.
* The Reid Roundabout Theorem 7.43 is quoted in the book without proof (it refers to Hilscher).
  Definitions 7.41–7.42 and the implications (iii) ⇔ (iv) ⇒ (i) are in
  `TimeScales.Symplectic.Roundabout` and `TimeScales.Symplectic.RoundaboutPicone`.
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}

/-! ### Lemma 7.33 -/

/-- Splitting a `2n × n`-matrix-valued function into its block rows. -/
theorem eq_fromRows (Z : ℝ → Matrix (n ⊕ n) n 𝕂) :
    Z = fun s ↦ fromRows (Z s).toRows₁ (Z s).toRows₂ := by
  funext s; rw [fromRows_toRows]

/-- **Lemma 7.33.** If `(X; U)` is a conjoined basis of (7.2) with `Ker X^σ(t) ⊆ Ker X(t)`, then
`Ker (X^σ)*(t) ⊆ Ker (μ(t) B*(t))`. -/
theorem ker_conjTranspose_sigma_subset {A B C D X U : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {t : ℝ} (ht : t ∈ T.kappa) (hker : ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0) :
    ∀ a, (X (T.σ t))ᴴ *ᵥ a = 0 → (T.μ t • B t)ᴴ *ᵥ a = 0 := by
  obtain ⟨Z', hN⟩ := hZ.exists_isNormalized hS
  set X' := fun s ↦ (Z' s).toRows₁
  set U' := fun s ↦ (Z' s).toRows₂
  rw [eq_fromRows Z'] at hN
  have htT := T.kappa_subset ht
  have hσT := T.sigma_mem htT
  have hsymp := (isNormalized_iff_isSymplectic hN.left.isMSolution hN.right.isMSolution).mp hN
  have h79 := formulas_7_9 (hsymp _ hσT)
  have h710 := formulas_7_10 hN.left.isMSolution hN.right.isMSolution ht (hsymp t htT)
  rw [fromBlocks_multiply, fromBlocks_inj] at h710
  obtain ⟨-, h12, -, -⟩ := h710
  intro a ha
  have hH : X (T.σ t) * (X' (T.σ t))ᴴ = X' (T.σ t) * (X (T.σ t))ᴴ := by
    have := h79.2.2.1
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have h1 : X (T.σ t) *ᵥ ((X' (T.σ t))ᴴ *ᵥ a) = 0 := by
    rw [mulVec_mulVec, hH, ← mulVec_mulVec, ha, mulVec_zero]
  have h2 := hker _ h1
  rw [← h12, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_neg,
    conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_mulVec, Matrix.neg_mul,
    neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ha, mulVec_zero, neg_zero, zero_add]
  exact h2

/-! ### Principal and associated solutions -/

/-- **Definition 7.34.** The principal solution at `t₀`: the first `n` columns of the solution
`𝒵` of `𝒵^Δ = S 𝒵`, `𝒵(t₀) = 𝒥`, i.e. `Z(t₀) = (0; -I)`. -/
noncomputable def principalSol (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (t₀ : ℝ) :
    ℝ → Matrix (n ⊕ n) n 𝕂 :=
  fun t ↦ mExp T S t t₀ * fromRows (0 : Matrix n n 𝕂) (-1 : Matrix n n 𝕂)

/-- **Definition 7.34.** The associated solution at `t₀`: the last `n` columns of `𝒵`, i.e.
`Z̃(t₀) = (I; 0)`. -/
noncomputable def associatedSol (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (t₀ : ℝ) :
    ℝ → Matrix (n ⊕ n) n 𝕂 :=
  fun t ↦ mExp T S t t₀ * fromRows (1 : Matrix n n 𝕂) (0 : Matrix n n 𝕂)

theorem Jmat_eq_fromCols : Jmat n 𝕂 = fromCols (fromRows (0 : Matrix n n 𝕂) (-1))
    (fromRows (1 : Matrix n n 𝕂) 0) := by
  rw [fromCols_fromRows_eq_fromBlocks, Jmat]

theorem fromCols_principalSol (t₀ t : ℝ) :
    fromCols (principalSol T S t₀ t) (associatedSol T S t₀ t) = mExp T S t t₀ * Jmat n 𝕂 := by
  rw [Jmat_eq_fromCols, mul_fromCols, principalSol, associatedSol]

theorem isMSolution_principalSol (hS : IsSymplecticSys T S) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsMSolution T S (principalSol T S t₀) := fun t ht ↦ by
  have h := (hasMDerivAt_mExp hS.isMRegressive ht₀ ht).mul_const (fromRows (0 : Matrix n n 𝕂) (-1))
    (T.kappa_subset ht)
  rw [Matrix.mul_assoc] at h
  exact h

theorem isMSolution_associatedSol (hS : IsSymplecticSys T S) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsMSolution T S (associatedSol T S t₀) := fun t ht ↦ by
  have h := (hasMDerivAt_mExp hS.isMRegressive ht₀ ht).mul_const (fromRows (1 : Matrix n n 𝕂) 0)
    (T.kappa_subset ht)
  rw [Matrix.mul_assoc] at h
  exact h

theorem principalSol_self (hS : IsSymplecticSys T S) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    principalSol T S t₀ t₀ = fromRows (0 : Matrix n n 𝕂) (-1) ∧
      associatedSol T S t₀ t₀ = fromRows (1 : Matrix n n 𝕂) 0 := by
  simp [principalSol, associatedSol, mExp_self hS.isMRegressive ht₀]

/-- **Remark 7.35.** The special normalized conjoined bases are normalized conjoined bases. -/
theorem isNormalized_principalSol (hS : IsSymplecticSys T S) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    IsNormalized T S (principalSol T S t₀) (associatedSol T S t₀) := by
  have hP := isMSolution_principalSol hS ht₀
  have hA := isMSolution_associatedSol hS ht₀
  rw [isNormalized_iff_isSymplectic hP hA]
  intro t ht
  have h𝒵 : IsMSolution T S (fun s ↦ fromCols (principalSol T S t₀ s) (associatedSol T S t₀ s)) :=
    fun s hs ↦ by
      have h := (hasMDerivAt_mExp hS.isMRegressive ht₀ hs).mul_const (Jmat n 𝕂)
        (T.kappa_subset hs)
      simpa only [fromCols_principalSol, Matrix.mul_assoc] using h
  rw [IsSymplectic, wronskian_eq hS h𝒵 h𝒵 ht ht₀, fromCols_principalSol,
    mExp_self hS.isMRegressive ht₀, Matrix.one_mul, Jmat_conjTranspose, Matrix.neg_mul,
    Jmat_mul_Jmat]
  simp

/-! ### Focal points and disconjugacy -/

/-- **Definition 7.39.** `(X; U)` has no focal points in `(a, b]`: `X(t)` is invertible at all
dense `t ∈ (a, b]`, and `Ker X^σ ⊆ Ker X` and `X (X^σ)† B ≥ 0` at the points of `T` in
`(a, b)`. -/
structure HasNoFocalPoints (T : TimeScale) (B X : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop where
  isUnit_of_isDense : ∀ t ∈ T, a < t → t ≤ b → T.IsDense t → IsUnit (X t)
  ker_subset : ∀ t ∈ T, a < t → t < b → ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0
  posSemidef : ∀ t ∈ T, a < t → t < b → (X t * (X (T.σ t))† * B t).PosSemidef

/-- **Definition 7.39.** The system (7.2) is disconjugate on `[a, b]` if the principal solution
at `a` has no focal points in `(a, b]`. -/
def IsDisconjugate (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (a b : ℝ) : Prop :=
  HasNoFocalPoints T (fun t ↦ (S t).toBlocks₁₂) (fun t ↦ (principalSol T S a t).toRows₁) a b

/-! ### The quadratic functional -/

/-- **Theorem 7.40.** For a solution `z` of (7.2) and a constant matrix `ℳ`,
`∫_a^b z* (S* ℳ + ℳ S + μ S* ℳ S) z Δt = z*(b) ℳ z(b) - z*(a) ℳ z(a)`
(entrywise, for matrix-valued `z`). -/
theorem deltaIntegral_quadratic_eq (K : Matrix (n ⊕ n) (n ⊕ n) 𝕂) (hS : T.IsRdContinuous S)
    {m : Type*} [Fintype m] {Z : ℝ → Matrix (n ⊕ n) m 𝕂} (hZ : IsMSolution T S Z) {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (i j : m) :
    T.deltaIntegral
        (fun t ↦ ((Z t)ᴴ * ((S t)ᴴ * K + K * S t + T.μ t • ((S t)ᴴ * K * S t)) * Z t) i j) a b =
      ((Z b)ᴴ * K * Z b) i j - ((Z a)ᴴ * K * Z a) i j := by
  have hZc : T.IsRdContinuous Z := IsRdContinuous.of_continuousOn hZ.continuousOn
  have hZh : T.IsRdContinuous (fun t ↦ (Z t)ᴴ) :=
    hZc.comp_continuous continuous_id.matrix_conjTranspose
  have hSh : T.IsRdContinuous (fun t ↦ (S t)ᴴ) :=
    hS.comp_continuous continuous_id.matrix_conjTranspose
  have hK := isRdContinuous_const T K
  have hW : T.IsRdContinuous
      (fun t ↦ (S t)ᴴ * K + K * S t + T.μ t • ((S t)ᴴ * K * S t)) :=
    ((hSh.mul hK).add (hK.mul hS)).add (T.isRdContinuous_mu.smul ((hSh.mul hK).mul hS))
  have hf := (hZh.matrix_mul hW).matrix_mul hZc
  refine T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (F := fun t ↦ ((Z t)ᴴ * K * Z t) i j)
    (isRdContinuous_matrix_iff.mp hf i j)
    (fun t ht ↦ ?_) ha hb
  exact hasMDerivAt_conjTranspose_mul_mul K hZ hZ ht i j

end TimeScale.Symplectic
