/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.Systems
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Conjoined bases (Bohner & Peterson, §7.2, first part)

Throughout, `S` is symplectic with respect to `T` (Definition 7.7), and `2n × m`-matrix-valued
solutions `Z` of (7.2) are written `Z = (X; U)` with `n × m` blocks (`fromRows X U`).

## Main definitions

* `TimeScale.Symplectic.IsConjoinedSolution`, `TimeScale.Symplectic.IsConjoinedBasis`,
  `TimeScale.Symplectic.IsNormalized` (Definition 7.25).
* `TimeScale.Symplectic.IsRiccatiSol T A B C D Q`: `Q` is a Hermitian solution of the Riccati
  equation (7.11), in the form (7.13) `Q^Δ + Q^σ (A + BQ) - (C + DQ) = 0`, `A + BQ ∈ ℛ`.

## Main statements

* `TimeScale.Symplectic.wronskian_eq` (Theorem 7.23, Wronskian identity) and
  `TimeScale.Symplectic.fromRows_conjTranspose_mul_Jmat_mul` (Remark 7.24).
* `TimeScale.Symplectic.isConjoined_fromRows_iff`, `TimeScale.Symplectic.normalized_fromRows_iff`
  (Remark 7.26).
* `TimeScale.Symplectic.isSymplectic_fromCols_iff` and
  `TimeScale.Symplectic.isNormalized_iff_isSymplectic` (Lemma 7.27).
* `TimeScale.Symplectic.formulas_7_9` and `TimeScale.Symplectic.formulas_7_10` (Remark 7.28).
* `TimeScale.Symplectic.IsConjoinedBasis.exists_isNormalized` (Lemma 7.29).
* `TimeScale.Symplectic.isRiccatiSol_of_conjoinedBasis`,
  `TimeScale.Symplectic.exists_conjoinedBasis_of_isRiccatiSol` (Theorem 7.32).
* `TimeScale.Symplectic.ker_conjTranspose_sigma_subset` (Lemma 7.33).

## Implementation notes

* Theorem 7.32 is stated for the whole time scale (`I = T`); the book allows a subinterval.
* The Riccati operator (7.11) itself was lost in the text extract; we use the form (7.13)
  together with the regressivity condition `A + BQ ∈ ℛ` of (7.12), which is what the proof of
  Theorem 7.32 uses (see `FORMALIZATION_NOTES.md`).
* A conjoined basis has rank `n` (`Matrix.rank`); `TimeScale.Symplectic.rank_eq_card_iff`
  translates this into invertibility of `Z* Z`, which is how the book uses it.
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}

/-! ### The Wronskian identity -/

/-- A matrix-valued function with zero `Δ`-derivative on `T^κ` is constant on `T`. -/
theorem eq_of_hasMDerivAt_zero {m p : Type*} {F : ℝ → Matrix m p 𝕂}
    (h : ∀ t ∈ T.kappa, HasMDerivAt T F 0 t) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    F a = F b := by
  ext i j
  exact T.eq_of_hasDeltaDerivAt_zero ha hb fun t ht ↦ h t ht i j

/-- For a constant matrix `K`, the derivative of `F* K G` along solutions of (7.2) is
`F* (S* K + K S + μ S* K S) G`. -/
theorem hasMDerivAt_conjTranspose_mul_mul (K : Matrix (n ⊕ n) (n ⊕ n) 𝕂) {m p : Type*}
    [Fintype m] [Fintype p]
    {F : ℝ → Matrix (n ⊕ n) m 𝕂} {G : ℝ → Matrix (n ⊕ n) p 𝕂} (hF : IsMSolution T S F)
    (hG : IsMSolution T S G) {t : ℝ} (ht : t ∈ T.kappa) :
    HasMDerivAt T (fun s ↦ (F s)ᴴ * K * G s)
      ((F t)ᴴ * ((S t)ᴴ * K + K * S t + T.μ t • ((S t)ᴴ * K * S t)) * G t) t := by
  have htT := T.kappa_subset ht
  have h := (((hF t ht).conjTranspose).mul_const K htT).mul (hG t ht) htT
  convert h using 1
  rw [sigma_eq_of_isMSolution hF ht, conjTranspose_mul, conjTranspose_mul, conjTranspose_add,
    conjTranspose_one, conjTranspose_smul, star_trivial]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]
  abel

/-- **Theorem 7.23 (Wronskian identity).** For solutions `F`, `G` of (7.2), `F* 𝒥 G` is
constant. -/
theorem wronskian_eq {m p : Type*} [Fintype m] [Fintype p] (hS : IsSymplecticSys T S)
    {F : ℝ → Matrix (n ⊕ n) m 𝕂} {G : ℝ → Matrix (n ⊕ n) p 𝕂} (hF : IsMSolution T S F)
    (hG : IsMSolution T S G) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    (F a)ᴴ * Jmat n 𝕂 * G a = (F b)ᴴ * Jmat n 𝕂 * G b := by
  refine eq_of_hasMDerivAt_zero (F := fun s ↦ (F s)ᴴ * Jmat n 𝕂 * G s) (fun t ht ↦ ?_) ha hb
  have h := hasMDerivAt_conjTranspose_mul_mul (Jmat n 𝕂) hF hG ht
  have h0 : (S t)ᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S t + T.μ t • ((S t)ᴴ * Jmat n 𝕂 * S t) = 0 :=
    hS.symplectic t ht
  rwa [h0, Matrix.mul_zero, Matrix.zero_mul] at h

/-! ### Conjoined bases -/

/-- **Definition 7.25.** A conjoined solution of (7.2): a `2n × n`-matrix-valued solution with
`Z* 𝒥 Z = 0`. -/
structure IsConjoinedSolution (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂)
    (Z : ℝ → Matrix (n ⊕ n) n 𝕂) : Prop where
  isMSolution : IsMSolution T S Z
  conjoined : ∀ t ∈ T, (Z t)ᴴ * Jmat n 𝕂 * Z t = 0

/-- **Definition 7.25.** A conjoined basis: a conjoined solution of rank `n`. -/
structure IsConjoinedBasis (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂)
    (Z : ℝ → Matrix (n ⊕ n) n 𝕂) : Prop extends IsConjoinedSolution T S Z where
  rank_eq : ∀ t ∈ T, (Z t).rank = Fintype.card n

/-- **Definition 7.25.** Two conjoined bases are normalized if `Z* 𝒥 Z̃ = I`. -/
structure IsNormalized (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂)
    (Z Z' : ℝ → Matrix (n ⊕ n) n 𝕂) : Prop where
  left : IsConjoinedBasis T S Z
  right : IsConjoinedBasis T S Z'
  normalized : ∀ t ∈ T, (Z t)ᴴ * Jmat n 𝕂 * Z' t = 1

/-- A `2n × n` matrix has rank `n` iff `Z* Z` is invertible. -/
theorem rank_eq_card_iff (Z : Matrix (n ⊕ n) n 𝕂) :
    Z.rank = Fintype.card n ↔ IsUnit (Zᴴ * Z) := by
  rw [← rank_conjTranspose_mul_self, ← mulVec_surjective_iff_rank_eq_card,
    mulVec_surjective_iff_isUnit]

/-- If `Z* 𝒥 Z' = I`, then `Z` has rank `n`. -/
theorem rank_eq_card_of_mul_eq_one {Z Z' : Matrix (n ⊕ n) n 𝕂}
    (h : Zᴴ * Jmat n 𝕂 * Z' = 1) : Z.rank = Fintype.card n := by
  refine le_antisymm (rank_le_card_width Z) ?_
  calc Fintype.card n = (Zᴴ * (Jmat n 𝕂 * Z')).rank := by rw [← Matrix.mul_assoc, h, rank_one]
    _ ≤ Zᴴ.rank := rank_mul_le_left _ _
    _ = Z.rank := rank_conjTranspose Z

/-- **Remark 7.26.** `(X; U)` satisfies `Z* 𝒥 Z = 0` iff `X* U` is Hermitian. -/
theorem isConjoined_fromRows_iff {m : Type*} (X U : Matrix n m 𝕂) :
    (fromRows X U)ᴴ * Jmat n 𝕂 * fromRows X U = 0 ↔ (Xᴴ * U).IsHermitian := by
  rw [fromRows_conjTranspose_mul_Jmat_mul, IsHermitian, conjTranspose_mul,
    conjTranspose_conjTranspose, sub_eq_zero, eq_comm]

/-- **Remark 7.26.** `(X; U)` and `(X̃; Ũ)` satisfy `Z* 𝒥 Z̃ = I` iff `X* Ũ - U* X̃ = I`. -/
theorem normalized_fromRows_iff (X U X' U' : Matrix n n 𝕂) :
    (fromRows X U)ᴴ * Jmat n 𝕂 * fromRows X' U' = 1 ↔ Xᴴ * U' - Uᴴ * X' = 1 := by
  rw [fromRows_conjTranspose_mul_Jmat_mul]

/-- The block form of `𝒵* 𝒥 𝒵` for `𝒵 = (Z Z̃)`. -/
theorem fromCols_conjTranspose_mul_Jmat_mul (Z Z' : Matrix (n ⊕ n) n 𝕂) :
    (fromCols Z Z')ᴴ * Jmat n 𝕂 * fromCols Z Z' =
      fromBlocks (Zᴴ * Jmat n 𝕂 * Z) (Zᴴ * Jmat n 𝕂 * Z') (Z'ᴴ * Jmat n 𝕂 * Z)
        (Z'ᴴ * Jmat n 𝕂 * Z') := by
  simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, mul_fromCols,
    fromCols_fromRows_eq_fromBlocks]

/-- **Lemma 7.27 (pointwise).** `𝒵 = (Z Z̃)` is symplectic iff `Z* 𝒥 Z = Z̃* 𝒥 Z̃ = 0` and
`Z* 𝒥 Z̃ = I`. -/
theorem isSymplectic_fromCols_iff (Z Z' : Matrix (n ⊕ n) n 𝕂) :
    IsSymplectic (fromCols Z Z') ↔
      Zᴴ * Jmat n 𝕂 * Z = 0 ∧ Z'ᴴ * Jmat n 𝕂 * Z' = 0 ∧ Zᴴ * Jmat n 𝕂 * Z' = 1 := by
  rw [IsSymplectic, fromCols_conjTranspose_mul_Jmat_mul, Jmat, fromBlocks_inj, ← Jmat]
  constructor
  · rintro ⟨h1, h2, -, h4⟩; exact ⟨h1, h4, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h3, ?_, h2⟩
    have := congrArg (fun M ↦ -Mᴴ) h3
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Jmat_conjTranspose,
      conjTranspose_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at this
    rw [← this, Matrix.mul_assoc]

/-- **Lemma 7.27.** Two solutions `Z`, `Z̃` of (7.2) are normalized (conjoined bases) iff
`𝒵 = (Z Z̃)` is symplectic on `T`. -/
theorem isNormalized_iff_isSymplectic {Z Z' : ℝ → Matrix (n ⊕ n) n 𝕂}
    (hZ : IsMSolution T S Z) (hZ' : IsMSolution T S Z') :
    IsNormalized T S Z Z' ↔ ∀ t ∈ T, IsSymplectic (fromCols (Z t) (Z' t)) := by
  simp only [isSymplectic_fromCols_iff]
  constructor
  · intro h t ht
    exact ⟨h.left.conjoined t ht, h.right.conjoined t ht, h.normalized t ht⟩
  · intro h
    have h2 : ∀ t ∈ T, (Z' t)ᴴ * Jmat n 𝕂 * Z t = -1 := fun t ht ↦ by
      have := congrArg (fun M ↦ -Mᴴ) (h t ht).2.2
      simp only [conjTranspose_mul, conjTranspose_conjTranspose, Jmat_conjTranspose,
        conjTranspose_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at this
      rw [Matrix.mul_assoc]; exact this
    refine ⟨⟨⟨hZ, fun t ht ↦ (h t ht).1⟩, fun t ht ↦ rank_eq_card_of_mul_eq_one (h t ht).2.2⟩,
      ⟨⟨hZ', fun t ht ↦ (h t ht).2.1⟩, fun t ht ↦ ?_⟩, fun t ht ↦ (h t ht).2.2⟩
    refine rank_eq_card_of_mul_eq_one (Z := Z' t) (Z' := -Z t) ?_
    rw [Matrix.mul_neg, h2 t ht, neg_neg]

/-- **Remark 7.28, (7.9).** For normalized conjoined bases `(X; U)`, `(X̃; Ũ)`:
`X* U`, `X̃* Ũ`, `X X̃*`, `U Ũ*` are Hermitian and `X* Ũ - U* X̃ = X Ũ* - X̃ U* = I`. -/
theorem formulas_7_9 {X U X' U' : Matrix n n 𝕂}
    (h : IsSymplectic (fromCols (fromRows X U) (fromRows X' U'))) :
    (Xᴴ * U).IsHermitian ∧ (X'ᴴ * U').IsHermitian ∧ (X * X'ᴴ).IsHermitian ∧
      (U * U'ᴴ).IsHermitian ∧ Xᴴ * U' - Uᴴ * X' = 1 ∧ X * U'ᴴ - X' * Uᴴ = 1 := by
  rw [fromCols_fromRows_eq_fromBlocks] at h
  obtain ⟨h1, h2, h3⟩ := (isSymplectic_fromBlocks_iff _ _ _ _).mp h
  obtain ⟨h4, h5, h6⟩ := (isSymplectic_fromBlocks_iff' _ _ _ _).mp h
  exact ⟨h1, h2, h4, h5, h3, h6⟩

/-- The fundamental matrix of two solutions satisfies `𝒵^σ = (I + μS) 𝒵`. -/
theorem fromCols_sigma {Z Z' : ℝ → Matrix (n ⊕ n) n 𝕂} (hZ : IsMSolution T S Z)
    (hZ' : IsMSolution T S Z') {t : ℝ} (ht : t ∈ T.kappa) :
    fromCols (Z (T.σ t)) (Z' (T.σ t)) = (1 + T.μ t • S t) * fromCols (Z t) (Z' t) := by
  rw [sigma_eq_of_isMSolution hZ ht, sigma_eq_of_isMSolution hZ' ht, mul_fromCols]

/-- **Remark 7.28, (7.10).** For normalized conjoined bases `(X; U)`, `(X̃; Ũ)` of (7.2),
`𝒵^σ 𝒵⁻¹ = I + μS`, i.e.
`(X^σ X̃^σ; U^σ Ũ^σ)(Ũ* -X̃*; -U* X*) = (I + μA μB; μC I + μD)`. -/
theorem formulas_7_10 {A B C D X U X' U' : ℝ → Matrix n n 𝕂}
    (hZ : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hZ' : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X' t) (U' t)))
    {t : ℝ} (ht : t ∈ T.kappa)
    (hsymp : IsSymplectic (fromCols (fromRows (X t) (U t)) (fromRows (X' t) (U' t)))) :
    fromBlocks (X (T.σ t)) (X' (T.σ t)) (U (T.σ t)) (U' (T.σ t)) *
        fromBlocks (U' t)ᴴ (-(X' t)ᴴ) (-(U t)ᴴ) (X t)ᴴ =
      fromBlocks (1 + T.μ t • A t) (T.μ t • B t) (T.μ t • C t) (1 + T.μ t • D t) := by
  have hσ := fromCols_sigma hZ hZ' ht
  simp only [fromCols_fromRows_eq_fromBlocks] at hσ hsymp
  rw [hσ, Matrix.mul_assoc]
  have hinv := (isSymplectic_fromBlocks_iff_inv _ _ _ _).mp hsymp
  rw [mul_eq_one_comm.mp hinv, Matrix.mul_one, ← fromBlocks_one, fromBlocks_smul, fromBlocks_add]
  simp

/-- **Lemma 7.29.** Every conjoined basis has a normalized partner. -/
theorem IsConjoinedBasis.exists_isNormalized (hS : IsSymplecticSys T S)
    {Z : ℝ → Matrix (n ⊕ n) n 𝕂} (hZ : IsConjoinedBasis T S Z) :
    ∃ Z', IsNormalized T S Z Z' := by
  obtain ⟨t₀, ht₀⟩ := T.nonempty
  set Z₀ := Z t₀
  have hu : IsUnit (Z₀ᴴ * Z₀) := (rank_eq_card_iff Z₀).mp (hZ.rank_eq t₀ ht₀)
  have hud := (Matrix.isUnit_iff_isUnit_det _).mp hu
  set G := (Z₀ᴴ * Z₀)⁻¹
  have hGh : Gᴴ = G := by
    rw [conjTranspose_nonsing_inv, conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨⟨Z', hZ', hZ'₀⟩, -⟩ := hS.existsUnique_mSolution ht₀ ((Jmat n 𝕂)ᴴ * Z₀ * G)
  have e1 : ∀ t ∈ T, (Z' t)ᴴ * Jmat n 𝕂 * Z' t = 0 := fun t ht ↦ by
    rw [← wronskian_eq hS hZ' hZ' ht₀ ht, hZ'₀]
    have hc := hZ.conjoined t₀ ht₀
    simp only [Matrix.mul_assoc] at hc
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hGh, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jmat n 𝕂) (Jmat n 𝕂)ᴴ, Jmat_mul_Jmat_conjTranspose, Matrix.one_mul,
      ← Matrix.mul_assoc (Jmat n 𝕂) Z₀, ← Matrix.mul_assoc Z₀ᴴ, hc, Matrix.zero_mul,
      Matrix.mul_zero]
  have e2 : ∀ t ∈ T, (Z t)ᴴ * Jmat n 𝕂 * Z' t = 1 := fun t ht ↦ by
    rw [← wronskian_eq hS hZ.isMSolution hZ' ht₀ ht, hZ'₀]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Jmat n 𝕂) (Jmat n 𝕂)ᴴ, Jmat_mul_Jmat_conjTranspose, Matrix.one_mul,
      ← Matrix.mul_assoc]
    exact Matrix.mul_nonsing_inv _ hud
  refine ⟨Z', hZ, ⟨⟨hZ', e1⟩, fun t ht ↦ ?_⟩, e2⟩
  have h2 : (Z' t)ᴴ * Jmat n 𝕂 * Z t = -1 := by
    have := congrArg (fun M ↦ -Mᴴ) (e2 t ht)
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Jmat_conjTranspose,
      conjTranspose_one, Matrix.mul_neg, Matrix.neg_mul, neg_neg] at this
    rw [Matrix.mul_assoc]; exact this
  refine rank_eq_card_of_mul_eq_one (Z := Z' t) (Z' := -Z t) ?_
  rw [Matrix.mul_neg, h2, neg_neg]

/-! ### The Riccati equation and Theorem 7.32 -/

/-- **(7.11)–(7.13).** `Q` is a Hermitian solution of the Riccati equation
`R Q = Q^Δ + Q^σ (A + B Q) - (C + D Q) = 0` with `A + B Q ∈ ℛ`. -/
structure IsRiccatiSol (T : TimeScale) (A B C D Q : ℝ → Matrix n n 𝕂) : Prop where
  hermitian : ∀ t ∈ T, (Q t).IsHermitian
  regressive : IsMRegressive T (fun t ↦ A t + B t * Q t)
  deriv : ∀ t ∈ T.kappa,
    HasMDerivAt T Q (C t + D t * Q t - Q (T.σ t) * (A t + B t * Q t)) t

/-- The block rows of a solution of (7.2). -/
theorem isMSolution_fromRows_iff {m : Type*} [Fintype m] {A B C D : ℝ → Matrix n n 𝕂}
    {X U : ℝ → Matrix n m 𝕂} :
    IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) (fun t ↦ fromRows (X t) (U t)) ↔
      ∀ t ∈ T.kappa, HasMDerivAt T X (A t * X t + B t * U t) t ∧
        HasMDerivAt T U (C t * X t + D t * U t) t := by
  refine forall₂_congr fun t _ ↦ ?_
  rw [fromBlocks_mul_fromRows]
  exact hasMDerivAt_fromRows_iff

/-- The blocks of an rd-continuous block matrix function are rd-continuous. -/
theorem isRdContinuous_toBlocks {A B C D : ℝ → Matrix n n 𝕂}
    (h : T.IsRdContinuous (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))) :
    T.IsRdContinuous A ∧ T.IsRdContinuous B ∧ T.IsRdContinuous C ∧ T.IsRdContinuous D := by
  rw [isRdContinuous_matrix_iff] at h
  simp only [isRdContinuous_matrix_iff]
  exact ⟨fun i j ↦ by simpa using h (Sum.inl i) (Sum.inl j),
    fun i j ↦ by simpa using h (Sum.inl i) (Sum.inr j),
    fun i j ↦ by simpa using h (Sum.inr i) (Sum.inl j),
    fun i j ↦ by simpa using h (Sum.inr i) (Sum.inr j)⟩

/-- **Theorem 7.32 (⇒).** If `(X; U)` is a conjoined basis of (7.2) with `X` invertible on `T`,
then `Q = U X⁻¹` is a Hermitian solution of the Riccati equation (7.11). -/
theorem isRiccatiSol_of_conjoinedBasis {A B C D X U : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hX : ∀ t ∈ T, IsUnit (X t)) :
    IsRiccatiSol T A B C D (fun t ↦ U t * (X t)⁻¹) := by
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hXd : ∀ t ∈ T, IsUnit (X t).det := fun t ht ↦ (Matrix.isUnit_iff_isUnit_det _).mp (hX t ht)
  have hderiv : ∀ t ∈ T.kappa, HasMDerivAt T (fun t ↦ U t * (X t)⁻¹)
      (C t + D t * (U t * (X t)⁻¹) - U (T.σ t) * (X (T.σ t))⁻¹ *
        (A t + B t * (U t * (X t)⁻¹))) t := by
    intro t ht
    have htT := T.kappa_subset ht
    have h := (hsol t ht).2.mul_inv' (hsol t ht).1 ht (hX t htT) (hX _ (T.sigma_mem htT))
    convert h using 1
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hXd t htT), Matrix.mul_one]
  have hcont : ContinuousOn (fun t ↦ U t * (X t)⁻¹) (T : Set ℝ) := by
    intro t ht
    refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
    exact (T.continuousOn_of_hasDeltaDerivAt (fun s hs ↦ hderiv s hs i j)) t ht
  refine ⟨fun t ht ↦ ?_, ⟨hA.add (hB.mul (IsRdContinuous.of_continuousOn hcont)), fun t ht ↦ ?_⟩,
    fun t ht ↦ ?_⟩
  · -- `U X⁻¹ = X⁻* (X* U) X⁻¹` is Hermitian
    have hXU : (X t)ᴴ * U t = (U t)ᴴ * X t := by
      have := (isConjoined_fromRows_iff (X t) (U t)).mp (hZ.conjoined t ht)
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this.symm
    calc (U t * (X t)⁻¹)ᴴ = ((X t)⁻¹)ᴴ * (U t)ᴴ * (X t * (X t)⁻¹) := by
          rw [conjTranspose_mul, Matrix.mul_nonsing_inv _ (hXd t ht), Matrix.mul_one]
      _ = ((X t)⁻¹)ᴴ * ((X t)ᴴ * U t) * (X t)⁻¹ := by rw [hXU]; simp only [Matrix.mul_assoc]
      _ = U t * (X t)⁻¹ := by
          rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ (hXd t ht),
            conjTranspose_one, Matrix.one_mul]
  · -- `I + μ (A + B U X⁻¹) = X^σ X⁻¹`
    have htT := T.kappa_subset ht
    have hσ := (hsol t ht).1.sigma htT
    have e : 1 + T.μ t • (A t + B t * (U t * (X t)⁻¹)) = X (T.σ t) * (X t)⁻¹ := by
      rw [hσ, Matrix.add_mul, Matrix.mul_nonsing_inv _ (hXd t htT), Matrix.smul_mul,
        Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hXd t htT), Matrix.mul_one,
        Matrix.mul_assoc]
    rw [e]
    exact (hX _ (T.sigma_mem htT)).mul ((Matrix.isUnit_nonsing_inv_iff).mpr (hX t htT))
  · exact hderiv t ht

/-- **Theorem 7.32 (⇐).** If `Q` is a Hermitian solution of the Riccati equation (7.11), then
`X = e_{A+BQ}(·, t₀)`, `U = Q X` is a conjoined basis of (7.2) with `X` invertible on `T`. -/
theorem exists_conjoinedBasis_of_isRiccatiSol {A B C D Q : ℝ → Matrix n n 𝕂}
    (hQ : IsRiccatiSol T A B C D Q) :
    ∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)) ∧ ∀ t ∈ T, IsUnit (X t) := by
  obtain ⟨t₀, ht₀⟩ := T.nonempty
  set X := fun t ↦ mExp T (fun t ↦ A t + B t * Q t) t t₀
  have hXu : ∀ t ∈ T, IsUnit (X t) := fun t ht ↦ isUnit_mExp hQ.regressive ht₀ ht
  refine ⟨X, fun t ↦ Q t * X t, ⟨⟨?_, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩, hXu⟩
  · rw [isMSolution_fromRows_iff]
    intro t ht
    have htT := T.kappa_subset ht
    have hX : HasMDerivAt T X ((A t + B t * Q t) * X t) t := hasMDerivAt_mExp hQ.regressive ht₀ ht
    refine ⟨?_, ?_⟩
    · convert hX using 1
      rw [Matrix.add_mul, Matrix.mul_assoc]
    · convert (hQ.deriv t ht).mul hX htT using 1
      simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc]
      abel
  · rw [isConjoined_fromRows_iff, IsHermitian]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, (hQ.hermitian t ht).eq,
      Matrix.mul_assoc]
  · rw [rank_eq_card_iff, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows]
    have e : (X t)ᴴ * X t + (Q t * X t)ᴴ * (Q t * X t) =
        (X t)ᴴ * (1 + (Q t)ᴴ * Q t) * X t := by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [e]
    have hP : (1 + (Q t)ᴴ * Q t).PosDef :=
      PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self _)
    have hXh : IsUnit (X t)ᴴ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [det_conjTranspose]; exact ((Matrix.isUnit_iff_isUnit_det _).mp (hXu t ht)).star)
    exact (hXh.mul hP.isUnit).mul (hXu t ht)

end TimeScale.Symplectic
