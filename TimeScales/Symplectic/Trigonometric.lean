/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.Transformation

/-!
# Trigonometric (self-reciprocal) symplectic systems (Bohner & Peterson, §7.3)

## Main definitions

* `TimeScale.Symplectic.IsTrigonometric T S` (Definition 7.50): the reciprocal system, obtained
  from (7.2) by the transformation (7.14) with `R = 𝒥`, is (7.2) itself.

## Main statements

* `TimeScale.Symplectic.isTransformation_Jmat`: `R = 𝒥` is a transformation matrix, so the
  reciprocal system is symplectic (Theorem 7.44).
* `TimeScale.Symplectic.isTrigonometric_iff` (Lemma 7.51, (7.21)): `𝒥* S 𝒥 = S`.
* `TimeScale.Symplectic.conjTranspose_Jmat_mul_mul_eq_iff` (Lemma 7.51, (7.22)):
  `S = (P Q; -Q P)`.
* `TimeScale.Symplectic.isSymplecticWrt_trig_iff` (Lemma 7.51, (7.23)).
* `TimeScale.Symplectic.trig_eq_zero_iff_complex` (Lemma 7.51): for real `P`, `Q`, (7.23) holds
  iff `M = P + iQ` satisfies `M* + M + μ M* M = 0`.
* `TimeScale.Symplectic.isTrigonometric_transform` (Theorem 7.52).

## Implementation notes

* In Theorem 7.52 the book takes "any matrix `H` with `H H* = X X* + X̃ X̃*`". We take such an `H`
  as a hypothesis, invertible on `T`, together with the (tacit) differentiability of the
  resulting transformation matrix `R = (H 0; K H*⁻¹)`, `K = (U X* + Ũ X̃*) H*⁻¹`. We prove that
  `R` is symplectic and that the transformed system is trigonometric. Instead of the complex
  unitary matrix `V = H⁻¹(X + iX̃)` used in the book, we show that `R⁻¹ (Z Z̃)` commutes with
  `𝒥`, which is the real form of the same argument.
* In the complex characterization of (7.23) the matrices `P` and `Q` must be real (as in the
  book's computation, which separates real and imaginary parts).
-/

@[expose] public section

open Set Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}

/-! ### Definition 7.50 and Lemma 7.51 -/

/-- The constant matrix `𝒥` is a transformation matrix. -/
theorem isTransformation_Jmat :
    IsTransformation T (fun _ ↦ Jmat n 𝕂) (fun _ ↦ (0 : Matrix (n ⊕ n) (n ⊕ n) 𝕂)) where
  rdContinuous := isRdContinuous_const T _
  rdContinuous_deriv := isRdContinuous_const T _
  deriv _ _ := hasMDerivAt_const _
  symplectic _ _ := isSymplectic_Jmat

/-- **Definition 7.50.** The system (7.2) is trigonometric (self-reciprocal) if its reciprocal,
the system obtained by the transformation (7.14) with `R = 𝒥`, is (7.2) itself. -/
def IsTrigonometric (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop :=
  ∀ t ∈ T.kappa, transformSys T S (fun _ ↦ Jmat n 𝕂) (fun _ ↦ 0) t = S t

/-- **Lemma 7.51, (7.21).** (7.2) is trigonometric iff `𝒥* S 𝒥 = S`. -/
theorem isTrigonometric_iff :
    IsTrigonometric T S ↔ ∀ t ∈ T.kappa, (Jmat n 𝕂)ᴴ * S t * Jmat n 𝕂 = S t := by
  simp only [IsTrigonometric, transformSys, sub_zero, Jmat_inv, Matrix.mul_assoc]

/-- `𝒥* M 𝒥 = M` iff `M` commutes with `𝒥`. -/
theorem conjTranspose_Jmat_mul_mul_eq_iff_commute (M : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    (Jmat n 𝕂)ᴴ * M * Jmat n 𝕂 = M ↔ Jmat n 𝕂 * M = M * Jmat n 𝕂 := by
  constructor
  · intro h
    calc Jmat n 𝕂 * M = Jmat n 𝕂 * ((Jmat n 𝕂)ᴴ * M * Jmat n 𝕂) := by rw [h]
      _ = Jmat n 𝕂 * (Jmat n 𝕂)ᴴ * M * Jmat n 𝕂 := by simp only [Matrix.mul_assoc]
      _ = M * Jmat n 𝕂 := by rw [Jmat_mul_Jmat_conjTranspose, Matrix.one_mul]
  · intro h
    rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, Jmat_conjTranspose_mul_Jmat, Matrix.one_mul]

/-- **Lemma 7.51, (7.22).** `𝒥* M 𝒥 = M` iff `M = (P Q; -Q P)`. -/
theorem conjTranspose_Jmat_mul_mul_eq_iff (M : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    (Jmat n 𝕂)ᴴ * M * Jmat n 𝕂 = M ↔ ∃ P Q : Matrix n n 𝕂, M = fromBlocks P Q (-Q) P := by
  rw [conjTranspose_Jmat_mul_mul_eq_iff_commute]
  constructor
  · intro h
    refine ⟨M.toBlocks₁₁, M.toBlocks₁₂, ?_⟩
    rw [← fromBlocks_toBlocks M, Jmat, fromBlocks_multiply, fromBlocks_multiply,
      fromBlocks_inj] at h
    simp only [Matrix.zero_mul, Matrix.one_mul, Matrix.neg_mul, zero_add, add_zero,
      Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg] at h
    obtain ⟨h1, h2, -, -⟩ := h
    conv_lhs => rw [← fromBlocks_toBlocks M]
    rw [h2, ← h1]
  · rintro ⟨P, Q, rfl⟩
    simp [Jmat, fromBlocks_multiply]

/-- **Lemma 7.51, (7.23).** `(P Q; -Q P)` is symplectic with respect to `μ` iff
`Q* - Q + μ (Q* P - P* Q) = 0` and `P* + P + μ (Q* Q + P* P) = 0`. -/
theorem isSymplecticWrt_trig_iff (μ : ℝ) (P Q : Matrix n n 𝕂) :
    IsSymplecticWrt μ (fromBlocks P Q (-Q) P) ↔
      Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q) = 0 ∧ Pᴴ + P + μ • (Qᴴ * Q + Pᴴ * P) = 0 := by
  rw [isSymplecticWrt_fromBlocks_iff]
  have e1 : (Qᴴ * (1 + μ • P))ᴴ - Qᴴ * (1 + μ • P) = -(Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q)) := by
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_conjTranspose, star_trivial]
    noncomm_ring; module
  have e2 : ((-Q)ᴴ * (1 + μ • P))ᴴ - (-Q)ᴴ * (1 + μ • P) = Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q) := by
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      conjTranspose_neg, conjTranspose_conjTranspose, star_trivial]
    noncomm_ring; module
  have e3 : (1 + μ • P)ᴴ * P - (μ • ((-Q)ᴴ * Q) - Pᴴ) = Pᴴ + P + μ • (Qᴴ * Q + Pᴴ * P) := by
    simp only [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_neg,
      star_trivial]
    noncomm_ring; module
  rw [IsHermitian, IsHermitian, ← sub_eq_zero, e1, neg_eq_zero, ← sub_eq_zero (a := _ᴴ), e2,
    ← sub_eq_zero (a := (1 + μ • P)ᴴ * P), e3]
  tauto

/-- **Lemma 7.51.** For real `P`, `Q`, the conditions (7.23) hold iff `M = P + iQ` satisfies
`M* + M + μ M* M = 0`. -/
theorem trig_eq_zero_iff_complex (μ : ℝ) (P Q : Matrix n n ℝ) :
    (Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q) = 0 ∧ Pᴴ + P + μ • (Qᴴ * Q + Pᴴ * P) = 0) ↔
      (P.map ((↑) : ℝ → ℂ) + Complex.I • Q.map ((↑) : ℝ → ℂ))ᴴ +
          (P.map ((↑) : ℝ → ℂ) + Complex.I • Q.map ((↑) : ℝ → ℂ)) +
        μ • ((P.map ((↑) : ℝ → ℂ) + Complex.I • Q.map ((↑) : ℝ → ℂ))ᴴ *
          (P.map ((↑) : ℝ → ℂ) + Complex.I • Q.map ((↑) : ℝ → ℂ))) = 0 := by
  set φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hφ : ∀ A : Matrix n n ℝ, A.map ((↑) : ℝ → ℂ) = φ A := fun _ ↦ rfl
  have hφs : ∀ A : Matrix n n ℝ, (φ A)ᴴ = φ Aᴴ := fun A ↦ by
    ext i j; simp [φ, conjTranspose_apply]
  have hφμ : ∀ A : Matrix n n ℝ, μ • φ A = φ (μ • A) := fun A ↦ by
    ext i j; simp [φ, Complex.real_smul]
  have key : (φ P + Complex.I • φ Q)ᴴ + (φ P + Complex.I • φ Q) +
      μ • ((φ P + Complex.I • φ Q)ᴴ * (φ P + Complex.I • φ Q)) =
      φ (Pᴴ + P + μ • (Qᴴ * Q + Pᴴ * P)) - Complex.I • φ (Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q)) := by
    simp only [conjTranspose_add, conjTranspose_smul, hφs, Complex.star_def, Complex.conj_I,
      map_add, map_sub, map_mul, ← hφμ]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_mul,
      neg_smul]
    match_scalars <;> first | ring1 | linear_combination (-(algebraMap ℝ ℂ μ)) * Complex.I_sq
  simp only [hφ, key]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp
  · intro h
    have h' : ∀ i j, (Pᴴ + P + μ • (Qᴴ * Q + Pᴴ * P)) i j = 0 ∧
        (Qᴴ - Q + μ • (Qᴴ * P - Pᴴ * Q)) i j = 0 := fun i j ↦ by
      have := congrFun (congrFun h i) j
      rw [Complex.ext_iff] at this
      simp [φ] at this
      refine ⟨by simpa using this.1, ?_⟩
      have h2 := this.2
      simp at h2 ⊢
      linarith
    exact ⟨Matrix.ext fun i j ↦ (h' i j).2, Matrix.ext fun i j ↦ (h' i j).1⟩

/-! ### Theorem 7.52 -/

/-- The matrix `K = (U X* + Ũ X̃*) H*⁻¹` of Theorem 7.52. -/
noncomputable def trigK (X U X' U' H : Matrix n n 𝕂) : Matrix n n 𝕂 :=
  (U * Xᴴ + U' * X'ᴴ) * (Hᴴ)⁻¹

/-- The transformation matrix `R = (H 0; K H*⁻¹)` of Theorem 7.52. -/
noncomputable def trigR (X U X' U' H : Matrix n n 𝕂) : Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  fromBlocks H 0 (trigK X U X' U' H) (Hᴴ)⁻¹

/-- **Theorem 7.52** (pointwise, `H* K - K* H = 0`): the matrix `R` is symplectic. -/
theorem isSymplectic_trigR {X U X' U' H : Matrix n n 𝕂}
    (h : IsSymplectic (fromCols (fromRows X U) (fromRows X' U'))) (hH : IsUnit H)
    (hHH : H * Hᴴ = X * Xᴴ + X' * X'ᴴ) : IsSymplectic (trigR X U X' U' H) := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := formulas_7_9 h
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hdh : IsUnit Hᴴ.det := by rw [det_conjTranspose]; exact hd.star
  rw [trigR, isSymplectic_fromBlocks_iff]
  refine ⟨?_, by simp [IsHermitian], by simp [Matrix.mul_nonsing_inv _ hdh]⟩
  -- `H* K` is Hermitian iff `W G = G* W` with `W = H H*`, `G = U X* + Ũ X̃*`
  set G := U * Xᴴ + U' * X'ᴴ with hG
  have e1 : Xᴴ * U = Uᴴ * X := by
    have := h1; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have e2 : X'ᴴ * U' = U'ᴴ * X' := by
    have := h2; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have e3 : Xᴴ * U' = 1 + Uᴴ * X' := by rw [← h5]; abel
  have e3' : X'ᴴ * U = U'ᴴ * X - 1 := by
    have := congrArg conjTranspose h5
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] at this
    rw [← this]; abel
  have e4 : X * X'ᴴ = X' * Xᴴ := by
    have := h3; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have hWG : (X * Xᴴ + X' * X'ᴴ) * G = Gᴴ * (X * Xᴴ + X' * X'ᴴ) := by
    have a1 : (X * Xᴴ + X' * X'ᴴ) * G = X * (Xᴴ * U) * Xᴴ + X * (Xᴴ * U') * X'ᴴ +
        X' * (X'ᴴ * U) * Xᴴ + X' * (X'ᴴ * U') * X'ᴴ := by
      rw [hG]; noncomm_ring
    have a2 : Gᴴ * (X * Xᴴ + X' * X'ᴴ) = X * (Uᴴ * X) * Xᴴ + X * (Uᴴ * X') * X'ᴴ +
        X' * (U'ᴴ * X) * Xᴴ + X' * (U'ᴴ * X') * X'ᴴ := by
      rw [hG]; simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose]
      noncomm_ring
    rw [a1, a2, e1, e2, e3, e3']
    have : X * (1 + Uᴴ * X') * X'ᴴ + X' * (U'ᴴ * X - 1) * Xᴴ =
        X * (Uᴴ * X') * X'ᴴ + X' * (U'ᴴ * X) * Xᴴ + (X * X'ᴴ - X' * Xᴴ) := by noncomm_ring
    rw [e4, sub_self, add_zero] at this
    calc _ = X * (Uᴴ * X) * Xᴴ + X' * (U'ᴴ * X') * X'ᴴ +
          (X * (1 + Uᴴ * X') * X'ᴴ + X' * (U'ᴴ * X - 1) * Xᴴ) := by abel
      _ = _ := by rw [this]; abel
  rw [← hHH] at hWG
  -- conclude `(H* K)* = H* K`
  rw [trigK, IsHermitian]
  have hK : (Hᴴ * (G * (Hᴴ)⁻¹))ᴴ = H⁻¹ * Gᴴ * H := by
    simp only [conjTranspose_mul, conjTranspose_nonsing_inv, conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  rw [hK]
  calc H⁻¹ * Gᴴ * H = H⁻¹ * (Gᴴ * (H * Hᴴ)) * (Hᴴ)⁻¹ := by
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdh]
    _ = H⁻¹ * (H * Hᴴ * G) * (Hᴴ)⁻¹ := by rw [hWG]
    _ = Hᴴ * (G * (Hᴴ)⁻¹) := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

/-- **Theorem 7.52** (pointwise): `R⁻¹ (Z Z̃) = (H⁻¹X H⁻¹X̃; -H⁻¹X̃ H⁻¹X)` commutes with `𝒥`. -/
theorem trigR_inv_mul_commute {X U X' U' H : Matrix n n 𝕂}
    (h : IsSymplectic (fromCols (fromRows X U) (fromRows X' U'))) (hH : IsUnit H)
    (hHH : H * Hᴴ = X * Xᴴ + X' * X'ᴴ) :
    (trigR X U X' U' H)⁻¹ * fromCols (fromRows X U) (fromRows X' U') =
      fromBlocks (H⁻¹ * X) (H⁻¹ * X') (-(H⁻¹ * X')) (H⁻¹ * X) := by
  obtain ⟨h1, h2, -, -, h5, -⟩ := formulas_7_9 h
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have e1 : Xᴴ * U = Uᴴ * X := by
    have := h1; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have e2 : X'ᴴ * U' = U'ᴴ * X' := by
    have := h2; rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have e3' : X'ᴴ * U - U'ᴴ * X = -1 := by
    have := congrArg conjTranspose h5
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] at this
    rw [← this]; abel
  have hHh : Hᴴ = H⁻¹ * (X * Xᴴ + X' * X'ᴴ) := by
    rw [← hHH, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  rw [trigR, inv_fromBlocks_of_isSymplectic (by rw [← trigR]; exact isSymplectic_trigR h hH hHH),
    fromCols_fromRows_eq_fromBlocks, fromBlocks_multiply]
  simp only [conjTranspose_nonsing_inv, conjTranspose_conjTranspose, Matrix.zero_mul, add_zero,
    trigK, conjTranspose_mul, conjTranspose_add]
  congr 1
  · rw [hHh]
    calc -(H⁻¹ * (X * Uᴴ + X' * U'ᴴ)) * X + H⁻¹ * (X * Xᴴ + X' * X'ᴴ) * U
        = H⁻¹ * (X * (Xᴴ * U - Uᴴ * X) + X' * (X'ᴴ * U - U'ᴴ * X)) := by noncomm_ring
      _ = -(H⁻¹ * X') := by rw [e1, e3']; simp
  · rw [hHh]
    calc -(H⁻¹ * (X * Uᴴ + X' * U'ᴴ)) * X' + H⁻¹ * (X * Xᴴ + X' * X'ᴴ) * U'
        = H⁻¹ * (X * (Xᴴ * U' - Uᴴ * X') + X' * (X'ᴴ * U' - U'ᴴ * X')) := by noncomm_ring
      _ = H⁻¹ * X := by rw [h5, e2]; simp

/-- The delta derivative of `(Z Z̃)` is `(Z^Δ Z̃^Δ)`. -/
theorem hasMDerivAt_fromCols {m p q : Type*} {Z : ℝ → Matrix m p 𝕂} {Z' : ℝ → Matrix m q 𝕂}
    {A : Matrix m p 𝕂} {B : Matrix m q 𝕂} {t : ℝ} (h₁ : HasMDerivAt T Z A t)
    (h₂ : HasMDerivAt T Z' B t) :
    HasMDerivAt T (fun s ↦ fromCols (Z s) (Z' s)) (fromCols A B) t := by
  intro i j
  rcases j with j | j
  · simpa using h₁ i j
  · simpa using h₂ i j

/-- Matrices of the form `(P Q; -Q P)` commute with `𝒥`. -/
theorem Jmat_mul_fromBlocks_trig (P Q : Matrix n n 𝕂) :
    Jmat n 𝕂 * fromBlocks P Q (-Q) P = fromBlocks P Q (-Q) P * Jmat n 𝕂 := by
  simp [Jmat, fromBlocks_multiply]

/-- **Theorem 7.52.** Let `Z = (X; U)` and `Z̃ = (X̃; Ũ)` be normalized conjoined bases of the
symplectic system (7.2), and let `H` be invertible on `T` with `H H* = X X* + X̃ X̃*`. If the matrix
`R = (H 0; K H*⁻¹)` with `K = (U X* + Ũ X̃*) H*⁻¹` is `C¹_rd` (with delta derivative `R'`), then
`R` is a transformation matrix of the form (7.17), and the transformation (7.14) with this `R`
takes (7.2) into a trigonometric symplectic system. -/
theorem isTrigonometric_transform (hS : IsSymplecticSys T S)
    {Z Z' : ℝ → Matrix (n ⊕ n) n 𝕂} (hN : IsNormalized T S Z Z') {H : ℝ → Matrix n n 𝕂}
    (hH : ∀ t ∈ T, IsUnit (H t))
    (hHH : ∀ t ∈ T, H t * (H t)ᴴ =
      (Z t).toRows₁ * ((Z t).toRows₁)ᴴ + (Z' t).toRows₁ * ((Z' t).toRows₁)ᴴ)
    {R' : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hRc : T.IsRdContinuous
      (fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)))
    (hR'c : T.IsRdContinuous R')
    (hR' : ∀ t ∈ T.kappa, HasMDerivAt T
      (fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)) (R' t) t) :
    IsTransformation T
        (fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)) R' ∧
      IsSymplecticSys T (transformSys T S
        (fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)) R') ∧
      IsTrigonometric T (transformSys T S
        (fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)) R') := by
  set R := fun t ↦ trigR (Z t).toRows₁ (Z t).toRows₂ (Z' t).toRows₁ (Z' t).toRows₂ (H t)
    with hRdef
  have hsymp := (isNormalized_iff_isSymplectic hN.left.isMSolution hN.right.isMSolution).mp hN
  have hsymp' : ∀ t ∈ T, IsSymplectic (fromCols (fromRows (Z t).toRows₁ (Z t).toRows₂)
      (fromRows (Z' t).toRows₁ (Z' t).toRows₂)) := fun t ht ↦ by
    simpa only [fromRows_toRows] using hsymp t ht
  have hR : IsTransformation T R R' :=
    ⟨hRc, hR'c, hR', fun t ht ↦ isSymplectic_trigR (hsymp' t ht) (hH t ht) (hHH t ht)⟩
  refine ⟨hR, hS.transform hR, ?_⟩
  rw [isTrigonometric_iff]
  intro t ht
  rw [conjTranspose_Jmat_mul_mul_eq_iff_commute]
  -- `Ψ = R⁻¹ (Z Z̃)` solves the transformed system and commutes with `𝒥`
  set Ψ := fun s ↦ (R s)⁻¹ * fromCols (Z s) (Z' s) with hΨ
  have hΦ : IsMSolution T S (fun s ↦ fromCols (Z s) (Z' s)) := fun s hs ↦ by
    have h := hasMDerivAt_fromCols (hN.left.isMSolution s hs) (hN.right.isMSolution s hs)
    rwa [← mul_fromCols] at h
  have hΨsol : IsMSolution T (transformSys T S R R') Ψ := isMSolution_transform hR hΦ
  have hcomm : ∀ s ∈ T, Jmat n 𝕂 * Ψ s = Ψ s * Jmat n 𝕂 := fun s hs ↦ by
    have e := trigR_inv_mul_commute (hsymp' s hs) (hH s hs) (hHH s hs)
    simp only [fromRows_toRows] at e
    simp only [hΨ, hRdef, e]
    exact Jmat_mul_fromBlocks_trig _ _
  have htT := T.kappa_subset ht
  have hd1 := ((hΨsol t ht).const_mul (Jmat n 𝕂) htT).congr_of_eventuallyEq
    (B := fun s ↦ Ψ s * Jmat n 𝕂)
    (by filter_upwards [self_mem_nhdsWithin] with s hs; exact hcomm s hs)
    (hcomm _ (T.sigma_mem htT))
  have heq := hd1.unique ((hΨsol t ht).mul_const (Jmat n 𝕂) htT) ht
  rw [Matrix.mul_assoc (transformSys T S R R' t) (Ψ t), ← hcomm t htT] at heq
  have hΨu : IsUnit (Ψ t) := (hR.symplectic t htT).inv.isUnit.mul (hsymp t htT).isUnit
  exact hΨu.mul_left_injective (by simpa only [Matrix.mul_assoc] using heq)

end TimeScale.Symplectic
