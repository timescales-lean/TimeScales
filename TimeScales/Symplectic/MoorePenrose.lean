/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The Moore–Penrose inverse (Bohner & Peterson, Definition 7.36 and Lemma 7.37)

## Main definitions

* `TimeScale.Symplectic.IsMoorePenroseInv M N` (Definition 7.36): `N` satisfies the four
  Penrose equations `MNM = M`, `NMN = N`, `(MN)* = MN`, `(NM)* = NM`.
* `TimeScale.Symplectic.pinv M` (Definition 7.36): the Moore–Penrose inverse `M†`.

## Main statements

* `TimeScale.Symplectic.IsMoorePenroseInv.unique`, `TimeScale.Symplectic.exists_isMoorePenroseInv`:
  existence and uniqueness, which the book takes from the literature.
* `TimeScale.Symplectic.pinv_conjTranspose`: `(M*)† = (M†)*`.
* `TimeScale.Symplectic.ker_subset_iff_eq_mul_pinv_mul` (Lemma 7.37): `Ker V ⊆ Ker W` iff
  `W = W V† V`.
* `TimeScale.Symplectic.eq_mul_pinv_mul_iff` (Exercise 7.38): `W = W V† V` iff `W† = V† V W†`.

## Implementation notes

Existence is proved from the spectral theorem: with `M* M = U D U*`, `D` real diagonal, put
`(M* M)⁺ = U D⁺ U*`, where `D⁺` inverts the nonzero diagonal entries; then `M† = (M* M)⁺ M*`.
`Ker V ⊆ Ker W` is stated as `∀ x, V x = 0 → W x = 0`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace TimeScale.Symplectic

variable {𝕂 : Type*} [RCLike 𝕂] {m k p : Type*} [Fintype m] [Fintype k] [Fintype p]

/-- **Definition 7.36.** `N` is a Moore–Penrose inverse of `M`. -/
structure IsMoorePenroseInv (M : Matrix m k 𝕂) (N : Matrix k m 𝕂) : Prop where
  mul_mul_self : M * N * M = M
  mul_mul_self' : N * M * N = N
  isHermitian_mul : (M * N).IsHermitian
  isHermitian_mul' : (N * M).IsHermitian

/-- **Definition 7.36**, uniqueness. -/
theorem IsMoorePenroseInv.unique {M : Matrix m k 𝕂} {N₁ N₂ : Matrix k m 𝕂}
    (h₁ : IsMoorePenroseInv M N₁) (h₂ : IsMoorePenroseInv M N₂) : N₁ = N₂ := by
  have a1 : N₁ᴴ * Mᴴ = M * N₁ := by rw [← conjTranspose_mul]; exact h₁.isHermitian_mul
  have a2 : N₂ᴴ * Mᴴ = M * N₂ := by rw [← conjTranspose_mul]; exact h₂.isHermitian_mul
  have b1 : Mᴴ * N₁ᴴ = N₁ * M := by rw [← conjTranspose_mul]; exact h₁.isHermitian_mul'
  have b2 : Mᴴ * N₂ᴴ = N₂ * M := by rw [← conjTranspose_mul]; exact h₂.isHermitian_mul'
  -- `Mᴴ = Mᴴ M N₂` and `Mᴴ = N₁ M Mᴴ`
  have c2 : Mᴴ = Mᴴ * (M * N₂) := by
    conv_lhs => rw [← h₂.mul_mul_self]
    rw [conjTranspose_mul, conjTranspose_mul, a2]
  have c1 : Mᴴ = N₁ * M * Mᴴ := by
    conv_lhs => rw [← h₁.mul_mul_self]
    rw [conjTranspose_mul, conjTranspose_mul, ← Matrix.mul_assoc, b1]
  have e1 : N₁ = N₁ * M * N₂ := by
    calc N₁ = N₁ * (N₁ᴴ * Mᴴ) := by rw [a1, ← Matrix.mul_assoc, h₁.mul_mul_self']
      _ = N₁ * (N₁ᴴ * (Mᴴ * (M * N₂))) := by rw [← c2]
      _ = N₁ * (N₁ᴴ * Mᴴ) * (M * N₂) := by simp only [Matrix.mul_assoc]
      _ = N₁ * M * N₂ := by
        rw [a1, show N₁ * (M * N₁) * (M * N₂) = N₁ * M * N₁ * M * N₂ by
          simp only [Matrix.mul_assoc], h₁.mul_mul_self']
  have e2 : N₂ = N₁ * M * N₂ := by
    calc N₂ = Mᴴ * N₂ᴴ * N₂ := by rw [b2, h₂.mul_mul_self']
      _ = N₁ * M * (Mᴴ * N₂ᴴ) * N₂ := by
        conv_lhs => rw [c1]
        simp only [Matrix.mul_assoc]
      _ = N₁ * M * N₂ := by
        rw [b2, show N₁ * M * (N₂ * M) * N₂ = N₁ * M * (N₂ * M * N₂) by
          simp only [Matrix.mul_assoc], h₂.mul_mul_self']
  rw [e1, ← e2]

section Existence

variable [DecidableEq k]

/-- The pseudo-inverse `(M* M)⁺ = U D⁺ U*` of the Hermitian matrix `M* M`. -/
noncomputable def gramPinv (M : Matrix m k 𝕂) : Matrix k k 𝕂 :=
  let hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  hH.eigenvectorUnitary.1 * diagonal (fun i ↦ ((hH.eigenvalues i : 𝕂))⁻¹) *
    star hH.eigenvectorUnitary.1

theorem exists_isMoorePenroseInv (M : Matrix m k 𝕂) : ∃ N, IsMoorePenroseInv M N := by
  set hH : (Mᴴ * M).IsHermitian := isHermitian_conjTranspose_mul_self M
  set U : Matrix k k 𝕂 := hH.eigenvectorUnitary.1
  set d : k → 𝕂 := fun i ↦ (hH.eigenvalues i : 𝕂)
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self _
  have hspec : Mᴴ * M = U * diagonal d * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rfl
  set P : Matrix k k 𝕂 := U * diagonal (fun i ↦ (d i)⁻¹) * star U
  have hPh : Pᴴ = P := by
    simp only [P, conjTranspose_mul, star_eq_conjTranspose, conjTranspose_conjTranspose,
      diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    simp [d, diagonal_apply]
  have hd : ∀ i, (d i)⁻¹ * d i * (d i)⁻¹ = (d i)⁻¹ := fun i ↦ by
    by_cases h : d i = 0 <;> simp [h]
  have hd' : ∀ i, d i * (d i)⁻¹ * d i = d i := fun i ↦ by
    by_cases h : d i = 0 <;> simp [h]
  have hdc : ∀ i, (d i)⁻¹ * d i = d i * (d i)⁻¹ := fun i ↦ mul_comm _ _
  have hd'' : ∀ i, (d i)⁻¹ * d i * d i = d i := fun i ↦ by
    by_cases h : d i = 0 <;> simp [h]
  -- `P H = H P`, `P H P = P`, `H P H = H`
  have hPH : P * (Mᴴ * M) = U * diagonal (fun i ↦ (d i)⁻¹ * d i) * star U := by
    rw [hspec]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
  have hHP : (Mᴴ * M) * P = U * diagonal (fun i ↦ (d i)⁻¹ * d i) * star U := by
    rw [hspec]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    simp only [hdc]
  have hPHP : P * (Mᴴ * M) * P = P := by
    rw [hPH]
    simp only [P, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    simp only [hd]
  have hHPH : (Mᴴ * M) * P * (Mᴴ * M) = Mᴴ * M := by
    rw [hHP, hspec]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal _),
      diagonal_mul_diagonal]
    simp only [hd'']
  -- `M P M* M = M`
  have hMPH : M * (P * (Mᴴ * M)) = M := by
    have hR : (M - M * (P * (Mᴴ * M)))ᴴ * (M - M * (P * (Mᴴ * M))) = 0 := by
      have hQh : (P * (Mᴴ * M))ᴴ = (Mᴴ * M) * P := by
        rw [conjTranspose_mul, hPh, conjTranspose_mul, conjTranspose_conjTranspose]
      rw [conjTranspose_sub, conjTranspose_mul, hQh]
      have hHPH' : Mᴴ * (M * (P * (Mᴴ * M))) = Mᴴ * M := by
        simpa only [Matrix.mul_assoc] using hHPH
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hHPH', sub_self]
    have := conjTranspose_mul_self_eq_zero.mp hR
    exact (sub_eq_zero.mp this).symm
  refine ⟨P * Mᴴ, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, hMPH]
  · calc P * Mᴴ * M * (P * Mᴴ) = (P * (Mᴴ * M) * P) * Mᴴ := by simp only [Matrix.mul_assoc]
      _ = P * Mᴴ := by rw [hPHP]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPh,
      Matrix.mul_assoc]
  · rw [IsHermitian, Matrix.mul_assoc, conjTranspose_mul, hPh, conjTranspose_mul,
      conjTranspose_conjTranspose, hHP, ← hPH]

end Existence

/-- **Definition 7.36.** The Moore–Penrose inverse `M†`. -/
noncomputable def pinv [DecidableEq k] (M : Matrix m k 𝕂) : Matrix k m 𝕂 :=
  (exists_isMoorePenroseInv M).choose

@[inherit_doc] postfix:max "†" => pinv

section Pinv

variable [DecidableEq k] [DecidableEq m]

theorem isMoorePenroseInv_pinv (M : Matrix m k 𝕂) : IsMoorePenroseInv M M† :=
  (exists_isMoorePenroseInv M).choose_spec

theorem pinv_eq {M : Matrix m k 𝕂} {N : Matrix k m 𝕂} (h : IsMoorePenroseInv M N) : M† = N :=
  (isMoorePenroseInv_pinv M).unique h

theorem mul_pinv_mul (M : Matrix m k 𝕂) : M * M† * M = M := (isMoorePenroseInv_pinv M).1

theorem pinv_mul_pinv (M : Matrix m k 𝕂) : M† * M * M† = M† := (isMoorePenroseInv_pinv M).2

theorem isHermitian_mul_pinv (M : Matrix m k 𝕂) : (M * M†).IsHermitian :=
  (isMoorePenroseInv_pinv M).3

theorem isHermitian_pinv_mul (M : Matrix m k 𝕂) : (M† * M).IsHermitian :=
  (isMoorePenroseInv_pinv M).4

/-- `(M*)† = (M†)*`. -/
theorem pinv_conjTranspose (M : Matrix m k 𝕂) : (Mᴴ)† = (M†)ᴴ := by
  refine pinv_eq ⟨?_, ?_, ?_, ?_⟩
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, mul_pinv_mul]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc, pinv_mul_pinv]
  · rw [← conjTranspose_mul]; exact (isHermitian_pinv_mul M).conjTranspose
  · rw [← conjTranspose_mul]; exact (isHermitian_mul_pinv M).conjTranspose

/-- For invertible `M`, `M† = M⁻¹`. -/
theorem pinv_eq_inv {M : Matrix k k 𝕂} (hM : IsUnit M) : M† = M⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine pinv_eq ⟨?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  · rw [Matrix.mul_nonsing_inv _ hd]; exact isHermitian_one
  · rw [Matrix.nonsing_inv_mul _ hd]; exact isHermitian_one

/-- `M† M M* = M*`. -/
theorem pinv_mul_mul_conjTranspose (M : Matrix m k 𝕂) : M† * M * Mᴴ = Mᴴ :=
  calc M† * M * Mᴴ = (M† * M)ᴴ * Mᴴ := by rw [(isHermitian_pinv_mul M).eq]
    _ = (M * (M† * M))ᴴ := by rw [conjTranspose_mul M]
    _ = Mᴴ := by rw [← Matrix.mul_assoc, mul_pinv_mul]

/-- `M* M M† = M*`. -/
theorem conjTranspose_mul_mul_pinv (M : Matrix m k 𝕂) : Mᴴ * (M * M†) = Mᴴ :=
  calc Mᴴ * (M * M†) = Mᴴ * (M * M†)ᴴ := by rw [(isHermitian_mul_pinv M).eq]
    _ = (M * M† * M)ᴴ := by rw [conjTranspose_mul (M * M†)]
    _ = Mᴴ := by rw [mul_pinv_mul]

/-- **Lemma 7.37.** `Ker V ⊆ Ker W` iff `W = W V† V`. -/
theorem ker_subset_iff_eq_mul_pinv_mul (V : Matrix m k 𝕂) (W : Matrix p k 𝕂) :
    (∀ x, V *ᵥ x = 0 → W *ᵥ x = 0) ↔ W = W * V† * V := by
  constructor
  · intro h
    rw [ext_iff_mulVec]
    intro x
    have hx : V *ᵥ (x - (V† * V) *ᵥ x) = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, mul_pinv_mul, sub_self]
    have := h _ hx
    rw [mulVec_sub, mulVec_mulVec, sub_eq_zero] at this
    rw [this, Matrix.mul_assoc]
  · intro h x hx
    rw [h, ← mulVec_mulVec, hx, mulVec_zero]

/-- **Exercise 7.38.** `W = W V† V` iff `W† = V† V W†`. -/
theorem eq_mul_pinv_mul_iff [DecidableEq p] (V : Matrix m k 𝕂) (W : Matrix p k 𝕂) :
    W = W * V† * V ↔ W† = V† * V * W† := by
  have hP : (V† * V)ᴴ = V† * V := isHermitian_pinv_mul V
  have hWW : (W† * W)ᴴ = W† * W := isHermitian_pinv_mul W
  have hWW' : (W * W†)ᴴ = W * W† := isHermitian_mul_pinv W
  have hWW'' : W = W * Wᴴ * (W†)ᴴ := by
    rw [Matrix.mul_assoc, ← conjTranspose_mul, hWW, ← Matrix.mul_assoc, mul_pinv_mul]
  have h1 : W† = Wᴴ * (W†)ᴴ * W† := by
    rw [← conjTranspose_mul, hWW, pinv_mul_pinv]
  constructor
  · intro h
    have h2 : Wᴴ = V† * V * Wᴴ := by
      conv_lhs => rw [h]
      rw [Matrix.mul_assoc, conjTranspose_mul, hP]
    calc W† = Wᴴ * (W†)ᴴ * W† := h1
      _ = V† * V * Wᴴ * (W†)ᴴ * W† := by rw [← h2]
      _ = V† * V * W† := by
        rw [show V† * V * Wᴴ * (W†)ᴴ * W† = V† * V * (Wᴴ * (W†)ᴴ * W†) by
          simp only [Matrix.mul_assoc], ← h1]
  · intro h
    calc W = W * Wᴴ * (W†)ᴴ := hWW''
      _ = W * Wᴴ * (V† * V * W†)ᴴ := by rw [← h]
      _ = W * Wᴴ * (W†)ᴴ * (V† * V) := by
        rw [conjTranspose_mul, hP]; simp only [Matrix.mul_assoc]
      _ = W * V† * V := by rw [← hWW'', Matrix.mul_assoc]

/-- The book's use of Lemma 7.37 in Theorem 7.47: if `Ker X^σ ⊆ Ker X`, then
`X (X^σ)† X^σ = X`. -/
theorem mul_pinv_mul_of_ker_subset {X Y : Matrix m k 𝕂} (h : ∀ x, Y *ᵥ x = 0 → X *ᵥ x = 0) :
    X * Y† * Y = X :=
  ((ker_subset_iff_eq_mul_pinv_mul Y X).mp h).symm

/-- The book's use of Lemma 7.37 in Theorem 7.47, transposed: if `Ker Y* ⊆ Ker B*`, then
`Y Y† B = B`. -/
theorem mul_pinv_mul_of_ker_conjTranspose_subset {Y : Matrix m k 𝕂} {B : Matrix m p 𝕂}
    (h : ∀ x, Yᴴ *ᵥ x = 0 → Bᴴ *ᵥ x = 0) : Y * Y† * B = B := by
  have h1 := (ker_subset_iff_eq_mul_pinv_mul Yᴴ Bᴴ).mp h
  calc Y * Y† * B = (Bᴴ * (Yᴴ)† * Yᴴ)ᴴ := by
        rw [pinv_conjTranspose]
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    _ = B := by rw [← h1, conjTranspose_conjTranspose]

/-- If `G` is invertible, then `Y (G Y)† G Y = Y`. -/
theorem mul_pinv_mul_of_isUnit {G : Matrix m m 𝕂} (hG : IsUnit G) (Y : Matrix m k 𝕂) :
    Y * (G * Y)† * (G * Y) = Y := by
  have hd := (Matrix.isUnit_iff_isUnit_det G).mp hG
  calc Y * (G * Y)† * (G * Y) = G⁻¹ * ((G * Y) * (G * Y)† * (G * Y)) := by
        simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = Y := by rw [mul_pinv_mul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

end Pinv

end TimeScale.Symplectic
