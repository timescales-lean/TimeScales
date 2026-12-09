/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Systems.Matrix.Exponential
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Symplectic and Hamiltonian matrices (Bohner & Peterson, §7.1, matrix algebra)

Matrices have entries in `𝕂` (`ℝ` or `ℂ`, an `RCLike` field), `A*` is the conjugate
transpose `Aᴴ`, and `2n × 2n`-matrices are indexed by `n ⊕ n`, so that
`fromBlocks A B C D` is the block matrix `(A B; C D)`.

## Main definitions

* `TimeScale.Symplectic.Jmat n 𝕂`: the matrix `𝒥 = (0 I; -I 0)`.
* `TimeScale.Symplectic.Mmat n 𝕂`: the matrix `ℳ = (0 0; I 0)` of Definition 7.15.
* `TimeScale.Symplectic.IsSymplectic`, `TimeScale.Symplectic.IsHamiltonian` (Definition 7.1).
* `TimeScale.Symplectic.IsSymplecticWrt μ S`: the pointwise condition (7.1),
  `S* 𝒥 + 𝒥 S + μ S* 𝒥 S = 0`.
* `TimeScale.Symplectic.IsHamiltonianWrt μ H`: the pointwise condition (7.4).
* `TimeScale.Symplectic.toSymplectic μ H = (I - μ H ℳ* ℳ)⁻¹ H` ((7.6)) and
  `TimeScale.Symplectic.toHamiltonian μ S = S (I + μ ℳ* ℳ S)⁻¹` (Theorem 7.17).

## Main statements

* `TimeScale.Symplectic.isSymplectic_fin_two_iff` (Exercise 7.2).
* `TimeScale.Symplectic.isSymplectic_fromBlocks_iff`,
  `TimeScale.Symplectic.isHamiltonian_fromBlocks_iff` (Lemma 7.3).
* `TimeScale.Symplectic.exercise_7_4` (Exercise 7.4).
* `TimeScale.Symplectic.isSymplectic_fromBlocks_iff_inv` (Lemma 7.5) and
  `TimeScale.Symplectic.isSymplectic_fromBlocks_iff'` (Remark 7.6).
* `TimeScale.Symplectic.isSymplecticWrt_zero_iff`, `TimeScale.Symplectic.isSymplecticWrt_one_iff`
  (Example 7.8), `TimeScale.Symplectic.IsSymplecticWrt.isSymplectic_one_add` (Lemma 7.9),
  `TimeScale.Symplectic.exercise_7_10` (Exercise 7.10),
  `TimeScale.Symplectic.IsSymplecticWrt.isUnit_one_add` (Theorem 7.11, pointwise),
  `TimeScale.Symplectic.isSymplecticWrt_fromBlocks_iff` (Theorem 7.13, pointwise).
* `TimeScale.Symplectic.isHamiltonianWrt_fromBlocks_iff` (Remark 7.16),
  `TimeScale.Symplectic.hamiltonianToSymplectic_fromBlocks` (Example 7.21),
  `TimeScale.Symplectic.IsHamiltonianWrt.isSymplecticWrt` (Theorem 7.17 and Exercise 7.18),
  `TimeScale.Symplectic.hamiltonian_eq_iff` (Theorem 7.17, the systems),
  `TimeScale.Symplectic.IsSymplecticWrt.isHamiltonianWrt` (Theorem 7.17, converse).

## Implementation notes

The book's `M` of Definition 7.15 is called `ℳ` (`Mmat`) here; its blocks were lost in the
text extract and were rebuilt from Remark 7.16: `ℳ* ℳ = (I 0; 0 0)` and `ℳ ℳ* = (0 0; 0 I)`
force `ℳ = (0 0; I 0)` (up to the irrelevant choice of unitary factors).

Mathlib's `Matrix.J` is `(0 -I; I 0)` and is used with transposes; we keep the book's sign and
conjugate transposes.
-/

@[expose] public section

open Matrix

namespace TimeScale.Symplectic

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The matrices `𝒥` and `ℳ` -/

/-- The `2n × 2n` matrix `𝒥 = (0 I; -I 0)`. -/
def Jmat (n 𝕂 : Type*) [DecidableEq n] [RCLike 𝕂] : Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  fromBlocks 0 1 (-1) 0

/-- The `2n × 2n` matrix `ℳ = (0 0; I 0)` of Definition 7.15. -/
def Mmat (n 𝕂 : Type*) [DecidableEq n] [RCLike 𝕂] : Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  fromBlocks 0 0 1 0

theorem Jmat_conjTranspose : (Jmat n 𝕂)ᴴ = -Jmat n 𝕂 := by
  simp [Jmat, fromBlocks_conjTranspose, fromBlocks_neg]

theorem Jmat_mul_Jmat : Jmat n 𝕂 * Jmat n 𝕂 = -1 := by
  simp [Jmat, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg]

theorem Jmat_conjTranspose_mul_Jmat : (Jmat n 𝕂)ᴴ * Jmat n 𝕂 = 1 := by
  rw [Jmat_conjTranspose, Matrix.neg_mul, Jmat_mul_Jmat, neg_neg]

theorem Jmat_mul_Jmat_conjTranspose : Jmat n 𝕂 * (Jmat n 𝕂)ᴴ = 1 := by
  rw [Jmat_conjTranspose, Matrix.mul_neg, Jmat_mul_Jmat, neg_neg]

theorem isUnit_Jmat : IsUnit (Jmat n 𝕂) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_right_inverse Jmat_mul_Jmat_conjTranspose)

theorem Jmat_inv : (Jmat n 𝕂)⁻¹ = (Jmat n 𝕂)ᴴ :=
  Matrix.inv_eq_right_inv Jmat_mul_Jmat_conjTranspose

theorem Mmat_conjTranspose_mul_Mmat : (Mmat n 𝕂)ᴴ * Mmat n 𝕂 = fromBlocks 1 0 0 0 := by
  simp [Mmat, fromBlocks_conjTranspose, fromBlocks_multiply]

theorem Mmat_mul_Mmat_conjTranspose : Mmat n 𝕂 * (Mmat n 𝕂)ᴴ = fromBlocks 0 0 0 1 := by
  simp [Mmat, fromBlocks_conjTranspose, fromBlocks_multiply]

/-- `ℳ* ℳ + ℳ ℳ* = I`. -/
theorem Mmat_add : (Mmat n 𝕂)ᴴ * Mmat n 𝕂 + Mmat n 𝕂 * (Mmat n 𝕂)ᴴ = 1 := by
  rw [Mmat_conjTranspose_mul_Mmat, Mmat_mul_Mmat_conjTranspose, fromBlocks_add, ← fromBlocks_one]
  simp

/-- The block form of `Z₁* 𝒥 Z₂` for `Z₁ = (A; C)`, `Z₂ = (B; D)`. -/
theorem fromRows_conjTranspose_mul_Jmat_mul {m p : Type*} (A : Matrix n m 𝕂) (C : Matrix n m 𝕂)
    (B : Matrix n p 𝕂) (D : Matrix n p 𝕂) :
    (fromRows A C)ᴴ * Jmat n 𝕂 * fromRows B D = Aᴴ * D - Cᴴ * B := by
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Jmat, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]
  simp [sub_eq_add_neg]
  abel

/-- The block form of `S* 𝒥 S` (proof of Lemma 7.3). -/
theorem fromBlocks_conjTranspose_mul_Jmat_mul (A B C D : Matrix n n 𝕂) :
    (fromBlocks A B C D)ᴴ * Jmat n 𝕂 * fromBlocks A B C D =
      fromBlocks (Aᴴ * C - Cᴴ * A) (Aᴴ * D - Cᴴ * B) (Bᴴ * C - Dᴴ * A) (Bᴴ * D - Dᴴ * B) := by
  simp only [Jmat, fromBlocks_conjTranspose, fromBlocks_multiply]
  congr 1 <;> simp [sub_eq_add_neg, add_comm]

/-! ### Symplectic and Hamiltonian matrices -/

/-- **Definition 7.1 (i).** `A` is symplectic if `A* 𝒥 A = 𝒥`. -/
def IsSymplectic (A : Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop :=
  Aᴴ * Jmat n 𝕂 * A = Jmat n 𝕂

/-- **Definition 7.1 (ii).** `A` is Hamiltonian if `A* 𝒥 + 𝒥 A = 0`. -/
def IsHamiltonian (A : Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop :=
  Aᴴ * Jmat n 𝕂 + Jmat n 𝕂 * A = 0

/-- `A` is Hamiltonian iff `A* 𝒥` is Hermitian (the note after Exercise 7.2). -/
theorem isHamiltonian_iff_isHermitian (A : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    IsHamiltonian A ↔ (Aᴴ * Jmat n 𝕂).IsHermitian := by
  rw [IsHamiltonian, IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose,
    Jmat_conjTranspose, Matrix.neg_mul, neg_eq_iff_add_eq_zero, add_comm]

/-- **Lemma 7.3 (i).** `(A B; C D)` is symplectic iff `A* C` and `B* D` are Hermitian and
`A* D - C* B = I`. -/
theorem isSymplectic_fromBlocks_iff (A B C D : Matrix n n 𝕂) :
    IsSymplectic (fromBlocks A B C D) ↔
      (Aᴴ * C).IsHermitian ∧ (Bᴴ * D).IsHermitian ∧ Aᴴ * D - Cᴴ * B = 1 := by
  rw [IsSymplectic, fromBlocks_conjTranspose_mul_Jmat_mul, Jmat, fromBlocks_inj]
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    exact ⟨(sub_eq_zero.mp h1).symm, (sub_eq_zero.mp h4).symm, h2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [h1, sub_self], h3, ?_, by rw [h2, sub_self]⟩
    have := congrArg conjTranspose h3
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
      conjTranspose_one] at this
    rw [← this]; abel

/-- **Lemma 7.3 (ii).** `(A B; C D)` is Hamiltonian iff `B` and `C` are Hermitian and
`D = -A*`. -/
theorem isHamiltonian_fromBlocks_iff (A B C D : Matrix n n 𝕂) :
    IsHamiltonian (fromBlocks A B C D) ↔ B.IsHermitian ∧ C.IsHermitian ∧ D = -Aᴴ := by
  simp only [IsHamiltonian, Jmat, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_add,
    IsHermitian]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.neg_mul, ← fromBlocks_zero, fromBlocks_inj]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_eq_zero, ← h4]; abel
    · rw [← sub_eq_zero, ← neg_eq_zero, ← h1]; abel
    · rw [← sub_eq_zero, sub_neg_eq_add, add_comm, h2]
  · rintro ⟨hB, hC, rfl⟩
    refine ⟨by rw [hC]; abel, by abel, ?_, by rw [hB]; abel⟩
    simp

/-- A symplectic matrix is invertible, with `A⁻¹ = -𝒥 A* 𝒥`. -/
theorem IsSymplectic.inv_mul {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (h : IsSymplectic A) :
    (-(Jmat n 𝕂 * Aᴴ * Jmat n 𝕂)) * A = 1 := by
  rw [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, h, Jmat_mul_Jmat,
    neg_neg]

theorem IsSymplectic.isUnit {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (h : IsSymplectic A) : IsUnit A :=
  (Matrix.isUnit_det_of_left_inverse h.inv_mul).elim fun _ _ ↦ by
    exact (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_left_inverse h.inv_mul)

theorem IsSymplectic.inv_eq {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (h : IsSymplectic A) :
    A⁻¹ = -(Jmat n 𝕂 * Aᴴ * Jmat n 𝕂) :=
  Matrix.inv_eq_left_inv h.inv_mul

/-- **Lemma 7.5.** `(A B; C D)` is symplectic iff it is invertible with inverse
`(D* -B*; -C* A*)`. -/
theorem isSymplectic_fromBlocks_iff_inv (A B C D : Matrix n n 𝕂) :
    IsSymplectic (fromBlocks A B C D) ↔
      fromBlocks Dᴴ (-Bᴴ) (-Cᴴ) Aᴴ * fromBlocks A B C D = 1 := by
  rw [isSymplectic_fromBlocks_iff, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj]
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.neg_mul]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg conjTranspose h3
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
        conjTranspose_one] at this
      rw [← this]; abel
    · rw [h2]; abel
    · rw [h1]; abel
    · rw [← h3]; abel
  · rintro ⟨-, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_eq_zero, ← neg_eq_zero, ← h3]; abel
    · rw [← sub_eq_zero, ← h2]; abel
    · rw [← h4]; abel

/-- **Lemma 7.5**, invertibility. -/
theorem IsSymplectic.fromBlocks_inv {A B C D : Matrix n n 𝕂}
    (h : IsSymplectic (fromBlocks A B C D)) :
    IsUnit (fromBlocks A B C D) ∧ (fromBlocks A B C D)⁻¹ = fromBlocks Dᴴ (-Bᴴ) (-Cᴴ) Aᴴ :=
  ⟨h.isUnit, Matrix.inv_eq_left_inv ((isSymplectic_fromBlocks_iff_inv A B C D).mp h)⟩

/-- A symplectic matrix also satisfies `A 𝒥 A* = 𝒥`. -/
theorem IsSymplectic.mul_Jmat_mul_conjTranspose {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (h : IsSymplectic A) : A * Jmat n 𝕂 * Aᴴ = Jmat n 𝕂 := by
  have h1 := h.inv_mul
  have h2 : A * (-(Jmat n 𝕂 * Aᴴ * Jmat n 𝕂)) = 1 := mul_eq_one_comm.mp h1
  have h3 : -(A * Jmat n 𝕂 * Aᴴ * Jmat n 𝕂) = 1 := by
    rw [← h2]; simp only [Matrix.mul_neg, Matrix.mul_assoc]
  calc A * Jmat n 𝕂 * Aᴴ = -(A * Jmat n 𝕂 * Aᴴ * Jmat n 𝕂) * Jmat n 𝕂 := by
        rw [Matrix.neg_mul, Matrix.mul_assoc _ (Jmat n 𝕂) (Jmat n 𝕂), Jmat_mul_Jmat,
          Matrix.mul_neg, Matrix.mul_one, neg_neg]
    _ = Jmat n 𝕂 := by rw [h3, Matrix.one_mul]

/-- The conjugate transpose of a symplectic matrix is symplectic. -/
theorem IsSymplectic.conjTranspose {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (h : IsSymplectic A) :
    IsSymplectic Aᴴ := by
  rw [IsSymplectic, conjTranspose_conjTranspose]
  exact h.mul_Jmat_mul_conjTranspose

theorem isSymplectic_conjTranspose_iff {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} :
    IsSymplectic Aᴴ ↔ IsSymplectic A :=
  ⟨fun h ↦ by simpa using h.conjTranspose, IsSymplectic.conjTranspose⟩

theorem IsSymplectic.mul {A B : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (hA : IsSymplectic A)
    (hB : IsSymplectic B) : IsSymplectic (A * B) := by
  rw [IsSymplectic, conjTranspose_mul]
  calc Bᴴ * Aᴴ * Jmat n 𝕂 * (A * B) = Bᴴ * (Aᴴ * Jmat n 𝕂 * A) * B := by
        simp only [Matrix.mul_assoc]
    _ = Jmat n 𝕂 := by rw [hA, hB]

theorem isSymplectic_one : IsSymplectic (1 : Matrix (n ⊕ n) (n ⊕ n) 𝕂) := by
  simp [IsSymplectic]

theorem isSymplectic_Jmat : IsSymplectic (Jmat n 𝕂) := by
  rw [IsSymplectic, Jmat_conjTranspose_mul_Jmat, Matrix.one_mul]

/-- The inverse of a symplectic matrix is symplectic. -/
theorem IsSymplectic.inv {A : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (h : IsSymplectic A) :
    IsSymplectic A⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp h.isUnit
  rw [IsSymplectic, conjTranspose_nonsing_inv]
  calc (Aᴴ)⁻¹ * Jmat n 𝕂 * A⁻¹ = (Aᴴ)⁻¹ * (Aᴴ * Jmat n 𝕂 * A) * A⁻¹ := by rw [h]
    _ = Jmat n 𝕂 := by
      have hu' : IsUnit Aᴴ.det := by rw [det_conjTranspose]; exact hu.star
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu', Matrix.one_mul]

/-- **Remark 7.6.** `(A B; C D)` is symplectic iff `A B*` and `C D*` are Hermitian and
`A D* - B C* = I`. -/
theorem isSymplectic_fromBlocks_iff' (A B C D : Matrix n n 𝕂) :
    IsSymplectic (fromBlocks A B C D) ↔
      (A * Bᴴ).IsHermitian ∧ (C * Dᴴ).IsHermitian ∧ A * Dᴴ - B * Cᴴ = 1 := by
  rw [← isSymplectic_conjTranspose_iff, fromBlocks_conjTranspose, isSymplectic_fromBlocks_iff]
  simp only [conjTranspose_conjTranspose]

/-! ### Exercises 7.2 and 7.4 -/

/-- **Exercise 7.2.** A real `2 × 2`-matrix is symplectic iff its determinant is `1`. -/
theorem isSymplectic_fin_two_iff (A : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) :
    IsSymplectic A ↔ A.det = 1 := by
  rw [← fromBlocks_toBlocks A, isSymplectic_fromBlocks_iff]
  set a := A.toBlocks₁₁; set b := A.toBlocks₁₂; set c := A.toBlocks₂₁; set d := A.toBlocks₂₂
  have hdet : (fromBlocks a b c d).det = a () () * d () () - b () () * c () () := by
    rw [Matrix.det_apply]
    rw [show (Finset.univ : Finset (Equiv.Perm (Unit ⊕ Unit))) =
      {1, Equiv.swap (Sum.inl ()) (Sum.inr ())} from by
        ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases h : σ (Sum.inl ()) with ⟨⟩ | ⟨⟩
        · left; ext x
          rcases x with ⟨⟩ | ⟨⟩
          · simp [h]
          · have : σ (Sum.inr ()) ≠ Sum.inl () := fun h' ↦ by
              have := σ.injective (h.trans h'.symm); simp at this
            rcases h'' : σ (Sum.inr ()) with ⟨⟩ | ⟨⟩
            · exact absurd h'' this
            · simp
        · right; ext x
          rcases x with ⟨⟩ | ⟨⟩
          · simp [h]
          · have : σ (Sum.inr ()) ≠ Sum.inr () := fun h' ↦ by
              have := σ.injective (h.trans h'.symm); simp at this
            rcases h'' : σ (Sum.inr ()) with ⟨⟩ | ⟨⟩
            · simp
            · exact absurd h'' this]
    rw [Finset.sum_pair (by
      intro h; have := congrArg (fun σ : Equiv.Perm (Unit ⊕ Unit) ↦ σ (Sum.inl ())) h
      simp at this)]
    simp
    ring
  rw [hdet]
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
  have hcomm : ∀ x y : Matrix Unit Unit ℝ, x * y = y * x := fun x y ↦ by
    ext i j; simp [Matrix.mul_apply, mul_comm]
  have htr : ∀ x : Matrix Unit Unit ℝ, xᴴ = x := fun x ↦ by ext i j; simp [Subsingleton.elim i j]
  simp only [htr, hcomm c a, hcomm d b, true_and]
  constructor
  · intro h
    have := congrFun (congrFun h ()) ()
    simp [Matrix.mul_apply, Matrix.sub_apply] at this
    linarith
  · intro h
    ext i j
    simp [Subsingleton.elim i (), Subsingleton.elim j (), Matrix.mul_apply]
    linarith

/-- **Exercise 7.4.** The matrix `(2 0 2 0; 0 1 0 2; 3 0 a b; 0 3 c d)` is symplectic iff
`a = 7/2`, `b = c = 0` and `d = 7`. -/
theorem exercise_7_4 (a b c d : ℝ) :
    IsSymplectic (fromBlocks !![2, 0; 0, 1] !![2, 0; 0, 2] !![3, 0; 0, 3] !![a, b; c, d]) ↔
      a = 7 / 2 ∧ b = 0 ∧ c = 0 ∧ d = 7 := by
  rw [isSymplectic_fromBlocks_iff]
  simp only [IsHermitian, ← Matrix.ext_iff, Fin.forall_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    norm_num

/-! ### Symplecticity with respect to a graininess -/

/-- **(7.1), pointwise.** `S` is symplectic with respect to the graininess `μ`:
`S* 𝒥 + 𝒥 S + μ S* 𝒥 S = 0`. -/
def IsSymplecticWrt (μ : ℝ) (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop :=
  Sᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S + μ • (Sᴴ * Jmat n 𝕂 * S) = 0

/-- The identity `(I + μS)* 𝒥 (I + μS) = 𝒥 + μ (S* 𝒥 + 𝒥 S + μ S* 𝒥 S)`. -/
theorem one_add_smul_conjTranspose_mul_Jmat_mul (μ : ℝ) (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    (1 + μ • S)ᴴ * Jmat n 𝕂 * (1 + μ • S) =
      Jmat n 𝕂 + μ • (Sᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S + μ • (Sᴴ * Jmat n 𝕂 * S)) := by
  rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial]
  noncomm_ring; module

/-- **Lemma 7.9 (pointwise).** If `S` is symplectic with respect to `μ`, then `I + μS` is
symplectic. -/
theorem IsSymplecticWrt.isSymplectic_one_add {μ : ℝ} {S : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (h : IsSymplecticWrt μ S) : IsSymplectic (1 + μ • S) := by
  rw [IsSymplectic, one_add_smul_conjTranspose_mul_Jmat_mul, show _ + _ = (0 : Matrix _ _ 𝕂)
    from h, smul_zero, add_zero]

/-- For `μ ≠ 0`, `S` is symplectic with respect to `μ` iff `I + μS` is symplectic. -/
theorem isSymplecticWrt_iff_of_ne_zero {μ : ℝ} (hμ : μ ≠ 0) (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    IsSymplecticWrt μ S ↔ IsSymplectic (1 + μ • S) := by
  refine ⟨IsSymplecticWrt.isSymplectic_one_add, fun h ↦ ?_⟩
  rw [IsSymplectic, one_add_smul_conjTranspose_mul_Jmat_mul, add_eq_left, smul_eq_zero] at h
  exact h.resolve_left hμ

/-- **Example 7.8 (i).** With respect to `μ = 0` (e.g. `T = ℝ`), symplectic means Hamiltonian. -/
theorem isSymplecticWrt_zero_iff (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    IsSymplecticWrt 0 S ↔ IsHamiltonian S := by
  simp [IsSymplecticWrt, IsHamiltonian]

/-- **Example 7.8 (ii).** With respect to `μ = 1` (e.g. `T = ℤ`), `S` is symplectic iff
`I + S` is symplectic. -/
theorem isSymplecticWrt_one_iff (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    IsSymplecticWrt 1 S ↔ IsSymplectic (1 + S) := by
  rw [isSymplecticWrt_iff_of_ne_zero one_ne_zero, one_smul]

/-- **Exercise 7.10.** The converse of Lemma 7.9 fails: for `μ = 0`, `I + μ I = I` is symplectic
but `I` is not symplectic with respect to `μ`. -/
theorem exercise_7_10 :
    IsSymplectic (1 + (0 : ℝ) • (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ)) ∧
      ¬IsSymplecticWrt 0 (1 : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) ℝ) := by
  refine ⟨by simpa using isSymplectic_one, fun h ↦ ?_⟩
  have := congrFun (congrFun h (Sum.inl ())) (Sum.inr ())
  simp [Jmat] at this

/-- **Theorem 7.11 (pointwise).** If `S` is symplectic with respect to `μ`, then `I + μS` is
invertible. -/
theorem IsSymplecticWrt.isUnit_one_add {μ : ℝ} {S : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (h : IsSymplecticWrt μ S) : IsUnit (1 + μ • S) :=
  h.isSymplectic_one_add.isUnit

/-- **Theorem 7.13 (pointwise).** `(A B; C D)` is symplectic with respect to `μ` iff
`B*(I + μD)` and `C*(I + μA)` are Hermitian and `(I + μA)* D = μ C* B - A*`. -/
theorem isSymplecticWrt_fromBlocks_iff (μ : ℝ) (A B C D : Matrix n n 𝕂) :
    IsSymplecticWrt μ (fromBlocks A B C D) ↔
      (Bᴴ * (1 + μ • D)).IsHermitian ∧ (Cᴴ * (1 + μ • A)).IsHermitian ∧
        (1 + μ • A)ᴴ * D = μ • (Cᴴ * B) - Aᴴ := by
  rw [IsSymplecticWrt, fromBlocks_conjTranspose_mul_Jmat_mul]
  simp only [Jmat, fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_smul, fromBlocks_add,
    ← fromBlocks_zero, fromBlocks_inj, IsHermitian, conjTranspose_mul, conjTranspose_add,
    conjTranspose_smul, conjTranspose_one, conjTranspose_conjTranspose, star_trivial]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2, -, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← sub_eq_zero, ← neg_eq_zero, ← h4]; noncomm_ring; module
    · rw [← sub_eq_zero, ← h1]; noncomm_ring; module
    · rw [← sub_eq_zero, ← h2]; noncomm_ring; module
  · rintro ⟨h1, h2, h3⟩
    have h3' := congrArg conjTranspose h3
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
      conjTranspose_sub, conjTranspose_conjTranspose, star_trivial] at h3'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← sub_eq_zero.mpr h2]; noncomm_ring; module
    · rw [← sub_eq_zero.mpr h3]; noncomm_ring; module
    · rw [← neg_eq_zero, ← sub_eq_zero.mpr h3']; noncomm_ring; module
    · rw [← neg_eq_zero, ← sub_eq_zero.mpr h1]; noncomm_ring; module

/-! ### Hamiltonian matrices with respect to a graininess -/

/-- **(7.4), pointwise.** `H` is Hamiltonian with respect to the graininess `μ`: `H` is
Hamiltonian and `I - μ H ℳ* ℳ` is invertible. -/
def IsHamiltonianWrt (μ : ℝ) (H : Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop :=
  IsHamiltonian H ∧ IsUnit (1 - μ • (H * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)))

/-- The coefficient matrix `S = (I - μ H ℳ* ℳ)⁻¹ H` of (7.6). -/
noncomputable def toSymplectic (μ : ℝ) (H : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  (1 - μ • (H * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)))⁻¹ * H

/-- The coefficient matrix `H = S (I + μ ℳ* ℳ S)⁻¹` of Theorem 7.17. -/
noncomputable def toHamiltonian (μ : ℝ) (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) :
    Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  S * (1 + μ • ((Mmat n 𝕂)ᴴ * Mmat n 𝕂 * S))⁻¹

theorem one_sub_smul_mul_Mmat (μ : ℝ) (A B C D : Matrix n n 𝕂) :
    1 - μ • (fromBlocks A B C D * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)) =
      fromBlocks (1 - μ • A) 0 (-(μ • C)) 1 := by
  rw [Mmat_conjTranspose_mul_Mmat, fromBlocks_multiply, fromBlocks_smul,
    ]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- **Remark 7.16.** `H` is Hamiltonian with respect to `μ` iff `H = (A B; C -A*)` with `B`, `C`
Hermitian and `I - μA` invertible. -/
theorem isHamiltonianWrt_fromBlocks_iff (μ : ℝ) (A B C D : Matrix n n 𝕂) :
    IsHamiltonianWrt μ (fromBlocks A B C D) ↔
      B.IsHermitian ∧ C.IsHermitian ∧ D = -Aᴴ ∧ IsUnit (1 - μ • A) := by
  rw [IsHamiltonianWrt, isHamiltonian_fromBlocks_iff, one_sub_smul_mul_Mmat,
    Matrix.isUnit_iff_isUnit_det, det_fromBlocks_zero₁₂, det_one, mul_one,
    ← Matrix.isUnit_iff_isUnit_det]
  tauto

/-- **Example 7.21.** For `H = (A B; C -A*)` with `Λ = (I - μA)⁻¹`, the matrix
`S = (I - μ H ℳ* ℳ)⁻¹ H` of (7.6) is `(ΛA ΛB; CΛ μCΛB - A*)`. -/
theorem hamiltonianToSymplectic_fromBlocks {μ : ℝ} {A B C : Matrix n n 𝕂}
    (hA : IsUnit (1 - μ • A)) :
    toSymplectic μ (fromBlocks A B C (-Aᴴ)) =
      fromBlocks ((1 - μ • A)⁻¹ * A) ((1 - μ • A)⁻¹ * B) (C * (1 - μ • A)⁻¹)
        (μ • (C * (1 - μ • A)⁻¹ * B) - Aᴴ) := by
  set Λ := (1 - μ • A)⁻¹ with hΛ
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h1 : Λ * (1 - μ • A) = 1 := Matrix.nonsing_inv_mul _ hu
  have h2 : (1 - μ • A) * Λ = 1 := Matrix.mul_nonsing_inv _ hu
  have hinv : (fromBlocks (1 - μ • A) 0 (-(μ • C)) 1 : Matrix (n ⊕ n) (n ⊕ n) 𝕂)⁻¹ =
      fromBlocks Λ 0 (μ • (C * Λ)) 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [fromBlocks_multiply, ← fromBlocks_one]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, zero_add,
      Matrix.one_mul, h1]
    congr 1
    rw [smul_mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]; abel
  have hCΛ : C * Λ = μ • (C * Λ * A) + C := by
    refine eq_add_of_sub_eq' ?_
    calc C * Λ - μ • (C * Λ * A) = C * (Λ * (1 - μ • A)) := by noncomm_ring
      _ = C := by rw [h1, Matrix.mul_one]
  rw [toSymplectic, one_sub_smul_mul_Mmat, hinv, fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero, Matrix.one_mul]
  congr 1
  · simp only [smul_mul_assoc, Matrix.mul_assoc] at hCΛ ⊢
    exact hCΛ.symm
  · rw [smul_mul_assoc, Matrix.mul_assoc]; abel

/-- The commutation `Λ A = A Λ` for `Λ = (I - μA)⁻¹` (used in Example 7.21). -/
theorem inv_one_sub_smul_comm {μ : ℝ} {A : Matrix n n 𝕂} :
    (1 - μ • A)⁻¹ * A = A * (1 - μ • A)⁻¹ := by
  have hc : (1 - μ • A) * A = A * (1 - μ • A) := by noncomm_ring
  by_cases hu : IsUnit (1 - μ • A).det
  · calc (1 - μ • A)⁻¹ * A = (1 - μ • A)⁻¹ * (A * (1 - μ • A)) * (1 - μ • A)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = (1 - μ • A)⁻¹ * ((1 - μ • A) * A) * (1 - μ • A)⁻¹ := by rw [hc]
      _ = A * (1 - μ • A)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu, Matrix.zero_mul, Matrix.mul_zero]

/-- `I + μ Λ A = Λ` for `Λ = (I - μA)⁻¹` ((7.7)). -/
theorem one_add_smul_inv_mul {μ : ℝ} {A : Matrix n n 𝕂} (hA : IsUnit (1 - μ • A)) :
    1 + μ • ((1 - μ • A)⁻¹ * A) = (1 - μ • A)⁻¹ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  calc 1 + μ • ((1 - μ • A)⁻¹ * A) = (1 - μ • A)⁻¹ * ((1 - μ • A) + μ • A) := by
        rw [Matrix.mul_add, Matrix.nonsing_inv_mul _ hu, mul_smul_comm]
    _ = (1 - μ • A)⁻¹ := by rw [sub_add_cancel, Matrix.mul_one]

/-- **Theorem 7.17 and Exercise 7.18.** If `H` is Hamiltonian with respect to `μ`, then
`S = (I - μ H ℳ* ℳ)⁻¹ H` is symplectic with respect to `μ`. -/
theorem IsHamiltonianWrt.isSymplecticWrt {μ : ℝ} {H : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hH : IsHamiltonianWrt μ H) :
    IsSymplecticWrt μ (toSymplectic μ H) := by
  rw [← fromBlocks_toBlocks H] at hH ⊢
  obtain ⟨hB, hC, hD, hA⟩ := (isHamiltonianWrt_fromBlocks_iff _ _ _ _ _).mp hH
  set A := H.toBlocks₁₁; set B := H.toBlocks₁₂; set C := H.toBlocks₂₁
  rw [hD, hamiltonianToSymplectic_fromBlocks hA, isSymplecticWrt_fromBlocks_iff,
    one_add_smul_inv_mul hA]
  set Λ := (1 - μ • A)⁻¹ with hΛ
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hA
  have h1 : (1 - μ • A) * Λ = 1 := Matrix.mul_nonsing_inv _ hu
  have hcomm : Λ * A = A * Λ := inv_one_sub_smul_comm
  have hBh : Bᴴ = B := hB
  have hCh : Cᴴ = C := hC
  refine ⟨?_, ?_, ?_⟩
  · -- `(I + μ D̃)* B̃ = B + μ² B Λ* C Λ B` is Hermitian
    have key : (Λ * B)ᴴ * (1 + μ • (μ • (C * Λ * B) - Aᴴ)) =
        B + (μ * μ) • (B * Λᴴ * C * Λ * B) := by
      have e : Λᴴ * (1 - μ • Aᴴ) = 1 := by
        have := congrArg conjTranspose h1
        simpa [conjTranspose_mul, conjTranspose_sub, conjTranspose_smul] using this
      calc (Λ * B)ᴴ * (1 + μ • (μ • (C * Λ * B) - Aᴴ))
          = Bᴴ * (Λᴴ * (1 - μ • Aᴴ)) + (μ * μ) • (Bᴴ * Λᴴ * C * Λ * B) := by
            rw [conjTranspose_mul]; noncomm_ring; module
        _ = B + (μ * μ) • (B * Λᴴ * C * Λ * B) := by rw [e, Matrix.mul_one, hBh]
    rw [IsHermitian, key]
    simp [conjTranspose_mul, hBh, hCh, Matrix.mul_assoc]
  · rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_mul, hCh,
      Matrix.mul_assoc]
  · have hc' : Λᴴ * Aᴴ = Aᴴ * Λᴴ := by rw [← conjTranspose_mul, ← conjTranspose_mul, hcomm]
    simp only [conjTranspose_mul, hCh]
    rw [Matrix.mul_sub, mul_smul_comm, hc']
    simp only [Matrix.mul_assoc]

/-- **Theorem 7.17, the systems.** If `I - μ H ℳ* ℳ` is invertible, then for `z^σ = z + μ z^Δ`,
`z^Δ = H (ℳ* ℳ z^σ + ℳ ℳ* z)` iff `z^Δ = S z` with `S = (I - μ H ℳ* ℳ)⁻¹ H`. -/
theorem hamiltonian_eq_iff {m : Type*} [Fintype m] {μ : ℝ} {H : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hH : IsUnit (1 - μ • (H * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)))) (z z' : Matrix (n ⊕ n) m 𝕂) :
    z' = H * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂 * (z + μ • z') + Mmat n 𝕂 * (Mmat n 𝕂)ᴴ * z) ↔
      z' = toSymplectic μ H * z := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hH
  rw [toSymplectic]
  have hsum : (Mmat n 𝕂)ᴴ * Mmat n 𝕂 + Mmat n 𝕂 * (Mmat n 𝕂)ᴴ = 1 := Mmat_add
  generalize (Mmat n 𝕂)ᴴ * Mmat n 𝕂 = N at hu hsum ⊢
  generalize Mmat n 𝕂 * (Mmat n 𝕂)ᴴ = K at hsum ⊢
  rw [eq_sub_of_add_eq' hsum]
  have key : H * (N * (z + μ • z') + (1 - N) * z) = H * z + μ • (H * N * z') := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_assoc]
    abel
  rw [key]
  constructor
  · intro h
    have : (1 - μ • (H * N)) * z' = H * z := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add]; exact h
    rw [Matrix.mul_assoc, ← this, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  · intro h
    have : (1 - μ • (H * N)) * z' = H * z := by
      rw [h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
    rwa [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add] at this

/-- **Theorem 7.17, converse.** If `S` is symplectic with respect to `μ` and `I + μ ℳ* ℳ S` is
invertible, then `H = S (I + μ ℳ* ℳ S)⁻¹` is Hamiltonian with respect to `μ` and
`S = (I - μ H ℳ* ℳ)⁻¹ H`. -/
theorem IsSymplecticWrt.isHamiltonianWrt {μ : ℝ} {S : Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hS : IsSymplecticWrt μ S) (hu : IsUnit (1 + μ • ((Mmat n 𝕂)ᴴ * Mmat n 𝕂 * S))) :
    IsHamiltonianWrt μ (toHamiltonian μ S) ∧ toSymplectic μ (toHamiltonian μ S) = S := by
  have e2 : ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)ᴴ * Jmat n 𝕂 + Jmat n 𝕂 * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂) -
      Jmat n 𝕂 = 0 := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Mmat_conjTranspose_mul_Mmat, Jmat,
      fromBlocks_multiply, fromBlocks_multiply, fromBlocks_add]
    ext (i | i) (j | j) <;> simp
  unfold toSymplectic toHamiltonian IsHamiltonianWrt
  generalize (Mmat n 𝕂)ᴴ * Mmat n 𝕂 = N at hu e2 ⊢
  generalize hG : 1 + μ • (N * S) = G at hu ⊢
  have hGd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have e1 : S * G⁻¹ * G = S := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGd, Matrix.mul_one]
  have hHN : (1 - μ • (S * G⁻¹ * N)) * S = S * G⁻¹ := by
    have h' : S * G⁻¹ = S * G⁻¹ * G - μ • (S * G⁻¹ * N * S) := by
      rw [← hG]
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]
      abel
    conv_rhs => rw [h']
    rw [e1, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  have hinv : (1 - μ • (S * G⁻¹ * N)) * (1 + μ • (S * N)) = 1 := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hHN]
    abel
  have hinvd : IsUnit (1 - μ • (S * G⁻¹ * N)).det := Matrix.isUnit_det_of_right_inverse hinv
  refine ⟨⟨?_, (Matrix.isUnit_iff_isUnit_det _).mpr hinvd⟩, ?_⟩
  swap
  · have := congrArg (fun X ↦ (1 - μ • (S * G⁻¹ * N))⁻¹ * X) hHN
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hinvd, Matrix.one_mul] at this ⊢
    exact this.symm
  -- `H* 𝒥 + 𝒥 H = G⁻* (S* 𝒥 G + G* 𝒥 S) G⁻¹` and `S* 𝒥 G + G* 𝒥 S = 0`
  have key : Sᴴ * Jmat n 𝕂 * G + Gᴴ * Jmat n 𝕂 * S = 0 := by
    have e : Sᴴ * Jmat n 𝕂 * G + Gᴴ * Jmat n 𝕂 * S =
        (Sᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S + μ • (Sᴴ * Jmat n 𝕂 * S)) +
          μ • (Sᴴ * (Nᴴ * Jmat n 𝕂 + Jmat n 𝕂 * N - Jmat n 𝕂) * S) := by
      rw [← hG, conjTranspose_add, conjTranspose_one, conjTranspose_smul, star_trivial,
        conjTranspose_mul]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_sub]
      abel
    rw [e, e2, show _ + _ = (0 : Matrix _ _ 𝕂) from hS]; simp
  have hGG : (G⁻¹)ᴴ * Gᴴ = 1 := by
    rw [← conjTranspose_mul, Matrix.mul_nonsing_inv _ hGd, conjTranspose_one]
  show (S * G⁻¹)ᴴ * Jmat n 𝕂 + Jmat n 𝕂 * (S * G⁻¹) = 0
  calc (S * G⁻¹)ᴴ * Jmat n 𝕂 + Jmat n 𝕂 * (S * G⁻¹)
      = (G⁻¹)ᴴ * (Sᴴ * Jmat n 𝕂 * G + Gᴴ * Jmat n 𝕂 * S) * G⁻¹ := by
        rw [conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
        congr 1
        · simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGd, Matrix.mul_one]
        · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hGG, Matrix.one_mul,
            Matrix.mul_assoc]
    _ = 0 := by rw [key, Matrix.mul_zero, Matrix.zero_mul]

end TimeScale.Symplectic
