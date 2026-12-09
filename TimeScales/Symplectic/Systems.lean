/-
Copyright (c) 2026 John M. Davis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John M. Davis
-/
module

public import TimeScales.Symplectic.Basic
public import TimeScales.Systems.SelfAdjoint.Basic

/-!
# Symplectic and Hamiltonian dynamic systems (Bohner & Peterson, §7.1)

## Main definitions

* `TimeScale.Symplectic.IsSymplecticSys T S` (Definition 7.7): `S ∈ C_rd` is symplectic with
  respect to `T`, condition (7.1). Its solutions are those of the linear system (7.2),
  `z^Δ = S(t) z` (`TimeScale.Systems.IsVSolution T S 0` and `TimeScale.Systems.IsMSolution T S`).
* `TimeScale.Symplectic.IsHamiltonianSys T H` (Definition 7.15): condition (7.4).
* `TimeScale.Symplectic.IsHamSolution T H z`: `z` solves the linear Hamiltonian system (7.5),
  `z^Δ = H(t) [ℳ* ℳ z^σ + ℳ ℳ* z]`.

## Main statements

* `TimeScale.Symplectic.IsSymplecticSys.isSymplectic_one_add` (Lemma 7.9).
* `TimeScale.Symplectic.IsSymplecticSys.isMRegressive` (Theorem 7.11).
* `TimeScale.Symplectic.IsSymplecticSys.existsUnique_vSolution`,
  `TimeScale.Symplectic.IsSymplecticSys.existsUnique_mSolution` (Corollary 7.12).
* `TimeScale.Symplectic.isSymplecticSys_fromBlocks_iff` (Theorem 7.13).
* `TimeScale.Symplectic.IsSymplecticSys.sigma_eq` (Exercise 7.14).
* `TimeScale.Symplectic.IsHamiltonianSys.isSymplecticSys`,
  `TimeScale.Symplectic.isHamSolution_iff`, `TimeScale.Symplectic.IsSymplecticSys.isHamiltonianSys`
  (Theorem 7.17 and Exercise 7.18).
* `TimeScale.Symplectic.toSymplectic_selfAdjoint`, `TimeScale.Symplectic.isSymplecticSys_saSystem`
  (Examples 7.19 and 7.20): the system (5.18) of the self-adjoint equation (5.17) is symplectic.

## Implementation notes

As for regressivity (Definition 5.5), the pointwise condition (7.1) is imposed on `T^κ`: at a
left-scattered maximum `S` does not enter the system (7.2). Example 7.19 (Chapter 4) is the case
`n = 1` of Example 7.20, for which we use the matrix `S` of (5.18) from Chapter 5.
-/

@[expose] public section

open Set Matrix

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}

/-! ### Symplectic systems -/

/-- **Definition 7.7.** `S ∈ C_rd` is symplectic with respect to `T`:
`S* 𝒥 + 𝒥 S + μ S* 𝒥 S = 0` on `T^κ` ((7.1)). -/
structure IsSymplecticSys (T : TimeScale) (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop where
  rdContinuous : T.IsRdContinuous S
  symplectic : ∀ t ∈ T.kappa, IsSymplecticWrt (T.μ t) (S t)

variable {S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}

/-- **Lemma 7.9.** If `S` is symplectic with respect to `T`, then `I + μS` is symplectic. -/
theorem IsSymplecticSys.isSymplectic_one_add (hS : IsSymplecticSys T S) {t : ℝ}
    (ht : t ∈ T.kappa) : IsSymplectic (1 + T.μ t • S t) :=
  (hS.symplectic t ht).isSymplectic_one_add

/-- **Theorem 7.11.** A symplectic system is regressive. -/
theorem IsSymplecticSys.isMRegressive (hS : IsSymplecticSys T S) : IsMRegressive T S :=
  ⟨hS.rdContinuous, fun t ht ↦ (hS.symplectic t ht).isUnit_one_add⟩

/-- **Corollary 7.12.** The initial value problem `z^Δ = S(t) z`, `z(t₀) = z₀` has a unique
solution. -/
theorem IsSymplecticSys.existsUnique_vSolution (hS : IsSymplecticSys T S) {t₀ : ℝ}
    (ht₀ : t₀ ∈ T) (z₀ : n ⊕ n → 𝕂) :
    (∃ z, IsVSolution T S 0 z ∧ z t₀ = z₀) ∧
      ∀ y z, IsVSolution T S 0 y → y t₀ = z₀ → IsVSolution T S 0 z → z t₀ = z₀ →
        ∀ t ∈ T, y t = z t :=
  Systems.existsUnique_vSolution hS.isMRegressive (isRdContinuous_const T 0) ht₀ z₀

/-- **Corollary 7.12**, for matrix-valued solutions. -/
theorem IsSymplecticSys.existsUnique_mSolution {m : Type*} [Fintype m]
    (hS : IsSymplecticSys T S) {t₀ : ℝ} (ht₀ : t₀ ∈ T) (Z₀ : Matrix (n ⊕ n) m 𝕂) :
    (∃ Z, IsMSolution T S Z ∧ Z t₀ = Z₀) ∧
      ∀ Y Z, IsMSolution T S Y → Y t₀ = Z₀ → IsMSolution T S Z → Z t₀ = Z₀ →
        ∀ t ∈ T, Y t = Z t :=
  Systems.existsUnique_mSolution hS.isMRegressive ht₀ Z₀

/-- **Theorem 7.13.** `S = (A B; C D)` is symplectic with respect to `T` iff `S ∈ C_rd` and
(7.3) holds: `B*(I + μD)` and `C*(I + μA)` are Hermitian and `(I + μA)* D = μ C* B - A*`. -/
theorem isSymplecticSys_fromBlocks_iff {A B C D : ℝ → Matrix n n 𝕂} :
    IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) ↔
      T.IsRdContinuous (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) ∧
        ∀ t ∈ T.kappa, (B t)ᴴ * (1 + T.μ t • D t) = (1 + T.μ t • D t)ᴴ * B t ∧
          (C t)ᴴ * (1 + T.μ t • A t) = (1 + T.μ t • A t)ᴴ * C t ∧
            (1 + T.μ t • A t)ᴴ * D t = T.μ t • ((C t)ᴴ * B t) - (A t)ᴴ := by
  have key : ∀ t, IsSymplecticWrt (T.μ t) (fromBlocks (A t) (B t) (C t) (D t)) ↔
      (B t)ᴴ * (1 + T.μ t • D t) = (1 + T.μ t • D t)ᴴ * B t ∧
        (C t)ᴴ * (1 + T.μ t • A t) = (1 + T.μ t • A t)ᴴ * C t ∧
          (1 + T.μ t • A t)ᴴ * D t = T.μ t • ((C t)ᴴ * B t) - (A t)ᴴ := fun t ↦ by
    rw [isSymplecticWrt_fromBlocks_iff]
    simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1.symm, h2.symm, h3⟩⟩
  exact ⟨fun h ↦ ⟨h.1, fun t ht ↦ (key t).mp (h.2 t ht)⟩,
    fun h ↦ ⟨h.1, fun t ht ↦ (key t).mpr (h.2 t ht)⟩⟩

/-- **Exercise 7.14.** A solution of (7.2) satisfies `z^σ = (I + μS) z`. -/
theorem sigma_eq_of_isMSolution {m : Type*} [Fintype m] {Z : ℝ → Matrix (n ⊕ n) m 𝕂}
    (hZ : IsMSolution T S Z) {t : ℝ} (ht : t ∈ T.kappa) :
    Z (T.σ t) = (1 + T.μ t • S t) * Z t := by
  rw [(hZ t ht).sigma (T.kappa_subset ht), Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]

/-! ### Hamiltonian systems -/

/-- **Definition 7.15.** `H ∈ C_rd` is Hamiltonian with respect to `T`: `H(t)` is Hamiltonian
and `I - μ(t) H(t) ℳ* ℳ` is invertible on `T^κ` ((7.4)). -/
structure IsHamiltonianSys (T : TimeScale) (H : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Prop where
  rdContinuous : T.IsRdContinuous H
  hamiltonian : ∀ t ∈ T.kappa, IsHamiltonianWrt (T.μ t) (H t)

/-- **(7.5).** `Z` solves the linear Hamiltonian system `Z^Δ = H(t) [ℳ* ℳ Z^σ + ℳ ℳ* Z]`. -/
def IsHamSolution {m : Type*} [Fintype m] (T : TimeScale) (H : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂)
    (Z : ℝ → Matrix (n ⊕ n) m 𝕂) : Prop :=
  ∀ t ∈ T.kappa, HasMDerivAt T Z
    (H t * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂 * Z (T.σ t) + Mmat n 𝕂 * (Mmat n 𝕂)ᴴ * Z t)) t

/-- `t ↦ (I - μ(t) H(t) ℳ* ℳ)⁻¹` is rd-continuous. -/
theorem isRdContinuous_inv_one_sub {H : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hH : T.IsRdContinuous H)
    (hu : ∀ t ∈ T.kappa, IsUnit (1 - T.μ t • (H t * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)))) :
    T.IsRdContinuous (fun t ↦ (1 - T.μ t • (H t * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂)))⁻¹) := by
  have hreg : IsMRegressive T (fun t ↦ -(H t * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂))) :=
    ⟨(hH.mul (isRdContinuous_const T _)).neg, fun t ht ↦ by
      rw [smul_neg, ← sub_eq_add_neg]; exact hu t ht⟩
  simpa only [smul_neg, ← sub_eq_add_neg] using hreg.rdContinuous_inv

/-- **Theorem 7.17 and Exercise 7.18.** If `H` is Hamiltonian with respect to `T`, then
`S = (I - μ H ℳ* ℳ)⁻¹ H` of (7.6) is symplectic with respect to `T`. -/
theorem IsHamiltonianSys.isSymplecticSys {H : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hH : IsHamiltonianSys T H) : IsSymplecticSys T (fun t ↦ toSymplectic (T.μ t) (H t)) where
  rdContinuous :=
    (isRdContinuous_inv_one_sub hH.rdContinuous fun t ht ↦ (hH.hamiltonian t ht).2).mul
      hH.rdContinuous
  symplectic t ht := (hH.hamiltonian t ht).isSymplecticWrt

/-- **Theorem 7.17.** If `I - μ H ℳ* ℳ` is invertible on `T^κ`, then the solutions of the
Hamiltonian system (7.5) are those of the system (7.2) with `S = (I - μ H ℳ* ℳ)⁻¹ H`. -/
theorem isHamSolution_iff {m : Type*} [Fintype m] {H : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂}
    (hu : ∀ t ∈ T.kappa, IsUnit (1 - T.μ t • (H t * ((Mmat n 𝕂)ᴴ * Mmat n 𝕂))))
    {Z : ℝ → Matrix (n ⊕ n) m 𝕂} :
    IsHamSolution T H Z ↔ IsMSolution T (fun t ↦ toSymplectic (T.μ t) (H t)) Z := by
  refine forall₂_congr fun t ht ↦ ?_
  constructor
  · intro h
    have hσ := h.sigma (T.kappa_subset ht)
    have heq := (hamiltonian_eq_iff (hu t ht) (Z t) _).mp (by rw [← hσ])
    rwa [heq] at h
  · intro h
    have hσ := h.sigma (T.kappa_subset ht)
    have heq := (hamiltonian_eq_iff (hu t ht) (Z t) (toSymplectic (T.μ t) (H t) * Z t)).mpr rfl
    rw [← hσ] at heq
    rw [← heq]
    exact h

/-- **Theorem 7.17, converse.** If `S` is symplectic with respect to `T` and `I + μ ℳ* ℳ S` is
invertible on `T^κ`, then `H = S (I + μ ℳ* ℳ S)⁻¹` is Hamiltonian with respect to `T`, and
`S = (I - μ H ℳ* ℳ)⁻¹ H` on `T^κ`. -/
theorem IsSymplecticSys.isHamiltonianSys (hS : IsSymplecticSys T S)
    (hu : ∀ t ∈ T.kappa, IsUnit (1 + T.μ t • ((Mmat n 𝕂)ᴴ * Mmat n 𝕂 * S t))) :
    IsHamiltonianSys T (fun t ↦ toHamiltonian (T.μ t) (S t)) ∧
      ∀ t ∈ T.kappa, toSymplectic (T.μ t) (toHamiltonian (T.μ t) (S t)) = S t := by
  have hreg : IsMRegressive T (fun t ↦ (Mmat n 𝕂)ᴴ * Mmat n 𝕂 * S t) :=
    ⟨(isRdContinuous_const T _).mul hS.rdContinuous, hu⟩
  refine ⟨⟨hS.rdContinuous.mul hreg.rdContinuous_inv, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · exact ((hS.symplectic t ht).isHamiltonianWrt (hu t ht)).1
  · exact ((hS.symplectic t ht).isHamiltonianWrt (hu t ht)).2

/-! ### Examples 7.19 and 7.20 -/

/-- **Examples 7.19 and 7.20.** For Hermitian `P`, `Q` with `P` invertible,
`H = (0 P⁻¹; -Q 0)` is Hamiltonian with respect to any `μ`. -/
theorem isHamiltonianWrt_selfAdjoint (μ : ℝ) {P Q : Matrix n n 𝕂} (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) : IsHamiltonianWrt μ (fromBlocks 0 P⁻¹ (-Q) 0) := by
  rw [isHamiltonianWrt_fromBlocks_iff]
  refine ⟨hP.inv, hQ.neg, by simp, by simp⟩

/-- **Examples 7.19 and 7.20.** `S = (I - μ H ℳ* ℳ)⁻¹ H = (0 P⁻¹; -Q -μ Q P⁻¹)`. -/
theorem toSymplectic_selfAdjoint (μ : ℝ) (P Q : Matrix n n 𝕂) :
    toSymplectic μ (fromBlocks 0 P⁻¹ (-Q) 0) = fromBlocks 0 P⁻¹ (-Q) (-(μ • (Q * P⁻¹))) := by
  have h := hamiltonianToSymplectic_fromBlocks (μ := μ) (A := (0 : Matrix n n 𝕂)) (B := P⁻¹)
    (C := -Q) (by simp)
  simpa [smul_neg] using h

/-- **Example 7.20.** The first order system (5.18) of the self-adjoint matrix equation (5.17) is
a symplectic (indeed Hamiltonian) system. -/
theorem isSymplecticSys_saSystem {P Q : ℝ → Matrix n n 𝕂} (hyp : SAHyp T P Q) :
    IsSymplecticSys T (saSystem T P Q) where
  rdContinuous := isRdContinuous_saSystem hyp
  symplectic t ht := by
    rw [saSystem, ← toSymplectic_selfAdjoint]
    exact (isHamiltonianWrt_selfAdjoint _ (hyp.hermitian_P t (T.kappa_subset ht))
      (hyp.hermitian_Q t (T.kappa_subset ht))).isSymplecticWrt

/-- **Example 7.19.** The Sturm–Liouville equation (4.1) `(p y^Δ)^Δ + q y^σ = 0` gives the
symplectic system `S = (0 1/p; -q -μq/p)`: the case `n = 1` of Example 7.20. -/
theorem isSymplecticSys_saSystem_unit {p q : ℝ → Matrix Unit Unit 𝕂} (hyp : SAHyp T p q) :
    IsSymplecticSys T (saSystem T p q) :=
  isSymplecticSys_saSystem hyp

end TimeScale.Symplectic
