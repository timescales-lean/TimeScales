/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.FocalPoints
public import TimeScales.Systems.SelfAdjoint.Jacobi

/-!
# Reid's roundabout theorem: definitions and the Riccati equation (Bohner & Peterson, §7.2)

Throughout, `S = (A B; C D)` is a symplectic system (7.2) and `ℳ = (0 0; I 0)`.

## Main definitions

* `TimeScale.Symplectic.symW μ S`: the matrix `S* ℳ + ℳ S + μ S* ℳ S` of the quadratic
  functional `ℱ(z) = ∫_a^b z* (S* ℳ + ℳ S + μ S* ℳ S) z Δt` (before Theorem 7.40).
* `TimeScale.Symplectic.IsAdmissibleSymp`, `TimeScale.Symplectic.sympFunctional`,
  `TimeScale.Symplectic.IsPosDefSymp` (Definition 7.41).
* `TimeScale.Symplectic.IsDenseNormal` (Definition 7.42).
* `TimeScale.Symplectic.HasNoFocalPointsIcc`: condition (iii) of Theorem 7.43.
* `TimeScale.Symplectic.IsRiccatiSolOn`: a Hermitian solution of the Riccati equation (7.11) on
  `[a, b]`, condition (iv) of Theorem 7.43.

## Main statements

* `TimeScale.Symplectic.picone_pointwise`: Picone's identity at a point.
* `TimeScale.Symplectic.isRiccatiSolOn_of_conjoinedBasis`: Theorem 7.43, (iii) ⇒ (iv).
* `TimeScale.Symplectic.exists_conjoinedBasis_of_isRiccatiSolOn`: Theorem 7.43, (iv) ⇒ (iii).
* `TimeScale.Symplectic.reid_iii_iff_iv`: Theorem 7.43, (iii) ⇔ (iv).

The implications (iii) ⇒ (i) and (iv) ⇒ (i) are in `TimeScales.Symplectic.RoundaboutPicone`.

## Implementation notes

* The book states Theorem 7.43 without proof and refers to Hilscher. The proofs here follow the
  route of Theorem 5.57 (Jacobi's condition): Picone's identity, integrated piecewise.
* The intervals in (iii) and (iv) are garbled in the printed text. We read (iii) as: `X` is
  invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`; this implies the book's "no focal
  points in `(a, b]`" (`TimeScale.Symplectic.HasNoFocalPointsIcc.hasNoFocalPoints`). We read (iv)
  as: `Q` is Hermitian on `[a, b]`, and `I + μ (A + B Q)` is invertible and
  `(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`.
* In `IsRiccatiSolOn` the derivative `Q^Δ(t)` is taken in `T` at each `t ∈ [a, b)`. At a
  left-dense `a` this also looks at `Q` to the left of `a`. The `Q = U X⁻¹` built from a conjoined
  basis has this property, so (iii) ⇔ (iv) holds as stated.
* An admissible `z = (x; u)` is given with an explicit derivative `x'` of `x`, and `x` and `u` are
  piecewise smooth on one common partition of `[a, b]`.
* The hard implications (i) ⇒ (ii) ⇒ (iii) are in `RoundaboutDisconj.lean`,
  `RoundaboutLegendre.lean`, `RoundaboutPerturb.lean` and `RoundaboutJacobi.lean`.
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}

/-! ### The quadratic functional -/

/-- The matrix `S* ℳ + ℳ S + μ S* ℳ S` of the quadratic functional of Theorem 7.40 and
Definition 7.41. -/
noncomputable def symW (μ : ℝ) (S : Matrix (n ⊕ n) (n ⊕ n) 𝕂) : Matrix (n ⊕ n) (n ⊕ n) 𝕂 :=
  Sᴴ * Mmat n 𝕂 + Mmat n 𝕂 * S + μ • (Sᴴ * Mmat n 𝕂 * S)

/-- In block form, for `z = (x; u)`,
`z* (S* ℳ + ℳ S + μ S* ℳ S) z = u* (A x + B u) + (C x + D u)* (x + μ (A x + B u))`. -/
theorem fromRows_conjTranspose_symW_mul {m : Type*} (μ : ℝ) (A B C D : Matrix n n 𝕂)
    (x u : Matrix n m 𝕂) :
    (fromRows x u)ᴴ * symW μ (fromBlocks A B C D) * fromRows x u =
      uᴴ * (A * x + B * u) + (C * x + D * u)ᴴ * (x + μ • (A * x + B * u)) := by
  simp only [symW, Mmat, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_multiply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, fromBlocks_add,
    fromBlocks_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, conjTranspose_add, conjTranspose_mul, Matrix.mul_assoc, smul_add]
  abel

/-! ### Picone's identity: the algebra -/

section PiconeAlgebra

variable {μ : ℝ} {A B C D Q : Matrix n n 𝕂}

/-- An identity behind Picone's formula: `G + D* E = B* (Q + μ K)` with `G = A + B Q`,
`E = I + μ G`, `K = C + D Q`. -/
theorem picone_F2 (hS : IsSymplecticWrt μ (fromBlocks A B C D)) :
    A + B * Q + Dᴴ * (1 + μ • (A + B * Q)) = Bᴴ * (Q + μ • (C + D * Q)) := by
  obtain ⟨h1, -, h3⟩ := (isSymplecticWrt_fromBlocks_iff μ A B C D).mp hS
  have h1' : (1 + μ • D)ᴴ * B = Bᴴ * (1 + μ • D) := by
    have := h1.eq; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have h3' := congrArg conjTranspose h3
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sub, conjTranspose_conjTranspose, star_trivial] at h3' h1'
  rw [← sub_eq_zero]
  have e : A + B * Q + Dᴴ * (1 + μ • (A + B * Q)) - Bᴴ * (Q + μ • (C + D * Q)) =
      (Dᴴ * (1 + μ • A) - (μ • (Bᴴ * C) - A)) + ((1 + μ • Dᴴ) * B - Bᴴ * (1 + μ • D)) * Q := by
    noncomm_ring; module
  rw [e, h3', h1']
  simp

/-- An identity behind Picone's formula: `Q G + K* E - G* (Q + μ K) - K = 0` for Hermitian `Q`. -/
theorem picone_F1 (hS : IsSymplecticWrt μ (fromBlocks A B C D)) (hQ : Qᴴ = Q) :
    Q * (A + B * Q) + (C + D * Q)ᴴ * (1 + μ • (A + B * Q)) -
      (A + B * Q)ᴴ * (Q + μ • (C + D * Q)) - (C + D * Q) = 0 := by
  obtain ⟨h1, h2, h3⟩ := (isSymplecticWrt_fromBlocks_iff μ A B C D).mp hS
  have h1' : (1 + μ • D)ᴴ * B = Bᴴ * (1 + μ • D) := by
    have := h1.eq; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have h2' : (1 + μ • A)ᴴ * C = Cᴴ * (1 + μ • A) := by
    have := h2.eq; rwa [conjTranspose_mul, conjTranspose_conjTranspose] at this
  have h3' := congrArg conjTranspose h3
  simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sub, conjTranspose_conjTranspose, star_trivial] at h3' h1' h2' h3 ⊢
  rw [hQ]
  have e : Q * (A + B * Q) + (Cᴴ + Q * Dᴴ) * (1 + μ • (A + B * Q)) -
      (Aᴴ + Q * Bᴴ) * (Q + μ • (C + D * Q)) - (C + D * Q) =
      (Cᴴ * (1 + μ • A) - (1 + μ • Aᴴ) * C) + Q * (Dᴴ * (1 + μ • A) - (μ • (Bᴴ * C) - A)) +
        Q * ((1 + μ • Dᴴ) * B - Bᴴ * (1 + μ • D)) * Q -
        ((1 + μ • Aᴴ) * D - (μ • (Cᴴ * B) - Aᴴ)) * Q := by
    noncomm_ring; module
  rw [e, h3', h1', h2', h3]
  simp

theorem picone_algebra {μ : ℝ} {A B C D Q Qs : Matrix n n 𝕂}
    (hF1 : Q * (A + B * Q) + (C + D * Q)ᴴ * (1 + μ • (A + B * Q)) -
      (A + B * Q)ᴴ * (Q + μ • (C + D * Q)) - (C + D * Q) = 0)
    (hF2 : A + B * Q + Dᴴ * (1 + μ • (A + B * Q)) = Bᴴ * (Q + μ • (C + D * Q)))
    (hQ : Qᴴ = Q) (hQs : Qs * (1 + μ • (A + B * Q)) = Q + μ • (C + D * Q))
    (X W V : Matrix n m 𝕂) (hBW : B * W = (1 + μ • (A + B * Q)) * V) :
    (Q * X + W)ᴴ * (A * X + B * (Q * X + W)) +
        (C * X + D * (Q * X + W))ᴴ * (X + μ • (A * X + B * (Q * X + W))) -
      ((A * X + B * (Q * X + W))ᴴ * Qs * (X + μ • (A * X + B * (Q * X + W))) +
        Xᴴ * (C + D * Q - Qs * (A + B * Q)) * X + Xᴴ * Qs * (A * X + B * (Q * X + W))) =
      Wᴴ * V := by
  set E := 1 + μ • (A + B * Q) with hE
  set G := A + B * Q with hG
  set K := C + D * Q with hK
  have hX' : A * X + B * (Q * X + W) = G * X + E * V := by
    rw [Matrix.mul_add, hBW, hG, Matrix.add_mul A (B * Q) X, Matrix.mul_assoc B Q X, add_assoc]
  have hxs : X + μ • (G * X + E * V) = E * (X + μ • V) := by
    rw [hE]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_add]
    abel
  have hQs2 : Qs * (G * X + E * V) = Qs * G * X + (Q + μ • K) * V := by
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQs]
  have hQs3 : Qs * (E * (X + μ • V)) = (Q + μ • K) * (X + μ • V) := by
    rw [← Matrix.mul_assoc, hQs]
  have hCU : C * X + D * (Q * X + W) = K * X + D * W := by
    rw [hK, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, add_assoc]
  rw [hX', hCU, hxs, Matrix.mul_assoc _ Qs, hQs3, Matrix.mul_assoc _ Qs, hQs2]
  have e : (Q * X + W)ᴴ * (G * X + E * V) + (K * X + D * W)ᴴ * (E * (X + μ • V)) -
      ((G * X + E * V)ᴴ * ((Q + μ • K) * (X + μ • V)) + Xᴴ * (K - Qs * G) * X +
        Xᴴ * (Qs * G * X + (Q + μ • K) * V)) - Wᴴ * V =
      Xᴴ * (Q * G + Kᴴ * E - Gᴴ * (Q + μ • K) - K) * (X + μ • V) +
        Wᴴ * (G + Dᴴ * E - Bᴴ * (Q + μ • K)) * (X + μ • V) +
        ((B * W)ᴴ - (E * V)ᴴ) * (Q + μ • K) * (X + μ • V) := by
    simp only [conjTranspose_mul, conjTranspose_add, conjTranspose_smul, star_trivial, hQ, hE, hG,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_add, smul_sub,
      smul_smul]
    module
  rw [← sub_eq_zero, e, hF1, hF2, hBW]
  simp


/-- **Picone's identity (pointwise).** Let `S = (A B; C D)` be symplectic with respect to `μ`,
`Q` Hermitian and `Q^σ (I + μ (A + B Q)) = Q + μ (C + D Q)` (the Riccati equation (7.11) at a
point, with `Q^σ = Q + μ Q^Δ`). For `x`, `u` with `x' = A x + B u` and `w = u - Q x`, if
`B w = (I + μ (A + B Q)) v`, then
`z* (S* ℳ + ℳ S + μ S* ℳ S) z - [x'* Q^σ x^σ + x* Q^Δ x + x* Q^σ x'] = w* v`
where `z = (x; u)`, `x^σ = x + μ x'` and `Q^Δ = C + D Q - Q^σ (A + B Q)`. -/
theorem picone_pointwise {m : Type*} (hS : IsSymplecticWrt μ (fromBlocks A B C D))
    (hQ : Qᴴ = Q) {Qs : Matrix n n 𝕂}
    (hQs : Qs * (1 + μ • (A + B * Q)) = Q + μ • (C + D * Q)) (x u v : Matrix n m 𝕂)
    (hv : B * (u - Q * x) = (1 + μ • (A + B * Q)) * v) :
    (fromRows x u)ᴴ * symW μ (fromBlocks A B C D) * fromRows x u -
      ((A * x + B * u)ᴴ * Qs * (x + μ • (A * x + B * u)) +
        xᴴ * (C + D * Q - Qs * (A + B * Q)) * x + xᴴ * Qs * (A * x + B * u)) =
      (u - Q * x)ᴴ * v := by
  rw [fromRows_conjTranspose_symW_mul]
  have hu : u = Q * x + (u - Q * x) := by abel
  have h := picone_algebra (picone_F1 hS hQ) (picone_F2 hS) hQ hQs x (u - Q * x) v hv
  rw [← hu] at h
  exact h

end PiconeAlgebra


/-! ### Definitions 7.41 and 7.42 -/

section Defs

variable (T)

/-- **Definition 7.41 (admissible).** `z = (x; u)` is admissible on `[a, b]` if `x ∈ C¹_prd`,
`u ∈ C_prd` (on one common partition `a = τ₀ ≤ ⋯ ≤ τ_N = b`) and `x^Δ = A x + B u` on `[a, b)`.
Here `x'` is the (piecewise) derivative of `x`. -/
def IsAdmissibleSymp (A B : ℝ → Matrix n n 𝕂) (a b : ℝ) (x x' u : ℝ → Matrix n Unit 𝕂) :
    Prop :=
  (∃ (N : ℕ) (τ : ℕ → ℝ) (v v' w : ℕ → ℝ → Matrix n Unit 𝕂), τ 0 = a ∧ τ N = b ∧
    (∀ i ≤ N, τ i ∈ T) ∧ (∀ i < N, τ i ≤ τ (i + 1)) ∧
    ∀ i < N, T.IsRdContinuous (v' i) ∧ (∀ t ∈ T.kappa, HasMDerivAt T (v i) (v' i t) t) ∧
      T.IsRdContinuous (w i) ∧ (∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) → x t = v i t) ∧
      (∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → x' t = v' i t ∧ u t = w i t)) ∧
  ∀ t ∈ T, a ≤ t → t < b → x' t = A t * x t + B t * u t

/-- The integrand `z* (S* ℳ + ℳ S + μ S* ℳ S) z` of the quadratic functional (its real part),
`z = (x; u)`. -/
noncomputable def sympIntegrand (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (x u : ℝ → Matrix n Unit 𝕂)
    (t : ℝ) : ℝ :=
  RCLike.re (((fromRows (x t) (u t))ᴴ * symW (T.μ t) (S t) * fromRows (x t) (u t)) () ())

/-- The quadratic functional `ℱ(z) = ∫_a^b z* (S* ℳ + ℳ S + μ S* ℳ S) z Δt`. -/
noncomputable def sympFunctional (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (a b : ℝ)
    (x u : ℝ → Matrix n Unit 𝕂) : ℝ :=
  T.deltaIntegral (sympIntegrand T S x u) a b

/-- **Definition 7.41.** `ℱ` is positive definite: `ℱ(z) > 0` for every admissible `z = (x; u)`
with `x(a) = x(b) = 0` and `x ≢ 0` on `[a, b]`. -/
def IsPosDefSymp (A B C D : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop :=
  ∀ x x' u, IsAdmissibleSymp T A B a b x x' u → x a = 0 → x b = 0 →
    (∃ t ∈ T, a ≤ t ∧ t ≤ b ∧ x t ≠ 0) →
    0 < sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u

/-- **Definition 7.42.** (7.2) is dense normal on `[a, s]`: the only solution `z = (x; u)` with
`x = 0` on `[a, s)` is `z = 0`. -/
def IsDenseNormal (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (a s : ℝ) : Prop :=
  ∀ x u : ℝ → Matrix n Unit 𝕂, IsMSolution T S (fun t ↦ fromRows (x t) (u t)) →
    (∀ t ∈ T, a ≤ t → t < s → x t = 0) → ∀ t ∈ T, x t = 0 ∧ u t = 0

/-- Condition (iii) of Theorem 7.43 on the first block row `X` of a conjoined basis: `X` is
invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`. -/
structure HasNoFocalPointsIcc (B X : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop where
  isUnit : ∀ t ∈ T, a ≤ t → t ≤ b → IsUnit (X t)
  posSemidef : ∀ t ∈ T, a ≤ t → t < b → (X t * (X (T.σ t))⁻¹ * B t).PosSemidef

/-- `Q` is a Hermitian solution of the Riccati equation (7.11)
`Q^Δ = C + D Q - Q^σ (A + B Q)` on `[a, b]`, with `I + μ (A + B Q)` invertible on `[a, b)`. -/
structure IsRiccatiSolOn (A B C D Q : ℝ → Matrix n n 𝕂) (a b : ℝ) : Prop where
  hermitian : ∀ t ∈ T, a ≤ t → t ≤ b → (Q t).IsHermitian
  continuousOn : ContinuousOn Q ((T : Set ℝ) ∩ Icc a b)
  isUnit : ∀ t ∈ T, a ≤ t → t < b → IsUnit (1 + T.μ t • (A t + B t * Q t))
  deriv : ∀ t ∈ T, a ≤ t → t < b →
    HasMDerivAt T Q (C t + D t * Q t - Q (T.σ t) * (A t + B t * Q t)) t

end Defs

/-- The interval condition implies the book's "no focal points in `(a, b]`". -/
theorem HasNoFocalPointsIcc.hasNoFocalPoints {B X : ℝ → Matrix n n 𝕂} {a b : ℝ} (hb : b ∈ T)
    (h : HasNoFocalPointsIcc T B X a b) : HasNoFocalPoints T B X a b where
  isUnit_of_isDense t ht hat htb _ := h.isUnit t ht hat.le htb
  ker_subset t ht hat htb c hc := by
    have hu := h.isUnit _ (T.sigma_mem ht) (hat.le.trans (T.le_sigma t)) (T.sigma_le_of_lt hb htb)
    have hc0 : c = 0 := (mulVec_injective_of_isUnit hu) (by rw [hc, mulVec_zero])
    rw [hc0, mulVec_zero]
  posSemidef t ht hat htb := by
    have hu := h.isUnit _ (T.sigma_mem ht) (hat.le.trans (T.le_sigma t)) (T.sigma_le_of_lt hb htb)
    rw [pinv_eq_inv hu]
    exact h.posSemidef t ht hat.le htb

/-! ### Restriction to `[a, b]` and uniqueness -/

/-- A `Δ`-derivative on `T` at `t ∈ [a, b)` is a `Δ`-derivative on `T ∩ [a, b]`. -/
theorem HasMDerivAt.restrictIcc {m k : Type*} {F : ℝ → Matrix m k 𝕂} {F' : Matrix m k 𝕂}
    {a b t : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (h : HasMDerivAt T F F' t)
    (ht : t ∈ (T : Set ℝ) ∩ Ico a b) : HasMDerivAt (T.restrictIcc ha hab) F F' t := by
  intro i j ε hε
  have hσ := T.sigma_restrictIcc_eq ha hb hab ht
  filter_upwards [(h i j ε hε).filter_mono
    (nhdsWithin_mono t (show ((T.restrictIcc ha hab : TimeScale) : Set ℝ) ⊆ (T : Set ℝ) from
      fun _ h ↦ h.1))] with s hs
  rwa [hσ]

theorem continuousWithinAt_fromRows' {m k : Type*} [Fintype m] [Fintype k]
    {X Y : ℝ → Matrix m k 𝕂} {s : Set ℝ} {t : ℝ} (hX : ContinuousWithinAt X s t)
    (hY : ContinuousWithinAt Y s t) : ContinuousWithinAt (fun r ↦ fromRows (X r) (Y r)) s t := by
  refine continuousWithinAt_pi.mpr fun i ↦ continuousWithinAt_pi.mpr fun j ↦ ?_
  rcases i with i | i
  · simpa using continuousWithinAt_entry hX i j
  · simpa using continuousWithinAt_entry hY i j

/-- If `Φ` is invertible on `[s, e]` and `Φ`, `Y` both solve `W^Δ = M W` on `[s, e)`, then
`Φ⁻¹ Y` is constant on `[s, e]`. -/
theorem inv_mul_eq_of_hasMDerivAt {p k : Type*} [Fintype p] [DecidableEq p] [Fintype k]
    {Φ M : ℝ → Matrix p p 𝕂} {Y : ℝ → Matrix p k 𝕂} {s e : ℝ} (hs : s ∈ T) (he : e ∈ T)
    (hΦu : ∀ t ∈ T, s ≤ t → t ≤ e → IsUnit (Φ t))
    (hΦ : ∀ t ∈ T, s ≤ t → t < e → HasMDerivAt T Φ (M t * Φ t) t)
    (hY : ∀ t ∈ T, s ≤ t → t < e → HasMDerivAt T Y (M t * Y t) t)
    (hΦc : ∀ t ∈ T, s ≤ t → t ≤ e → ContinuousWithinAt Φ (T : Set ℝ) t)
    (hYc : ∀ t ∈ T, s ≤ t → t ≤ e → ContinuousWithinAt Y (T : Set ℝ) t) :
    ∀ t ∈ T, s ≤ t → t ≤ e → (Φ t)⁻¹ * Y t = (Φ s)⁻¹ * Y s := by
  intro t ht hst hte
  refine eq_of_hasMDerivAt_zero_Ico hs ht hst (fun r hr h1 h2 ↦ ?_)
    (((hΦc t ht hst hte).matrix_inv' (hΦu t ht hst hte)).matrix_mul' (hYc t ht hst hte))
  have hre : r < e := h2.trans_le hte
  have hrκ : r ∈ T.kappa := T.mem_kappa_of_lt hr he hre
  have hu1 := hΦu r hr h1 hre.le
  have hu2 := hΦu _ (T.sigma_mem hr) (h1.trans (T.le_sigma r)) (T.sigma_le_of_lt he hre)
  have h := ((hΦ r hr h1 hre).inv hrκ hu1 hu2).mul (hY r hr h1 hre) hr
  convert h using 1
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu1
  simp only [Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd,
    neg_add_cancel]

/-! ### (iii) ⇒ (iv) -/

variable {A B C D : ℝ → Matrix n n 𝕂}

/-- `I + μ (A + B U X⁻¹) = X^σ X⁻¹` along a solution with `X` invertible. -/
theorem one_add_smul_eq_sigma_mul_inv {X U : ℝ → Matrix n n 𝕂}
    (hsol : ∀ t ∈ T.kappa, HasMDerivAt T X (A t * X t + B t * U t) t ∧
      HasMDerivAt T U (C t * X t + D t * U t) t) {t : ℝ} (ht : t ∈ T.kappa)
    (hX : IsUnit (X t)) :
    1 + T.μ t • (A t + B t * (U t * (X t)⁻¹)) = X (T.σ t) * (X t)⁻¹ := by
  have hXd := (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [(hsol t ht).1.sigma (T.kappa_subset ht), Matrix.add_mul, Matrix.mul_nonsing_inv _ hXd,
    Matrix.smul_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXd,
    Matrix.mul_one, Matrix.mul_assoc]

/-- If `(X; U)` is a conjoined basis with `X` invertible on `[a, b]`, then `Q = U X⁻¹` is a
Hermitian solution of the Riccati equation (7.11) on `[a, b]`. -/
theorem isRiccatiSolOn_of_isUnit {X U : ℝ → Matrix n n 𝕂} {a b : ℝ} (hb : b ∈ T)
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hX : ∀ t ∈ T, a ≤ t → t ≤ b → IsUnit (X t)) :
    IsRiccatiSolOn T A B C D (fun t ↦ U t * (X t)⁻¹) a b := by
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  have hXd : ∀ t ∈ T, a ≤ t → t ≤ b → IsUnit (X t).det := fun t ht h1 h2 ↦
    (Matrix.isUnit_iff_isUnit_det _).mp (hX t ht h1 h2)
  have hσu : ∀ t ∈ T, a ≤ t → t < b → IsUnit (X (T.σ t)) := fun t ht h1 h2 ↦
    hX _ (T.sigma_mem ht) (h1.trans (T.le_sigma t)) (T.sigma_le_of_lt hb h2)
  have hE : ∀ t ∈ T, a ≤ t → t < b →
      1 + T.μ t • (A t + B t * (U t * (X t)⁻¹)) = X (T.σ t) * (X t)⁻¹ := fun t ht h1 h2 ↦
    one_add_smul_eq_sigma_mul_inv hsol (T.mem_kappa_of_lt ht hb h2) (hX t ht h1 h2.le)
  have hderiv : ∀ t ∈ T, a ≤ t → t < b → HasMDerivAt T (fun t ↦ U t * (X t)⁻¹)
      (C t + D t * (U t * (X t)⁻¹) - U (T.σ t) * (X (T.σ t))⁻¹ *
        (A t + B t * (U t * (X t)⁻¹))) t := by
    intro t ht h1 h2
    have htκ := T.mem_kappa_of_lt ht hb h2
    have h := (hsol t htκ).2.mul_inv' (hsol t htκ).1 htκ (hX t ht h1 h2.le)
      (hσu t ht h1 h2)
    convert h using 1
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hXd t ht h1 h2.le), Matrix.mul_one]
  refine ⟨fun t ht h1 h2 ↦ ?_, fun t ht ↦ ?_, fun t ht h1 h2 ↦ ?_, fun t ht h1 h2 ↦ ?_⟩
  · -- `U X⁻¹ = X⁻* (X* U) X⁻¹` is Hermitian
    have hXU : (X t)ᴴ * U t = (U t)ᴴ * X t := by
      have := (isConjoined_fromRows_iff (X t) (U t)).mp (hZ.conjoined t ht)
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
      exact this.symm
    calc (U t * (X t)⁻¹)ᴴ = ((X t)⁻¹)ᴴ * (U t)ᴴ * (X t * (X t)⁻¹) := by
          rw [conjTranspose_mul, Matrix.mul_nonsing_inv _ (hXd t ht h1 h2), Matrix.mul_one]
      _ = ((X t)⁻¹)ᴴ * ((X t)ᴴ * U t) * (X t)⁻¹ := by rw [hXU]; simp only [Matrix.mul_assoc]
      _ = U t * (X t)⁻¹ := by
          rw [← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_nonsing_inv _ (hXd t ht h1 h2),
            conjTranspose_one, Matrix.one_mul]
  · have hXc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
    have hUc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
    exact ((hUc t ht.1).matrix_mul' ((hXc t ht.1).matrix_inv'
      (hX t ht.1 ht.2.1 ht.2.2))).mono inter_subset_left
  · rw [hE t ht h1 h2]
    exact (hσu t ht h1 h2).mul ((Matrix.isUnit_nonsing_inv_iff).mpr (hX t ht h1 h2.le))
  · exact hderiv t ht h1 h2

/-- **Theorem 7.43, (iii) ⇒ (iv).** If `(X; U)` is a conjoined basis with `X` invertible on
`[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`, then `Q = U X⁻¹` is a Hermitian solution of the
Riccati equation (7.11) on `[a, b]` with `(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`. -/
theorem isRiccatiSolOn_of_conjoinedBasis {X U : ℝ → Matrix n n 𝕂} {a b : ℝ} (hb : b ∈ T)
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    (hX : HasNoFocalPointsIcc T B X a b) :
    IsRiccatiSolOn T A B C D (fun t ↦ U t * (X t)⁻¹) a b ∧
      ∀ t ∈ T, a ≤ t → t < b →
        ((1 + T.μ t • (A t + B t * (U t * (X t)⁻¹)))⁻¹ * B t).PosSemidef := by
  refine ⟨isRiccatiSolOn_of_isUnit hb hZ hX.isUnit, fun t ht h1 h2 ↦ ?_⟩
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  rw [one_add_smul_eq_sigma_mul_inv hsol (T.mem_kappa_of_lt ht hb h2) (hX.isUnit t ht h1 h2.le),
    Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hX.isUnit t ht h1 h2.le))]
  exact hX.posSemidef t ht h1 h2

/-! ### (iv) ⇒ (iii) -/

/-- **Theorem 7.43, (iv) ⇒ (iii).** If `Q` is a Hermitian solution of (7.11) on `[a, b]` with
`(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`, then the solution `(X; U)` of (7.2) with
`X(a) = I`, `U(a) = Q(a)` is a conjoined basis with `X` invertible on `[a, b]`,
`X (X^σ)⁻¹ B ≥ 0` on `[a, b)` and `U = Q X` on `[a, b]`. -/
theorem exists_conjoinedBasis_of_isRiccatiSolOn {Q : ℝ → Matrix n n 𝕂} {a b : ℝ}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hQ : IsRiccatiSolOn T A B C D Q a b)
    (hP : ∀ t ∈ T, a ≤ t → t < b → ((1 + T.μ t • (A t + B t * Q t))⁻¹ * B t).PosSemidef) :
    ∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)) ∧ HasNoFocalPointsIcc T B X a b ∧
      ∀ t ∈ T, a ≤ t → t ≤ b → U t = Q t * X t := by
  classical
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  set T' := T.restrictIcc ha hab with hT'
  have ha' : a ∈ T' := ⟨ha, le_rfl, hab⟩
  have hb' : b ∈ T' := ⟨hb, hab, le_rfl⟩
  have hT'T : ∀ t ∈ T', t ∈ T ∧ a ≤ t ∧ t ≤ b := fun t ht ↦ ht
  -- an rd-continuous version on `T'` of `G = A + B Q`
  set Qc : ℝ → Matrix n n 𝕂 := fun t ↦ Q (max a (min t b)) with hQc
  have hcl : ∀ t, a ≤ t → t ≤ b → max a (min t b) = t := fun t h1 h2 ↦ by
    rw [min_eq_left h2, max_eq_right h1]
  have hQcc : ContinuousOn Qc (T : Set ℝ) :=
    hQ.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦ max a (min t b)).continuousOn
      (fun t ht ↦ ⟨clamp_mem ha hb ht, le_max_left _ _, max_le hab (min_le_right _ _)⟩)
  have hG0 : T.IsRdContinuous (fun t ↦ A t + B t * Qc t) :=
    hA.add (hB.mul (IsRdContinuous.of_continuousOn hQcc))
  have hG0e := isRdContinuous_matrix_iff.mp hG0
  choose g hg using fun i j ↦ T.exists_isRdContinuous_restrictIcc ha hb hab
    (f := fun t ↦ (A t + B t * Qc t) i j) (fun t ht ↦ (hG0e i j).isRdContinuousAt ht.1)
    (fun hld ↦ (hG0e i j).exists_left_limit b hld)
  set G' : ℝ → Matrix n n 𝕂 := fun t ↦ Matrix.of fun i j ↦ g i j t with hG'
  have hG'eq : ∀ t ∈ T, a ≤ t → t < b → G' t = A t + B t * Q t := by
    intro t ht h1 h2
    ext i j
    simp only [G', of_apply]
    rw [(hg i j).2 t ⟨ht, h1, h2⟩]
    simp only [Qc, hcl t h1 h2.le]
  have hG'r : IsMRegressive T' G' := by
    refine ⟨isRdContinuous_matrix_iff.mpr fun i j ↦ (hg i j).1, fun t ht ↦ ?_⟩
    obtain ⟨htT, hat, htb⟩ := T'.kappa_subset ht
    rcases htb.lt_or_eq with htb' | rfl
    · rw [T.mu_restrictIcc_eq ha hb hab ⟨htT, hat, htb'⟩, hG'eq t htT hat htb']
      exact hQ.isUnit t htT hat htb'
    · rw [T.mu_restrictIcc_right ha htT hab, zero_smul, add_zero]
      exact isUnit_one
  -- the fundamental matrix of `G` on `T'` and of `S` on `T`
  set Xt : ℝ → Matrix n n 𝕂 := fun t ↦ mExp T' G' t a with hXt
  set Φ : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ mExp T S t a with hΦ
  have hSr := hS.isMRegressive
  set Z0 : Matrix (n ⊕ n) n 𝕂 := fromRows 1 (Q a) with hZ0
  set Z : ℝ → Matrix (n ⊕ n) n 𝕂 := fun t ↦ Φ t * Z0 with hZ
  have hZsol : IsMSolution T S Z := fun t ht ↦ by
    have h := (hasMDerivAt_mExp hSr ha ht).mul_const Z0 (T.kappa_subset ht)
    simpa only [Z, Φ, Matrix.mul_assoc] using h
  set Z1 : ℝ → Matrix (n ⊕ n) n 𝕂 := fun t ↦ Φ t * fromRows (0 : Matrix n n 𝕂) (1 : Matrix n n 𝕂)
    with hZ1
  have hZ1sol : IsMSolution T S Z1 := fun t ht ↦ by
    have h := (hasMDerivAt_mExp hSr ha ht).mul_const (fromRows (0 : Matrix n n 𝕂) 1)
      (T.kappa_subset ht)
    simpa only [Z1, Φ, Matrix.mul_assoc] using h
  have hΦa : Φ a = 1 := mExp_self hSr ha
  -- `Z` is a conjoined basis
  have hZcb : IsConjoinedBasis T S Z := by
    refine ⟨⟨hZsol, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
    · rw [← wronskian_eq hS hZsol hZsol ha ht]
      simp only [Z, hΦa, Matrix.one_mul, Z0]
      rw [isConjoined_fromRows_iff, conjTranspose_one, Matrix.one_mul]
      exact hQ.hermitian a ha le_rfl hab
    · refine rank_eq_card_of_mul_eq_one (Z' := Z1 t) ?_
      rw [← wronskian_eq hS hZsol hZ1sol ha ht]
      simp only [Z, Z1, hΦa, Matrix.one_mul, Z0, Jmat,
        conjTranspose_fromRows_eq_fromCols_conjTranspose]
      rw [Matrix.mul_assoc, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
      simp
  -- on `[a, b]`, `Z = (X̃; Q X̃)`
  set Y : ℝ → Matrix (n ⊕ n) n 𝕂 := fun t ↦ fromRows (Xt t) (Q t * Xt t) with hY
  have hXtc : ContinuousOn Xt (T' : Set ℝ) := continuousOn_mExp hG'r ha'
  have hcoe : ((T' : TimeScale) : Set ℝ) = (T : Set ℝ) ∩ Icc a b := T.coe_restrictIcc ha hab
  have hkey : ∀ t ∈ T', a ≤ t → t ≤ b → (Φ t)⁻¹ * Y t = (Φ a)⁻¹ * Y a := by
    refine inv_mul_eq_of_hasMDerivAt (M := S) ha' hb' (fun t ht _ _ ↦ isUnit_mExp hSr ha ht.1)
      (fun t ht h1 h2 ↦ ?_) (fun t ht h1 h2 ↦ ?_) (fun t ht _ _ ↦ ?_) (fun t ht _ _ ↦ ?_)
    · exact HasMDerivAt.restrictIcc ha hb hab
        (hasMDerivAt_mExp hSr ha (T.mem_kappa_of_lt ht.1 hb h2)) ⟨ht.1, h1, h2⟩
    · have htI : t ∈ (T : Set ℝ) ∩ Ico a b := ⟨ht.1, h1, h2⟩
      have hσ : T'.σ t = T.σ t := T.sigma_restrictIcc_eq ha hb hab htI
      have hX' : HasMDerivAt T' Xt (G' t * Xt t) t :=
        hasMDerivAt_mExp hG'r ha' (T'.mem_kappa_of_lt ht hb' h2)
      have hQ' := HasMDerivAt.restrictIcc ha hb hab (hQ.deriv t ht.1 h1 h2) htI
      have hU' := hQ'.mul hX' ht
      rw [hG'eq t ht.1 h1 h2] at hX' hU'
      rw [hσ] at hU'
      have h := hasMDerivAt_fromRows_iff.mpr ⟨hX', hU'⟩
      convert h using 1
      simp only [S, Y, fromBlocks_mul_fromRows]
      congr 1
      · simp only [Matrix.add_mul, Matrix.mul_assoc]
      · simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        abel
    · exact ((continuousOn_mExp hSr ha) t ht.1).mono (fun _ h ↦ h.1)
    · have hQc : ContinuousWithinAt Q (T' : Set ℝ) t := by
        rw [hcoe]; exact hQ.continuousOn t (hcoe ▸ ht)
      exact continuousWithinAt_fromRows' (hXtc t ht) (hQc.matrix_mul' (hXtc t ht))
  have hYa : Y a = Z0 := by
    simp only [Y, Z0, Xt, mExp_self hG'r ha', Matrix.mul_one]
  have hYZ : ∀ t ∈ T, a ≤ t → t ≤ b → Z t = Y t := by
    intro t ht h1 h2
    have h := hkey t ⟨ht, h1, h2⟩ h1 h2
    rw [hΦa, inv_one, Matrix.one_mul, hYa] at h
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mExp hSr ha ht)
    simp only [Z]
    rw [← h, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  refine ⟨fun t ↦ (Z t).toRows₁, fun t ↦ (Z t).toRows₂, ?_, ?_, fun t ht h1 h2 ↦ ?_⟩
  · simpa only [fromRows_toRows] using hZcb
  · have hXeq : ∀ t ∈ T, a ≤ t → t ≤ b → (Z t).toRows₁ = Xt t := fun t ht h1 h2 ↦ by
      rw [hYZ t ht h1 h2]; simp [Y]
    have hXu : ∀ t ∈ T, a ≤ t → t ≤ b → IsUnit ((Z t).toRows₁) := fun t ht h1 h2 ↦ by
      rw [hXeq t ht h1 h2]; exact isUnit_mExp hG'r ha' ⟨ht, h1, h2⟩
    refine ⟨hXu, fun t ht h1 h2 ↦ ?_⟩
    have hsol := isMSolution_fromRows_iff.mp (by simpa only [fromRows_toRows] using hZsol :
      IsMSolution T S (fun t ↦ fromRows (Z t).toRows₁ (Z t).toRows₂))
    have htκ := T.mem_kappa_of_lt ht hb h2
    have hE := one_add_smul_eq_sigma_mul_inv hsol htκ (hXu t ht h1 h2.le)
    have hUQ : (Z t).toRows₂ * ((Z t).toRows₁)⁻¹ = Q t := by
      rw [hYZ t ht h1 h2.le]
      simp only [Y, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (isUnit_mExp hG'r ha' ⟨ht, h1, h2.le⟩)), Matrix.mul_one]
    rw [hUQ] at hE
    have hd := (Matrix.isUnit_iff_isUnit_det _).mp (hXu t ht h1 h2.le)
    have e : (Z t).toRows₁ * ((Z (T.σ t)).toRows₁)⁻¹ = (1 + T.μ t • (A t + B t * Q t))⁻¹ := by
      rw [hE, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hd]
    rw [e]
    exact hP t ht h1 h2
  · change (Z t).toRows₂ = Q t * (Z t).toRows₁
    rw [hYZ t ht h1 h2]
    simp [Y]

/-! ### Theorem 7.43: the proven implications -/

/-- **Theorem 7.43, (iii) ⇔ (iv).** (7.2) has a conjoined basis `(X; U)` with `X` invertible on
`[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)` iff the Riccati equation (7.11) has a Hermitian
solution `Q` on `[a, b]` with `(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)`. -/
theorem reid_iii_iff_iv (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    (∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)) ∧ HasNoFocalPointsIcc T B X a b) ↔
    ∃ Q : ℝ → Matrix n n 𝕂, IsRiccatiSolOn T A B C D Q a b ∧
      ∀ t ∈ T, a ≤ t → t < b → ((1 + T.μ t • (A t + B t * Q t))⁻¹ * B t).PosSemidef := by
  constructor
  · rintro ⟨X, U, hZ, hX⟩
    exact ⟨_, isRiccatiSolOn_of_conjoinedBasis hb hZ hX⟩
  · rintro ⟨Q, hQ, hP⟩
    obtain ⟨X, U, hZ, hX, -⟩ := exists_conjoinedBasis_of_isRiccatiSolOn hS ha hb hab hQ hP
    exact ⟨X, U, hZ, hX⟩

end TimeScale.Symplectic
