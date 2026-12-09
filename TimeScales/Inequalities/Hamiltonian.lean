/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Systems.SelfAdjoint.Basic
public import TimeScales.Systems.Matrix.Exponential
public import TimeScales.Systems.System.Transition
public import TimeScales.Systems.Matrix.Eigenvalues
public import TimeScales.Systems.SelfAdjoint.Oscillation
public import TimeScales.Inequalities.Jensen

/-!
# Lyapunov inequalities for linear Hamiltonian systems (Bohner & Peterson, §6.5)

The linear Hamiltonian dynamic system (6.12) is
`x^Δ = A(t) x^σ + B(t) u`, `u^Δ = -G(t) x^σ - A*(t) u`,
with `A, B, G` rd-continuous, `I - μ(t) A(t)` invertible, and `B(t)`, `G(t)` positive
semidefinite. A pair `(y, v)` is admissible if it satisfies the first equation. The quadratic
functional is `F(y, v) = ∫_a^b (v* B v - (y^σ)* G y^σ)(t) Δt`.

## Main definitions

* `TimeScale.Inequalities.HamHyp`: the standing hypotheses on `A`, `B`, `G`.
* `TimeScale.Inequalities.IsHamAdmissible`, `TimeScale.Inequalities.IsHamSolution`.
* `TimeScale.Inequalities.hamFunctional`: the functional `F`.
* `TimeScale.Inequalities.hamW`: `W(t, r) = e_{-A*}(t, r)`.
* `TimeScale.Inequalities.hamF T A B p r s`: `∫_r^s W*(t, p) B(t) W(t, p) Δt` (entrywise, via
  `TimeScale.Inequalities.mInt`). The book's `F(s, r)` is `hamF T A B r r s`, and the matrix `F`
  of Theorem 6.45 is `hamF T A B c a b`.

## Main statements

* `TimeScale.Inequalities.hamFunctional_sub` (Lemma 6.42).
* `TimeScale.Inequalities.HamHyp.qf_inv_le_hamFunctional_B` (Lemma 6.43) and the more general
  `TimeScale.Inequalities.HamHyp.qf_inv_le_deltaIntegral_of_base` with an arbitrary base point
  of `W`.
* `TimeScale.Inequalities.HamHyp.isUnit_hamF_of_posDef` (Remark 6.44).
* `TimeScale.Inequalities.hamF_of_A_eq_zero`, `TimeScale.Inequalities.hamF_of_A_eq_zero_of_B_eq_one`
  (Remark 6.46).
* `TimeScale.Inequalities.HamHyp.ham_lyapunov` (Theorem 6.45) and
  `TimeScale.Inequalities.HamHyp.ham_lyapunov_rightFocal` (Theorem 6.48).
* Supporting facts: `F` is Hermitian and positive semidefinite
  (`TimeScale.Inequalities.HamHyp.posSemidef_hamF`), changes with the base point by
  `F(r, s; q) = W*(p, q) F(r, s; p) W(p, q)` (`TimeScale.Inequalities.HamHyp.hamF_base_change`),
  and `λ_max` is continuous (`TimeScale.Inequalities.continuous_lamMax`), so `ν = λ_max ∘ G` is
  rd-continuous.

## Implementation notes

Quadratic forms `TimeScale.Systems.qf M v = Re (v* M v)` are reused from §5.3, and `‖v‖²` is
written `Re (v* v)`. The matrix integral `hamF` is defined entrywise.

Lemma 6.43 is proved directly: with `w(t) = W*(t, p) y(t)` one has `w^Δ = W* B v`, so for every
`η`, `2 Re η* (w(s) - w(r)) ≤ η* F η + ∫ v* B v` by positive semidefiniteness of `B`, and
`η = F⁻¹ (w(s) - w(r))` gives the claim. The book instead constructs a solution with the same
boundary values and applies Lemma 6.42. The base point `p` of `W` is arbitrary; the book's
statement is the case `p = r`. Theorems 6.45 and 6.48 use the base point `c`, which avoids the
book's change of base `W(t, a) = W(t, c) W(c, a)` in the main estimate.

The inequality `M⁻¹ + N⁻¹ ≥ 4 (M + N)⁻¹` used in the proof of Theorem 6.45 is proved for the
quadratic forms at one vector, from the variational bound
`Re x* M⁻¹ x ≥ 2 Re y* x - Re y* M y` (`TimeScale.Inequalities.two_re_sub_qf_le_qf_inv`).

Squared Euclidean norms `‖v‖²` are written `Re (v* v)`. In Theorems 6.45 and 6.48, "`x` is
nontrivial" is taken on `[a, b]`, the maximum point `c` is a hypothesis, and the book's
invertibility assumptions on `F(b, c)` and `F(c, a)` are kept as stated
(`hamF T A B c c b` and `hamF T A B a a c`); the proof moves `F(c, a)` to base point `c` with
`TimeScale.Inequalities.HamHyp.isUnit_hamF_iff`.

Theorem 6.47 (disconjugacy) goes from positive definiteness of the functional to disconjugacy,
the implication (i) ⇒ (ii) of Reid's roundabout theorem 7.43. It is in
`TimeScales/Symplectic/HamiltonianDisconj.lean` (`TimeScale.Inequalities.HamHyp.isDisconjugate`).
-/

@[expose] public section

open Set Filter Topology Matrix
open scoped ComplexOrder

namespace TimeScale.Inequalities

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n]
variable {T : TimeScale}

/-! ### Quadratic forms -/

omit [DecidableEq n] in
theorem star_mulVec_dotProduct (M : Matrix n n 𝕂) (x z : n → 𝕂) :
    star (M *ᵥ x) ⬝ᵥ z = star x ⬝ᵥ Mᴴ *ᵥ z := by
  rw [star_mulVec, ← dotProduct_mulVec]

omit [DecidableEq n] in
/-- `Re (z* x) = Re (x* z)`. -/
theorem re_star_dotProduct_comm (x z : n → 𝕂) :
    RCLike.re (star z ⬝ᵥ x) = RCLike.re (star x ⬝ᵥ z) := by
  rw [← RCLike.conj_re (star x ⬝ᵥ z), ← RCLike.star_def, ← star_dotProduct_star, star_star]

omit [DecidableEq n] in
/-- For Hermitian `M`, `Re (q* M p) = Re (p* M q)`. -/
theorem re_dotProduct_mulVec_comm {M : Matrix n n 𝕂} (hM : M.IsHermitian) (p q : n → 𝕂) :
    RCLike.re (star q ⬝ᵥ M *ᵥ p) = RCLike.re (star p ⬝ᵥ M *ᵥ q) := by
  rw [re_star_dotProduct_comm, star_mulVec_dotProduct, hM.eq]

omit [DecidableEq n] in
/-- `qf M p - qf M q - qf M (p - q) = 2 Re (q* M (p - q))` for Hermitian `M`. -/
theorem qf_sub_qf_sub_qf {M : Matrix n n 𝕂} (hM : M.IsHermitian) (p q : n → 𝕂) :
    qf M p - qf M q - qf M (p - q) = 2 * RCLike.re (star q ⬝ᵥ M *ᵥ (p - q)) := by
  have h := re_dotProduct_mulVec_comm hM p q
  simp only [qf, mulVec_sub, star_sub, sub_dotProduct, dotProduct_sub, map_sub] at h ⊢
  linarith

omit [DecidableEq n] in
theorem qf_nonneg {M : Matrix n n 𝕂} (hM : M.PosSemidef) (v : n → 𝕂) : 0 ≤ qf M v := by
  have h := hM.dotProduct_mulVec_nonneg v
  exact (RCLike.nonneg_iff.mp h).1

omit [DecidableEq n] in
/-- For positive semidefinite `M`, `2 Re (p* M q) ≤ qf M p + qf M q`. -/
theorem two_re_le_qf_add_qf {M : Matrix n n 𝕂} (hM : M.PosSemidef) (p q : n → 𝕂) :
    2 * RCLike.re (star p ⬝ᵥ M *ᵥ q) ≤ qf M p + qf M q := by
  have h := qf_sub_qf_sub_qf hM.isHermitian p q
  have h0 := qf_nonneg hM (p - q)
  have hc := re_dotProduct_mulVec_comm hM.isHermitian p q
  have e : RCLike.re (star q ⬝ᵥ M *ᵥ (p - q)) = RCLike.re (star q ⬝ᵥ M *ᵥ p) - qf M q := by
    simp [qf, mulVec_sub, dotProduct_sub]
  rw [e, hc] at h
  linarith

omit [DecidableEq n] in
theorem qf_ofReal_smul (M : Matrix n n 𝕂) (c : ℝ) (v : n → 𝕂) :
    qf M ((c : 𝕂) • v) = c ^ 2 * qf M v := by
  simp only [qf, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    RCLike.star_def, RCLike.conj_ofReal]
  rw [← mul_assoc, ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
  ring

/-- **Variational bound.** If `M` is Hermitian, `qf M ≥ 0` and `M` is invertible, then
`2 Re (y* x) - qf M y ≤ qf M⁻¹ x` for all `y`. -/
theorem two_re_sub_qf_le_qf_inv {M : Matrix n n 𝕂} (hM : M.PosSemidef) (hu : IsUnit M)
    (x y : n → 𝕂) : 2 * RCLike.re (star y ⬝ᵥ x) - qf M y ≤ qf M⁻¹ x := by
  set z := M⁻¹ *ᵥ x
  have hMz : M *ᵥ z = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det M).mp hu), one_mulVec]
  have h := two_re_le_qf_add_qf hM y z
  have hz : qf M z = qf M⁻¹ x := by
    rw [qf, hMz, re_star_dotProduct_comm, qf]
  rw [hMz, hz] at h
  linarith

/-- `qf M⁻¹ x ≥ re (x* x) / λ_max(M)` for `M` positive semidefinite and invertible. -/
theorem div_lamMax_le_qf_inv [Nonempty n] {M : Matrix n n 𝕂} (hM : M.PosSemidef) (hu : IsUnit M)
    (x : n → 𝕂) : RCLike.re (star x ⬝ᵥ x) / lamMax M ≤ qf M⁻¹ x := by
  have hpd : M.PosDef := hM.posDef_iff_isUnit.mpr hu
  have hlam : 0 < lamMax M := by
    obtain ⟨v, hv, hMv⟩ := exists_re_dotProduct_eq_lamMax M
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have := hpd.re_dotProduct_pos hv0
    rw [← hMv]; exact this
  have h := two_re_sub_qf_le_qf_inv hM hu x ((((lamMax M)⁻¹ : ℝ) : 𝕂) • x)
  have hq : qf M x ≤ lamMax M * RCLike.re (star x ⬝ᵥ x) := re_dotProduct_le_lamMax M x
  rw [qf_ofReal_smul] at h
  have hre : RCLike.re (star ((((lamMax M)⁻¹ : ℝ) : 𝕂) • x) ⬝ᵥ x) =
      (lamMax M)⁻¹ * RCLike.re (star x ⬝ᵥ x) := by
    rw [star_smul, smul_dotProduct, RCLike.star_def, RCLike.conj_ofReal, smul_eq_mul,
      RCLike.re_ofReal_mul]
  rw [hre] at h
  have hx0 : 0 ≤ RCLike.re (star x ⬝ᵥ x) := by
    have := dotProduct_star_self_nonneg x
    exact (RCLike.nonneg_iff.mp (by simp [dotProduct_comm])).1
  rw [div_eq_inv_mul]
  have h2 : (lamMax M)⁻¹ ^ 2 * qf M x ≤ (lamMax M)⁻¹ * RCLike.re (star x ⬝ᵥ x) := by
    calc (lamMax M)⁻¹ ^ 2 * qf M x ≤ (lamMax M)⁻¹ ^ 2 * (lamMax M * RCLike.re (star x ⬝ᵥ x)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (lamMax M)⁻¹ * RCLike.re (star x ⬝ᵥ x) := by field_simp
  linarith

/-- `qf M⁻¹ x + qf N⁻¹ x ≥ 4 qf (M + N)⁻¹ x` for positive semidefinite invertible `M`, `N`
(the inequality `M⁻¹ + N⁻¹ ≥ 4 (M + N)⁻¹` of the proof of Theorem 6.45, at one vector). -/
theorem four_qf_add_inv_le {M N : Matrix n n 𝕂} (hM : M.PosSemidef) (hMu : IsUnit M)
    (hN : N.PosSemidef) (hNu : IsUnit N) (x : n → 𝕂) :
    4 * qf (M + N)⁻¹ x ≤ qf M⁻¹ x + qf N⁻¹ x := by
  have hS : (M + N).PosSemidef := hM.add hN
  have hSu : IsUnit (M + N) := by
    have hMd : M.PosDef := hM.posDef_iff_isUnit.mpr hMu
    exact (hMd.add_posSemidef hN).isUnit
  set z := (M + N)⁻¹ *ᵥ x
  have hSz : (M + N) *ᵥ z = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSu), one_mulVec]
  have h1 := two_re_sub_qf_le_qf_inv hM hMu x ((2 : 𝕂) • z)
  have h2 := two_re_sub_qf_le_qf_inv hN hNu x ((2 : 𝕂) • z)
  have hz : qf (M + N) z = qf (M + N)⁻¹ x := by
    rw [qf, hSz, re_star_dotProduct_comm, qf]
  have hsplit : qf (M + N) z = qf M z + qf N z := by
    simp [qf, add_mulVec, dotProduct_add]
  have hre : RCLike.re (star ((2 : 𝕂) • z) ⬝ᵥ x) = 2 * qf (M + N)⁻¹ x := by
    rw [← hz, qf, ← hSz]
    simp [star_smul, smul_dotProduct]
  have hq : ∀ K : Matrix n n 𝕂, qf K ((2 : 𝕂) • z) = 4 * qf K z := fun K ↦ by
    have := qf_ofReal_smul K 2 z
    rw [RCLike.ofReal_ofNat] at this
    rw [this]; norm_num
  rw [hre, hq] at h1 h2
  linarith

/-! ### Rd-continuity and differentiation helpers -/

section Helpers

variable {m : Type*} [Fintype m]

omit [DecidableEq n] [Fintype m] in
theorem _root_.TimeScale.IsRdContinuous.mulVec' {M : ℝ → Matrix m n 𝕂} {v : ℝ → n → 𝕂}
    (hM : T.IsRdContinuous M) (hv : T.IsRdContinuous v) :
    T.IsRdContinuous (fun t ↦ M t *ᵥ v t) :=
  (hM.prodMk' hv).comp_continuous (h := fun p : Matrix m n 𝕂 × (n → 𝕂) ↦ p.1 *ᵥ p.2)
    (continuous_fst.matrix_mulVec continuous_snd)

omit [DecidableEq n] in
theorem _root_.TimeScale.IsRdContinuous.star_dotProduct {u z : ℝ → n → 𝕂}
    (hu : T.IsRdContinuous u) (hz : T.IsRdContinuous z) :
    T.IsRdContinuous (fun t ↦ star (u t) ⬝ᵥ z t) :=
  (hu.prodMk' hz).comp_continuous (h := fun p : (n → 𝕂) × (n → 𝕂) ↦ star p.1 ⬝ᵥ p.2)
    (continuous_fst.star.dotProduct continuous_snd)

omit [DecidableEq n] in
theorem _root_.TimeScale.IsRdContinuous.re' {f : ℝ → 𝕂} (hf : T.IsRdContinuous f) :
    T.IsRdContinuous (fun t ↦ RCLike.re (f t)) :=
  hf.comp_continuous RCLike.continuous_re

omit [DecidableEq n] in
theorem _root_.TimeScale.IsRdContinuous.qf {M : ℝ → Matrix n n 𝕂} {v : ℝ → n → 𝕂}
    (hM : T.IsRdContinuous M) (hv : T.IsRdContinuous v) :
    T.IsRdContinuous (fun t ↦ qf (M t) (v t)) :=
  (hv.star_dotProduct (hM.mulVec' hv)).re'

omit [DecidableEq n] in
theorem isRdContinuous_sigmaComp_of_continuousOn {α : Type*} [TopologicalSpace α] {f : ℝ → α}
    (hf : ContinuousOn f (T : Set ℝ)) : T.IsRdContinuous (fun t ↦ f (T.σ t)) :=
  (IsRdContinuous.of_continuousOn hf).sigmaComp

omit [DecidableEq n] in
/-- Product rule for `t ↦ u(t)* z(t)`. -/
theorem hasDeltaDerivAt_star_dotProduct {u z : ℝ → n → 𝕂} {u' z' : n → 𝕂} {t : ℝ}
    (hu : T.HasDeltaDerivAt u u' t) (hz : T.HasDeltaDerivAt z z' t) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ star (u s) ⬝ᵥ z s)
      (star u' ⬝ᵥ z (T.σ t) + star (u t) ⬝ᵥ z') t := by
  have hi : ∀ i, T.HasDeltaDerivAt (fun s ↦ star (u s i) * z s i)
      (star (u t i) * z' i + star (u' i) * z (T.σ t) i) t := fun i ↦ by
    have h1 := (hasDeltaDerivAt_pi.mp hu i).clm_comp
      (RCLike.conjCLE (K := 𝕂)).toContinuousLinearMap
    have h2 := hasDeltaDerivAt_pi.mp hz i
    simp only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply, ← RCLike.star_def] at h1
    exact h1.mul' h2 ht
  have h := hasDeltaDerivAt_finset_sum Finset.univ fun i _ ↦ hi i
  simp only [dotProduct, Pi.star_apply]
  convert h using 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ add_comm _ _

omit [DecidableEq n] in
/-- Product rule for `t ↦ M(t) y(t)`. -/
theorem hasDeltaDerivAt_mulVec {M : ℝ → Matrix m n 𝕂} {M' : Matrix m n 𝕂} {y : ℝ → n → 𝕂}
    {y' : n → 𝕂} {t : ℝ} (hM : HasMDerivAt T M M' t) (hy : T.HasDeltaDerivAt y y' t)
    (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ M s *ᵥ y s) (M t *ᵥ y' + M' *ᵥ y (T.σ t)) t := by
  refine hasDeltaDerivAt_pi.mpr fun i ↦ ?_
  have hj : ∀ j ∈ (Finset.univ : Finset n), T.HasDeltaDerivAt (fun s ↦ M s i j * y s j)
      (M t i j * y' j + M' i j * y (T.σ t) j) t := fun j _ ↦
    (hM i j).mul' (hasDeltaDerivAt_pi.mp hy j) ht
  have h := hasDeltaDerivAt_finset_sum Finset.univ hj
  simp only [mulVec, dotProduct, Pi.add_apply]
  convert h using 1
  rw [← Finset.sum_add_distrib]

end Helpers

/-! ### The system (6.12) -/

/-- The standing hypotheses of §6.5 on (6.12): `A`, `B`, `G` rd-continuous, `I - μ A`
invertible on `T^κ`, and `B`, `G` positive semidefinite on `T`. -/
structure HamHyp (T : TimeScale) (A B G : ℝ → Matrix n n 𝕂) : Prop where
  rdContinuous_A : T.IsRdContinuous A
  rdContinuous_B : T.IsRdContinuous B
  rdContinuous_G : T.IsRdContinuous G
  isUnit : ∀ t ∈ T.kappa, IsUnit (1 - T.μ t • A t)
  posSemidef_B : ∀ t ∈ T, (B t).PosSemidef
  posSemidef_G : ∀ t ∈ T, (G t).PosSemidef

/-- `(y, v)` is *admissible* for (6.12): `y^Δ = A y^σ + B v` on `T^κ`, with `v` rd-continuous. -/
structure IsHamAdmissible (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) (y v : ℝ → n → 𝕂) :
    Prop where
  hasDeltaDerivAt : ∀ t ∈ T.kappa, T.HasDeltaDerivAt y (A t *ᵥ y (T.σ t) + B t *ᵥ v t) t
  rdContinuous : T.IsRdContinuous v

/-- `(x, u)` solves (6.12): `x^Δ = A x^σ + B u` and `u^Δ = -G x^σ - A* u` on `T^κ`. -/
structure IsHamSolution (T : TimeScale) (A B G : ℝ → Matrix n n 𝕂) (x u : ℝ → n → 𝕂) : Prop
    extends IsHamAdmissible T A B x u where
  hasDeltaDerivAt_u : ∀ t ∈ T.kappa,
    T.HasDeltaDerivAt u (-(G t *ᵥ x (T.σ t)) - (A t)ᴴ *ᵥ u t) t

/-- The quadratic functional `F(y, v) = ∫_a^b (v* B v - (y^σ)* G y^σ)(t) Δt`. -/
noncomputable def hamFunctional (T : TimeScale) (B G : ℝ → Matrix n n 𝕂) (a b : ℝ)
    (y v : ℝ → n → 𝕂) : ℝ :=
  T.deltaIntegral (fun t ↦ qf (B t) (v t) - qf (G t) (y (T.σ t))) a b

variable {A B G : ℝ → Matrix n n 𝕂}

omit [DecidableEq n] in
theorem IsHamAdmissible.continuousOn {y v : ℝ → n → 𝕂} (hy : IsHamAdmissible T A B y v) :
    ContinuousOn y (T : Set ℝ) :=
  T.continuousOn_of_hasDeltaDerivAt hy.hasDeltaDerivAt

omit [DecidableEq n] in
theorem IsHamAdmissible.sub {x u y v : ℝ → n → 𝕂} (hy : IsHamAdmissible T A B y v)
    (hx : IsHamAdmissible T A B x u) :
    IsHamAdmissible T A B (fun t ↦ y t - x t) (fun t ↦ v t - u t) where
  hasDeltaDerivAt t ht := by
    have h := (hy.hasDeltaDerivAt t ht).sub (hx.hasDeltaDerivAt t ht)
    convert h using 1
    rw [mulVec_sub, mulVec_sub]; abel
  rdContinuous := hy.rdContinuous.sub hx.rdContinuous

theorem isRdContinuous_hamIntegrand (h : HamHyp T A B G) {y v : ℝ → n → 𝕂}
    (hy : IsHamAdmissible T A B y v) :
    T.IsRdContinuous (fun t ↦ qf (B t) (v t) - qf (G t) (y (T.σ t))) :=
  (h.rdContinuous_B.qf hy.rdContinuous).sub
    (h.rdContinuous_G.qf (isRdContinuous_sigmaComp_of_continuousOn hy.continuousOn))

/-- **Lemma 6.42.** If `(x, u)` solves (6.12) and `(y, v)` is admissible, then
`F(y, v) - F(x, u) = F(y - x, v - u) + 2 Re [(y - x)*(b) u(b) - (y - x)*(a) u(a)]`. -/
theorem hamFunctional_sub (h : HamHyp T A B G) {x u y v : ℝ → n → 𝕂}
    (hx : IsHamSolution T A B G x u) (hy : IsHamAdmissible T A B y v) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) :
    hamFunctional T B G a b y v - hamFunctional T B G a b x u =
      hamFunctional T B G a b (fun t ↦ y t - x t) (fun t ↦ v t - u t) +
        2 * RCLike.re (star (y b - x b) ⬝ᵥ u b - star (y a - x a) ⬝ᵥ u a) := by
  set z : ℝ → n → 𝕂 := fun t ↦ y t - x t with hzdef
  have hz := hy.sub hx.toIsHamAdmissible
  have hxc := hx.continuousOn
  have hzc := hz.continuousOn
  have huc : ContinuousOn u (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hx.hasDeltaDerivAt_u
  -- The derivative of `h(t) = u(t)* z(t)`.
  set u' : ℝ → n → 𝕂 := fun t ↦ -(G t *ᵥ x (T.σ t)) - (A t)ᴴ *ᵥ u t
  set z' : ℝ → n → 𝕂 := fun t ↦ A t *ᵥ z (T.σ t) + B t *ᵥ (v t - u t)
  set hd : ℝ → 𝕂 := fun t ↦ star (u' t) ⬝ᵥ z (T.σ t) + star (u t) ⬝ᵥ z' t
  have hderiv : ∀ t ∈ T.kappa,
      T.HasDeltaDerivAt (fun s ↦ 2 * RCLike.re (star (u s) ⬝ᵥ z s)) (2 * RCLike.re (hd t)) t := by
    intro t ht
    have h1 := hasDeltaDerivAt_star_dotProduct (hx.hasDeltaDerivAt_u t ht) (hz.hasDeltaDerivAt t ht)
      (T.kappa_subset ht)
    have h2 := (h1.clm_comp (RCLike.reCLM (K := 𝕂))).const_smul 2
    simp only [RCLike.reCLM_apply, smul_eq_mul] at h2
    exact h2
  have hrd_u' : T.IsRdContinuous u' :=
    (h.rdContinuous_G.mulVec' (isRdContinuous_sigmaComp_of_continuousOn hxc)).neg.sub
      (h.rdContinuous_A.conjTranspose'.mulVec' (IsRdContinuous.of_continuousOn huc))
  have hrd_z' : T.IsRdContinuous z' :=
    (h.rdContinuous_A.mulVec' (isRdContinuous_sigmaComp_of_continuousOn hzc)).add
      (h.rdContinuous_B.mulVec' hz.rdContinuous)
  have hrd_hd : T.IsRdContinuous (fun t ↦ 2 * RCLike.re (hd t)) :=
    ((hrd_u'.star_dotProduct (isRdContinuous_sigmaComp_of_continuousOn hzc)).add
      ((IsRdContinuous.of_continuousOn huc).star_dotProduct hrd_z')).re'.const_mul 2
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd_hd hderiv ha hb
  -- The pointwise identity.
  have hpt : ∀ t ∈ T, (qf (B t) (v t) - qf (G t) (y (T.σ t))) -
      (qf (B t) (u t) - qf (G t) (x (T.σ t))) -
      (qf (B t) (v t - u t) - qf (G t) (z (T.σ t))) = 2 * RCLike.re (hd t) := by
    intro t ht
    have hB := qf_sub_qf_sub_qf (h.posSemidef_B t ht).isHermitian (v t) (u t)
    have hG := qf_sub_qf_sub_qf (h.posSemidef_G t ht).isHermitian (y (T.σ t)) (x (T.σ t))
    have hGe := (h.posSemidef_G t ht).isHermitian.eq
    have e : RCLike.re (hd t) = RCLike.re (star (u t) ⬝ᵥ B t *ᵥ (v t - u t)) -
        RCLike.re (star (x (T.σ t)) ⬝ᵥ G t *ᵥ (y (T.σ t) - x (T.σ t))) := by
      simp only [hd, u', z', hzdef, star_sub, star_neg, sub_dotProduct, neg_dotProduct,
        star_mulVec_dotProduct, conjTranspose_conjTranspose, hGe, dotProduct_add, map_add,
        map_sub, map_neg]
      ring
    rw [e]
    simp only [hzdef] at hG ⊢
    linarith
  have hsplit : hamFunctional T B G a b y v - hamFunctional T B G a b x u -
      hamFunctional T B G a b z (fun t ↦ v t - u t) =
      T.deltaIntegral (fun t ↦ 2 * RCLike.re (hd t)) a b := by
    simp only [hamFunctional]
    rw [← T.deltaIntegral_sub (isRdContinuous_hamIntegrand h hy)
      (isRdContinuous_hamIntegrand h hx.toIsHamAdmissible) ha hb,
      ← T.deltaIntegral_sub ((isRdContinuous_hamIntegrand h hy).sub
        (isRdContinuous_hamIntegrand h hx.toIsHamAdmissible))
        (isRdContinuous_hamIntegrand h hz) ha hb]
    exact T.deltaIntegral_congr_on hpt a b
  rw [hftc] at hsplit
  have hb' : RCLike.re (star (u b) ⬝ᵥ z b) = RCLike.re (star (z b) ⬝ᵥ u b) :=
    (re_star_dotProduct_comm _ _).symm
  have ha' : RCLike.re (star (u a) ⬝ᵥ z a) = RCLike.re (star (z a) ⬝ᵥ u a) :=
    (re_star_dotProduct_comm _ _).symm
  simp only [hzdef] at hb' ha' hsplit
  rw [map_sub]
  linarith

/-! ### The matrices `W` and `F` -/

omit [DecidableEq n] in
theorem _root_.TimeScale.IsRdContinuous.matrix_mul' {M N : ℝ → Matrix n n 𝕂}
    (hM : T.IsRdContinuous M) (hN : T.IsRdContinuous N) :
    T.IsRdContinuous (fun t ↦ M t * N t) :=
  (hM.prodMk' hN).comp_continuous (h := fun p : Matrix n n 𝕂 × Matrix n n 𝕂 ↦ p.1 * p.2)
    (continuous_fst.matrix_mul continuous_snd)

omit [DecidableEq n] [Fintype n] in
theorem _root_.TimeScale.IsRdContinuous.matrix_apply {M : ℝ → Matrix n n 𝕂}
    (hM : T.IsRdContinuous M) (i j : n) : T.IsRdContinuous (fun t ↦ M t i j) :=
  hM.comp_continuous (h := fun N : Matrix n n 𝕂 ↦ N i j) ((continuous_apply j).comp
    (continuous_apply i))

omit [DecidableEq n] in
theorem isRdContinuous_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂}
    (hf : ∀ i ∈ s, T.IsRdContinuous (f i)) : T.IsRdContinuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRdContinuous_const T (0 : 𝕂)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [DecidableEq n] in
/-- A `Δ`-integral of a finite sum of rd-continuous scalar functions. -/
theorem deltaIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → 𝕂}
    (hf : ∀ i, T.IsRdContinuous (f i)) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ ∑ i ∈ s, f i t) a b = ∑ i ∈ s, T.deltaIntegral (f i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deltaIntegral]
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [T.deltaIntegral_add (hf j) (isRdContinuous_finset_sum' s fun i _ ↦ hf i) ha hb, ih]

omit [DecidableEq n] in
/-- The real part commutes with the `Δ`-integral. -/
theorem deltaIntegral_re {f : ℝ → 𝕂} (hf : T.IsRdContinuous f) {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ RCLike.re (f t)) a b = RCLike.re (T.deltaIntegral f a b) :=
  deltaIntegral_clm (RCLike.reCLM (K := 𝕂)) hf ha hb

/-- Under `HamHyp`, `-A*` is regressive: `I + μ (-A*) = (I - μ A)*`. -/
theorem HamHyp.isMRegressive (h : HamHyp T A B G) : IsMRegressive T (fun s ↦ -(A s)ᴴ) where
  rdContinuous := h.rdContinuous_A.conjTranspose'.neg
  isUnit t ht := by
    have hu := (h.isUnit t ht).star
    convert hu using 1
    rw [star_eq_conjTranspose, conjTranspose_sub, conjTranspose_one, conjTranspose_smul,
      star_trivial, smul_neg, sub_eq_add_neg]

/-- `W(t, p) = e_{-A*}(t, p)`, the fundamental matrix of `u^Δ = -A* u`. -/
noncomputable def hamW (T : TimeScale) (A : ℝ → Matrix n n 𝕂) (t p : ℝ) : Matrix n n 𝕂 :=
  mExp T (fun s ↦ -(A s)ᴴ) t p

/-- `F(r, s; p) = ∫_r^s W*(t, p) B(t) W(t, p) Δt`, defined entrywise. -/
noncomputable def hamF (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) (p r s : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ T.deltaIntegral (fun t ↦ ((hamW T A t p)ᴴ * B t * hamW T A t p) i j) r s

theorem HamHyp.isRdContinuous_hamW (h : HamHyp T A B G) {p : ℝ} (hp : p ∈ T) :
    T.IsRdContinuous (fun t ↦ hamW T A t p) :=
  IsRdContinuous.of_continuousOn (continuousOn_mExp h.isMRegressive hp)

theorem HamHyp.isRdContinuous_hamF_integrand (h : HamHyp T A B G) {p : ℝ} (hp : p ∈ T) :
    T.IsRdContinuous (fun t ↦ (hamW T A t p)ᴴ * B t * hamW T A t p) :=
  ((h.isRdContinuous_hamW hp).conjTranspose'.matrix_mul' h.rdContinuous_B).matrix_mul'
    (h.isRdContinuous_hamW hp)

/-- The quadratic form of `F` is the integral of the quadratic forms:
`η* F η = ∫_r^s (W η)* B (W η) Δt`. -/
theorem HamHyp.qf_hamF (h : HamHyp T A B G) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (η : n → 𝕂) :
    qf (hamF T A B p r s) η = T.deltaIntegral (fun t ↦ qf (B t) (hamW T A t p *ᵥ η)) r s := by
  set X : ℝ → Matrix n n 𝕂 := fun t ↦ (hamW T A t p)ᴴ * B t * hamW T A t p
  have hX := h.isRdContinuous_hamF_integrand hp
  have hXij : ∀ i j, T.IsRdContinuous (fun t ↦ star (η i) * X t i j * η j) := fun i j ↦
    ((hX.matrix_apply i j).const_mul (star (η i))).mul (isRdContinuous_const T (η j))
  have hpt : ∀ t, qf (B t) (hamW T A t p *ᵥ η) =
      RCLike.re (∑ i, ∑ j, star (η i) * X t i j * η j) := fun t ↦ by
    rw [qf, star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec]
    simp only [X, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  have hrd : T.IsRdContinuous (fun t ↦ ∑ i, ∑ j, star (η i) * X t i j * η j) := by
    exact isRdContinuous_finset_sum' _ fun i _ ↦ isRdContinuous_finset_sum' _ fun j _ ↦ hXij i j
  simp_rw [hpt]
  rw [deltaIntegral_re hrd hr hs, qf]
  congr 1
  rw [deltaIntegral_finset_sum _ (fun i ↦ ?_) hr hs]
  · simp only [dotProduct, mulVec, Pi.star_apply, hamF, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [deltaIntegral_finset_sum _ (hXij i) hr hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_comm _ (η j), ← mul_assoc]
    rw [deltaIntegral_const_mul, mul_comm (η j)]
  · exact isRdContinuous_finset_sum' _ fun j _ ↦ hXij i j


theorem HamHyp.hamW_self (h : HamHyp T A B G) {p : ℝ} (hp : p ∈ T) : hamW T A p p = 1 :=
  mExp_self h.isMRegressive hp

/-- If `y^Δ = A y^σ + B v`, then `(W*(·, p) y)^Δ = W*(·, p) B v`. -/
theorem HamHyp.hasDeltaDerivAt_hamW_mulVec (h : HamHyp T A B G) {y v : ℝ → n → 𝕂}
    (hy : IsHamAdmissible T A B y v) {p t : ℝ} (hp : p ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun r ↦ (hamW T A r p)ᴴ *ᵥ y r) ((hamW T A t p)ᴴ *ᵥ (B t *ᵥ v t)) t := by
  have hW := (hasMDerivAt_mExp h.isMRegressive hp ht).conjTranspose
  have h1 := hasDeltaDerivAt_mulVec hW (hy.hasDeltaDerivAt t ht) (T.kappa_subset ht)
  convert h1 using 1
  · rfl
  unfold hamW
  rw [conjTranspose_mul, conjTranspose_neg, conjTranspose_conjTranspose, mul_neg,
    neg_mulVec, ← mulVec_mulVec, mulVec_add]
  abel

/-- The key estimate behind Lemma 6.43: for every `η`,
`2 Re η* ξ ≤ η* F η + ∫_r^s v* B v`, where `ξ = W*(s, p) y(s) - W*(r, p) y(r)`. -/
theorem HamHyp.two_re_le_qf_hamF_add (h : HamHyp T A B G) {y v : ℝ → n → 𝕂}
    (hy : IsHamAdmissible T A B y v) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (hrs : r ≤ s) (η : n → 𝕂) :
    2 * RCLike.re (star η ⬝ᵥ ((hamW T A s p)ᴴ *ᵥ y s - (hamW T A r p)ᴴ *ᵥ y r)) ≤
      qf (hamF T A B p r s) η + T.deltaIntegral (fun t ↦ qf (B t) (v t)) r s := by
  have hWrd := h.isRdContinuous_hamW hp
  have hWη : T.IsRdContinuous (fun t ↦ hamW T A t p *ᵥ η) :=
    hWrd.mulVec' (isRdContinuous_const T η)
  have hBv : T.IsRdContinuous (fun t ↦ B t *ᵥ v t) := h.rdContinuous_B.mulVec' hy.rdContinuous
  have hrd : T.IsRdContinuous
      (fun t ↦ RCLike.re (star (hamW T A t p *ᵥ η) ⬝ᵥ B t *ᵥ v t)) :=
    (hWη.star_dotProduct hBv).re'
  have hderiv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt
      (fun r ↦ RCLike.re (star η ⬝ᵥ (hamW T A r p)ᴴ *ᵥ y r))
      (RCLike.re (star (hamW T A t p *ᵥ η) ⬝ᵥ B t *ᵥ v t)) t := by
    intro t ht
    have h1 := hasDeltaDerivAt_star_dotProduct (T.hasDeltaDerivAt_const η t)
      (h.hasDeltaDerivAt_hamW_mulVec hy hp ht) (T.kappa_subset ht)
    have h2 := h1.clm_comp (RCLike.reCLM (K := 𝕂))
    simp only [RCLike.reCLM_apply, star_zero, zero_dotProduct, zero_add] at h2
    rwa [star_mulVec_dotProduct]
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hrd hderiv hr hs
  have hmono := T.deltaIntegral_mono (hrd.const_mul 2)
    ((h.rdContinuous_B.qf hWη).add (h.rdContinuous_B.qf hy.rdContinuous)) hr hs hrs
    (fun t ht ↦ two_re_le_qf_add_qf (h.posSemidef_B t ht.1) _ _)
  rw [deltaIntegral_const_mul, hftc, T.deltaIntegral_add (h.rdContinuous_B.qf hWη)
    (h.rdContinuous_B.qf hy.rdContinuous) hr hs, ← h.qf_hamF hp hr hs] at hmono
  rw [dotProduct_sub, map_sub]
  exact hmono

/-- **Lemma 6.43** (with an arbitrary base point `p` of `W`). If `(y, v)` is admissible,
`r ≤ s` and `F = ∫_r^s W*(t, p) B W(t, p) Δt` is invertible, then with
`ξ = W*(s, p) y(s) - W*(r, p) y(r)`, `ξ* F⁻¹ ξ ≤ ∫_r^s v* B v Δt`. -/
theorem HamHyp.qf_inv_le_deltaIntegral_of_base (h : HamHyp T A B G) {y v : ℝ → n → 𝕂}
    (hy : IsHamAdmissible T A B y v) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (hrs : r ≤ s) (hF : IsUnit (hamF T A B p r s)) :
    qf (hamF T A B p r s)⁻¹ ((hamW T A s p)ᴴ *ᵥ y s - (hamW T A r p)ᴴ *ᵥ y r) ≤
      T.deltaIntegral (fun t ↦ qf (B t) (v t)) r s := by
  set F := hamF T A B p r s
  set ξ := (hamW T A s p)ᴴ *ᵥ y s - (hamW T A r p)ᴴ *ᵥ y r
  have key := h.two_re_le_qf_hamF_add hy hp hr hs hrs (F⁻¹ *ᵥ ξ)
  have hFF : F *ᵥ (F⁻¹ *ᵥ ξ) = ξ := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec]
  have e : RCLike.re (star (F⁻¹ *ᵥ ξ) ⬝ᵥ ξ) = qf F⁻¹ ξ := by
    rw [re_star_dotProduct_comm, qf]
  have e' : qf F (F⁻¹ *ᵥ ξ) = qf F⁻¹ ξ := by rw [qf, hFF, e]
  rw [e, e'] at key
  linarith

/-- **Lemma 6.43.** If `(y, v)` is admissible, `r ≤ s` and `F(s, r) = ∫_r^s W*(t, r) B W(t, r) Δt`
is invertible, then
`∫_r^s v* B v Δt ≥ [W*(s, r) y(s) - y(r)]* F⁻¹(s, r) [W*(s, r) y(s) - y(r)]`. -/
theorem HamHyp.qf_inv_le_hamFunctional_B (h : HamHyp T A B G) {y v : ℝ → n → 𝕂}
    (hy : IsHamAdmissible T A B y v) {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s)
    (hF : IsUnit (hamF T A B r r s)) :
    qf (hamF T A B r r s)⁻¹ ((hamW T A s r)ᴴ *ᵥ y s - y r) ≤
      T.deltaIntegral (fun t ↦ qf (B t) (v t)) r s := by
  have := h.qf_inv_le_deltaIntegral_of_base hy hr hr hs hrs hF
  rwa [h.hamW_self hr, conjTranspose_one, one_mulVec] at this


/-! ### Entrywise matrix integrals and properties of `F` -/

/-- The entrywise `Δ`-integral of a matrix-valued function. -/
noncomputable def mInt (T : TimeScale) (Y : ℝ → Matrix n n 𝕂) (r s : ℝ) : Matrix n n 𝕂 :=
  Matrix.of fun i j ↦ T.deltaIntegral (fun t ↦ Y t i j) r s

theorem hamF_eq_mInt (T : TimeScale) (A B : ℝ → Matrix n n 𝕂) (p r s : ℝ) :
    hamF T A B p r s = mInt T (fun t ↦ (hamW T A t p)ᴴ * B t * hamW T A t p) r s := rfl

omit [DecidableEq n] [Fintype n] in
theorem mInt_congr {Y Z : ℝ → Matrix n n 𝕂} (h : ∀ t ∈ T, Y t = Z t) (r s : ℝ) :
    mInt T Y r s = mInt T Z r s := by
  ext i j
  exact T.deltaIntegral_congr_on (fun t ht ↦ by rw [h t ht]) r s

omit [DecidableEq n] in
theorem mInt_mul {Y : ℝ → Matrix n n 𝕂} (hY : T.IsRdContinuous Y) (P Q : Matrix n n 𝕂)
    {r s : ℝ} (hr : r ∈ T) (hs : s ∈ T) :
    mInt T (fun t ↦ P * Y t * Q) r s = P * mInt T Y r s * Q := by
  ext i j
  simp only [mInt, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  have hkl : ∀ k l, T.IsRdContinuous (fun t ↦ P i k * Y t k l * Q l j) := fun k l ↦
    ((hY.matrix_apply k l).const_mul (P i k)).mul (isRdContinuous_const T (Q l j))
  rw [deltaIntegral_finset_sum _ (fun l ↦ isRdContinuous_finset_sum' _ fun k _ ↦ hkl k l) hr hs]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [deltaIntegral_finset_sum _ (fun k ↦ hkl k l) hr hs]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [mul_right_comm (P i k) _ (Q l j)]
  rw [deltaIntegral_const_mul, mul_right_comm]

omit [DecidableEq n] [Fintype n] in
theorem mInt_conjTranspose {Y : ℝ → Matrix n n 𝕂} (hY : T.IsRdContinuous Y) {r s : ℝ}
    (hr : r ∈ T) (hs : s ∈ T) : (mInt T Y r s)ᴴ = mInt T (fun t ↦ (Y t)ᴴ) r s := by
  ext i j
  simp only [mInt, conjTranspose_apply, Matrix.of_apply]
  have := deltaIntegral_clm (RCLike.conjCLE (K := 𝕂)).toContinuousLinearMap
    (hY.matrix_apply j i) hr hs
  simp only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply] at this
  rw [RCLike.star_def, ← this]

omit [DecidableEq n] [Fintype n] in
theorem mInt_add_adjacent {Y : ℝ → Matrix n n 𝕂} (hY : T.IsRdContinuous Y) {a b c : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) : mInt T Y a b + mInt T Y b c = mInt T Y a c := by
  ext i j
  exact T.deltaIntegral_add_adjacent (hY.matrix_apply i j) ha hb hc

theorem HamHyp.hamF_add_adjacent (h : HamHyp T A B G) {p a b c : ℝ} (hp : p ∈ T) (ha : a ∈ T)
    (hb : b ∈ T) (hc : c ∈ T) : hamF T A B p a b + hamF T A B p b c = hamF T A B p a c :=
  mInt_add_adjacent (h.isRdContinuous_hamF_integrand hp) ha hb hc

theorem HamHyp.isHermitian_hamF (h : HamHyp T A B G) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T)
    (hs : s ∈ T) : (hamF T A B p r s).IsHermitian := by
  rw [IsHermitian, hamF_eq_mInt, mInt_conjTranspose (h.isRdContinuous_hamF_integrand hp) hr hs]
  refine mInt_congr (fun t ht ↦ ?_) r s
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    (h.posSemidef_B t ht).isHermitian.eq, Matrix.mul_assoc]

theorem HamHyp.posSemidef_hamF (h : HamHyp T A B G) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T)
    (hs : s ∈ T) (hrs : r ≤ s) : (hamF T A B p r s).PosSemidef := by
  refine posSemidef_of_re_nonneg (h.isHermitian_hamF hp hr hs) fun η ↦ ?_
  have := h.qf_hamF hp hr hs η
  rw [qf] at this
  rw [this]
  have hmono := T.deltaIntegral_mono (isRdContinuous_const T 0)
    (h.rdContinuous_B.qf ((h.isRdContinuous_hamW hp).mulVec' (isRdContinuous_const T η))) hr hs
    hrs (fun t ht ↦ qf_nonneg (h.posSemidef_B t ht.1) _)
  rwa [T.deltaIntegral_const hr hs, smul_zero] at hmono

/-- Change of the base point of `W`: `F(r, s; q) = W*(p, q) F(r, s; p) W(p, q)`. -/
theorem HamHyp.hamF_base_change (h : HamHyp T A B G) {p q r s : ℝ} (hp : p ∈ T) (hq : q ∈ T)
    (hr : r ∈ T) (hs : s ∈ T) :
    hamF T A B q r s = (hamW T A p q)ᴴ * hamF T A B p r s * hamW T A p q := by
  rw [hamF_eq_mInt, hamF_eq_mInt, ← mInt_mul (h.isRdContinuous_hamF_integrand hp) _ _ hr hs]
  refine mInt_congr (fun t ht ↦ ?_) r s
  have hW : hamW T A t q = hamW T A t p * hamW T A p q :=
    (mExp_mul_mExp h.isMRegressive hq hp ht).symm
  rw [hW, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem HamHyp.isUnit_hamF_iff (h : HamHyp T A B G) {p q r s : ℝ} (hp : p ∈ T) (hq : q ∈ T)
    (hr : r ∈ T) (hs : s ∈ T) : IsUnit (hamF T A B q r s) ↔ IsUnit (hamF T A B p r s) := by
  have hK : IsUnit (hamW T A p q) := isUnit_mExp h.isMRegressive hq hp
  rw [h.hamF_base_change hp hq hr hs, isUnit_iff_isUnit_det, isUnit_iff_isUnit_det _, det_mul,
    det_mul, IsUnit.mul_iff, IsUnit.mul_iff, det_conjTranspose]
  have hd := (isUnit_iff_isUnit_det _).mp hK
  have hd' : IsUnit (star (hamW T A p q).det) := hd.star
  tauto

/-- **Remark 6.44.** If `B(t)` is positive definite on `[r, s)`, `r < s`, then `F(r, s; p)` is
invertible, so the invertibility assumption of Lemma 6.43 can be dropped. -/
theorem HamHyp.isUnit_hamF_of_posDef (h : HamHyp T A B G) {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T)
    (hs : s ∈ T) (hrs : r < s) (hB : ∀ t ∈ T, r ≤ t → t < s → (B t).PosDef) :
    IsUnit (hamF T A B p r s) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨η, hη, hFη⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have hpos : 0 < qf (hamF T A B p r s) η := by
    rw [h.qf_hamF hp hr hs]
    refine deltaIntegral_pos (h.rdContinuous_B.qf ((h.isRdContinuous_hamW hp).mulVec'
      (isRdContinuous_const T η))) hr hs hrs fun t ht ↦ ?_
    have hWη : hamW T A t p *ᵥ η ≠ 0 := by
      intro h0
      have hinj := mulVec_injective_iff_isUnit.mpr (isUnit_mExp h.isMRegressive hp ht.1)
      exact hη (hinj (h0.trans (mulVec_zero _).symm))
    exact (hB t ht.1 ht.2.1 ht.2.2).re_dotProduct_pos hWη
  rw [qf, hFη, dotProduct_zero, map_zero] at hpos
  exact lt_irrefl _ hpos

/-- **Remark 6.46.** If `A = 0`, then `W = I` and `F = ∫ B(t) Δt`. -/
theorem hamF_of_A_eq_zero {B : ℝ → Matrix n n 𝕂} {p r s : ℝ} (hp : p ∈ T) :
    hamF T 0 B p r s = mInt T B r s := by
  rw [hamF_eq_mInt]
  refine mInt_congr (fun t ht ↦ ?_) r s
  have h0 : (fun s ↦ -((0 : ℝ → Matrix n n 𝕂) s)ᴴ) = 0 := by funext s; simp
  rw [hamW, h0, mExp_zero hp t ht, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- **Remark 6.46.** If moreover `B = I`, then `F = (s - r) I`. -/
theorem hamF_of_A_eq_zero_of_B_eq_one {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T) :
    hamF T (0 : ℝ → Matrix n n 𝕂) 1 p r s = (s - r) • (1 : Matrix n n 𝕂) := by
  rw [hamF_of_A_eq_zero hp]
  ext i j
  simp only [mInt, Matrix.of_apply, Pi.one_apply]
  rw [T.deltaIntegral_const hr hs, Matrix.smul_apply]


/-! ### Lyapunov inequalities -/

omit [DecidableEq n] in
theorem qf_neg_vec (M : Matrix n n 𝕂) (v : n → 𝕂) : qf M (-v) = qf M v := by
  simp [qf, mulVec_neg]

/-- `(M + N)⁻¹ ≤ M⁻¹` for `M > 0` and `N ≥ 0`, at one vector. -/
theorem qf_inv_add_le {M N : Matrix n n 𝕂} (hM : M.PosSemidef) (hMu : IsUnit M)
    (hN : N.PosSemidef) (x : n → 𝕂) : qf (M + N)⁻¹ x ≤ qf M⁻¹ x := by
  have hSu : IsUnit (M + N) := ((hM.posDef_iff_isUnit.mpr hMu).add_posSemidef hN).isUnit
  set y := (M + N)⁻¹ *ᵥ x
  have hSy : (M + N) *ᵥ y = x := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hSu), one_mulVec]
  have h1 := two_re_sub_qf_le_qf_inv hM hMu x y
  have hre : RCLike.re (star y ⬝ᵥ x) = qf (M + N)⁻¹ x := by rw [re_star_dotProduct_comm, qf]
  have hSq : qf (M + N) y = qf (M + N)⁻¹ x := by rw [qf, hSy, hre]
  have hsplit : qf (M + N) y = qf M y + qf N y := by simp [qf, add_mulVec, dotProduct_add]
  have hN0 := qf_nonneg hN y
  linarith

omit [DecidableEq n] in
theorem re_star_dotProduct_self (v : n → 𝕂) : RCLike.re (star v ⬝ᵥ v) = ∑ k, ‖v k‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, RCLike.conj_mul, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← RCLike.ofReal_pow, RCLike.ofReal_re]

omit [DecidableEq n] in
/-- `|v|² > 0` for `v ≠ 0`. -/
theorem re_star_dotProduct_self_pos {v : n → 𝕂} (hv : v ≠ 0) : 0 < RCLike.re (star v ⬝ᵥ v) := by
  rw [re_star_dotProduct_self]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  have hk' : 0 < ‖v k‖ := norm_pos_iff.mpr hk
  exact Finset.sum_pos' (fun _ _ ↦ by positivity) ⟨k, Finset.mem_univ k, by positivity⟩

section LamMax

variable [Nonempty n]

theorem lamMax_le_sum_norm (D : Matrix n n 𝕂) : lamMax D ≤ ∑ i, ∑ j, ‖D i j‖ := by
  refine lamMax_le_of_forall fun v ↦ ?_
  set N := RCLike.re (star v ⬝ᵥ v)
  have hN : ∀ k, ‖v k‖ ^ 2 ≤ N := fun k ↦ by
    rw [show N = _ from re_star_dotProduct_self v]
    exact Finset.single_le_sum (f := fun k ↦ ‖v k‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ k)
  have hvv : ∀ i j, ‖v i‖ * ‖v j‖ ≤ N := fun i j ↦ by
    nlinarith [two_mul_le_add_sq ‖v i‖ ‖v j‖, hN i, hN j]
  have e : star v ⬝ᵥ D *ᵥ v = ∑ i, ∑ j, star (v i) * D i j * v j := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]
  calc RCLike.re (star v ⬝ᵥ D *ᵥ v) ≤ ‖star v ⬝ᵥ D *ᵥ v‖ := RCLike.re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖star (v i) * D i j * v j‖ := by
      rw [e]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖D i j‖ * N := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      rw [norm_mul, norm_mul, norm_star]
      nlinarith [hvv i j, norm_nonneg (D i j)]
    _ = (∑ i, ∑ j, ‖D i j‖) * N := by simp only [Finset.sum_mul]

/-- `λ_max` is continuous. -/
theorem continuous_lamMax : Continuous (lamMax : Matrix n n 𝕂 → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro N
  set K : Matrix n n 𝕂 → ℝ := fun M ↦ ∑ i, ∑ j, ‖(M - N) i j‖
  have hK : Continuous K := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    exact ((continuous_id.sub continuous_const).matrix_elem i j).norm
  have hb : ∀ M, ‖lamMax M - lamMax N‖ ≤ K M := fun M ↦ by
    have h1 := lamMax_add_le N (M - N)
    have h2 := lamMax_add_le M (N - M)
    rw [add_sub_cancel] at h1 h2
    have h3 := lamMax_le_sum_norm (M - N)
    have h4 := lamMax_le_sum_norm (N - M)
    have e : ∑ i, ∑ j, ‖(N - M) i j‖ = K M := by
      simp only [K, Matrix.sub_apply, norm_sub_rev]
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hK0 : Filter.Tendsto K (𝓝 N) (𝓝 0) := by
    have := hK.tendsto N
    simpa [K] using this
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero_norm (fun M ↦ by rw [norm_norm]; exact hb M) hK0)

/-- `ν(t) = λ_max(G(t))` is rd-continuous. -/
theorem HamHyp.isRdContinuous_lamMax_G (h : HamHyp T A B G) :
    T.IsRdContinuous (fun t ↦ lamMax (G t)) :=
  h.rdContinuous_G.comp_continuous continuous_lamMax

end LamMax

/-- If `(x, u)` solves (6.12) and `x* u` vanishes at `a` and `b`, then `F(x, u) = 0`. -/
theorem HamHyp.hamFunctional_eq_zero (h : HamHyp T A B G) {x u : ℝ → n → 𝕂}
    (hx : IsHamSolution T A B G x u) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hxa : star (x a) ⬝ᵥ u a = 0) (hxb : star (x b) ⬝ᵥ u b = 0) :
    hamFunctional T B G a b x u = 0 := by
  have h0 : IsHamAdmissible T A B (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun t _ ↦ by simpa using T.hasDeltaDerivAt_const (0 : n → 𝕂) t, isRdContinuous_const T 0⟩
  have key := hamFunctional_sub h hx h0 ha hb
  have e0 : hamFunctional T B G a b (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    simp only [hamFunctional, qf, mulVec_zero, dotProduct_zero, map_zero, sub_self]
    rw [T.deltaIntegral_const ha hb, smul_zero]
  have eneg : hamFunctional T B G a b (fun t ↦ 0 - x t) (fun t ↦ 0 - u t) =
      hamFunctional T B G a b x u := by
    simp only [hamFunctional, zero_sub, qf_neg_vec]
  rw [e0, eneg] at key
  simp only [zero_sub, star_neg, neg_dotProduct, hxa, hxb, neg_zero, sub_zero, map_zero,
    mul_zero, add_zero] at key
  linarith

/-- If `F(x, u) = 0`, then `∫_a^b u* B u Δt = ∫_a^b (x^σ)* G x^σ Δt`. -/
theorem HamHyp.deltaIntegral_qf_B_eq (h : HamHyp T A B G) {x u : ℝ → n → 𝕂}
    (hx : IsHamSolution T A B G x u) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hF : hamFunctional T B G a b x u = 0) :
    T.deltaIntegral (fun t ↦ qf (B t) (u t)) a b =
      T.deltaIntegral (fun t ↦ qf (G t) (x (T.σ t))) a b := by
  rw [hamFunctional, T.deltaIntegral_sub (h.rdContinuous_B.qf hx.rdContinuous)
    (h.rdContinuous_G.qf (isRdContinuous_sigmaComp_of_continuousOn
      hx.toIsHamAdmissible.continuousOn)) ha hb] at hF
  linarith

/-- The upper estimate in the proofs of Theorems 6.45 and 6.48: if `|x(t)|` is maximal at `c` on
`[a, b]`, then `∫_a^b (x^σ)* G x^σ Δt ≤ |x(c)|² ∫_a^b λ_max(G(t)) Δt`. -/
theorem HamHyp.deltaIntegral_qf_G_le [Nonempty n] (h : HamHyp T A B G) {x : ℝ → n → 𝕂}
    (hxc : ContinuousOn x (T : Set ℝ)) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hmax : ∀ t ∈ T, a ≤ t → t ≤ b →
      RCLike.re (star (x t) ⬝ᵥ x t) ≤ RCLike.re (star (x c) ⬝ᵥ x c)) :
    T.deltaIntegral (fun t ↦ qf (G t) (x (T.σ t))) a b ≤
      RCLike.re (star (x c) ⬝ᵥ x c) * T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
  rw [← deltaIntegral_const_mul]
  refine T.deltaIntegral_mono (h.rdContinuous_G.qf (isRdContinuous_sigmaComp_of_continuousOn hxc))
    (h.isRdContinuous_lamMax_G.const_mul _) ha hb hab fun t ht ↦ ?_
  have hG := h.posSemidef_G t ht.1
  have hlam : 0 ≤ lamMax (G t) := (lamMin_nonneg_of_posSemidef hG).trans (lamMin_le_lamMax _)
  have h1 := re_dotProduct_le_lamMax (G t) (x (T.σ t))
  have h2 := hmax (T.σ t) (T.sigma_mem ht.1) (ht.2.1.trans (T.le_sigma t))
    (T.sigma_le_of_lt hb ht.2.2)
  rw [qf]
  nlinarith

/-- **Theorem 6.45 (Lyapunov's inequality).** Let `(x, u)` solve (6.12) with `x(a) = x(b) = 0`
and `x` nontrivial on `[a, b]`. Let `|x(c)| = max_{t ∈ [a, b)} |x(t)|` and suppose that
`F(b, c) = ∫_c^b W*(t, c) B W(t, c) Δt` and `F(c, a) = ∫_a^c W*(t, a) B W(t, a) Δt` are
invertible. If `λ` is the largest eigenvalue of `F = ∫_a^b W*(t, c) B W(t, c) Δt` and `ν(t)` the
largest eigenvalue of `G(t)`, then `∫_a^b ν(t) Δt ≥ 4 / λ`. -/
theorem HamHyp.ham_lyapunov [Nonempty n] (h : HamHyp T A B G) {x u : ℝ → n → 𝕂}
    (hx : IsHamSolution T A B G x u) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hxa : x a = 0) (hxb : x b = 0) (hnt : ∃ t ∈ T, a ≤ t ∧ t ≤ b ∧ x t ≠ 0) (hac : a ≤ c)
    (hcb : c < b) (hmax : ∀ t ∈ T, a ≤ t → t < b →
      RCLike.re (star (x t) ⬝ᵥ x t) ≤ RCLike.re (star (x c) ⬝ᵥ x c))
    (hFbc : IsUnit (hamF T A B c c b)) (hFca : IsUnit (hamF T A B a a c)) :
    4 / lamMax (hamF T A B c a b) ≤ T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
  set Nc := RCLike.re (star (x c) ⬝ᵥ x c)
  have hmax' : ∀ t ∈ T, a ≤ t → t ≤ b → RCLike.re (star (x t) ⬝ᵥ x t) ≤ Nc := by
    intro t ht hat htb
    rcases htb.lt_or_eq with htb | rfl
    · exact hmax t ht hat htb
    · rw [hxb, dotProduct_zero, map_zero]
      exact (hmax a ha le_rfl (hac.trans_lt hcb)).trans' (by simp [hxa])
  have hNc : 0 < Nc := by
    obtain ⟨t, ht, hat, htb, hxt⟩ := hnt
    exact (re_star_dotProduct_self_pos hxt).trans_le (hmax' t ht hat htb)
  -- `F(x, u) = 0`.
  have hF0 := h.hamFunctional_eq_zero hx ha hb (by simp [hxa]) (by simp [hxb])
  have heq := h.deltaIntegral_qf_B_eq hx ha hb hF0
  -- Lemma 6.43 on `[a, c]` and `[c, b]`, with base point `c`.
  have hFM : IsUnit (hamF T A B c a c) := (h.isUnit_hamF_iff hc ha ha hc).mp hFca
  have h1 := h.qf_inv_le_deltaIntegral_of_base hx.toIsHamAdmissible hc ha hc hac hFM
  have h2 := h.qf_inv_le_deltaIntegral_of_base hx.toIsHamAdmissible hc hc hb hcb.le hFbc
  rw [h.hamW_self hc, conjTranspose_one, one_mulVec, hxa, mulVec_zero, sub_zero] at h1
  rw [h.hamW_self hc, conjTranspose_one, one_mulVec, hxb, mulVec_zero, zero_sub, qf_neg_vec] at h2
  have hsplit := T.deltaIntegral_add_adjacent (h.rdContinuous_B.qf hx.rdContinuous) ha hc hb
  have hM := h.posSemidef_hamF hc ha hc hac
  have hN := h.posSemidef_hamF hc hc hb hcb.le
  have h4 := four_qf_add_inv_le hM hFM hN hFbc (x c)
  rw [h.hamF_add_adjacent hc ha hc hb] at h4
  have hSu : IsUnit (hamF T A B c a b) := by
    have := ((hM.posDef_iff_isUnit.mpr hFM).add_posSemidef hN).isUnit
    rwa [h.hamF_add_adjacent hc ha hc hb] at this
  have h5 := div_lamMax_le_qf_inv (h.posSemidef_hamF hc ha hb (hac.trans hcb.le)) hSu (x c)
  have h6 := h.deltaIntegral_qf_G_le hx.toIsHamAdmissible.continuousOn ha hb (hac.trans hcb.le)
    hmax'
  have key : Nc * (4 / lamMax (hamF T A B c a b)) ≤
      Nc * T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
    have : Nc * (4 / lamMax (hamF T A B c a b)) = 4 * (Nc / lamMax (hamF T A B c a b)) := by
      ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left key hNc

/-- **Theorem 6.48 (right-focal Lyapunov inequality).** Let `(x, u)` solve (6.12) with
`x(a) = u(b) = 0` and `x` nontrivial on `[a, b]`. Let `|x(c)| = max_{t ∈ [a, b]} |x(t)|` and
suppose that `F(c, a) = ∫_a^c W*(t, a) B W(t, a) Δt` is invertible. With `λ` the largest
eigenvalue of `F = ∫_a^b W*(t, c) B W(t, c) Δt` and `ν(t)` that of `G(t)`,
`∫_a^b ν(t) Δt ≥ 1 / λ`. -/
theorem HamHyp.ham_lyapunov_rightFocal [Nonempty n] (h : HamHyp T A B G) {x u : ℝ → n → 𝕂}
    (hx : IsHamSolution T A B G x u) {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hxa : x a = 0) (hub : u b = 0) (hnt : ∃ t ∈ T, a ≤ t ∧ t ≤ b ∧ x t ≠ 0) (hac : a ≤ c)
    (hcb : c ≤ b) (hmax : ∀ t ∈ T, a ≤ t → t ≤ b →
      RCLike.re (star (x t) ⬝ᵥ x t) ≤ RCLike.re (star (x c) ⬝ᵥ x c))
    (hFca : IsUnit (hamF T A B a a c)) :
    1 / lamMax (hamF T A B c a b) ≤ T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
  set Nc := RCLike.re (star (x c) ⬝ᵥ x c)
  have hNc : 0 < Nc := by
    obtain ⟨t, ht, hat, htb, hxt⟩ := hnt
    exact (re_star_dotProduct_self_pos hxt).trans_le (hmax t ht hat htb)
  have hF0 := h.hamFunctional_eq_zero hx ha hb (by simp [hxa]) (by simp [hub])
  have heq := h.deltaIntegral_qf_B_eq hx ha hb hF0
  have hFM : IsUnit (hamF T A B c a c) := (h.isUnit_hamF_iff hc ha ha hc).mp hFca
  have h1 := h.qf_inv_le_deltaIntegral_of_base hx.toIsHamAdmissible hc ha hc hac hFM
  rw [h.hamW_self hc, conjTranspose_one, one_mulVec, hxa, mulVec_zero, sub_zero] at h1
  have hsplit := T.deltaIntegral_add_adjacent (h.rdContinuous_B.qf hx.rdContinuous) ha hc hb
  have hcb0 : 0 ≤ T.deltaIntegral (fun t ↦ qf (B t) (u t)) c b := by
    have hmono := T.deltaIntegral_mono (isRdContinuous_const T 0)
      (h.rdContinuous_B.qf hx.rdContinuous) hc hb hcb
      (fun t ht ↦ qf_nonneg (h.posSemidef_B t ht.1) _)
    rwa [T.deltaIntegral_const hc hb, smul_zero] at hmono
  have hM := h.posSemidef_hamF hc ha hc hac
  have hN := h.posSemidef_hamF hc hc hb hcb
  have h3 := qf_inv_add_le hM hFM hN (x c)
  rw [h.hamF_add_adjacent hc ha hc hb] at h3
  have hSu : IsUnit (hamF T A B c a b) := by
    have := ((hM.posDef_iff_isUnit.mpr hFM).add_posSemidef hN).isUnit
    rwa [h.hamF_add_adjacent hc ha hc hb] at this
  have h5 := div_lamMax_le_qf_inv (h.posSemidef_hamF hc ha hb (hac.trans hcb)) hSu (x c)
  have h6 := h.deltaIntegral_qf_G_le hx.toIsHamAdmissible.continuousOn ha hb (hac.trans hcb) hmax
  have key : Nc * (1 / lamMax (hamF T A B c a b)) ≤
      Nc * T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
    rw [mul_one_div]
    linarith
  exact le_of_mul_le_mul_left key hNc


end TimeScale.Inequalities
