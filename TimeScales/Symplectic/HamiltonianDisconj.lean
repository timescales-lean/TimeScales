/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.RoundaboutDisconj
public import TimeScales.Inequalities.Hamiltonian

/-!
# Disconjugacy of linear Hamiltonian systems (Bohner & Peterson, Theorem 6.47)

Theorem 6.47 gives a Lyapunov-type sufficient condition for disconjugacy of the linear
Hamiltonian system (6.12), `x^Δ = A x^σ + B u`, `u^Δ = -G x^σ - A* u`. The book says its proof is
similar to that of Theorem 6.40: a Lyapunov-type estimate shows that the quadratic functional is
positive definite, and positivity gives disconjugacy. For systems the second step is the
implication (i) ⇒ (ii) of Reid's roundabout theorem (Theorem 7.43), so this file lives with
Chapter 7.

* (6.12) is the symplectic system (7.2) with `S = (ΛA ΛB; -GΛ, -μGΛB - A*)`, `Λ = (I - μA)⁻¹`
  (Theorem 7.17 and Example 7.21; `TimeScale.Inequalities.HamHyp.isSymplecticSys`). Along
  `x^Δ = ΛA x + ΛB u` the integrand of `ℱ` (Definition 7.41) is `u* B u - (x^σ)* G x^σ`
  (`TimeScale.Inequalities.HamHyp.sympIntegrand_eq`), the integrand of Lemma 6.42.
* Lemma 6.43 holds for the piecewise admissible pairs of Definition 7.41
  (`TimeScale.Inequalities.HamHyp.qf_inv_le_of_admissible`): the estimate is a pointwise
  completion of squares integrated piece by piece, with `(η* W* x)^Δ = (W η)* B u` on each piece.
* With the maximum point `c` of `|x|` (`TimeScale.Symplectic.IsAdmissibleSymp.exists_max`), the
  argument of Theorem 6.45 gives `ℱ(z) ≥ |x(c)|² (4 / λ - ∫ ν) > 0`
  (`TimeScale.Inequalities.HamHyp.isPosDefSymp`).
* `TimeScale.Inequalities.HamHyp.isDisconjugate` then applies
  `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp`.

## Hypotheses

The book's "notation from Theorem 6.45" involves the maximum point `c` of a solution, which is
not available in Theorem 6.47. The Lean statement asks, for every `c ∈ (a, b)`, that `F(b, c)` and
`F(c, a)` be invertible and `∫_a^b ν < 4 / λ_c`. Theorem 7.43 assumes dense normality; the Lean
statement asks that (6.12) be dense normal on `[a, s]` for every `s ∈ (a, b]` that is dense or
right-dense. At a right-dense `t` this makes `X̂(t)` invertible, and then the right-dense
condition of `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp` is `B(t) ≥ 0`. See
`FORMALIZATION_NOTES.md`, Ch. 6 note 21.
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems TimeScale.Inequalities

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}

/-! ### Restricting admissible pairs -/

omit [DecidableEq n] in
/-- An admissible pair on `[a, b]` is admissible on every subinterval `[c, e]`. -/
theorem IsAdmissibleSymp.restrict {A B : ℝ → Matrix n n 𝕂} {a b c e : ℝ}
    {x x' u : ℝ → Matrix n Unit 𝕂} (h : IsAdmissibleSymp T A B a b x x' u) (hc : c ∈ T)
    (he : e ∈ T) (hac : a ≤ c) (hce : c ≤ e) (heb : e ≤ b) :
    IsAdmissibleSymp T A B c e x x' u := by
  classical
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, hrel⟩ := h
  set τ' : ℕ → ℝ := fun k ↦ max c (min (τ k) e) with hτ'
  refine ⟨⟨N, τ', fun i ↦ if τ' i < τ' (i + 1) then v i else fun _ ↦ x (τ' i),
    fun i ↦ if τ' i < τ' (i + 1) then v' i else fun _ ↦ 0,
    fun i ↦ if τ' i < τ' (i + 1) then w i else fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_⟩,
    fun t ht h1 h2 ↦ hrel t ht (hac.trans h1) (h2.trans_le heb)⟩
  · simp only [τ', h0, min_eq_left (hac.trans hce), max_eq_left hac]
  · simp only [τ', hN, min_eq_right heb, max_eq_right hce]
  · exact fun i hi ↦ Systems.clamp_mem hc he (hT i hi)
  · exact fun i hi ↦ max_le_max le_rfl (min_le_min (hmono i hi) le_rfl)
  · intro i hi
    obtain ⟨hrd, hd, hw, hxv, hxw⟩ := hp i hi
    by_cases hlt : τ' i < τ' (i + 1)
    · simp only [hlt, ite_true]
      have h1 : τ i ≤ τ' i := le_max_of_le_right (le_min le_rfl (by
        by_contra hh
        rw [not_le] at hh
        have : τ' i = e := by
          simp only [τ', min_eq_right hh.le, max_eq_right hce]
        have : τ' (i + 1) ≤ e := max_le hce (min_le_right _ _)
        linarith))
      have h2 : τ' (i + 1) ≤ τ (i + 1) := by
        have : c < τ' (i + 1) := lt_of_le_of_lt (le_max_left _ _) hlt
        simp only [τ'] at this ⊢
        rw [max_eq_right (lt_max_iff.mp this |>.resolve_left (lt_irrefl c)).le]
        exact min_le_left _ _
      exact ⟨hrd, hd, hw, fun t ht h1' h2' ↦ hxv t ht (h1.trans h1') (h2'.trans h2),
        fun t ht h1' h2' ↦ hxw t ht (h1.trans h1') (h2'.trans_le h2)⟩
    · simp only [hlt, ite_false]
      have heq : τ' (i + 1) = τ' i :=
        le_antisymm (not_lt.mp hlt) (max_le_max le_rfl (min_le_min (hmono i hi) le_rfl))
      refine ⟨isRdContinuous_const T _, fun t _ ↦ hasMDerivAt_const _, isRdContinuous_const T _,
        fun t _ h1 h2 ↦ ?_,
        fun t _ h1 h2 ↦ absurd (h1.trans_lt (h2.trans_le heq.le)) (lt_irrefl _)⟩
      rw [le_antisymm (h2.trans heq.le) h1]

/-! ### The system (6.12) as a symplectic system -/

section HamSys

variable (T) in
/-- `Λ = (I - μ A)⁻¹`. -/
noncomputable def hamΛ (A : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 := (1 - T.μ t • A t)⁻¹

variable (T) in
/-- The blocks of `S = (ΛA ΛB; -GΛ, -μGΛB - A*)` of Example 7.21 for the system (6.12). -/
noncomputable def hamSA (A : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 := hamΛ T A t * A t

variable (T) in
@[inherit_doc hamSA]
noncomputable def hamSB (A B : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 := hamΛ T A t * B t

variable (T) in
@[inherit_doc hamSA]
noncomputable def hamSC (A G : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 := -G t * hamΛ T A t

variable (T) in
@[inherit_doc hamSA]
noncomputable def hamSD (A B G : ℝ → Matrix n n 𝕂) (t : ℝ) : Matrix n n 𝕂 :=
  T.μ t • (-G t * hamΛ T A t * B t) - (A t)ᴴ

variable {A B G : ℝ → Matrix n n 𝕂}

theorem mu_eq_zero_of_not_mem_kappa {t : ℝ} (ht : t ∈ T) (hk : t ∉ T.kappa) : T.μ t = 0 := by
  rcases T.sigma_eq_self_or_isRightScattered ht with h | h
  · exact (T.mu_eq_zero_iff t).mpr h
  · exact absurd (T.mem_kappa_of_isRightScattered h) hk

theorem _root_.TimeScale.Inequalities.HamHyp.isUnit_one_sub (h : HamHyp T A B G) {t : ℝ}
    (ht : t ∈ T) :
    IsUnit (1 - T.μ t • A t) := by
  by_cases hk : t ∈ T.kappa
  · exact h.isUnit t hk
  · rw [mu_eq_zero_of_not_mem_kappa ht hk, zero_smul, sub_zero]; exact isUnit_one

theorem _root_.TimeScale.Inequalities.HamHyp.isRdContinuous_hamΛ (h : HamHyp T A B G) :
    T.IsRdContinuous (hamΛ T A) := by
  have hreg : IsMRegressive T (fun t ↦ -A t) :=
    ⟨h.rdContinuous_A.neg, fun t ht ↦ by rw [smul_neg, ← sub_eq_add_neg]; exact h.isUnit t ht⟩
  show T.IsRdContinuous fun t ↦ (1 - T.μ t • A t)⁻¹
  simpa only [smul_neg, ← sub_eq_add_neg] using hreg.rdContinuous_inv

/-- The system (6.12) is the symplectic system (7.2) with `S = (ΛA ΛB; -GΛ, -μGΛB - A*)`
(Theorem 7.17 and Example 7.21). -/
theorem _root_.TimeScale.Inequalities.HamHyp.isSymplecticSys (h : HamHyp T A B G) :
    IsSymplecticSys T (fun t ↦ fromBlocks (hamSA T A t) (hamSB T A B t) (hamSC T A G t)
      (hamSD T A B G t)) where
  rdContinuous := by
    have hΛ := h.isRdContinuous_hamΛ
    have hSA : T.IsRdContinuous (hamSA T A) := hΛ.mul h.rdContinuous_A
    have hSB : T.IsRdContinuous (hamSB T A B) := hΛ.mul h.rdContinuous_B
    have hSC : T.IsRdContinuous (hamSC T A G) := h.rdContinuous_G.neg.mul hΛ
    have hSD : T.IsRdContinuous (hamSD T A B G) :=
      (T.isRdContinuous_mu.smul ((h.rdContinuous_G.neg.mul hΛ).mul h.rdContinuous_B)).sub
        h.rdContinuous_A.conjTranspose'
    rw [isRdContinuous_matrix_iff]
    rintro (i | i) (j | j)
    · simpa using isRdContinuous_matrix_iff.mp hSA i j
    · simpa using isRdContinuous_matrix_iff.mp hSB i j
    · simpa using isRdContinuous_matrix_iff.mp hSC i j
    · simpa using isRdContinuous_matrix_iff.mp hSD i j
  symplectic t ht := by
    have hu := h.isUnit t ht
    have hH : IsHamiltonianWrt (T.μ t) (fromBlocks (A t) (B t) (-G t) (-(A t)ᴴ)) :=
      (isHamiltonianWrt_fromBlocks_iff _ _ _ _ _).mpr
        ⟨(h.posSemidef_B t (T.kappa_subset ht)).1, (h.posSemidef_G t (T.kappa_subset ht)).1.neg,
          rfl, hu⟩
    have := hH.isSymplecticWrt
    rwa [hamiltonianToSymplectic_fromBlocks hu] at this

/-- Along `x' = ΛA x + ΛB u`, with `y = x + μ x'` (that is, `x^σ`): `x' = A y + B u` and
`-GΛ x - (μGΛB + A*) u = -G y - A* u`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.ham_rel (h : HamHyp T A B G) {t : ℝ} (ht : t ∈ T)
    {x x' u : Matrix n Unit 𝕂} (hrel : x' = hamSA T A t * x + hamSB T A B t * u) :
    x' = A t * (x + T.μ t • x') + B t * u ∧
      hamSC T A G t * x + hamSD T A B G t * u = -(G t * (x + T.μ t • x')) - (A t)ᴴ * u := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp (h.isUnit_one_sub ht)
  have hx' : x' = hamΛ T A t * (A t * x + B t * u) := by
    rw [hrel, hamSA, hamSB, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add]
  have h1 : (1 - T.μ t • A t) * x' = A t * x + B t * u := by
    rw [hx', ← Matrix.mul_assoc, hamΛ, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  have h2 : (1 - T.μ t • A t) * (x + T.μ t • x') = x + T.μ t • (B t * u) := by
    rw [Matrix.mul_add, Matrix.mul_smul, h1]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_add]
    abel
  have hy : hamΛ T A t * (x + T.μ t • (B t * u)) = x + T.μ t • x' := by
    rw [← h2, ← Matrix.mul_assoc, hamΛ, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_eq_iff_eq_add] at h1
    rw [Matrix.mul_add, Matrix.mul_smul, add_right_comm, ← h1]
  · rw [← hy, hamSC, hamSD, Matrix.sub_mul, Matrix.smul_mul]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.neg_mul, smul_neg,
      Matrix.mul_assoc, neg_add]
    abel

/-- The integrand of `ℱ` for the system (6.12): `z* (S* ℳ + ℳ S + μ S* ℳ S) z = u* B u - y* G y`
with `y = x + μ x' = x^σ`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.sympIntegrand_eq (h : HamHyp T A B G) {t : ℝ}
    (ht : t ∈ T) {x x' u : ℝ → Matrix n Unit 𝕂}
    (hrel : x' t = hamSA T A t * x t + hamSB T A B t * u t) :
    sympIntegrand T (fun t ↦ fromBlocks (hamSA T A t) (hamSB T A B t) (hamSC T A G t)
      (hamSD T A B G t)) x u t =
      RCLike.re (((u t)ᴴ * B t * u t) () ()) -
        RCLike.re (((x t + T.μ t • x' t)ᴴ * G t * (x t + T.μ t • x' t)) () ()) := by
  obtain ⟨h1, h2⟩ := h.ham_rel ht hrel
  have hG := (h.posSemidef_G t ht).1
  set y := x t + T.μ t • x' t with hydef
  simp only [sympIntegrand]
  rw [fromRows_conjTranspose_symW_mul, ← hrel, ← hydef, h2, h1, ← map_sub, ← Matrix.sub_apply]
  congr 1
  refine congrFun (congrFun ?_ ()) ()
  rw [conjTranspose_sub, conjTranspose_neg, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hG.eq]
  simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_assoc]
  abel

end HamSys

/-! ### Columns and vectors -/

section Vectors

/-- The vector of entries of a column. -/
def vecOf (x : Matrix n Unit 𝕂) : n → 𝕂 := fun i ↦ x i ()

omit [Fintype n] [DecidableEq n] in
theorem vecOf_eq_zero_iff {x : Matrix n Unit 𝕂} : vecOf x = 0 ↔ x = 0 := by
  constructor
  · intro h; ext i j; simpa [vecOf] using congrFun h i
  · rintro rfl; rfl

omit [Fintype n] [DecidableEq n] in
theorem continuous_vecOf : Continuous (vecOf : Matrix n Unit 𝕂 → n → 𝕂) :=
  continuous_pi fun i ↦ (continuous_apply ()).comp (continuous_apply i)

omit [DecidableEq n] in
theorem vecOf_mul (M : Matrix n n 𝕂) (x : Matrix n Unit 𝕂) : vecOf (M * x) = M *ᵥ vecOf x := by
  ext i; simp [vecOf, Matrix.mul_apply, mulVec, dotProduct]

omit [Fintype n] [DecidableEq n] in
@[simp] theorem vecOf_zero : vecOf (0 : Matrix n Unit 𝕂) = 0 := rfl

omit [RCLike 𝕂] [Fintype n] [DecidableEq n] in
theorem vecOf_colOf (c : n → 𝕂) : vecOf (colOf c) = c := rfl

omit [DecidableEq n] in
theorem entry_eq_dotProduct (D : Matrix n n 𝕂) (y z : Matrix n Unit 𝕂) :
    (yᴴ * D * z) () () = star (vecOf y) ⬝ᵥ D *ᵥ vecOf z := by
  simp only [vecOf, Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq n] in
theorem re_entry_eq_qf (D : Matrix n n 𝕂) (z : Matrix n Unit 𝕂) :
    RCLike.re ((zᴴ * D * z) () ()) = qf D (vecOf z) := by
  rw [entry_eq_dotProduct, qf]

end Vectors

/-! ### Continuity and the maximum of an admissible `x` -/

omit [DecidableEq n] in
/-- The `x` of an admissible pair is continuous on `T ∩ [a, b]`. -/
theorem IsAdmissibleSymp.continuousOn {A B : ℝ → Matrix n n 𝕂} {a b : ℝ}
    {x x' u : ℝ → Matrix n Unit 𝕂} (h : IsAdmissibleSymp T A B a b x x' u) :
    ContinuousOn x ((T : Set ℝ) ∩ Icc a b) := by
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, -⟩ := h
  suffices ∀ k ≤ N, ContinuousOn x ((T : Set ℝ) ∩ Icc (τ 0) (τ k)) by
    simpa [h0, hN] using this N le_rfl
  intro k hk
  induction k with
  | zero =>
    refine (continuousOn_const (c := x (τ 0))).congr fun t ht ↦ ?_
    rw [le_antisymm ht.2.2 ht.2.1]
  | succ k ih =>
    have h0k := mono_of_step hmono (Nat.zero_le k) (by omega : k ≤ N)
    have hkk := hmono k (by omega)
    have hpiece : ContinuousOn x ((T : Set ℝ) ∩ Icc (τ k) (τ (k + 1))) := by
      obtain ⟨-, hd, -, hxv, -⟩ := hp k (by omega)
      exact ((continuousOn_of_hasMDerivAt_kappa hd).mono inter_subset_left).congr
        fun t ht ↦ hxv t ht.1 ht.2.1 ht.2.2
    have heq : (T : Set ℝ) ∩ Icc (τ 0) (τ (k + 1)) =
        ((T : Set ℝ) ∩ Icc (τ 0) (τ k)) ∪ ((T : Set ℝ) ∩ Icc (τ k) (τ (k + 1))) := by
      rw [← inter_union_distrib_left, Icc_union_Icc_eq_Icc h0k hkk]
    rw [heq]
    exact (ih (by omega)).union_of_isClosed hpiece (T.isClosed.inter isClosed_Icc)
      (T.isClosed.inter isClosed_Icc)

omit [DecidableEq n] in
/-- An admissible `x` attains its maximal norm on `T ∩ [a, b]`. -/
theorem IsAdmissibleSymp.exists_max {A B : ℝ → Matrix n n 𝕂} {a b : ℝ} (ha : a ∈ T)
    (hab : a ≤ b) {x x' u : ℝ → Matrix n Unit 𝕂} (h : IsAdmissibleSymp T A B a b x x' u) :
    ∃ c ∈ T, a ≤ c ∧ c ≤ b ∧ ∀ t ∈ T, a ≤ t → t ≤ b →
      RCLike.re (star (vecOf (x t)) ⬝ᵥ vecOf (x t)) ≤
        RCLike.re (star (vecOf (x c)) ⬝ᵥ vecOf (x c)) := by
  have hK : IsCompact ((T : Set ℝ) ∩ Icc a b) := isCompact_Icc.inter_left T.isClosed
  have hf : ContinuousOn (fun t ↦ RCLike.re (star (vecOf (x t)) ⬝ᵥ vecOf (x t)))
      ((T : Set ℝ) ∩ Icc a b) := by
    have hv := continuous_vecOf.comp_continuousOn h.continuousOn
    have hc : Continuous (fun v : n → 𝕂 ↦ RCLike.re (star v ⬝ᵥ v)) := by
      simp only [dotProduct, Pi.star_apply]; fun_prop
    exact hc.comp_continuousOn hv
  obtain ⟨c, hc, hmax⟩ := hK.exists_isMaxOn ⟨a, ha, le_rfl, hab⟩ hf
  exact ⟨c, hc.1, hc.2.1, hc.2.2, fun t ht h1 h2 ↦ hmax ⟨ht, h1, h2⟩⟩

/-! ### Lemma 6.43 for piecewise admissible pairs -/

section Lemma643

variable {A B G : ℝ → Matrix n n 𝕂}

/-- On a smooth piece of an admissible pair, `(η* W*(·, p) v)^Δ = (W(·, p) η)* B w`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.deltaIntegral_piece (h : HamHyp T A B G)
    {p s e : ℝ} (hp : p ∈ T) (hs : s ∈ T) (he : e ∈ T) (hse : s ≤ e)
    {v v' w : ℝ → Matrix n Unit 𝕂} (hd : ∀ t ∈ T.kappa, HasMDerivAt T v (v' t) t)
    (hw : T.IsRdContinuous w)
    (hrel : ∀ t ∈ T, s ≤ t → t < e → v' t = hamSA T A t * v t + hamSB T A B t * w t)
    (η : Matrix n Unit 𝕂) :
    T.IsRdContinuous (fun t ↦ RCLike.re (((hamW T A t p * η)ᴴ * B t * w t) () ())) ∧
    T.deltaIntegral (fun t ↦ RCLike.re (((hamW T A t p * η)ᴴ * B t * w t) () ())) s e =
      RCLike.re ((ηᴴ * (hamW T A e p)ᴴ * v e) () ()) -
        RCLike.re ((ηᴴ * (hamW T A s p)ᴴ * v s) () ()) := by
  have hWc : ContinuousOn (fun t ↦ hamW T A t p) (T : Set ℝ) := continuousOn_mExp h.isMRegressive hp
  have hWrd := h.isRdContinuous_hamW hp
  have hvc := continuousOn_of_hasMDerivAt_kappa hd
  have hI : T.IsRdContinuous (fun t ↦ RCLike.re (((hamW T A t p * η)ᴴ * B t * w t) () ())) :=
    (((hWrd.matrix_mul (isRdContinuous_const T η)).conjTranspose'.matrix_mul
      h.rdContinuous_B).matrix_mul hw).reEntry
  refine ⟨hI, ?_⟩
  rw [SelfAdjoint.deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico
    (F := fun t ↦ RCLike.re ((ηᴴ * (hamW T A t p)ᴴ * v t) () ())) hI hs he hse ?_ ?_]
  · intro r hr h1 h2
    have hκ := T.mem_kappa_of_lt hr he h2
    have hW := (hasMDerivAt_mExp h.isMRegressive hp hκ).conjTranspose
    have hv := hd r hκ
    have hprod := ((hW.mul' hv hr).const_mul ηᴴ hr).re_entry
    convert hprod using 1
    · funext t; simp only [hamW, Matrix.mul_assoc]
    · obtain ⟨hr1, -⟩ := h.ham_rel hr (hrel r hr h1 h2)
      rw [hv.sigma hr]
      congr 1
      refine congrFun (congrFun ?_ ()) ()
      rw [Matrix.mul_assoc _ (B r), ← sub_eq_of_eq_add' hr1]
      simp only [hamW, Matrix.mul_sub, Matrix.mul_smul, smul_neg, conjTranspose_mul,
        conjTranspose_neg, conjTranspose_conjTranspose,
        Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc]
      abel
  · exact continuous_reEntry.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_const.matrix_mul' (hWc e he).conjTranspose').matrix_mul' (hvc e he))

/-- `2 Re y* M z ≤ y* M y + z* M z` for `M ≥ 0`, for columns. -/
theorem two_re_entry_le {M : Matrix n n 𝕂} (hM : M.PosSemidef) (y z : Matrix n Unit 𝕂) :
    2 * RCLike.re ((yᴴ * M * z) () ()) ≤
      RCLike.re ((yᴴ * M * y) () ()) + RCLike.re ((zᴴ * M * z) () ()) := by
  have h0 := re_quad_nonneg hM (y - z)
  have hsym : RCLike.re ((zᴴ * M * y) () ()) = RCLike.re ((yᴴ * M * z) () ()) := by
    have : zᴴ * M * y = (yᴴ * M * z)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hM.1.eq,
        Matrix.mul_assoc]
    rw [this, conjTranspose_apply, RCLike.star_def, RCLike.conj_re]
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply, map_sub]
    at h0
  linarith

theorem deltaIntegral_mono_of_integrableOn {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ico a b) T.deltaMeasure) (hg : IntegrableOn g (Ico a b) T.deltaMeasure)
    (h : ∀ t ∈ T, a ≤ t → t < b → f t ≤ g t) : T.deltaIntegral f a b ≤ T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
  refine setIntegral_mono_ae_restrict hf hg ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
    with t ht htI
  exact h t ht htI.1 htI.2

theorem deltaIntegral_add' {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Ico a b) T.deltaMeasure) (hg : IntegrableOn g (Ico a b) T.deltaMeasure) :
    T.deltaIntegral (fun t ↦ f t + g t) a b = T.deltaIntegral f a b + T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab,
    integral_add hf hg]

/-- **Lemma 6.43, key estimate, for piecewise admissible pairs.** If `z = (x; u)` is admissible
for (6.12) on `[r, s]`, then for every `η`,
`2 Re η* (W*(s, p) x(s) - W*(r, p) x(r)) ≤ ∫_r^s (W η)* B (W η) Δt + ∫_r^s u* B u Δt`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.two_re_le_of_admissible (h : HamHyp T A B G)
    {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T (hamSA T A) (hamSB T A B) r s x x' u)
    (η : Matrix n Unit 𝕂) :
    IntegrableOn (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) (Ico r s) T.deltaMeasure ∧
    2 * (RCLike.re ((ηᴴ * (hamW T A s p)ᴴ * x s) () ()) -
      RCLike.re ((ηᴴ * (hamW T A r p)ᴴ * x r) () ())) ≤
      T.deltaIntegral (fun t ↦ RCLike.re (((hamW T A t p * η)ᴴ * B t * (hamW T A t p * η)) () ()))
        r s + T.deltaIntegral (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) r s := by
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp'⟩, hrel⟩ := hadm
  have hI : ∀ k ≤ N, r ≤ τ k ∧ τ k ≤ s := fun k hk ↦
    ⟨h0 ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩
  set g : ℝ → ℝ := fun t ↦ RCLike.re (((hamW T A t p * η)ᴴ * B t * u t) () ()) with hg
  set Φ : ℝ → ℝ := fun t ↦ RCLike.re ((ηᴴ * (hamW T A t p)ᴴ * x t) () ()) with hΦ
  set qB : ℝ → ℝ := fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ()) with hqB
  set qW : ℝ → ℝ := fun t ↦
    RCLike.re (((hamW T A t p * η)ᴴ * B t * (hamW T A t p * η)) () ()) with hqW
  have hpiece : ∀ i < N,
      (IntegrableOn g (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
        T.deltaIntegral g (τ i) (τ (i + 1)) = Φ (τ (i + 1)) - Φ (τ i)) ∧
      IntegrableOn qB (Ico (τ i) (τ (i + 1))) T.deltaMeasure := by
    intro i hi
    obtain ⟨-, hd, hw, hxv, hxw⟩ := hp' i hi
    have hsi := hT i hi.le
    have hei := hT (i + 1) hi
    have hse := hmono i hi
    have hrel' : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) →
        v' i t = hamSA T A t * v i t + hamSB T A B t * w i t := by
      intro t ht h1 h2
      obtain ⟨e1, e2⟩ := hxw t ht h1 h2
      rw [← e1, ← e2, ← hxv t ht h1 h2.le]
      exact hrel t ht ((hI i hi.le).1.trans h1) (h2.trans_le (hI (i + 1) hi).2)
    obtain ⟨hIrd, hval⟩ := h.deltaIntegral_piece hp hsi hei hse hd hw hrel' η
    obtain ⟨ig, eg⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := g) hsi hei hse hIrd
      measure_empty (fun t ht h1 h2 _ ↦ by simp only [g]; rw [(hxw t ht h1 h2).2])
    obtain ⟨iq, -⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := qB) hsi hei hse
      ((hw.conjTranspose'.matrix_mul h.rdContinuous_B).matrix_mul hw).reEntry
      measure_empty (fun t ht h1 h2 _ ↦ by simp only [qB]; rw [(hxw t ht h1 h2).2])
    refine ⟨⟨ig, ?_⟩, iq⟩
    rw [eg, hval]
    simp only [Φ]
    rw [hxv _ hei hse le_rfl, hxv _ hsi le_rfl hse]
  have hall := deltaIntegral_telescope (g := g) (G := Φ) hmono (fun i hi ↦ (hpiece i hi).1)
  have iq := integrableOn_partition hmono (fun i hi ↦ (hpiece i hi).2)
  rw [h0, hN] at hall iq
  have hWrd := h.isRdContinuous_hamW hp
  have hWη := hWrd.matrix_mul (isRdContinuous_const T η)
  have iW : IntegrableOn qW (Ico r s) T.deltaMeasure :=
    ((hWη.conjTranspose'.matrix_mul h.rdContinuous_B).matrix_mul hWη).reEntry.integrableOn_Ico
      hr hs
  refine ⟨iq, ?_⟩
  rw [← hall.2, ← deltaIntegral_const_mul, ← deltaIntegral_add' hrs iW iq]
  exact deltaIntegral_mono_of_integrableOn hrs (hall.1.const_mul 2) (iW.add iq)
    fun t ht _ _ ↦ two_re_entry_le (h.posSemidef_B t ht) _ _

/-- **Lemma 6.43 for piecewise admissible pairs** (with base point `p` of `W`). If `z = (x; u)`
is admissible for (6.12) on `[r, s]` and `F = ∫_r^s W*(t, p) B W(t, p) Δt` is invertible, then
`ξ* F⁻¹ ξ ≤ ∫_r^s u* B u Δt` with `ξ = W*(s, p) x(s) - W*(r, p) x(r)`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.qf_inv_le_of_admissible (h : HamHyp T A B G)
    {p r s : ℝ} (hp : p ∈ T) (hr : r ∈ T) (hs : s ∈ T) (hrs : r ≤ s)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T (hamSA T A) (hamSB T A B) r s x x' u)
    (hF : IsUnit (hamF T A B p r s)) :
    IntegrableOn (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) (Ico r s) T.deltaMeasure ∧
    qf (hamF T A B p r s)⁻¹
      ((hamW T A s p)ᴴ *ᵥ vecOf (x s) - (hamW T A r p)ᴴ *ᵥ vecOf (x r)) ≤
      T.deltaIntegral (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) r s := by
  set F := hamF T A B p r s
  set ξ := (hamW T A s p)ᴴ *ᵥ vecOf (x s) - (hamW T A r p)ᴴ *ᵥ vecOf (x r)
  set η := F⁻¹ *ᵥ ξ
  obtain ⟨iq, key⟩ := h.two_re_le_of_admissible hp hr hs hrs hadm (colOf η)
  refine ⟨iq, ?_⟩
  rw [entry_eq_dotProduct, entry_eq_dotProduct, vecOf_colOf, ← map_sub, ← dotProduct_sub]
    at key
  have hW : (fun t ↦ RCLike.re (((hamW T A t p * colOf η)ᴴ * B t * (hamW T A t p * colOf η)) () ()))
      = fun t ↦ qf (B t) (hamW T A t p *ᵥ η) := by
    funext t; rw [re_entry_eq_qf, vecOf_mul, vecOf_colOf]
  rw [hW, ← h.qf_hamF hp hr hs η] at key
  have hFF : F *ᵥ η = ξ := by
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hF), one_mulVec]
  have e : RCLike.re (star η ⬝ᵥ ξ) = qf F⁻¹ ξ := by
    rw [re_star_dotProduct_comm, qf]
  have e' : qf F η = qf F⁻¹ ξ := by rw [qf, hFF, e]
  rw [e, e'] at key
  linarith

omit [DecidableEq n] in
/-- Along an admissible pair, `x + μ x' = x^σ` on `[a, b)`. -/
theorem IsAdmissibleSymp.add_smul_eq_sigma {A B : ℝ → Matrix n n 𝕂} {a b : ℝ}
    {x x' u : ℝ → Matrix n Unit 𝕂} (h : IsAdmissibleSymp T A B a b x x' u) {t : ℝ} (ht : t ∈ T)
    (hat : a ≤ t) (htb : t < b) : x t + T.μ t • x' t = x (T.σ t) := by
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, -⟩ := h
  obtain ⟨i, hi, h1, h2⟩ := exists_piece_lt (τ := τ) (h0 ▸ hat) (hN ▸ htb)
  obtain ⟨-, hd, -, hxv, hxw⟩ := hp i hi
  have he := hT (i + 1) hi
  have hκ := T.mem_kappa_of_lt ht he h2
  rw [hxv t ht h1 h2.le, (hxw t ht h1 h2).1, ← (hd t hκ).sigma ht,
    hxv _ (T.sigma_mem ht) (h1.trans (T.le_sigma t)) (T.sigma_le_of_lt he h2)]

omit [DecidableEq n] in
/-- Along an admissible pair, `(x + μ x')* G (x + μ x')` is integrable on `[a, b)`. -/
theorem IsAdmissibleSymp.integrableOn_sigma {A B G : ℝ → Matrix n n 𝕂} {a b : ℝ}
    {x x' u : ℝ → Matrix n Unit 𝕂} (h : IsAdmissibleSymp T A B a b x x' u)
    (hG : T.IsRdContinuous G) :
    IntegrableOn (fun t ↦ RCLike.re (((x t + T.μ t • x' t)ᴴ * G t * (x t + T.μ t • x' t)) () ()))
      (Ico a b) T.deltaMeasure := by
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, -⟩ := h
  rw [← h0, ← hN]
  refine integrableOn_partition hmono fun i hi ↦ ?_
  obtain ⟨-, hd, -, hxv, hxw⟩ := hp i hi
  have he := hT (i + 1) hi
  have hvσ := isRdContinuous_sigmaComp_of_continuousOn (continuousOn_of_hasMDerivAt_kappa hd)
  refine (SelfAdjoint.deltaIntegral_congr_Ico_ae (hT i hi.le) he (hmono i hi)
    (((hvσ.conjTranspose'.matrix_mul hG).matrix_mul hvσ).reEntry) measure_empty
    fun t ht h1 h2 _ ↦ ?_).1
  have hκ := T.mem_kappa_of_lt ht he h2
  change RCLike.re (((x t + T.μ t • x' t)ᴴ * G t * (x t + T.μ t • x' t)) () ()) = _
  rw [hxv t ht h1 h2.le, (hxw t ht h1 h2).1, ← (hd t hκ).sigma ht]

theorem deltaIntegral_congr_on {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ T, a ≤ t → t < b → f t = g t) : T.deltaIntegral f a b = T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  filter_upwards [T.ae_mem_deltaMeasure] with t ht htI
  exact h t ht htI.1 htI.2

/-! ### Positivity of `ℱ` from the Lyapunov-type bound -/

/-- **Theorem 6.47, positivity.** If for every `c ∈ (a, b)` the matrices `F(b, c)` and `F(c, a)`
are invertible and `∫_a^b ν(t) Δt < 4 / λ_c`, where `ν(t)` is the largest eigenvalue of `G(t)` and
`λ_c` that of `F = ∫_a^b W*(t, c) B W(t, c) Δt`, then the quadratic functional `ℱ` of (6.12),
written as a symplectic system, is positive definite on `[a, b]`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.isPosDefSymp [Nonempty n] {A B G : ℝ → Matrix n n 𝕂}
    (h : HamHyp T A B G) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hF : ∀ c ∈ T, a < c → c < b → IsUnit (hamF T A B c c b) ∧ IsUnit (hamF T A B a a c))
    (hL : ∀ c ∈ T, a < c → c < b →
      T.deltaIntegral (fun t ↦ lamMax (G t)) a b < 4 / lamMax (hamF T A B c a b)) :
    IsPosDefSymp T (hamSA T A) (hamSB T A B) (hamSC T A G) (hamSD T A B G) a b := by
  intro x x' u hadm hxa hxb ⟨t0, ht0, hat0, ht0b, hx0⟩
  have hab : a ≤ b := hat0.trans ht0b
  obtain ⟨c, hc, hac, hcb, hmax⟩ := hadm.exists_max ha hab
  set Nc := RCLike.re (star (vecOf (x c)) ⬝ᵥ vecOf (x c)) with hNc
  have hN0 : 0 < Nc := (re_star_dotProduct_self_pos (mt vecOf_eq_zero_iff.mp hx0)).trans_le
    (hmax t0 ht0 hat0 ht0b)
  have hxc : x c ≠ 0 := fun h0 ↦ by simp [Nc, h0] at hN0
  have hca : a < c := lt_of_le_of_ne hac fun e ↦ hxc (e ▸ hxa)
  have hcb' : c < b := lt_of_le_of_ne hcb fun e ↦ hxc (e ▸ hxb)
  obtain ⟨hFbc, hFca⟩ := hF c hc hca hcb'
  have hFM : IsUnit (hamF T A B c a c) := (h.isUnit_hamF_iff hc ha ha hc).mp hFca
  obtain ⟨i1, h1⟩ := h.qf_inv_le_of_admissible hc ha hc hac
    (hadm.restrict ha hc le_rfl hac hcb) hFM
  obtain ⟨i2, h2⟩ := h.qf_inv_le_of_admissible hc hc hb hcb
    (hadm.restrict hc hb hac hcb le_rfl) hFbc
  rw [h.hamW_self hc, conjTranspose_one, one_mulVec, hxa, vecOf_zero, mulVec_zero, sub_zero]
    at h1
  rw [h.hamW_self hc, conjTranspose_one, one_mulVec, hxb, vecOf_zero, mulVec_zero, zero_sub,
    qf_neg_vec] at h2
  obtain ⟨iqB, hsplit⟩ := SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hac hcb i1 i2
  have hM := h.posSemidef_hamF hc ha hc hac
  have hN := h.posSemidef_hamF hc hc hb hcb
  have h4 := four_qf_add_inv_le hM hFM hN hFbc (vecOf (x c))
  rw [h.hamF_add_adjacent hc ha hc hb] at h4
  have hSu : IsUnit (hamF T A B c a b) := by
    have := ((hM.posDef_iff_isUnit.mpr hFM).add_posSemidef hN).isUnit
    rwa [h.hamF_add_adjacent hc ha hc hb] at this
  have h5 := div_lamMax_le_qf_inv (h.posSemidef_hamF hc ha hb hab) hSu (vecOf (x c))
  -- the `G` term
  have iqG := hadm.integrableOn_sigma h.rdContinuous_G
  have hGle : T.deltaIntegral (fun t ↦ RCLike.re (((x t + T.μ t • x' t)ᴴ * G t *
      (x t + T.μ t • x' t)) () ())) a b ≤ Nc * T.deltaIntegral (fun t ↦ lamMax (G t)) a b := by
    rw [← deltaIntegral_const_mul]
    refine deltaIntegral_mono_of_integrableOn hab iqG
      ((h.isRdContinuous_lamMax_G.const_mul Nc).integrableOn_Ico ha hb) fun t ht h1 h2 ↦ ?_
    rw [hadm.add_smul_eq_sigma ht h1 h2, re_entry_eq_qf, qf]
    have hlam : 0 ≤ lamMax (G t) :=
      (lamMin_nonneg_of_posSemidef (h.posSemidef_G t ht)).trans (lamMin_le_lamMax _)
    have e1 := re_dotProduct_le_lamMax (G t) (vecOf (x (T.σ t)))
    have e2 := hmax (T.σ t) (T.sigma_mem ht) (h1.trans (T.le_sigma t)) (T.sigma_le_of_lt hb h2)
    nlinarith
  have hFeq : sympFunctional T (fun t ↦ fromBlocks (hamSA T A t) (hamSB T A B t)
      (hamSC T A G t) (hamSD T A B G t)) a b x u =
      T.deltaIntegral (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) a b -
        T.deltaIntegral (fun t ↦ RCLike.re (((x t + T.μ t • x' t)ᴴ * G t *
          (x t + T.μ t • x' t)) () ())) a b := by
    rw [sympFunctional, deltaIntegral_congr_on hab fun t ht h1 h2 ↦
      h.sympIntegrand_eq ht (hadm.2 t ht h1 h2)]
    exact deltaIntegral_sub' hab iqB iqG
  rw [hFeq]
  have hLc := hL c hc hca hcb'
  have key : Nc * (4 / lamMax (hamF T A B c a b)) ≤
      T.deltaIntegral (fun t ↦ RCLike.re (((u t)ᴴ * B t * u t) () ())) a b := by
    have : Nc * (4 / lamMax (hamF T A B c a b)) = 4 * (Nc / lamMax (hamF T A B c a b)) := by
      ring
    rw [this, ← hsplit]
    linarith
  nlinarith [mul_lt_mul_of_pos_left hLc hN0]

end Lemma643

/-! ### Theorem 6.47 -/

/-- **Theorem 6.47 (sufficient condition for disconjugacy of (6.12)).** Suppose that for every
`c ∈ (a, b)` the matrices `F(b, c)`, `F(c, a)` of Theorem 6.45 are invertible and
`∫_a^b ν(t) Δt < 4 / λ_c`, where `ν(t)` is the largest eigenvalue of `G(t)` and `λ_c` that of
`F = ∫_a^b W*(t, c) B W(t, c) Δt`. Suppose also that (6.12), as the symplectic system (7.2), is
dense normal on `[a, s]` for every `s ∈ (a, b]` that is dense or right-dense. Then (6.12) is
disconjugate on `[a, b]`. -/
theorem _root_.TimeScale.Inequalities.HamHyp.isDisconjugate [Nonempty n]
    {A B G : ℝ → Matrix n n 𝕂} (h : HamHyp T A B G) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hF : ∀ c ∈ T, a < c → c < b → IsUnit (hamF T A B c c b) ∧ IsUnit (hamF T A B a a c))
    (hL : ∀ c ∈ T, a < c → c < b →
      T.deltaIntegral (fun t ↦ lamMax (G t)) a b < 4 / lamMax (hamF T A B c a b))
    (hN : ∀ s ∈ T, a < s → s ≤ b → (T.IsDense s ∨ T.σ s = s) →
      IsDenseNormal T (fun t ↦ fromBlocks (hamSA T A t) (hamSB T A B t) (hamSC T A G t)
        (hamSD T A B G t)) a s) :
    IsDisconjugate T (fun t ↦ fromBlocks (hamSA T A t) (hamSB T A B t) (hamSC T A G t)
      (hamSD T A B G t)) a b := by
  have hS := h.isSymplecticSys
  have hP := h.isPosDefSymp ha hb hF hL
  refine isDisconjugate_of_isPosDefSymp (A := hamSA T A) (B := hamSB T A B) (C := hamSC T A G)
    (D := hamSD T A B G) hS ha hb hP (fun s hs h1 h2 hd ↦ hN s hs h1 h2 (Or.inl hd))
    fun t ht hat htb hσ ↦ ?_
  have hu := isUnit_principalSol_of_isPosDefSymp (A := hamSA T A) (B := hamSB T A B)
    (C := hamSC T A G) (D := hamSD T A B G) hS ha hb hP ht hat.le htb.le
    (hN t ht hat htb.le (Or.inr hσ))
  have hμ : T.μ t = 0 := (T.mu_eq_zero_iff t).mpr hσ
  rw [hσ, pinv_eq_inv hu, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mul, hamSB, hamΛ, hμ, zero_smul, sub_zero, inv_one, Matrix.one_mul]
  exact h.posSemidef_B t ht

end TimeScale.Symplectic
