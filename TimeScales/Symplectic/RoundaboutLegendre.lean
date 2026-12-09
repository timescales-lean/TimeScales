/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.RoundaboutDisconj

/-!
# Reid's roundabout theorem: the Legendre condition (Bohner & Peterson, Theorem 7.43)

The Legendre-type condition behind the implication (i) ⇒ (ii) of Reid's roundabout theorem
(Theorem 7.43): if the quadratic functional `ℱ` of Definition 7.41 is positive definite on
`[a, b]`, `(X; U)` is a conjoined basis and `X(t)` is invertible at a right-dense `t ∈ [a, b)`,
then `B(t) ≥ 0`. Hilscher (2001) cites this step from Došlý and Hilscher (2001, Remark 12); the
proof here is different and uses Picone's identity (`sympPicone_integral`).

Suppose `Re d* B(t) d < 0`. Near `t`, `X` is invertible and
`q(τ) = Re (det X^σ)* d* X adj(X^σ) B d` is negative (`exists_legQ_neg`). Pick points
`t < r_M < ⋯ < r_1 < r_0 = e` of `T` with `M = n + 1`. With `G = adj(X^σ) B d`, some nonzero
`c ∈ 𝕂^M` has `∑ c_k ∫_{r_{k+1}}^{r_k} G = 0`. Put `w = c_k (det X^σ) d` on `[r_{k+1}, r_k)`,
`y = ∫ c G` (so `X^σ y^Δ = B w`), `x = X y` and `u = U y + w`. Then `x^Δ = A x + B u`, the pair
vanishes outside `[r_M, e)`, and Picone's identity gives `ℱ = ∫ |c_k|² q < 0`. One more step shows
`x ≢ 0`, contradicting `ℱ > 0`. The adjugate keeps every function rd-continuous on all of `T`.

With the principal solution, this removes the right-dense hypothesis of
`isDisconjugate_of_isPosDefSymp` when (7.2) is dense normal at right-dense points as well
(`isDisconjugate_of_isPosDefSymp_of_normal`).

The file also holds two general tools for admissible pairs: restriction to a subinterval
(`IsAdmissibleSymp.restrict`) and columns as vectors (`vecOf`).

## Main results

* `TimeScale.Symplectic.posSemidef_B_of_isPosDefSymp`: the Legendre condition
* `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp_of_normal`: Theorem 7.43, (i) ⇒ (ii)
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}

/-! ### Restricting admissible pairs -/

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

end Vectors

/-! ### Local facts at a right-dense point -/

section Local

variable {A B C D : ℝ → Matrix n n 𝕂}

/-- At a point with `μ(t) = 0`, the block `B(t)` of a symplectic system is Hermitian. -/
theorem IsSymplecticSys.isHermitian_B
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))) {t : ℝ}
    (ht : t ∈ T.kappa) (hμ : T.μ t = 0) : (B t).IsHermitian := by
  have h := ((isSymplecticWrt_fromBlocks_iff _ _ _ _ _).mp (hS.symplectic t ht)).1
  rw [hμ, zero_smul, add_zero, Matrix.mul_one] at h
  simpa using h.conjTranspose

/-- Below any `s > t` there is a point of `T` in `(t, s)` when `t` is right-dense. -/
theorem exists_mem_Ioo_of_sigma_eq {t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t) {b : ℝ} (hb : b ∈ T)
    (htb : t < b) {s : ℝ} (hs : t < s) : ∃ r ∈ T, t < r ∧ r < s := by
  have hne := (T.isRightDense_iff_nhdsWithin_Ioi_neBot ht).mp ⟨ht, hσ, b, hb, htb⟩
  have e1 : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, r ∈ (T : Set ℝ) ∩ Ioi t := self_mem_nhdsWithin
  have e2 : ∀ᶠ r in 𝓝[(T : Set ℝ) ∩ Ioi t] t, r < s := nhdsWithin_le_nhds (Iio_mem_nhds hs)
  obtain ⟨r, hr, hrs⟩ := (e1.and e2).exists
  exact ⟨r, hr.1, hr.2, hrs⟩

/-- A strictly decreasing sequence in `T ∩ (t, e]` starting at `e`, for right-dense `t`. -/
theorem exists_strictAnti_seq {t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t) {e : ℝ} (he : e ∈ T)
    (hte : t < e) :
    ∃ r : ℕ → ℝ, r 0 = e ∧ (∀ k, r k ∈ T ∧ t < r k) ∧ StrictAnti r := by
  classical
  have hnext : ∀ s : ℝ, ∃ s' : ℝ, t < s → s' ∈ T ∧ t < s' ∧ s' < s := fun s ↦ by
    by_cases hs : t < s
    · obtain ⟨r, hr, h1, h2⟩ := exists_mem_Ioo_of_sigma_eq ht hσ he hte hs
      exact ⟨r, fun _ ↦ ⟨hr, h1, h2⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose f hf using hnext
  refine ⟨fun k ↦ f^[k] e, rfl, ?_, ?_⟩
  · intro k
    induction k with
    | zero => exact ⟨he, hte⟩
    | succ k ih =>
      change f^[k + 1] e ∈ T ∧ t < f^[k + 1] e
      rw [Function.iterate_succ_apply']
      exact ⟨(hf _ ih.2).1, (hf _ ih.2).2.1⟩
  · refine strictAnti_nat_of_succ_lt fun k ↦ ?_
    have : t < f^[k] e := by
      induction k with
      | zero => exact hte
      | succ k ih => rw [Function.iterate_succ_apply']; exact (hf _ ih).2.1
    change f^[k + 1] e < f^[k] e
    rw [Function.iterate_succ_apply']
    exact (hf _ this).2.2

variable (T) in
/-- The function `Re (det X^σ)* d* X adj(X^σ) B d`, which is `|det X^σ|² Re d* X (X^σ)⁻¹ B d`
where `X^σ` is invertible, and needs no inverse. -/
noncomputable def legQ (B X : ℝ → Matrix n n 𝕂) (d : Matrix n Unit 𝕂) (τ : ℝ) : ℝ :=
  RCLike.re (star (X (T.σ τ)).det * (dᴴ * X τ * adjugate (X (T.σ τ)) * B τ * d) () ())

/-- Near a right-dense `t` where `X(t)` is invertible and `Re d* B(t) d < 0`, `X` stays invertible
and `legQ` stays negative on some `[t, e]`. -/
theorem exists_legQ_neg {B X : ℝ → Matrix n n 𝕂} (hXc : ContinuousOn X (T : Set ℝ))
    (hB : T.IsRdContinuous B) {t : ℝ} (ht : t ∈ T) (hσ : T.σ t = t) (hXt : IsUnit (X t))
    {d : Matrix n Unit 𝕂} (hd : RCLike.re ((dᴴ * B t * d) () ()) < 0) {b : ℝ} (hb : b ∈ T)
    (htb : t < b) :
    ∃ e ∈ T, t < e ∧ e < b ∧ ∃ η > 0,
      ∀ τ ∈ T, t ≤ τ → τ ≤ e → IsUnit (X τ) ∧ legQ T B X d τ < -η := by
  set δ := (X t).det with hδ
  have hδ0 : δ ≠ 0 := ((isUnit_iff_isUnit_det _).mp hXt).ne_zero
  have hq : legQ T B X d t = ‖δ‖ ^ 2 * RCLike.re ((dᴴ * B t * d) () ()) := by
    simp only [legQ, hσ]
    rw [Matrix.mul_assoc dᴴ (X t), mul_adjugate, ← hδ]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, RCLike.star_def, RCLike.conj_mul]
    rw [← RCLike.ofReal_pow, RCLike.re_ofReal_mul]
  have hqneg : legQ T B X d t < 0 := by
    rw [hq]
    exact mul_neg_of_pos_of_neg (by positivity) hd
  -- continuity of the ingredients within `T` at `t`
  have h1 : Tendsto X (𝓝[(T : Set ℝ)] t) (𝓝 (X t)) := hXc t ht
  have h2 : Tendsto (fun τ ↦ X (T.σ τ)) (𝓝[(T : Set ℝ)] t) (𝓝 (X t)) := by
    have := h1.comp (T.tendsto_sigma_nhdsWithin_of_sigma_eq ht hσ)
    exact this
  have h3 : Tendsto B (𝓝[(T : Set ℝ)] t) (𝓝 (B t)) :=
    hB.continuousWithinAt_of_sigma_eq t ht hσ
  set Φ : Matrix n n 𝕂 × Matrix n n 𝕂 × Matrix n n 𝕂 → ℝ := fun p ↦
    RCLike.re (star p.2.1.det * (dᴴ * p.1 * adjugate p.2.1 * p.2.2 * d) () ()) with hΦ
  have hp1 : Continuous fun p : Matrix n n 𝕂 × Matrix n n 𝕂 × Matrix n n 𝕂 ↦ p.1 :=
    continuous_fst
  have hp2 : Continuous fun p : Matrix n n 𝕂 × Matrix n n 𝕂 × Matrix n n 𝕂 ↦ p.2.1 :=
    continuous_fst.comp continuous_snd
  have hp3 : Continuous fun p : Matrix n n 𝕂 × Matrix n n 𝕂 × Matrix n n 𝕂 ↦ p.2.2 :=
    continuous_snd.comp continuous_snd
  have hΦc : Continuous Φ := by
    refine RCLike.continuous_re.comp (Continuous.mul ?_ ?_)
    · exact continuous_star.comp hp2.matrix_det
    · exact ((continuous_apply ()).comp (continuous_apply ())).comp
        ((((continuous_const.matrix_mul hp1).matrix_mul hp2.matrix_adjugate).matrix_mul
          hp3).matrix_mul continuous_const)
  have hT : Tendsto (fun τ ↦ legQ T B X d τ) (𝓝[(T : Set ℝ)] t) (𝓝 (legQ T B X d t)) := by
    have := (hΦc.tendsto (X t, X t, B t)).comp (h1.prodMk_nhds (h2.prodMk_nhds h3))
    simpa [Φ, legQ, hσ, Function.comp_def] using this
  have hdet : Tendsto (fun τ ↦ (X τ).det) (𝓝[(T : Set ℝ)] t) (𝓝 δ) :=
    (continuous_id.matrix_det.tendsto _).comp h1
  have hev : ∀ᶠ τ in 𝓝[(T : Set ℝ)] t, (X τ).det ≠ 0 ∧ legQ T B X d τ < legQ T B X d t / 2 :=
    (hdet.eventually_ne hδ0).and (hT.eventually_lt_const (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  obtain ⟨e, he, hte, heb⟩ := exists_mem_Ioo_of_sigma_eq ht hσ hb htb
    (lt_min (by linarith : t < t + ε) htb : t < min (t + ε) b)
  refine ⟨e, he, hte, heb.trans_le (min_le_right _ _), -(legQ T B X d t / 2), by linarith,
    fun τ hτ h1 h2 ↦ ?_⟩
  have hd' : dist τ t < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [heb.trans_le (min_le_left _ _)]
  obtain ⟨hne, hlt⟩ := hball hd' hτ
  exact ⟨(isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne), by linarith⟩

variable (T) in
/-- The entrywise `Δ`-integral `∫_c^τ f` of a matrix-valued `f`. -/
noncomputable def mInt {m k : Type*} (f : ℝ → Matrix m k 𝕂) (c τ : ℝ) : Matrix m k 𝕂 :=
  Matrix.of fun i j ↦ T.deltaIntegral (fun s ↦ f s i j) c τ

omit [Fintype n] [DecidableEq n] in
@[simp] theorem mInt_self {m k : Type*} (f : ℝ → Matrix m k 𝕂) (c : ℝ) : mInt T f c c = 0 := by
  ext i j; simp [mInt, deltaIntegral_self]

omit [Fintype n] [DecidableEq n] in
theorem hasMDerivAt_mInt {m k : Type*} [Fintype m] [Fintype k] {f : ℝ → Matrix m k 𝕂}
    (hf : T.IsRdContinuous f) {c τ : ℝ} (hc : c ∈ T) (hτ : τ ∈ T) :
    HasMDerivAt T (fun s ↦ mInt T f c s) (f τ) τ := fun i j ↦ by
  simpa [mInt] using T.hasDeltaDerivAt_deltaIntegral (isRdContinuous_matrix_iff.mp hf i j) hc hτ

/-- `adj(Y) = det(Y) Y⁻¹` for invertible `Y`. -/
theorem adjugate_eq_det_smul_inv {Y : Matrix n n 𝕂} (hY : IsUnit Y.det) :
    adjugate Y = Y.det • Y⁻¹ := by
  rw [inv_def, smul_smul, Ring.mul_inverse_cancel _ hY, one_smul]

/-- The Picone remainder for `w = (s det Y) d` in terms of the adjugate. -/
theorem re_rem_eq (s : 𝕂) (d : Matrix n Unit 𝕂) (X₁ Y B₁ : Matrix n n 𝕂) (hY : IsUnit Y.det) :
    RCLike.re ((((s * Y.det) • d)ᴴ * (X₁ * Y⁻¹ * B₁) * ((s * Y.det) • d)) () ()) =
      ‖s‖ ^ 2 * RCLike.re (star Y.det * (dᴴ * X₁ * adjugate Y * B₁ * d) () ()) := by
  rw [adjugate_eq_det_smul_inv hY]
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_assoc]
  set E := (dᴴ * (X₁ * (Y⁻¹ * (B₁ * d)))) () ()
  have : s * Y.det * (star (s * Y.det) * E) = ((‖s‖ ^ 2 : ℝ) : 𝕂) * (star Y.det * (Y.det * E)) := by
    rw [RCLike.ofReal_pow, ← RCLike.conj_mul, star_mul', RCLike.star_def]
    ring
  rw [this, RCLike.re_ofReal_mul]

end Local

/-! ### The Legendre condition -/

section Legendre

variable {A B C D X U : ℝ → Matrix n n 𝕂}

/-- **Legendre condition.** If `ℱ > 0` on `[a, b]` and `(X; U)` is a conjoined basis with `X(t)`
invertible at a right-dense `t ∈ [a, b)`, then `B(t) ≥ 0`. -/
theorem posSemidef_B_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b) {t : ℝ} (ht : t ∈ T)
    (hat : a ≤ t) (htb : t < b) (hσ : T.σ t = t) (hXt : IsUnit (X t)) : (B t).PosSemidef := by
  classical
  have htκ : t ∈ T.kappa := T.mem_kappa_of_lt ht hb htb
  refine posSemidef_of_re_nonneg (hS.isHermitian_B htκ ((T.mu_eq_zero_iff t).mpr hσ)) fun v ↦ ?_
  by_contra hneg
  push Not at hneg
  set d := colOf v with hd
  have hdB : RCLike.re ((dᴴ * B t * d) () ()) < 0 := by
    rwa [entry_eq_dotProduct, hd, vecOf_colOf]
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hXc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have hUc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
  have hXr := IsRdContinuous.of_continuousOn hXc
  have hUr := IsRdContinuous.of_continuousOn hUc
  obtain ⟨e, he, hte, heb, η, hη, hloc⟩ := exists_legQ_neg hXc hB ht hσ hXt hdB hb htb
  obtain ⟨r, hr0, hrT, hranti⟩ := exists_strictAnti_seq ht hσ he hte
  have hrle : ∀ {j k : ℕ}, j ≤ k → r k ≤ r j := fun h ↦ hranti.antitone h
  have hre : ∀ k, r k ≤ e := fun k ↦ hr0 ▸ hrle (Nat.zero_le k)
  set M := Fintype.card n + 1 with hM
  have hrM : r M ∈ T := (hrT M).1
  have harM : a ≤ r M := hat.trans (hrT M).2.le
  have hrMe : r M ≤ e := hre M
  -- the ingredients of the test pair
  set δ : ℝ → 𝕂 := fun τ ↦ (X (T.σ τ)).det with hδ
  set G : ℝ → Matrix n Unit 𝕂 := fun τ ↦ adjugate (X (T.σ τ)) * B τ * d with hG
  have hXσ : T.IsRdContinuous (fun τ ↦ X (T.σ τ)) := hXr.sigmaComp
  have hGc : T.IsRdContinuous G :=
    ((hXσ.comp_continuous continuous_id.matrix_adjugate).matrix_mul hB).matrix_mul
      (isRdContinuous_const T _)
  have hδc : T.IsRdContinuous δ := hXσ.comp_continuous continuous_id.matrix_det
  set V : ℕ → Matrix n Unit 𝕂 := fun k ↦ mInt T G (r (k + 1)) (r k) with hV
  -- `M > n` pieces: a nontrivial combination of the `V k` vanishes
  obtain ⟨c, hc0, k0, hk0M, hck0⟩ :
      ∃ c : ℕ → 𝕂, ∑ k ∈ Finset.range M, c k • V k = 0 ∧ ∃ k0 < M, c k0 ≠ 0 := by
    have hli : ¬ LinearIndependent 𝕂 (fun k : Fin M ↦ V k) := by
      intro h
      have := h.fintype_card_le_finrank
      simp [Module.finrank_matrix, hM] at this
    obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hli
    refine ⟨fun k ↦ if h : k < M then g ⟨k, h⟩ else 0, ?_, i, i.2, by simpa using hi⟩
    rw [Finset.sum_range (fun k ↦ (if h : k < M then g ⟨k, h⟩ else 0) • V k)]
    simpa using hg
  -- the test pair: `x = X y`, `u = U y + w` with `w = s (det X^σ) d` piecewise constant `s`
  set cl : ℕ → ℝ → ℝ := fun k τ ↦ max (r (k + 1)) (min τ (r k)) with hcl
  set y : ℝ → Matrix n Unit 𝕂 := fun τ ↦
    ∑ k ∈ Finset.range M, c k • mInt T G (r (k + 1)) (cl k τ) with hy
  set sc : ℝ → 𝕂 := fun τ ↦
    ∑ k ∈ Finset.range M, if r (k + 1) ≤ τ ∧ τ < r k then c k else 0 with hsc
  set x : ℝ → Matrix n Unit 𝕂 := fun τ ↦ X τ * y τ with hx
  set u : ℝ → Matrix n Unit 𝕂 := fun τ ↦ U τ * y τ + (sc τ * δ τ) • d with hu
  set x' : ℝ → Matrix n Unit 𝕂 := fun τ ↦ A τ * x τ + B τ * u τ with hx'
  set Y : ℕ → Matrix n Unit 𝕂 := fun k ↦
    ∑ j ∈ Finset.range M, if k < j then c j • V j else 0 with hY
  set yk : ℕ → ℝ → Matrix n Unit 𝕂 := fun k τ ↦ Y k + c k • mInt T G (r (k + 1)) τ with hyk
  have hy_lo : ∀ τ, τ ≤ r M → y τ = 0 := fun τ hτ ↦ by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have h1 : τ ≤ r (k + 1) := hτ.trans (hrle (Finset.mem_range.mp hk))
    simp [cl, max_eq_left ((min_le_left _ _).trans h1)]
  have hy_hi : ∀ τ, e ≤ τ → y τ = 0 := fun τ hτ ↦ by
    rw [← hc0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [cl, min_eq_right ((hre k).trans hτ),
      max_eq_right (hranti (Nat.lt_succ_self k)).le, V]
  have hy_mid : ∀ k < M, ∀ τ, r (k + 1) ≤ τ → τ ≤ r k → y τ = yk k τ := by
    intro k hk τ h1 h2
    have hterm : ∀ j ∈ Finset.range M, c j • mInt T G (r (j + 1)) (cl j τ) =
        (if k < j then c j • V j else 0) + (if k = j then c j • mInt T G (r (j + 1)) τ else 0) := by
      intro j _
      rcases lt_trichotomy k j with hkj | rfl | hjk
      · have : r j ≤ τ := (hrle hkj).trans h1
        simp [cl, hkj, hkj.ne, min_eq_right this, max_eq_right (hranti (Nat.lt_succ_self j)).le, V]
      · simp [cl, min_eq_left h2, max_eq_right h1]
      · have : τ ≤ r (j + 1) := h2.trans (hrle hjk)
        simp [cl, hjk.not_gt, hjk.ne', max_eq_left ((min_le_left _ _).trans this)]
    change ∑ j ∈ Finset.range M, c j • mInt T G (r (j + 1)) (cl j τ) = yk k τ
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hk, yk, Y]
  have hsc_piece : ∀ k < M, ∀ τ, r (k + 1) ≤ τ → τ < r k → sc τ = c k := by
    intro k hk τ h1 h2
    change (∑ j ∈ Finset.range M, if r (j + 1) ≤ τ ∧ τ < r j then c j else 0) = c k
    rw [Finset.sum_eq_single k]
    · simp [h1, h2]
    · intro j _ hjk
      rcases lt_or_gt_of_ne hjk with hjk | hjk
      · have : r k ≤ r (j + 1) := hrle hjk
        simp only [ite_eq_right_iff, and_imp]
        intro h _; linarith
      · have : r j ≤ r (k + 1) := hrle hjk
        simp only [ite_eq_right_iff, and_imp]
        intro _ h; linarith
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  have hsc_out : ∀ τ, τ < r M ∨ e ≤ τ → sc τ = 0 := by
    intro τ hτ
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp only [ite_eq_right_iff, and_imp]
    intro h1 h2
    rcases hτ with hτ | hτ
    · linarith [hrle (Finset.mem_range.mp hk)]
    · linarith [hre k]
  -- outside `[r M, e)` the pair vanishes
  have hx_zero : ∀ τ, τ ≤ r M ∨ e ≤ τ → x τ = 0 := by
    rintro τ (h | h)
    · simp [x, hy_lo τ h]
    · simp [x, hy_hi τ h]
  have hu_zero : ∀ τ, τ < r M ∨ e ≤ τ → u τ = 0 ∧ x' τ = 0 := by
    intro τ h
    have hy0 : y τ = 0 := h.elim (fun h ↦ hy_lo τ h.le) (hy_hi τ)
    have hu0 : u τ = 0 := by simp [u, hy0, hsc_out τ h]
    refine ⟨hu0, ?_⟩
    simp [x', hu0, hx_zero τ (h.imp_left le_of_lt)]
  -- the smooth pieces
  have hykd : ∀ k, ∀ τ ∈ T, HasMDerivAt T (yk k) (c k • G τ) τ := by
    intro k τ hτ
    simpa using (hasMDerivAt_const (Y k)).add
      ((hasMDerivAt_mInt hGc (hrT (k + 1)).1 hτ).const_smul (c k))
  have hykr : ∀ k, T.IsRdContinuous (yk k) := fun k ↦ IsRdContinuous.of_continuousOn
    (continuousOn_of_hasMDerivAt_kappa fun τ hτ ↦ hykd k τ (T.kappa_subset hτ))
  set vk : ℕ → ℝ → Matrix n Unit 𝕂 := fun k τ ↦ X τ * yk k τ with hvk
  set vk' : ℕ → ℝ → Matrix n Unit 𝕂 := fun k τ ↦
    (A τ * X τ + B τ * U τ) * yk k τ + X (T.σ τ) * (c k • G τ) with hvk'
  set wk : ℕ → ℝ → Matrix n Unit 𝕂 := fun k τ ↦ U τ * yk k τ + (c k * δ τ) • d with hwk
  have hvkd : ∀ k, ∀ τ ∈ T.kappa, HasMDerivAt T (vk k) (vk' k τ) τ := fun k τ hτ ↦
    ((hsol τ hτ).1).mul (hykd k τ (T.kappa_subset hτ)) (T.kappa_subset hτ)
  have hvk'r : ∀ k, T.IsRdContinuous (vk' k) := fun k ↦
    (((hA.matrix_mul hXr).add (hB.matrix_mul hUr)).matrix_mul (hykr k)).add
      (hXσ.matrix_mul ((isRdContinuous_const T (c k)).smul hGc))
  have hwkr : ∀ k, T.IsRdContinuous (wk k) := fun k ↦
    (hUr.matrix_mul (hykr k)).add
      (((isRdContinuous_const T (c k)).smul hδc).smul (isRdContinuous_const T d))
  have hkey : ∀ k τ, X (T.σ τ) * (c k • G τ) = (c k * δ τ) • (B τ * d) := by
    intro k τ
    simp only [G, δ, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate, Matrix.smul_mul,
      Matrix.one_mul, smul_smul]
  have hpiece : ∀ k < M, ∀ τ, r (k + 1) ≤ τ → τ < r k →
      x τ = vk k τ ∧ x' τ = vk' k τ ∧ u τ = wk k τ := by
    intro k hk τ h1 h2
    have hyτ := hy_mid k hk τ h1 h2.le
    have hscτ := hsc_piece k hk τ h1 h2
    refine ⟨by simp [x, vk, hyτ], ?_, by simp [u, wk, hyτ, hscτ]⟩
    simp only [x', x, u, vk', hyτ, hscτ, hkey, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc,
      Matrix.mul_smul]
    abel
  have hxpiece : ∀ k < M, ∀ τ, r (k + 1) ≤ τ → τ ≤ r k → x τ = vk k τ := fun k hk τ h1 h2 ↦ by
    simp [x, vk, hy_mid k hk τ h1 h2]
  -- admissibility on `[a, b]`: zero on `[a, r M]`, `M` smooth pieces, zero on `[e, b]`
  set τs : ℕ → ℝ := fun j ↦ if j = 0 then a else if j ≤ M + 1 then r (M + 1 - j) else b
    with hτs
  have hτs0 : τs 0 = a := by simp [τs]
  have hτsN : τs (M + 2) = b := by
    simp [τs]
  have hτsr : ∀ j, 1 ≤ j → j ≤ M + 1 → τs j = r (M + 1 - j) := fun j h1 h2 ↦ by
    simp [τs, h2, show j ≠ 0 by omega]
  have hrb : ∀ k, r k ≤ b := fun k ↦ (hre k).trans heb.le
  have hadm : IsAdmissibleSymp T A B a b x x' u := by
    refine ⟨⟨M + 2, τs,
      fun i ↦ if i = 0 ∨ M < i then fun _ ↦ 0 else vk (M - i),
      fun i ↦ if i = 0 ∨ M < i then fun _ ↦ 0 else vk' (M - i),
      fun i ↦ if i = 0 ∨ M < i then fun _ ↦ 0 else wk (M - i), hτs0, hτsN, ?_, ?_, ?_⟩,
      fun _ _ _ _ ↦ rfl⟩
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa [hτs0] using ha
      rcases le_or_gt i (M + 1) with hiM | hiM
      · rw [hτsr i hi0 hiM]; exact (hrT _).1
      · rw [show i = M + 2 by omega, hτsN]; exact hb
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [hτs0, hτsr 1 le_rfl (by omega)]; simpa using harM
      rcases le_or_gt i M with hiM | hiM
      · rw [hτsr i hi0 (by omega), hτsr (i + 1) (by omega) (by omega)]
        exact hrle (by omega)
      · rw [show i = M + 1 by omega, hτsr (M + 1) (by omega) le_rfl, hτsN]
        simpa using hrb 0
    · intro i hi
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · -- the zero piece `[a, r M]`
        simp only [true_or, ite_true]
        rw [hτs0, hτsr 1 le_rfl (by omega)]
        simp only [Nat.add_sub_cancel]
        exact ⟨isRdContinuous_const T _, fun _ _ ↦ hasMDerivAt_const _, isRdContinuous_const T _,
          fun τ _ _ h2 ↦ hx_zero τ (Or.inl h2),
          fun τ _ _ h2 ↦ ⟨(hu_zero τ (Or.inl h2)).2, (hu_zero τ (Or.inl h2)).1⟩⟩
      rcases le_or_gt i M with hiM | hiM
      · -- the piece `[r (k + 1), r k]`, `k = M - i`
        have hc : ¬(i = 0 ∨ M < i) := by omega
        simp only [hc, ite_false]
        have hk : M - i < M := by omega
        rw [hτsr i hi0 (by omega), hτsr (i + 1) (by omega) (by omega),
          show M + 1 - i = M - i + 1 by omega, show M + 1 - (i + 1) = M - i by omega]
        exact ⟨hvk'r _, hvkd _, hwkr _, fun τ _ h1 h2 ↦ hxpiece _ hk τ h1 h2,
          fun τ _ h1 h2 ↦ ⟨(hpiece _ hk τ h1 h2).2.1, (hpiece _ hk τ h1 h2).2.2⟩⟩
      · -- the zero piece `[e, b]`
        have hiM1 : i = M + 1 := by omega
        have hc : i = 0 ∨ M < i := Or.inr hiM
        simp only [hc, ite_true]
        rw [hiM1, hτsr (M + 1) (by omega) le_rfl, hτsN, Nat.sub_self, hr0]
        exact ⟨isRdContinuous_const T _, fun _ _ ↦ hasMDerivAt_const _, isRdContinuous_const T _,
          fun τ _ h1 _ ↦ hx_zero τ (Or.inr h1),
          fun τ _ h1 _ ↦ ⟨(hu_zero τ (Or.inr h1)).2, (hu_zero τ (Or.inr h1)).1⟩⟩
  -- Picone's identity on `[r M, e]`, where `X` is invertible
  have hXI : ∀ τ ∈ T, r M ≤ τ → τ ≤ e → IsUnit (X τ) := fun τ hτ h1 h2 ↦
    (hloc τ hτ ((hrT M).2.le.trans h1) h2).1
  obtain ⟨hI1, hI2, hP⟩ := sympPicone_integral hS hZ hrM he hXI
    (hadm.restrict hrM he harM hrMe heb.le)
  have hrem : ∀ τ ∈ T, r M ≤ τ → τ < e →
      sympRem T B X U x u τ = ‖sc τ‖ ^ 2 * legQ T B X d τ := by
    intro τ hτ h1 h2
    have hXτ := hXI τ hτ h1 h2.le
    have hXσu := hXI (T.σ τ) (T.sigma_mem hτ) (h1.trans (T.le_sigma τ)) (T.sigma_le_of_lt he h2)
    have hw : u τ - U τ * (X τ)⁻¹ * x τ = (sc τ * δ τ) • d := by
      simp only [u, x, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (X τ)⁻¹, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hXτ),
        Matrix.one_mul]
      abel
    rw [sympRem, hw]
    exact re_rem_eq _ _ _ _ _ ((isUnit_iff_isUnit_det _).mp hXσu)
  have hk0r : r (k0 + 1) < r k0 := hranti (Nat.lt_succ_self k0)
  have hMk0 : r M ≤ r (k0 + 1) := hrle (by omega)
  have hrem_le : ∀ τ ∈ T, r M ≤ τ → τ < e → sympRem T B X U x u τ ≤ 0 := fun τ hτ h1 h2 ↦ by
    rw [hrem τ hτ h1 h2]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (by linarith [(hloc τ hτ ((hrT M).2.le.trans h1) h2.le).2])
  have hck0' : 0 < ‖c k0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hck0) 2
  have hrem_k0 : ∀ τ ∈ T, r (k0 + 1) ≤ τ → τ < r k0 →
      sympRem T B X U x u τ ≤ ‖c k0‖ ^ 2 * -η := fun τ hτ h1 h2 ↦ by
    rw [hrem τ hτ (hMk0.trans h1) (h2.trans_le (hre k0)), hsc_piece k0 hk0M τ h1 h2]
    exact mul_le_mul_of_nonneg_left
      (hloc τ hτ ((hrT _).2.le.trans h1) (h2.le.trans (hre k0))).2.le hck0'.le
  have hremneg : T.deltaIntegral (sympRem T B X U x u) (r M) e < 0 := by
    have i1 := hI2.mono_set (Ico_subset_Ico le_rfl (hk0r.le.trans (hre k0)))
    have i2 := hI2.mono_set (Ico_subset_Ico hMk0 (hre k0))
    have i3 := hI2.mono_set (Ico_subset_Ico (hMk0.trans hk0r.le) le_rfl)
    have j1 := deltaIntegral_le_mul hrM (hrT _).1 hMk0 i1
      (fun τ hτ h1 h2 ↦ hrem_le τ hτ h1 (h2.trans (hk0r.trans_le (hre k0))))
    have j2 := deltaIntegral_le_mul (hrT _).1 (hrT _).1 hk0r.le
      (i2.mono_set (Ico_subset_Ico le_rfl le_rfl)) hrem_k0
    have j3 := deltaIntegral_le_mul (hrT _).1 he (hre k0) i3
      (fun τ hτ h1 h2 ↦ hrem_le τ hτ ((hMk0.trans hk0r.le).trans h1) h2)
    have s1 := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hk0r.le (hre k0)
      (i2.mono_set (Ico_subset_Ico le_rfl le_rfl)) i3)
    have s2 := (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hMk0
      (hk0r.le.trans (hre k0)) i1 s1.1)
    rw [← s2.2, ← s1.2]
    have : (r k0 - r (k0 + 1)) * (‖c k0‖ ^ 2 * -η) < 0 :=
      mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
    linarith
  -- `ℱ(z) = ∫_{r M}^e (remainder) < 0`
  have hFneg : sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u < 0 := by
    set f := sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u with hf
    obtain ⟨z1, e1⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := f) (g := fun _ ↦ (0 : ℝ))
      ha hrM harM (isRdContinuous_const T _) measure_empty
      (fun τ _ _ h2 _ ↦ by
        simp [f, sympIntegrand, hx_zero τ (Or.inl h2.le), (hu_zero τ (Or.inl h2)).1])
    obtain ⟨z3, e3⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := f) (g := fun _ ↦ (0 : ℝ))
      he hb heb.le (isRdContinuous_const T _) measure_empty
      (fun τ _ h1 _ _ ↦ by
        simp [f, sympIntegrand, hx_zero τ (Or.inr h1), (hu_zero τ (Or.inr h1)).1])
    have s1 := SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hrMe heb.le hI1 z3
    have s2 := SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn harM (hrMe.trans heb.le)
      z1 s1.1
    have hP' : T.deltaIntegral f (r M) e = T.deltaIntegral (sympRem T B X U x u) (r M) e := by
      rw [show T.deltaIntegral f (r M) e = _ from hP]
      simp [sympPiconeF, hx_zero e (Or.inr le_rfl), hx_zero (r M) (Or.inl le_rfl)]
    simp only [sympFunctional]
    rw [← s2.2, ← s1.2, e1, e3, deltaIntegral_zero' _ _ harM, deltaIntegral_zero' _ _ heb.le, hP']
    linarith
  -- `x ≢ 0`: otherwise `x^Δ = 0` at `r (k0 + 1)` would force `B d = 0` there
  have hxne : ∃ τ ∈ T, a ≤ τ ∧ τ ≤ b ∧ x τ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hτ0T : r (k0 + 1) ∈ T := (hrT _).1
    have hτ0κ : r (k0 + 1) ∈ T.kappa := T.mem_kappa_of_lt hτ0T (hrT k0).1 hk0r
    have hxz : ∀ s ∈ T, r (k0 + 1) ≤ s → s ≤ r k0 → vk k0 s = 0 := fun s hs h1 h2 ↦ by
      rw [← hxpiece k0 hk0M s h1 h2]
      exact hcon s hs (harM.trans (hMk0.trans h1)) (h2.trans (hrb k0))
    have h0 : vk' k0 (r (k0 + 1)) = 0 :=
      (hvkd k0 _ hτ0κ).eq_zero_of_eq_zero_right hτ0T (hrT k0).1 hk0r hxz
    have hu0 := (isUnit_iff_isUnit_det _).mp
      (hXI _ hτ0T hMk0 (hk0r.le.trans (hre k0)))
    have hy0 : yk k0 (r (k0 + 1)) = 0 := by
      have hx0 : X (r (k0 + 1)) * yk k0 (r (k0 + 1)) = 0 := hxz _ hτ0T le_rfl hk0r.le
      calc yk k0 (r (k0 + 1))
          = (X (r (k0 + 1)))⁻¹ * (X (r (k0 + 1)) * yk k0 (r (k0 + 1))) := by
            rw [← Matrix.mul_assoc, nonsing_inv_mul _ hu0, Matrix.one_mul]
        _ = 0 := by rw [hx0, Matrix.mul_zero]
    have hBd : (c k0 * δ (r (k0 + 1))) • (B (r (k0 + 1)) * d) = 0 := by
      simpa only [vk', hy0, Matrix.mul_zero, zero_add, hkey] using h0
    have hσ0 : T.σ (r (k0 + 1)) ∈ T := T.sigma_mem hτ0T
    have hδ0 : δ (r (k0 + 1)) ≠ 0 := ((isUnit_iff_isUnit_det _).mp (hXI _ hσ0
      (hMk0.trans (T.le_sigma _)) ((T.sigma_le_of_lt (hrT k0).1 hk0r).trans (hre k0)))).ne_zero
    have hBd' : B (r (k0 + 1)) * d = 0 :=
      (smul_eq_zero.mp hBd).resolve_left (mul_ne_zero hck0 hδ0)
    have hq := (hloc _ hτ0T (hrT _).2.le (hk0r.le.trans (hre k0))).2
    have : legQ T B X d (r (k0 + 1)) = 0 := by
      simp [legQ, Matrix.mul_assoc, hBd']
    linarith
  have hpos := hF x x' u hadm (hx_zero a (Or.inl harM)) (hx_zero b (Or.inr heb.le)) hxne
  linarith

/-- **Theorem 7.43, (i) ⇒ (ii).** If `ℱ > 0` on `[a, b]` and (7.2) is dense normal on `[a, s]` for
every `s ∈ (a, b]` that is dense or right-dense, then (7.2) is disconjugate on `[a, b]`. -/
theorem isDisconjugate_of_isPosDefSymp_of_normal
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b)
    (hN : ∀ s ∈ T, a < s → s ≤ b → (T.IsDense s ∨ T.σ s = s) →
      IsDenseNormal T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s) :
    IsDisconjugate T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  refine isDisconjugate_of_isPosDefSymp hS ha hb hF (fun s hs h1 h2 hd ↦ hN s hs h1 h2 (Or.inl hd))
    fun t ht hat htb hσ ↦ ?_
  have hu := isUnit_principalSol_of_isPosDefSymp hS ha hb hF ht hat.le htb.le
    (hN t ht hat htb.le (Or.inr hσ))
  have hZ : IsConjoinedBasis T S
      (fun s ↦ fromRows ((principalSol T S a s).toRows₁) ((principalSol T S a s).toRows₂)) := by
    have := (isNormalized_principalSol hS ha).left
    rwa [eq_fromRows (principalSol T S a)] at this
  rw [hσ, pinv_eq_inv hu, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mul]
  exact posSemidef_B_of_isPosDefSymp hS hZ ha hb hF ht hat.le htb hσ hu

end Legendre

end TimeScale.Symplectic
