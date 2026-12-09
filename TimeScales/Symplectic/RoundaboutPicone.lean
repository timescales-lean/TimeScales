/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.Roundabout

/-!
# Reid's roundabout theorem: positive definiteness (Bohner & Peterson, Theorem 7.43)

## Main statements

* `TimeScale.Symplectic.sympPicone_integral`: Picone's identity integrated over `[a, b]`,
  `ℱ(z) = x* Q x |_a^b + ∫_a^b w* X (X^σ)⁻¹ B w Δt` with `Q = U X⁻¹` and `w = u - Q x`.
* `TimeScale.Symplectic.isPosDefSymp_of_conjoinedBasis`: Theorem 7.43, (iii) ⇒ (i).
* `TimeScale.Symplectic.isPosDefSymp_of_isRiccatiSolOn`: Theorem 7.43, (iv) ⇒ (i).

## Implementation notes

* On each smooth piece the remainder `w* X (X^σ)⁻¹ B w` is replaced by an rd-continuous function
  built from `X` and `U` clamped to `[a, b]`, as in the proof of Theorem 5.57.
* If `ℱ(z) = 0`, the remainder vanishes, so `B w = 0` and `x^Δ = (A + B Q) x`. Then `X⁻¹ x` is
  constant (`TimeScale.Symplectic.inv_mul_eq_of_hasMDerivAt`), so `x(a) = 0` forces `x = 0`.
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {A B C D : ℝ → Matrix n n 𝕂}

/-! ### (iii) ⇒ (i): Picone's identity integrated -/

section PiconeIntegral

variable {X U : ℝ → Matrix n n 𝕂}

theorem isRdContinuous_fromRows {m k : Type*} [Fintype m] [Fintype k] {F G : ℝ → Matrix m k 𝕂}
    (hF : T.IsRdContinuous F) (hG : T.IsRdContinuous G) :
    T.IsRdContinuous (fun t ↦ fromRows (F t) (G t)) := by
  rw [isRdContinuous_matrix_iff] at hF hG ⊢
  rintro (i | i) j
  · simpa using hF i j
  · simpa using hG i j

/-- If `D ≥ 0` and `Re z* D z = 0`, then `D z = 0`. -/
theorem mul_eq_zero_of_re_quad_eq_zero {D : Matrix n n 𝕂} (hD : D.PosSemidef)
    {z : Matrix n Unit 𝕂} (h : RCLike.re ((zᴴ * D * z) () ()) = 0) : D * z = 0 := by
  rw [quad_entry_eq] at h
  have h0 : star (fun i ↦ z i ()) ⬝ᵥ D *ᵥ (fun i ↦ z i ()) = 0 := by
    have hnn := RCLike.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg (fun i ↦ z i ()))
    exact RCLike.ext (by simpa using h) (by simpa using hnn.2)
  have hDz := (hD.dotProduct_mulVec_zero_iff).mp h0
  ext i j
  cases j
  have := congrFun hDz i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using this

variable (T) in
/-- The remainder `w* X (X^σ)⁻¹ B w` in Picone's identity (real part), `w = u - U X⁻¹ x`. -/
noncomputable def sympRem (B X U : ℝ → Matrix n n 𝕂) (x u : ℝ → Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((u t - U t * (X t)⁻¹ * x t)ᴴ * (X t * (X (T.σ t))⁻¹ * B t) *
    (u t - U t * (X t)⁻¹ * x t)) () ())

/-- The function `x* Q x` with `Q = U X⁻¹` (real part) differentiated in Picone's identity. -/
noncomputable def sympPiconeF (X U : ℝ → Matrix n n 𝕂) (x : ℝ → Matrix n Unit 𝕂) (t : ℝ) : ℝ :=
  RCLike.re (((x t)ᴴ * (U t * (X t)⁻¹ * x t)) () ())

/-- Picone's identity integrated over one smooth piece `[s, e] ⊆ [a, b]`. -/
theorem sympPicone_piece
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hX : HasNoFocalPointsIcc T B X a b)
    {s e : ℝ} (hs : s ∈ T) (he : e ∈ T) (has : a ≤ s) (hse : s ≤ e) (heb : e ≤ b)
    {v v' w : ℝ → Matrix n Unit 𝕂} (hd : ∀ t ∈ T.kappa, HasMDerivAt T v (v' t) t)
    (hw : T.IsRdContinuous w)
    (hrel : ∀ t ∈ T, s ≤ t → t < e → v' t = A t * v t + B t * w t) :
    ∃ R : ℝ → ℝ, T.IsRdContinuous R ∧ (∀ t ∈ T, s ≤ t → t < e → R t = sympRem T B X U v w t) ∧
      T.IsRdContinuous (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) v w) ∧
      T.deltaIntegral (fun t ↦ sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) v w t -
        R t) s e = sympPiconeF X U v e - sympPiconeF X U v s := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hab : a ≤ b := has.trans (hse.trans heb)
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  have hXc0 := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have hUc0 := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
  obtain ⟨hRic, -⟩ := isRiccatiSolOn_of_conjoinedBasis hb hZ hX
  have hcT : ∀ t ∈ T, max a (min t b) ∈ T := fun t ht ↦ clamp_mem ha hb ht
  have hcI : ∀ t, a ≤ max a (min t b) ∧ max a (min t b) ≤ b := fun t ↦
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hcl : ∀ t, a ≤ t → t ≤ b → max a (min t b) = t := fun t h1 h2 ↦ by
    rw [min_eq_left h2, max_eq_right h1]
  have hclc : Continuous (fun t : ℝ ↦ max a (min t b)) := by fun_prop
  set Xc : ℝ → Matrix n n 𝕂 := fun t ↦ X (max a (min t b)) with hXc_def
  set Uc : ℝ → Matrix n n 𝕂 := fun t ↦ U (max a (min t b)) with hUc_def
  have hXc : ContinuousOn Xc (T : Set ℝ) := hXc0.comp hclc.continuousOn (fun t ht ↦ hcT t ht)
  have hUc : ContinuousOn Uc (T : Set ℝ) := hUc0.comp hclc.continuousOn (fun t ht ↦ hcT t ht)
  have hXci : ContinuousOn (fun t ↦ (Xc t)⁻¹) (T : Set ℝ) := fun t ht ↦
    (hXc t ht).matrix_inv' (hX.isUnit _ (hcT t ht) (hcI t).1 (hcI t).2)
  have hXc_rd := IsRdContinuous.of_continuousOn hXc
  have hUc_rd := IsRdContinuous.of_continuousOn hUc
  have hXci_rd := IsRdContinuous.of_continuousOn hXci
  obtain ⟨-, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hvc := continuousOn_of_hasMDerivAt_kappa hd
  have hv_rd := IsRdContinuous.of_continuousOn hvc
  set wc : ℝ → Matrix n Unit 𝕂 := fun t ↦ w t - Uc t * (Xc t)⁻¹ * v t with hwc
  have hwc_rd : T.IsRdContinuous wc := hw.sub ((hUc_rd.matrix_mul hXci_rd).matrix_mul hv_rd)
  set R : ℝ → ℝ := fun t ↦
    RCLike.re (((wc t)ᴴ * (Xc t * (Xc (T.σ t))⁻¹ * B t) * wc t) () ()) with hR_def
  have hR : T.IsRdContinuous R :=
    ((hwc_rd.conjTranspose'.matrix_mul ((hXc_rd.matrix_mul hXci_rd.sigmaComp).matrix_mul
      hB)).matrix_mul hwc_rd).reEntry
  have hW : T.IsRdContinuous (fun t ↦ symW (T.μ t) (S t)) := by
    have hSr := hS.rdContinuous
    exact ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).add
      ((isRdContinuous_const T _).matrix_mul hSr)).add (T.isRdContinuous_mu.smul
        ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).matrix_mul hSr))
  have hzr := isRdContinuous_fromRows hv_rd hw
  have hI : T.IsRdContinuous (sympIntegrand T S v w) :=
    ((hzr.conjTranspose'.matrix_mul hW).matrix_mul hzr).reEntry
  have hRe : ∀ t ∈ T, s ≤ t → t < e → R t = sympRem T B X U v w t := by
    intro t ht h1 h2
    have hσ : T.σ t ≤ b := (T.sigma_le_of_lt he h2).trans heb
    simp only [R, wc, Xc, Uc, sympRem]
    rw [hcl t (has.trans h1) (h2.le.trans heb), hcl _ ((has.trans h1).trans (T.le_sigma t)) hσ]
  refine ⟨R, hR, hRe, hI, ?_⟩
  refine SelfAdjoint.deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico (hI.sub hR) hs he hse
    (fun r hr h1 h2 ↦ ?_) ?_
  · have har : a ≤ r := has.trans h1
    have hrb : r < b := h2.trans_le heb
    have hrκ := T.mem_kappa_of_lt hr hb hrb
    have hQd := hRic.deriv r hr har hrb
    have hv := hd r hrκ
    have hF := (hv.conjTranspose).mul' (hQd.mul hv hr) hr
    have h := HasMDerivAt.re_entry hF
    convert h using 1
    · exact rfl
    set Q0 := U r * (X r)⁻¹ with hQ0
    set Qs := U (T.σ r) * (X (T.σ r))⁻¹ with hQs_def
    set G := A r + B r * Q0 with hG
    set K := C r + D r * Q0 with hK
    set μr := T.μ r with hμr
    have hherm : Q0ᴴ = Q0 := (hRic.hermitian r hr har hrb.le).eq
    have hEd := (Matrix.isUnit_iff_isUnit_det _).mp (hRic.isUnit r hr har hrb)
    have hσQ : Qs = Q0 + μr • (K - Qs * G) := hQd.sigma hr
    have hQs : Qs * (1 + μr • G) = Q0 + μr • K := by
      calc Qs * (1 + μr • G) = Qs + μr • (Qs * G) := by
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
        _ = Q0 + μr • (K - Qs * G) + μr • (Qs * G) := by rw [← hσQ]
        _ = Q0 + μr • K := by rw [smul_sub]; abel
    set wt := w r - Q0 * v r with hwt
    set vv := (1 + μr • G)⁻¹ * (B r * wt) with hvv
    have hvB : B r * wt = (1 + μr • G) * vv := (Matrix.mul_nonsing_inv_cancel_left _ _ hEd).symm
    have hpic := picone_pointwise (hS.symplectic r hrκ) hherm hQs (v r) (w r) vv hvB
    have hEinv : (1 + μr • G)⁻¹ = X r * (X (T.σ r))⁻¹ := by
      have hXd := (Matrix.isUnit_iff_isUnit_det _).mp (hX.isUnit r hr har hrb.le)
      rw [one_add_smul_eq_sigma_mul_inv hsol hrκ (hX.isUnit r hr har hrb.le), Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hXd]
    have hvσ : v (T.σ r) = v r + μr • v' r := hv.sigma hr
    have hrel' := hrel r hr h1 h2
    have key : (fromRows (v r) (w r))ᴴ * symW μr (fromBlocks (A r) (B r) (C r) (D r)) *
        fromRows (v r) (w r) - wtᴴ * (X r * (X (T.σ r))⁻¹ * B r) * wt =
        (v r)ᴴ * ((K - Qs * G) * v r + Qs * v' r) + (v' r)ᴴ * (Qs * v (T.σ r)) := by
      have e2 : wtᴴ * (X r * (X (T.σ r))⁻¹ * B r) * wt = wtᴴ * vv := by
        rw [hvv, ← hEinv]; simp only [Matrix.mul_assoc]
      rw [e2, ← hpic, sub_sub_cancel, hvσ, hrel']
      simp only [hK, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.mul_smul, smul_add]
      abel
    rw [hRe r hr h1 h2]
    change RCLike.re (((fromRows (v r) (w r))ᴴ * symW μr (fromBlocks (A r) (B r) (C r) (D r)) *
        fromRows (v r) (w r)) () ()) - RCLike.re ((wtᴴ * (X r * (X (T.σ r))⁻¹ * B r) * wt) () ()) =
      RCLike.re (((v r)ᴴ * ((K - Qs * G) * v r + Qs * v' r) + (v' r)ᴴ * (Qs * v (T.σ r))) () ())
    rw [← key, Matrix.sub_apply, map_sub]
  · have hXie := (hXc0 e he).matrix_inv' (hX.isUnit e he (has.trans hse) heb)
    refine continuous_reEntry.continuousAt.comp_continuousWithinAt ?_
    exact (hvc e he).conjTranspose'.matrix_mul'
      (((hUc0 e he).matrix_mul' hXie).matrix_mul' (hvc e he))

/-- **Picone's identity, integrated** over `[a, b]` for an admissible `z = (x; u)`:
`ℱ(z) = x* Q x |_a^b + ∫_a^b w* X (X^σ)⁻¹ B w Δt` with `Q = U X⁻¹`, `w = u - Q x`. -/
theorem sympPicone_integral
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hX : HasNoFocalPointsIcc T B X a b)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) :
    IntegrableOn (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) (Ico a b)
      T.deltaMeasure ∧
    IntegrableOn (sympRem T B X U x u) (Ico a b) T.deltaMeasure ∧
    sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u =
      sympPiconeF X U x b - sympPiconeF X U x a + T.deltaIntegral (sympRem T B X U x u) a b := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, hrel⟩ := hadm
  have hI : ∀ k ≤ N, a ≤ τ k ∧ τ k ≤ b := fun k hk ↦
    ⟨h0 ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩
  have hab : a ≤ b := h0 ▸ hN ▸ mono_of_step hmono (Nat.zero_le N) le_rfl
  have hpiece : ∀ i < N,
      IntegrableOn (sympIntegrand T S x u) (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      IntegrableOn (sympRem T B X U x u) (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      T.deltaIntegral (fun t ↦ sympIntegrand T S x u t - sympRem T B X U x u t)
        (τ i) (τ (i + 1)) = sympPiconeF X U x (τ (i + 1)) - sympPiconeF X U x (τ i) := by
    intro i hi
    obtain ⟨-, hd, hw, hxv, hxw⟩ := hp i hi
    have hs := hT i hi.le
    have he' := hT (i + 1) hi
    have hse := hmono i hi
    have hrel' : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → v' i t = A t * v i t + B t * w i t := by
      intro t ht h1 h2
      obtain ⟨e1, e2⟩ := hxw t ht h1 h2
      rw [← e1, ← e2, ← hxv t ht h1 h2.le]
      exact hrel t ht ((hI i hi.le).1.trans h1) (h2.trans_le (hI (i + 1) hi).2)
    obtain ⟨R, hR, hRe, hF, hFTC⟩ := sympPicone_piece hS hZ ha hb hX hs he' (hI i hi.le).1 hse
      (hI (i + 1) hi).2 hd hw hrel'
    have hqe : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) →
        sympIntegrand T S x u t = sympIntegrand T S (v i) (w i) t := by
      intro t ht h1 h2
      simp only [sympIntegrand]
      rw [hxv t ht h1 h2.le, (hxw t ht h1 h2).2]
    have hre : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → sympRem T B X U x u t = R t := by
      intro t ht h1 h2
      rw [hRe t ht h1 h2]
      simp only [sympRem]
      rw [hxv t ht h1 h2.le, (hxw t ht h1 h2).2]
    obtain ⟨iF, eF⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := sympIntegrand T S x u) hs he'
      hse hF measure_empty (fun t ht h1 h2 _ ↦ hqe t ht h1 h2)
    obtain ⟨iR, eR⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := sympRem T B X U x u) hs he'
      hse hR measure_empty (fun t ht h1 h2 _ ↦ hre t ht h1 h2)
    refine ⟨iF, iR, ?_⟩
    rw [deltaIntegral_sub' hse iF iR, eF, eR, ← T.deltaIntegral_sub hF hR hs he', hFTC]
    simp only [sympPiconeF]
    rw [hxv _ he' hse le_rfl, hxv _ hs le_rfl hse]
  have hall := deltaIntegral_telescope
    (g := fun t ↦ sympIntegrand T S x u t - sympRem T B X U x u t)
    (G := sympPiconeF X U x) hmono
    (fun i hi ↦ ⟨((hpiece i hi).1.sub (hpiece i hi).2.1), (hpiece i hi).2.2⟩)
  have iF := integrableOn_partition hmono (fun i hi ↦ (hpiece i hi).1)
  have iR := integrableOn_partition hmono (fun i hi ↦ (hpiece i hi).2.1)
  rw [h0, hN] at hall iF iR
  refine ⟨iF, iR, ?_⟩
  simp only [sympFunctional]
  rw [← hall.2, deltaIntegral_sub' hab iF iR]
  ring

/-- If the Picone remainder vanishes a.e. on `[a, b)`, then `X⁻¹ x` is constant on `[a, b]`. -/
theorem sympPicone_rem_zero
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hX : HasNoFocalPointsIcc T B X a b)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u)
    (h0 : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico a b)), sympRem T B X U x u t = 0) :
    ∀ t ∈ T, a ≤ t → t ≤ b → (X t)⁻¹ * x t = (X a)⁻¹ * x a := by
  obtain ⟨⟨N, τ, v, v', w, h0', hN, hT, hmono, hp⟩, hrel⟩ := hadm
  have hI : ∀ k ≤ N, a ≤ τ k ∧ τ k ≤ b := fun k hk ↦
    ⟨h0' ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩
  have hsol := isMSolution_fromRows_iff.mp hZ.isMSolution
  have hXc0 := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have hpiece : ∀ i < N, ∀ t ∈ T, τ i ≤ t → t ≤ τ (i + 1) →
      (X t)⁻¹ * x t = (X (τ i))⁻¹ * x (τ i) := by
    intro i hi
    obtain ⟨-, hd, hw, hxv, hxw⟩ := hp i hi
    have hs := hT i hi.le
    have he' := hT (i + 1) hi
    have has := (hI i hi.le).1
    have he'b := (hI (i + 1) hi).2
    have hrel' : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → v' i t = A t * v i t + B t * w i t := by
      intro t ht h1 h2
      obtain ⟨e1, e2⟩ := hxw t ht h1 h2
      rw [← e1, ← e2, ← hxv t ht h1 h2.le]
      exact hrel t ht (has.trans h1) (h2.trans_le he'b)
    obtain ⟨R, hR, hRe, -, -⟩ := sympPicone_piece hS hZ ha hb hX hs he' has (hmono i hi) he'b hd
      hw hrel'
    have hre : ∀ t ∈ T, τ i ≤ t → t < τ (i + 1) → sympRem T B X U x u t = R t := by
      intro t ht h1 h2
      rw [hRe t ht h1 h2]
      simp only [sympRem]
      rw [hxv t ht h1 h2.le, (hxw t ht h1 h2).2]
    have hR0 : ∀ᵐ r ∂(T.deltaMeasure.restrict (Ico (τ i) (τ (i + 1)))), R r = 0 := by
      have h0'' := ae_restrict_of_ae_restrict_of_subset (Ico_subset_Ico has he'b) h0
      filter_upwards [h0'', ae_restrict_of_ae T.ae_mem_deltaMeasure,
        ae_restrict_mem measurableSet_Ico] with r hr hrT hrI
      rw [← hre r hrT hrI.1 hrI.2]
      exact hr
    have hvc := continuousOn_of_hasMDerivAt_kappa hd
    -- on the piece, `v^Δ = (A + B U X⁻¹) v`
    have hderiv : ∀ r ∈ T, τ i ≤ r → r < τ (i + 1) →
        HasMDerivAt T (v i) ((A r + B r * (U r * (X r)⁻¹)) * v i r) r := by
      intro r hr h1 h2
      have hrb : r < b := h2.trans_le he'b
      have hrκ := T.mem_kappa_of_lt hr hb hrb
      have hXu := hX.isUnit r hr (has.trans h1) hrb.le
      have hXσu := hX.isUnit _ (T.sigma_mem hr) ((has.trans h1).trans (T.le_sigma r))
        (T.sigma_le_of_lt hb hrb)
      have hXd := (Matrix.isUnit_iff_isUnit_det _).mp hXu
      have hXσd := (Matrix.isUnit_iff_isUnit_det _).mp hXσu
      have hRr := SelfAdjoint.eq_zero_of_ae_eq_zero hR he' hR0 hr h1 h2
      rw [hRe r hr h1 h2] at hRr
      have hz := mul_eq_zero_of_re_quad_eq_zero (hX.posSemidef r hr (has.trans h1) hrb) hRr
      set wt := w i r - U r * (X r)⁻¹ * v i r with hwt
      have h3 : (X (T.σ r))⁻¹ * (B r * wt) = 0 := by
        calc (X (T.σ r))⁻¹ * (B r * wt) = (X r)⁻¹ * (X r * (X (T.σ r))⁻¹ * B r * wt) := by
              simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hXd]
          _ = 0 := by rw [hz, Matrix.mul_zero]
      have hBw : B r * wt = 0 := by
        calc B r * wt = X (T.σ r) * ((X (T.σ r))⁻¹ * (B r * wt)) :=
              (Matrix.mul_nonsing_inv_cancel_left _ _ hXσd).symm
          _ = 0 := by rw [h3, Matrix.mul_zero]
      have e : v' i r = (A r + B r * (U r * (X r)⁻¹)) * v i r := by
        have hw' : w i r = U r * (X r)⁻¹ * v i r + wt := by rw [hwt]; abel
        rw [hrel' r hr h1 h2, hw', Matrix.mul_add, hBw, add_zero, Matrix.add_mul,
          Matrix.mul_assoc (B r)]
      rw [← e]
      exact hd r hrκ
    have hXd' : ∀ r ∈ T, τ i ≤ r → r < τ (i + 1) →
        HasMDerivAt T X ((A r + B r * (U r * (X r)⁻¹)) * X r) r := by
      intro r hr h1 h2
      have hrb : r < b := h2.trans_le he'b
      have hXd := (Matrix.isUnit_iff_isUnit_det _).mp (hX.isUnit r hr (has.trans h1) hrb.le)
      have h := (hsol r (T.mem_kappa_of_lt hr hb hrb)).1
      convert h using 1
      rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hXd,
        Matrix.mul_one]
    intro t ht h1 h2
    have := inv_mul_eq_of_hasMDerivAt (M := fun r ↦ A r + B r * (U r * (X r)⁻¹)) hs he'
      (fun r hr h1 h2 ↦ hX.isUnit r hr (has.trans h1) (h2.trans he'b)) hXd' hderiv
      (fun r hr _ _ ↦ hXc0 r hr) (fun r hr _ _ ↦ hvc r hr) t ht h1 h2
    rw [hxv t ht h1 h2, hxv _ hs le_rfl (hmono i hi), this]
  have hchain : ∀ k ≤ N, (X (τ k))⁻¹ * x (τ k) = (X a)⁻¹ * x a := by
    intro k hk
    induction k with
    | zero => rw [h0']
    | succ k ih =>
      rw [hpiece k (by omega) _ (hT (k + 1) hk) (hmono k (by omega)) le_rfl, ih (by omega)]
  intro t ht h1 h2
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hab : a = b := by rw [← h0', ← hN, hN0]
    have : t = a := le_antisymm (h2.trans hab.ge) h1
    rw [this]
  · obtain ⟨i, hi, hi1, hi2⟩ := exists_piece hmono hNpos (h0' ▸ h1) (hN ▸ h2)
    rw [hpiece i hi t ht hi1 hi2, hchain i hi.le]

/-- **Theorem 7.43, (iii) ⇒ (i).** If (7.2) has a conjoined basis `(X; U)` with `X` invertible on
`[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`, then the quadratic functional `ℱ` is positive
definite on `[a, b]`. -/
theorem isPosDefSymp_of_conjoinedBasis
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hX : HasNoFocalPointsIcc T B X a b) :
    IsPosDefSymp T A B C D a b := by
  intro x x' u hadm hxa hxb hne
  obtain ⟨t, ht, h1, h2, hxt⟩ := hne
  have hab : a ≤ b := h1.trans h2
  obtain ⟨-, iR, heq⟩ := sympPicone_integral hS hZ ha hb hX hadm
  have hFa : sympPiconeF X U x a = 0 := by simp [sympPiconeF, hxa]
  have hFb : sympPiconeF X U x b = 0 := by simp [sympPiconeF, hxb]
  rw [hFa, hFb, sub_zero, zero_add] at heq
  have hnn : 0 ≤ᵐ[T.deltaMeasure.restrict (Ico a b)] sympRem T B X U x u := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure, ae_restrict_mem measurableSet_Ico]
      with s hs hsI
    exact re_quad_nonneg (hX.posSemidef s hs hsI.1 hsI.2) _
  have hint : 0 ≤ T.deltaIntegral (sympRem T B X U x u) a b := by
    rw [T.deltaIntegral_of_le _ hab]
    exact setIntegral_nonneg_of_ae_restrict hnn
  rw [heq]
  refine lt_of_le_of_ne hint fun h0 ↦ hxt ?_
  rw [T.deltaIntegral_of_le _ hab] at h0
  have hc := sympPicone_rem_zero hS hZ ha hb hX hadm
    ((setIntegral_eq_zero_iff_of_nonneg_ae hnn iR).mp h0.symm) t ht h1 h2
  rw [hxa, Matrix.mul_zero] at hc
  have hXd := (Matrix.isUnit_iff_isUnit_det _).mp (hX.isUnit t ht h1 h2)
  calc x t = X t * ((X t)⁻¹ * x t) := (Matrix.mul_nonsing_inv_cancel_left _ _ hXd).symm
    _ = 0 := by rw [hc, Matrix.mul_zero]

end PiconeIntegral

/-- **Theorem 7.43, (iv) ⇒ (i).** A Hermitian solution `Q` of (7.11) on `[a, b]` with
`(I + μ (A + B Q))⁻¹ B ≥ 0` on `[a, b)` makes the quadratic functional `ℱ` positive definite. -/
theorem isPosDefSymp_of_isRiccatiSolOn {Q : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hQ : IsRiccatiSolOn T A B C D Q a b)
    (hP : ∀ t ∈ T, a ≤ t → t < b → ((1 + T.μ t • (A t + B t * Q t))⁻¹ * B t).PosSemidef) :
    IsPosDefSymp T A B C D a b := by
  obtain ⟨X, U, hZ, hX, -⟩ := exists_conjoinedBasis_of_isRiccatiSolOn hS ha hb hab hQ hP
  exact isPosDefSymp_of_conjoinedBasis hS hZ ha hb hX

end TimeScale.Symplectic
