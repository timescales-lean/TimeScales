/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TimeScales.DeltaDeriv
public import TimeScales.Examples
public import TimeScales.RdContinuous

/-!
# Lebesgue Delta-Measure and Delta-Integration on Time Scales

This file formalizes `Δ`-integration from Section 1.4 of Martin Bohner and Allan Peterson,
*Dynamic Equations on Time Scales: An Introduction with Applications* (Birkhäuser, 2001),
using the Lebesgue `Δ`-measure `μ_Δ` (Cabada & Vivero; Bohner & Guseinov) integrated seamlessly
with Mathlib's `MeasureTheory` and Bochner integration.

## Main definitions

* `TimeScale.deltaMeasure T`: the Lebesgue `Δ`-measure on `ℝ` supported on `T`, defined as
  `volume.restrict T + ∑'_{t ∈ RS(T)} μ(t) • δ_t`.
* `TimeScale.deltaIntegral T f a b`: the signed `Δ`-integral `∫_a^b f(t) Δt`, defined as
  `∫ t in Ico a b, f t ∂T.deltaMeasure` for `a ≤ b` and `-∫ t in Ico b a, f t ∂T.deltaMeasure`
  for `b < a`.

## Main results

* `TimeScale.deltaMeasure_Ico`: `T.deltaMeasure (Ico a b) = ENNReal.ofReal (b - a)` for
  `a ≤ b` in `T`.
* `TimeScale.deltaIntegral_sigma`: `T.deltaIntegral f t (T.σ t) = T.μ t • f t` for `t ∈ T`
  (Theorem 1.75).
* `TimeScale.IsRdContinuous.integrableOn_Ico`: every rd-continuous function is `Δ`-integrable
  on `[a, b)` for `a, b ∈ T`.
* `TimeScale.hasDeltaDerivAt_deltaIntegral` (Theorem 1.74, Fundamental Theorem of Calculus I):
  every rd-continuous function `f` admits an antiderivative `F(t) = ∫_{t₀}^t f(s) Δs` with
  `F^Δ(t) = f(t)` for all `t ∈ T`.
* `TimeScale.deltaIntegral_eq_sub_of_hasDeltaDerivAt` (Fundamental Theorem of Calculus II):
  if `F^Δ = f` on `T^κ` with `f ∈ C_rd`, then `∫_a^b f(t) Δt = F(b) - F(a)`.
* `TimeScale.deltaIntegral_add`, `.deltaIntegral_sub`, `.deltaIntegral_const_smul`,
  `.deltaIntegral_add_adjacent`, `.norm_deltaIntegral_le_deltaIntegral_norm`,
  `.deltaIntegral_mono`, `.deltaIntegral_parts` (Theorem 1.77).
* `TimeScale.reals_deltaIntegral_eq_intervalIntegral`: on `T = ℝ`, `Δ`-integration coincides
  with Mathlib's `intervalIntegral`.
* `TimeScale.integers_deltaIntegral_eq_sum`: on `T = ℤ`, `Δ`-integration coincides with finite
  summation `∑ k ∈ Finset.Ico m n, f k`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeScale

/-! ### The Lebesgue `Δ`-measure `μ_Δ` -/

/-- The Lebesgue `Δ`-measure associated with a time scale `T`:
`μ_Δ = volume|_T + ∑'_{t ∈ RS(T)} μ(t) • δ_t`. -/
noncomputable def deltaMeasure (T : TimeScale) : Measure ℝ :=
  volume.restrict (T : Set ℝ) +
    Measure.sum fun t : T.rightScatteredSet ↦ ENNReal.ofReal (T.μ t) • Measure.dirac (t : ℝ)

section DeltaMeasure

variable (T : TimeScale)

/-- The `Δ`-measure assigns measure `0` to the complement of `T`. -/
theorem deltaMeasure_compl : T.deltaMeasure (T : Set ℝ)ᶜ = 0 := by
  have hcl : MeasurableSet (T : Set ℝ)ᶜ := T.isClosed.measurableSet.compl
  rw [deltaMeasure, FunLike.coe_add, Pi.add_apply, Measure.restrict_apply hcl, compl_inter_self,
    measure_empty, zero_add, Measure.sum_apply _ hcl]
  refine tsum_eq_zero_iff.mpr fun t ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hcl]
  have hmem : (t : ℝ) ∉ (T : Set ℝ)ᶜ := not_not.mpr (T.rightScatteredSet_subset t.2)
  simp [hmem]

/-- Almost every point with respect to `T.deltaMeasure` belongs to `T`. -/
theorem ae_mem_deltaMeasure : ∀ᵐ t ∂T.deltaMeasure, t ∈ (T : Set ℝ) := by
  rw [ae_iff]
  exact T.deltaMeasure_compl

/-- Every function agrees `μ_Δ`-almost everywhere with its indicator on `T`. -/
theorem ae_eq_indicator_deltaMeasure {α : Type*} [Zero α] (f : ℝ → α) :
    f =ᵐ[T.deltaMeasure] (T : Set ℝ).indicator f := by
  filter_upwards [T.ae_mem_deltaMeasure] with t ht
  exact (Set.indicator_of_mem ht f).symm

/-- For `x ∉ T` with an element of `T` strictly below `x`, `ρ(x) ∈ T`. -/
private theorem rho_mem_of_exists_lt {x : ℝ} (h : ∃ s ∈ T, s < x) : T.ρ x ∈ T := by
  rw [T.rho_eq_sSup h]
  have hne : {s : ℝ | s ∈ T ∧ s < x}.Nonempty := let ⟨s, hs, hsx⟩ := h; ⟨s, hs, hsx⟩
  have hbdd : BddAbove {s : ℝ | s ∈ T ∧ s < x} := ⟨x, fun _ hs ↦ hs.2.le⟩
  have hcl : sSup {s : ℝ | s ∈ T ∧ s < x} ∈ closure {s : ℝ | s ∈ T ∧ s < x} :=
    csSup_mem_closure hne hbdd
  have hsub : {s : ℝ | s ∈ T ∧ s < x} ⊆ (T : Set ℝ) := fun _ hs ↦ hs.1
  exact closure_minimal hsub T.isClosed hcl

/-- Decomposition of `[a, b) \ T` as the disjoint union of the scattered gaps `(t, σ(t))`
for right-scattered points `t ∈ [a, b) ∩ T`. -/
theorem Ico_diff_eq_iUnion_gap {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    Ico a b \ (T : Set ℝ) =
      ⋃ t : T.rightScatteredSet, if (t : ℝ) ∈ Ico a b then Ioo (t : ℝ) (T.σ t) else ∅ := by
  ext x
  simp only [Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨⟨hax, hxb⟩, hxT⟩
    have hax' : a < x := lt_of_le_of_ne hax fun heq ↦ hxT (heq ▸ ha)
    have hex_lt : ∃ s ∈ T, s < x := ⟨a, ha, hax'⟩
    set t : ℝ := T.ρ x
    have htT : t ∈ T := T.rho_mem_of_exists_lt hex_lt
    have hat : a ≤ t := T.le_rho_of_lt ha hax'
    have htx : t < x := lt_of_le_of_ne (T.rho_le x) fun heq ↦ hxT (heq ▸ htT)
    have htb : t < b := htx.trans hxb
    have hx_le_σ : x ≤ T.σ t := by
      rw [T.sigma_eq_sInf ⟨b, hb, htb⟩]
      refine le_csInf (let ⟨s, hs, hts⟩ := (⟨b, hb, htb⟩ : ∃ s ∈ T, t < s); ⟨s, hs, hts⟩) ?_
      rintro s ⟨hsT, hts⟩
      by_contra hsx
      have hsx' : s < x := lt_of_le_of_ne (not_le.mp hsx).le fun heq ↦ hxT (heq ▸ hsT)
      exact not_le.mpr hts (T.le_rho_of_lt hsT hsx')
    have hx_lt_σ : x < T.σ t := lt_of_le_of_ne hx_le_σ fun heq ↦ hxT (heq ▸ T.sigma_mem htT)
    have hrs : t ∈ T.rightScatteredSet := ⟨htT, htx.trans hx_lt_σ⟩
    refine ⟨⟨t, hrs⟩, ?_⟩
    have htIco : t ∈ Ico a b := ⟨hat, htb⟩
    simpa [htIco] using ⟨htx, hx_lt_σ⟩
  · rintro ⟨⟨t, hrs⟩, hx⟩
    by_cases ht : t ∈ Ico a b
    · simp only [ht, ↓reduceIte] at hx
      have hσb : T.σ t ≤ b := T.sigma_le_of_lt hb ht.2
      refine ⟨⟨ht.1.trans hx.1.le, hx.2.trans_le hσb⟩, fun hxT ↦ ?_⟩
      exact T.not_mem_of_lt_of_lt_sigma hx.1 hx.2 hxT
    · simp only [ht, ↓reduceIte] at hx
      exact False.elim hx

/-- **Key Measure Identity**: For `a, b ∈ T` with `a ≤ b`, `μ_Δ([a, b)) = b - a`. -/
theorem deltaMeasure_Ico {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaMeasure (Ico a b) = ENNReal.ofReal (b - a) := by
  have : Countable T.rightScatteredSet := T.countable_rightScatteredSet.to_subtype
  let gap : T.rightScatteredSet → Set ℝ :=
    fun t ↦ if (t : ℝ) ∈ Ico a b then Ioo (t : ℝ) (T.σ t) else ∅
  have hgap_meas : ∀ t, MeasurableSet (gap t) := by
    intro t
    dsimp only [gap]
    split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have hgap_disj : Pairwise fun t₁ t₂ ↦ Disjoint (gap t₁) (gap t₂) := by
    intro t₁ t₂ hne
    dsimp only [gap]
    split_ifs with h1 h2
    · rw [Set.disjoint_left]
      intro x hx1 hx2
      have hne' : (t₁ : ℝ) ≠ (t₂ : ℝ) := fun h ↦ hne (Subtype.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hle : T.σ t₁ ≤ t₂ := T.sigma_le_of_lt t₂.2.mem hlt
        linarith [hx1.2, hx2.1]
      · have hle : T.σ t₂ ≤ t₁ := T.sigma_le_of_lt t₁.2.mem hgt
        linarith [hx2.2, hx1.1]
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact empty_disjoint _
  have hsum :
      (Measure.sum fun t : T.rightScatteredSet ↦
        ENNReal.ofReal (T.μ t) • Measure.dirac (t : ℝ)) (Ico a b) =
      volume (Ico a b \ (T : Set ℝ)) := by
    rw [Measure.sum_apply _ measurableSet_Ico, T.Ico_diff_eq_iUnion_gap ha hb,
      measure_iUnion hgap_disj hgap_meas]
    congr 1
    ext t
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ico]
    dsimp only [gap]
    by_cases ht : (t : ℝ) ∈ Ico a b
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem, Pi.one_apply, mul_one, Real.volume_Ioo]
      rfl
    · simp [ht]
  have hdisj : Disjoint (Ico a b ∩ (T : Set ℝ)) (Ico a b \ (T : Set ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  rw [deltaMeasure, FunLike.coe_add, Pi.add_apply, Measure.restrict_apply measurableSet_Ico, hsum,
    ← measure_union hdisj (measurableSet_Ico.diff T.isClosed.measurableSet),
    inter_union_sdiff, Real.volume_Ico]

theorem deltaMeasure_Ico_lt_top {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaMeasure (Ico a b) < ⊤ := by
  rw [T.deltaMeasure_Ico ha hb]
  exact ENNReal.ofReal_lt_top

/-- On a single scattered step `[t, σ(t))`, `μ_Δ` restricts to `μ(t) • δ_t`. -/
theorem deltaMeasure_restrict_Ico_sigma {t : ℝ} (hrs : T.IsRightScattered t) :
    T.deltaMeasure.restrict (Ico t (T.σ t)) = ENNReal.ofReal (T.μ t) • Measure.dirac t := by
  ext s hs
  rw [Measure.restrict_apply hs, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' t hs, deltaMeasure, FunLike.coe_add, Pi.add_apply,
    Measure.restrict_apply (hs.inter measurableSet_Ico),
    Measure.sum_apply _ (hs.inter measurableSet_Ico)]
  have hvol : volume (s ∩ Ico t (T.σ t) ∩ (T : Set ℝ)) = 0 := by
    refine measure_mono_null (t := {t}) ?_ (measure_singleton t)
    rintro x ⟨⟨_, htx, hxσ⟩, hxT⟩
    rw [mem_singleton_iff]
    rcases eq_or_lt_of_le htx with rfl | hlt
    · rfl
    · exact absurd hxT (T.not_mem_of_lt_of_lt_sigma hlt hxσ)
  rw [hvol, zero_add]
  have hsingle : ∀ u : T.rightScatteredSet, u ≠ ⟨t, hrs⟩ →
      (ENNReal.ofReal (T.μ u) • Measure.dirac (u : ℝ)) (s ∩ Ico t (T.σ t)) = 0 := by
    intro u hne
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (hs.inter measurableSet_Ico)]
    have hnotmem : (u : ℝ) ∉ s ∩ Ico t (T.σ t) := by
      rintro ⟨_, htu, huσ⟩
      rcases eq_or_lt_of_le htu with heq | hlt
      · exact hne (Subtype.ext heq.symm)
      · exact T.not_mem_of_lt_of_lt_sigma hlt huσ u.2.mem
    simp [hnotmem]
  rw [tsum_eq_single ⟨t, hrs⟩ hsingle, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' t (hs.inter measurableSet_Ico)]
  by_cases hts : t ∈ s
  · have htmem : t ∈ s ∩ Ico t (T.σ t) := ⟨hts, left_mem_Ico.mpr hrs.lt_sigma⟩
    simp [hts, htmem]
  · have htnotmem : t ∉ s ∩ Ico t (T.σ t) := fun h ↦ hts h.1
    simp [hts, htnotmem]

end DeltaMeasure

/-! ### Definition and integrability of the `Δ`-integral -/

section DeltaIntegralDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The signed `Δ`-integral `∫_a^b f(t) Δt` on a time scale `T`:
equals `∫ t in Ico a b, f t ∂T.deltaMeasure` when `a ≤ b`, and
`-(∫ t in Ico b a, f t ∂T.deltaMeasure)` when `b < a`. -/
noncomputable def deltaIntegral (T : TimeScale) (f : ℝ → E) (a b : ℝ) : E :=
  if a ≤ b then ∫ t in Ico a b, f t ∂T.deltaMeasure
  else -(∫ t in Ico b a, f t ∂T.deltaMeasure)

variable (T : TimeScale) (f g : ℝ → E)

theorem deltaIntegral_of_le {a b : ℝ} (hab : a ≤ b) :
    T.deltaIntegral f a b = ∫ t in Ico a b, f t ∂T.deltaMeasure := by
  unfold deltaIntegral
  simp [hab]

theorem deltaIntegral_of_gt {a b : ℝ} (hba : b < a) :
    T.deltaIntegral f a b = -(∫ t in Ico b a, f t ∂T.deltaMeasure) := by
  unfold deltaIntegral
  simp [not_le.mpr hba]

@[simp]
theorem deltaIntegral_self (a : ℝ) : T.deltaIntegral f a a = 0 := by
  rw [T.deltaIntegral_of_le f le_rfl, Ico_self, setIntegral_empty]

theorem deltaIntegral_symm (a b : ℝ) :
    T.deltaIntegral f b a = -T.deltaIntegral f a b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [T.deltaIntegral_of_le f hab.le, T.deltaIntegral_of_gt f hab]
  · simp
  · rw [T.deltaIntegral_of_gt f hba, T.deltaIntegral_of_le f hba.le, neg_neg]

/-- `Δ`-integration depends only on the values of `f` on `T`. -/
theorem deltaIntegral_congr_on {f g : ℝ → E} (hfg : ∀ t ∈ T, f t = g t) (a b : ℝ) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  have hae : ∀ x y : ℝ, ∫ t in Ico x y, f t ∂T.deltaMeasure =
      ∫ t in Ico x y, g t ∂T.deltaMeasure := by
    intro x y
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [T.ae_mem_deltaMeasure] with t ht _
    exact hfg t ht
  unfold deltaIntegral
  split_ifs
  · exact hae a b
  · rw [hae b a]

/-- `Δ`-integration from `a` to `b` depends only on the values of `f` on
`T ∩ [min a b, max a b)`. -/
theorem deltaIntegral_congr_Ico {f g : ℝ → E} {a b : ℝ}
    (hfg : ∀ t ∈ (T : Set ℝ) ∩ Ico (min a b) (max a b), f t = g t) :
    T.deltaIntegral f a b = T.deltaIntegral g a b := by
  unfold deltaIntegral
  split_ifs with hab
  · refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [T.ae_mem_deltaMeasure] with t ht htIco
    exact hfg t ⟨ht, by rwa [min_eq_left hab, max_eq_right hab]⟩
  · congr 1
    have hba : b ≤ a := le_of_not_ge hab
    refine setIntegral_congr_ae measurableSet_Ico ?_
    filter_upwards [T.ae_mem_deltaMeasure] with t ht htIco
    exact hfg t ⟨ht, by rwa [min_eq_right hba, max_eq_left hba]⟩

/-- **Theorem 1.75 (Bohner & Peterson)**: For every `t ∈ T` and every `f : ℝ → E`,
`∫_t^{σ(t)} f(s) Δs = μ(t) • f(t)`. -/
theorem deltaIntegral_sigma [CompleteSpace E] {t : ℝ} (ht : t ∈ T) :
    T.deltaIntegral f t (T.σ t) = T.μ t • f t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · rw [hσ, T.deltaIntegral_self, (T.mu_eq_zero_iff t).mpr hσ, zero_smul]
  · rw [T.deltaIntegral_of_le f (T.le_sigma t), T.deltaMeasure_restrict_Ico_sigma hrs,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (T.mu_nonneg t)]

/-- The `Δ`-integral of a constant function is `(b - a) • c`. -/
theorem deltaIntegral_const [CompleteSpace E] {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (c : E) :
    T.deltaIntegral (fun _ ↦ c) a b = (b - a) • c := by
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le _ hab, setIntegral_const, Measure.real,
      T.deltaMeasure_Ico ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  · rw [T.deltaIntegral_symm _ b a, T.deltaIntegral_of_le _ hba, setIntegral_const, Measure.real,
      T.deltaMeasure_Ico hb ha, ENNReal.toReal_ofReal (sub_nonneg.mpr hba),
      ← neg_smul, neg_sub]

omit [NormedSpace ℝ E] in
/-- Every rd-continuous function into a second-countable Borel normed space (such as `ℝ` or `ℂ`)
is `μ_Δ`-integrable on `[a, b)` for all `a, b ∈ T`. -/
theorem IsRdContinuous.integrableOn_Ico [SecondCountableTopology E] [MeasurableSpace E]
    [BorelSpace E] {T : TimeScale} {f : ℝ → E} (hf : T.IsRdContinuous f)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    IntegrableOn f (Ico a b) T.deltaMeasure := by
  have : IsFiniteMeasure (T.deltaMeasure.restrict (Ico a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact T.deltaMeasure_Ico_lt_top ha hb⟩
  have hmeas : AEStronglyMeasurable f (T.deltaMeasure.restrict (Ico a b)) := by
    have hsm : StronglyMeasurable ((T : Set ℝ).indicator f) :=
      hf.measurable_indicator.stronglyMeasurable
    exact hsm.aestronglyMeasurable.congr
      (ae_restrict_of_ae (T.ae_eq_indicator_deltaMeasure f).symm)
  obtain ⟨M, _, hM⟩ := hf.exists_norm_le_on_Icc a b
  have hbound : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico a b)), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t htT htIco
    exact hM t ⟨htT, Ico_subset_Icc_self htIco⟩
  exact Integrable.of_bound hmeas M hbound

end DeltaIntegralDefs

/-! ### Properties of the `Δ`-integral (Theorem 1.77) -/

section IntegralProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
variable (T : TimeScale) {f g : ℝ → E}

theorem deltaIntegral_add (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ f t + g t) a b =
      T.deltaIntegral f a b + T.deltaIntegral g a b := by
  rcases le_total a b with hab | hba
  · rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab]
    exact integral_add (hf.integrableOn_Ico ha hb) (hg.integrableOn_Ico ha hb)
  · rw [T.deltaIntegral_symm _ b a, T.deltaIntegral_symm f b a, T.deltaIntegral_symm g b a,
      T.deltaIntegral_of_le _ hba, T.deltaIntegral_of_le _ hba, T.deltaIntegral_of_le _ hba,
      integral_add (hf.integrableOn_Ico hb ha) (hg.integrableOn_Ico hb ha), neg_add]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem deltaIntegral_neg (f : ℝ → E) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ -f t) a b = -T.deltaIntegral f a b := by
  unfold deltaIntegral
  split_ifs
  · exact integral_neg f
  · rw [integral_neg]

theorem deltaIntegral_sub (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ f t - g t) a b =
      T.deltaIntegral f a b - T.deltaIntegral g a b := by
  simpa only [sub_eq_add_neg, T.deltaIntegral_neg] using T.deltaIntegral_add hf hg.neg ha hb

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem deltaIntegral_const_smul (c : ℝ) (f : ℝ → E) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ c • f t) a b = c • T.deltaIntegral f a b := by
  unfold deltaIntegral
  split_ifs
  · exact integral_smul c f
  · rw [integral_smul, smul_neg]

theorem deltaIntegral_const_mul {𝕂 : Type*} [RCLike 𝕂] (c : 𝕂) (f : ℝ → 𝕂) (a b : ℝ) :
    T.deltaIntegral (fun t ↦ c * f t) a b = c * T.deltaIntegral f a b := by
  unfold deltaIntegral
  split_ifs
  · exact integral_const_mul c f
  · rw [integral_const_mul, mul_neg]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **Additivity on adjacent intervals** for any `f` that is `μ_Δ`-integrable on every `[x, y)`
with endpoints in `T` (for example a regulated function, see
`TimeScale.IsRegulated.integrableOn_Ico`). -/
theorem deltaIntegral_add_adjacent_of_forall_integrableOn
    (hf : ∀ x y : ℝ, x ∈ T → y ∈ T → IntegrableOn f (Ico x y) T.deltaMeasure)
    {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    T.deltaIntegral f a b + T.deltaIntegral f b c = T.deltaIntegral f a c := by
  have hmono : ∀ x y z : ℝ, x ∈ T → y ∈ T → z ∈ T → x ≤ y → y ≤ z →
      T.deltaIntegral f x y + T.deltaIntegral f y z = T.deltaIntegral f x z := by
    intro x y z hx hy hz hxy hyz
    have hdisj : Disjoint (Ico x y) (Ico y z) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h2.1 h1.2
    rw [T.deltaIntegral_of_le f hxy, T.deltaIntegral_of_le f hyz,
      T.deltaIntegral_of_le f (hxy.trans hyz),
      ← setIntegral_union hdisj measurableSet_Ico
        (hf x y hx hy) (hf y z hy hz),
      Ico_union_Ico_eq_Ico hxy hyz]
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact hmono a b c ha hb hc hab hbc
    · rcases le_total a c with hac | hca
      · have h := hmono a c b ha hc hb hac hcb
        rw [T.deltaIntegral_symm f b c] at h
        calc T.deltaIntegral f a b + T.deltaIntegral f b c
            = (T.deltaIntegral f a c + -T.deltaIntegral f b c) + T.deltaIntegral f b c := by
              rw [h]
          _ = T.deltaIntegral f a c := by abel
      · have h := hmono c a b hc ha hb hca hab
        rw [T.deltaIntegral_symm f c a, T.deltaIntegral_symm f c b]
        calc T.deltaIntegral f a b + -T.deltaIntegral f c b
            = T.deltaIntegral f a b + -(T.deltaIntegral f c a + T.deltaIntegral f a b) := by
              rw [h]
          _ = -T.deltaIntegral f c a := by abel
  · rcases le_total a c with hac | hca
    · have h := hmono b a c hb ha hc hba hac
      rw [T.deltaIntegral_symm f b a]
      calc -T.deltaIntegral f b a + T.deltaIntegral f b c
          = -T.deltaIntegral f b a + (T.deltaIntegral f b a + T.deltaIntegral f a c) := by
            rw [h]
        _ = T.deltaIntegral f a c := by abel
    · rcases le_total b c with hbc | hcb
      · have h := hmono b c a hb hc ha hbc hca
        rw [T.deltaIntegral_symm f b a, T.deltaIntegral_symm f c a]
        calc -T.deltaIntegral f b a + T.deltaIntegral f b c
            = -(T.deltaIntegral f b c + T.deltaIntegral f c a) + T.deltaIntegral f b c := by
              rw [h]
          _ = -T.deltaIntegral f c a := by abel
      · have h := hmono c b a hc hb ha hcb hba
        rw [T.deltaIntegral_symm f b a, T.deltaIntegral_symm f c b, T.deltaIntegral_symm f c a,
          ← h]
        abel


/-- **Additivity on adjacent intervals** (Theorem 1.77(iv)):
`∫_a^b f(t) Δt + ∫_b^c f(t) Δt = ∫_a^c f(t) Δt` for all `a, b, c ∈ T` and `f ∈ C_rd`. -/
theorem deltaIntegral_add_adjacent (hf : T.IsRdContinuous f)
    {a b c : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T) :
    T.deltaIntegral f a b + T.deltaIntegral f b c = T.deltaIntegral f a c :=
  T.deltaIntegral_add_adjacent_of_forall_integrableOn
    (fun _ _ hx hy ↦ hf.integrableOn_Ico hx hy) ha hb hc

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Linearity (difference) of the `Δ`-integral for functions that are `μ_Δ`-integrable on
`[min a b, max a b)`. -/
theorem deltaIntegral_sub_of_integrableOn {a b : ℝ}
    (hf : IntegrableOn f (Ico (min a b) (max a b)) T.deltaMeasure)
    (hg : IntegrableOn g (Ico (min a b) (max a b)) T.deltaMeasure) :
    T.deltaIntegral (fun t ↦ f t - g t) a b = T.deltaIntegral f a b - T.deltaIntegral g a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at hf hg
    rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab]
    exact integral_sub hf hg
  · rw [min_eq_right hba, max_eq_left hba] at hf hg
    rw [T.deltaIntegral_symm _ b a, T.deltaIntegral_symm f b a, T.deltaIntegral_symm g b a,
      T.deltaIntegral_of_le _ hba, T.deltaIntegral_of_le _ hba, T.deltaIntegral_of_le _ hba,
      integral_sub hf hg]
    abel

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- Uniform norm bound for the `Δ`-integral: if `‖f t‖ ≤ M` on `T ∩ Ico a b` (`a ≤ b` in `T`),
then `‖∫_a^b f(t) Δt‖ ≤ M * (b - a)`. -/
theorem norm_deltaIntegral_le_of_norm_le {a b M : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hbound : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, ‖f t‖ ≤ M) :
    ‖T.deltaIntegral f a b‖ ≤ M * (b - a) := by
  rw [T.deltaIntegral_of_le f hab]
  have hae : ∀ᵐ t ∂(T.deltaMeasure.restrict (Ico a b)), ‖f t‖ ≤ M := by
    filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
      ae_restrict_mem measurableSet_Ico] with t htT htIco
    exact hbound t ⟨htT, htIco⟩
  calc ‖∫ t in Ico a b, f t ∂T.deltaMeasure‖
      ≤ M * (T.deltaMeasure (Ico a b)).toReal := by
        simpa only [Measure.real, mul_comm M] using norm_setIntegral_le_of_norm_le_const_ae
          (hs := T.deltaMeasure_Ico_lt_top ha hb) (hC := hae)
    _ = M * (b - a) := by
        rw [T.deltaMeasure_Ico ha hb, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **Triangle inequality for `Δ`-integrals** (Theorem 1.77(vii)):
for `a ≤ b` in `T`, `‖∫_a^b f(t) Δt‖ ≤ ∫_a^b ‖f(t)‖ Δt`. -/
theorem norm_deltaIntegral_le_deltaIntegral_norm {a b : ℝ} (hab : a ≤ b) :
    ‖T.deltaIntegral f a b‖ ≤ T.deltaIntegral (fun t ↦ ‖f t‖) a b := by
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le (fun t ↦ ‖f t‖) hab]
  exact norm_integral_le_integral_norm f

/-- **Monotonicity of `Δ`-integrals** (Theorem 1.77(viii)):
if `f ≤ g` on `T ∩ Ico a b` (`a ≤ b` in `T`) with `f, g ∈ C_rd`, then
`∫_a^b f(t) Δt ≤ ∫_a^b g(t) Δt`. -/
theorem deltaIntegral_mono {f g : ℝ → ℝ} (hf : T.IsRdContinuous f) (hg : T.IsRdContinuous g)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hle : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, f t ≤ g t) :
    T.deltaIntegral f a b ≤ T.deltaIntegral g a b := by
  rw [T.deltaIntegral_of_le f hab, T.deltaIntegral_of_le g hab]
  refine setIntegral_mono_ae_restrict (hf.integrableOn_Ico ha hb) (hg.integrableOn_Ico ha hb) ?_
  filter_upwards [ae_restrict_of_ae T.ae_mem_deltaMeasure,
    ae_restrict_mem measurableSet_Ico] with t htT htIco
  exact hle t ⟨htT, htIco⟩

/-! ### Fundamental Theorem of Calculus on Time Scales (Theorem 1.74) -/

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- **Fundamental Theorem of Calculus, Part I, pointwise form.** Let `f` be `μ_Δ`-integrable on
every `[x, y)` with endpoints in `T` and bounded on `T ∩ [t - 1, t + 1]`. If `f` is continuous
within `T` at `t` whenever `σ(t) = t`, then `F(s) = ∫_{t₀}^s f(τ) Δτ` has `F^Δ(t) = f(t)`.
This is the step used both for rd-continuous `f` (Theorem 1.74) and for regulated `f`
(the pre-antiderivative of Theorem 1.70, `TimeScale.hasPreDeltaDeriv_deltaIntegral`). -/
theorem hasDeltaDerivAt_deltaIntegral_of_integrableOn [CompleteSpace E]
    (hint : ∀ x y : ℝ, x ∈ T → y ∈ T → IntegrableOn f (Ico x y) T.deltaMeasure)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ (T : Set ℝ) ∩ Icc (t - 1) (t + 1), ‖f s‖ ≤ M)
    (hcont : T.σ t = t → ContinuousWithinAt f (T : Set ℝ) t) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral f t₀ s) (f t) t := by
  rcases T.sigma_eq_self_or_isRightScattered ht with hσ | hrs
  · -- Case 1: `σ(t) = t`, so `f` is continuous within `T` at `t`.
    have hcont : ContinuousWithinAt f (T : Set ℝ) t := hcont hσ
    intro ε hε
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨δ, hδ, hball⟩ := hcont ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun {s} hsdist hsT ↦ ?_⟩
    rw [hσ]
    have hsub : T.deltaIntegral f t₀ t - T.deltaIntegral f t₀ s - (t - s) • f t =
        T.deltaIntegral (fun u ↦ f u - f t) s t := by
      have hadj := T.deltaIntegral_add_adjacent_of_forall_integrableOn hint ht₀ hsT ht
      have hdiff : T.deltaIntegral f t₀ t - T.deltaIntegral f t₀ s = T.deltaIntegral f s t :=
        sub_eq_of_eq_add' hadj.symm
      have hmin : min s t ∈ T := by rcases min_choice s t with h | h <;> rw [h] <;> assumption
      have hmax : max s t ∈ T := by rcases max_choice s t with h | h <;> rw [h] <;> assumption
      rw [hdiff, T.deltaIntegral_sub_of_integrableOn (hint _ _ hmin hmax)
        (integrableOn_const (T.deltaMeasure_Ico_lt_top hmin hmax).ne),
        T.deltaIntegral_const hsT ht (f t)]
    rw [hsub]
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      refine T.norm_deltaIntegral_le_of_norm_le hsT ht hst fun u ⟨huT, hsu, hut⟩ ↦ ?_
      have hudist : dist u t < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hut)]
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] at hsdist
        linarith
      exact (dist_eq_norm (f u) (f t) ▸ hball huT hudist).le
    · rw [T.deltaIntegral_symm _ t s, norm_neg, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
      refine T.norm_deltaIntegral_le_of_norm_le ht hsT hts fun u ⟨huT, htu, hus⟩ ↦ ?_
      have hudist : dist u t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr htu)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] at hsdist
        linarith
      exact (dist_eq_norm (f u) (f t) ▸ hball huT hudist).le
  · -- Case 2: `t` is right-scattered.
    rw [T.hasDeltaDerivAt_iff_of_isRightScattered hrs]
    refine ⟨?_, ?_⟩
    · -- Local Lipschitz continuity of `s ↦ ∫_{t₀}^s f Δτ` at `t` within `T`.
      obtain ⟨M, hM, hbound⟩ := hbdd
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨min 1 (ε / (M + 1)), lt_min one_pos (div_pos hε (by positivity)),
        fun s hsT hsdist ↦ ?_⟩
      have hs1 : |s - t| < 1 := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hsdist (min_le_left _ _)
      have hs2 : |s - t| < ε / (M + 1) := by
        rw [← Real.dist_eq]
        exact lt_of_lt_of_le hsdist (min_le_right _ _)
      have hdiff : T.deltaIntegral f t₀ s - T.deltaIntegral f t₀ t = T.deltaIntegral f t s :=
        sub_eq_of_eq_add' (T.deltaIntegral_add_adjacent_of_forall_integrableOn hint ht₀ ht hsT).symm
      rw [dist_eq_norm, hdiff]
      have hlip : ‖T.deltaIntegral f t s‖ ≤ M * |s - t| := by
        rcases le_total t s with hts | hst
        · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
          refine T.norm_deltaIntegral_le_of_norm_le ht hsT hts fun u ⟨huT, htu, hus⟩ ↦ ?_
          have habs := abs_lt.mp hs1
          exact hbound u ⟨huT, by linarith, by linarith⟩
        · rw [T.deltaIntegral_symm _ s t, norm_neg, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
          refine T.norm_deltaIntegral_le_of_norm_le hsT ht hst fun u ⟨huT, hsu, hut⟩ ↦ ?_
          have habs := abs_lt.mp hs1
          exact hbound u ⟨huT, by linarith, by linarith⟩
      calc ‖T.deltaIntegral f t s‖ ≤ M * |s - t| := hlip
        _ ≤ (M + 1) * |s - t| := by gcongr; linarith
        _ < (M + 1) * (ε / (M + 1)) := by gcongr
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · -- Difference quotient value at right-scattered `t`.
      have hdiff : T.deltaIntegral f t₀ (T.σ t) - T.deltaIntegral f t₀ t =
          T.deltaIntegral f t (T.σ t) :=
        sub_eq_of_eq_add'
          (T.deltaIntegral_add_adjacent_of_forall_integrableOn hint ht₀ ht (T.sigma_mem ht)).symm
      rw [hdiff, T.deltaIntegral_sigma f ht, smul_smul, inv_mul_cancel₀ hrs.mu_pos.ne', one_smul]

/-- **Theorem 1.74 (Fundamental Theorem of Calculus, Part I — Existence of Antiderivatives)**:
For any rd-continuous function `f : ℝ → E` and any basepoint `t₀ ∈ T`, the indefinite
`Δ`-integral `F(t) = ∫_{t₀}^t f(s) Δs` satisfies `F^Δ(t) = f(t)` at every point `t ∈ T`. -/
theorem hasDeltaDerivAt_deltaIntegral [CompleteSpace E] (hf : T.IsRdContinuous f)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.HasDeltaDerivAt (fun s ↦ T.deltaIntegral f t₀ s) (f t) t :=
  T.hasDeltaDerivAt_deltaIntegral_of_integrableOn (fun _ _ hx hy ↦ hf.integrableOn_Ico hx hy)
    ht₀ ht (hf.exists_norm_le_on_Icc (t - 1) (t + 1))
    (fun hσ ↦ hf.continuousWithinAt_of_sigma_eq t ht hσ)

/-- **Fundamental Theorem of Calculus, Part II (Cauchy Integral Formula)**:
if `F : ℝ → E` has `Δ`-derivative `f` on `T^κ` and `f` is rd-continuous on `T`, then
`∫_a^b f(t) Δt = F(b) - F(a)` for all `a, b ∈ T`. -/
theorem deltaIntegral_eq_sub_of_hasDeltaDerivAt [CompleteSpace E] {F : ℝ → E}
    (hf : T.IsRdContinuous f)
    (hF : ∀ t ∈ T.kappa, T.HasDeltaDerivAt F (f t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral f a b = F b - F a := by
  have heq := T.sub_eq_of_hasDeltaDerivAt_eq ha hb hF
    (fun t ht ↦ T.hasDeltaDerivAt_deltaIntegral hf ha ht.1)
  rw [T.deltaIntegral_self, sub_zero] at heq
  exact eq_sub_of_add_eq' (by rw [heq]; abel)

/-- **Theorem 1.76**: an rd-continuous, nonnegative delta derivative makes its
antiderivative nondecreasing on the time scale. -/
theorem monotoneOn_of_deltaDeriv_nonneg {f f' : ℝ → ℝ} (hf' : T.IsRdContinuous f')
    (hderiv : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hnonneg : ∀ t ∈ T.kappa, 0 ≤ f' t) :
    MonotoneOn f (T : Set ℝ) := by
  intro a ha b hb hab
  have hnonnegIntegral : 0 ≤ T.deltaIntegral f' a b := by
    have hmono := T.deltaIntegral_mono
      (isRdContinuous_const T (0 : ℝ)) hf' ha hb hab
      (fun t ht ↦ hnonneg t (T.mem_kappa_of_lt ht.1 hb ht.2.2))
    simpa only [T.deltaIntegral_const ha hb (0 : ℝ), smul_zero] using hmono
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt hf' hderiv ha hb
  rw [hftc] at hnonnegIntegral
  linarith

/-- **Integration by Parts (Form I, Theorem 1.77(v))**:
`∫_a^b f(σ(t)) g^Δ(t) Δt = (f(b) g(b) - f(a) g(a)) - ∫_a^b f^Δ(t) g(t) Δt`. -/
theorem deltaIntegral_mul_deriv_sigma {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [NormedAlgebra ℝ 𝕂] [CompleteSpace 𝕂] [SecondCountableTopology 𝕂]
    [MeasurableSpace 𝕂] [BorelSpace 𝕂]
    {f g f' g' : ℝ → 𝕂}
    (hf' : T.IsRdContinuous f') (hg' : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ f (T.σ t) * g' t) a b =
      (f b * g b - f a * g a) - T.deltaIntegral (fun t ↦ f' t * g t) a b := by
  have hfc : ContinuousOn f (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hdf
  have hgc : ContinuousOn g (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hdg
  have h1 : T.IsRdContinuous (fun t ↦ f' t * g t) :=
    hf'.mul (IsRdContinuous.of_continuousOn hgc)
  have h2 : T.IsRdContinuous (fun t ↦ f (T.σ t) * g' t) :=
    (IsRdContinuous.of_continuousOn hfc).sigmaComp.mul hg'
  have hprod : T.deltaIntegral (fun t ↦ f' t * g t + f (T.σ t) * g' t) a b =
      f b * g b - f a * g a :=
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (h1.add h2)
      (fun t ht ↦ (hdf t ht).mul (hdg t ht) ht.1) ha hb
  rw [T.deltaIntegral_add h1 h2 ha hb] at hprod
  exact eq_sub_of_add_eq' hprod

/-- **Integration by Parts (Form II, Theorem 1.77(vi))**:
`∫_a^b f(t) g^Δ(t) Δt = (f(b) g(b) - f(a) g(a)) - ∫_a^b f^Δ(t) g(σ(t)) Δt`. -/
theorem deltaIntegral_mul_deriv {𝕂 : Type*} [NontriviallyNormedField 𝕂]
    [NormedAlgebra ℝ 𝕂] [CompleteSpace 𝕂] [SecondCountableTopology 𝕂]
    [MeasurableSpace 𝕂] [BorelSpace 𝕂]
    {f g f' g' : ℝ → 𝕂}
    (hf' : T.IsRdContinuous f') (hg' : T.IsRdContinuous g')
    (hdf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (f' t) t)
    (hdg : ∀ t ∈ T.kappa, T.HasDeltaDerivAt g (g' t) t)
    {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun t ↦ f t * g' t) a b =
      (f b * g b - f a * g a) - T.deltaIntegral (fun t ↦ f' t * g (T.σ t)) a b := by
  have hfc : ContinuousOn f (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hdf
  have hgc : ContinuousOn g (T : Set ℝ) := T.continuousOn_of_hasDeltaDerivAt hdg
  have h1 : T.IsRdContinuous (fun t ↦ f t * g' t) :=
    (IsRdContinuous.of_continuousOn hfc).mul hg'
  have h2 : T.IsRdContinuous (fun t ↦ f' t * g (T.σ t)) :=
    hf'.mul (IsRdContinuous.of_continuousOn hgc).sigmaComp
  have hprod : T.deltaIntegral (fun t ↦ f t * g' t + f' t * g (T.σ t)) a b =
      f b * g b - f a * g a :=
    T.deltaIntegral_eq_sub_of_hasDeltaDerivAt (h1.add h2)
      (fun t ht ↦ (hdf t ht).mul' (hdg t ht) ht.1) ha hb
  rw [T.deltaIntegral_add h1 h2 ha hb] at hprod
  exact eq_sub_of_add_eq hprod

end IntegralProperties

/-! ### Interval-local `Δ`-integration and Fundamental Theorem of Calculus -/

section IntervalLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

theorem deltaMeasure_restrict_Ico_restrictIcc (T : TimeScale) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b) :
    (T.restrictIcc ha hab).deltaMeasure.restrict (Ico a b) = T.deltaMeasure.restrict (Ico a b) := by
  let T' := T.restrictIcc ha hab
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  simp only [deltaMeasure, FunLike.coe_add, Pi.add_apply,
    Measure.restrict_apply (hs.inter measurableSet_Ico),
    Measure.sum_apply _ (hs.inter measurableSet_Ico)]
  congr 1
  · congr 1
    ext x
    simp only [mem_inter_iff, coe_restrictIcc, mem_Ico, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.1⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, h1.2.1, h1.2.2.le⟩⟩
  · refine tsum_eq_tsum_of_ne_zero_bij (fun t ↦ ⟨(t.1 : ℝ), ?_⟩) ?_ ?_ ?_
    · have hne : (t.1 : ℝ) ∈ s ∩ Ico a b := by
        by_contra hnot
        apply t.2
        simp [Measure.dirac_apply' _ (hs.inter measurableSet_Ico), hnot]
      have htIco : (t.1 : ℝ) ∈ (T : Set ℝ) ∩ Ico a b := ⟨t.1.2.mem, hne.2⟩
      have hσ : T'.σ (t.1 : ℝ) = T.σ (t.1 : ℝ) := T.sigma_restrictIcc_eq ha hb hab htIco
      exact ⟨⟨htIco.1, Ico_subset_Icc_self hne.2⟩, hσ.symm ▸ t.1.2.lt_sigma⟩
    · intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : T'.rightScatteredSet ↦ (z : ℝ)) hxy
    · intro u hu
      have hne : (u : ℝ) ∈ s ∩ Ico a b := by
        by_contra hnot
        apply hu
        simp [Measure.dirac_apply' _ (hs.inter measurableSet_Ico), hnot]
      have huIco : (u : ℝ) ∈ (T : Set ℝ) ∩ Ico a b := ⟨u.2.mem.1, hne.2⟩
      have hσ : T'.σ (u : ℝ) = T.σ (u : ℝ) := T.sigma_restrictIcc_eq ha hb hab huIco
      have huT : (u : ℝ) ∈ T.rightScatteredSet := ⟨huIco.1, hσ ▸ u.2.lt_sigma⟩
      refine ⟨⟨⟨(u : ℝ), huT⟩, ?_⟩, Subtype.ext rfl⟩
      have hμ : T'.μ (u : ℝ) = T.μ (u : ℝ) := by unfold TimeScale.μ; rw [hσ]
      change (ENNReal.ofReal (T.μ (u : ℝ)) • Measure.dirac (u : ℝ)) (s ∩ Ico a b) ≠ 0
      rw [← hμ]
      exact hu
    · intro t
      have hne : (t.1 : ℝ) ∈ s ∩ Ico a b := by
        by_contra hnot
        apply t.2
        simp [Measure.dirac_apply' _ (hs.inter measurableSet_Ico), hnot]
      have hσ : T'.σ (t.1 : ℝ) = T.σ (t.1 : ℝ) :=
        T.sigma_restrictIcc_eq ha hb hab ⟨t.1.2.mem, hne.2⟩
      have hμ : T'.μ (t.1 : ℝ) = T.μ (t.1 : ℝ) := by unfold TimeScale.μ; rw [hσ]
      change (ENNReal.ofReal (T'.μ (t.1 : ℝ)) • Measure.dirac (t.1 : ℝ)) (s ∩ Ico a b) =
        (ENNReal.ofReal (T.μ (t.1 : ℝ)) • Measure.dirac (t.1 : ℝ)) (s ∩ Ico a b)
      rw [hμ]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
theorem deltaIntegral_restrictIcc_eq (T : TimeScale) {f : ℝ → E} {a b : ℝ} (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≤ b) :
    (T.restrictIcc ha hab).deltaIntegral f a b = T.deltaIntegral f a b := by
  rw [(T.restrictIcc ha hab).deltaIntegral_of_le f hab, T.deltaIntegral_of_le f hab,
    T.deltaMeasure_restrict_Ico_restrictIcc ha hb hab]

omit [NormedSpace ℝ E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] in
/-- A function that is pointwise rd-continuous on `T ∩ [a, b)` with a left limit at `b` (when `b`
is left-dense) agrees on `T ∩ [a, b)` with a function that is globally rd-continuous on the
restricted time scale `T ∩ [a, b]`. -/
theorem exists_isRdContinuous_restrictIcc (T : TimeScale) {f : ℝ → E} {a b : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hf : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.IsRdContinuousAt f t)
    (hf_left : T.IsLeftDense b → ∃ l, Tendsto f (𝓝[(T : Set ℝ) ∩ Iio b] b) (𝓝 l)) :
    ∃ g : ℝ → E, (T.restrictIcc ha hab).IsRdContinuous g ∧
      ∀ t ∈ (T : Set ℝ) ∩ Ico a b, g t = f t := by
  classical
  let T' := T.restrictIcc ha hab
  let g : ℝ → E := fun x ↦
    if x = b then
      if h : T.IsLeftDense b then (hf_left h).choose else f b
    else f x
  have hg_eq : ∀ t, t < b → g t = f t := fun t htb ↦ by simp [g, ne_of_lt htb]
  have hld_sub : ∀ {t : ℝ}, T'.IsLeftDense t → T.IsLeftDense t := by
    intro t hld'
    rw [T.isLeftDense_iff hld'.mem.1]
    intro ε hε
    obtain ⟨s, hs', h1, h2⟩ := (T'.isLeftDense_iff hld'.mem).mp hld' ε hε
    exact ⟨s, hs'.1, h1, h2⟩
  refine ⟨g, ⟨?_, ?_⟩, fun t ht ↦ hg_eq t ht.2.2⟩
  · intro t ht hσ'
    rcases eq_or_lt_of_le ht.2.2 with rfl | htb
    · by_cases hld' : T'.IsLeftDense t
      · have hld : T.IsLeftDense t := hld_sub hld'
        set L := (hf_left hld).choose
        have hL : Tendsto f (𝓝[(T : Set ℝ) ∩ Iio t] t) (𝓝 L) := (hf_left hld).choose_spec
        have hgt : g t = L := by simp [g, hld, L]
        rw [Metric.continuousWithinAt_iff, hgt]
        intro ε hε
        have hev := (Metric.tendsto_nhds.mp hL) ε hε
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, hball⟩ := hev
        refine ⟨δ, hδ, fun s hs' hsdist ↦ ?_⟩
        rcases eq_or_lt_of_le hs'.2.2 with rfl | hst
        · simpa [hgt] using hε
        · rw [hg_eq s hst]
          exact hball hsdist ⟨hs'.1, hst⟩
      · have hnotrd' : ¬T'.IsRightDense t := fun hrd' ↦ by
          obtain ⟨s, hs', hts⟩ := hrd'.exists_gt
          exact not_lt_of_ge hs'.2.2 hts
        have hev : ∀ᶠ s in 𝓝[(T' : Set ℝ)] t, s = t := by
          filter_upwards [T'.eventually_le_of_not_isRightDense ht hnotrd',
            T'.eventually_ge_of_not_isLeftDense ht hld'] with s h1 h2
          exact le_antisymm h1 h2
        exact tendsto_const_nhds.congr' (hev.mono fun s hs ↦ by rw [hs])
    · have hσ : T.σ t = t := by
        rw [← T.sigma_restrictIcc_eq ha hb hab ⟨ht.1, ht.2.1, htb⟩, hσ']
      have hcont : ContinuousWithinAt f (T' : Set ℝ) t :=
        ((hf t ⟨ht.1, ht.2.1, htb⟩).continuousWithinAt_of_sigma_eq hσ).mono (fun _ h ↦ h.1)
      refine hcont.congr_of_eventuallyEq ?_ (hg_eq t htb)
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htb)] with s hsb
      exact hg_eq s hsb
  · intro t hld'
    have hld : T.IsLeftDense t := hld_sub hld'
    have hsub : (T' : Set ℝ) ∩ Iio t ⊆ (T : Set ℝ) ∩ Iio t :=
      Set.inter_subset_inter_left _ (fun _ h ↦ h.1)
    rcases eq_or_lt_of_le hld'.mem.2.2 with rfl | htb
    · obtain ⟨L, hL⟩ := hf_left hld
      refine ⟨L, (hL.mono_left (nhdsWithin_mono t hsub)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hg_eq s hs.2).symm
    · obtain ⟨L, hL⟩ := (hf t ⟨hld'.mem.1, hld'.mem.2.1, htb⟩).exists_left_limit hld
      refine ⟨L, (hL.mono_left (nhdsWithin_mono t hsub)).congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (hg_eq s (hs.2.trans htb)).symm

/-- **Interval-local monotonicity of `Δ`-integrals**: if `f, g` are pointwise rd-continuous on
`T ∩ [a, b]` (`a ≤ b` in `T`) and `f ≤ g` on `T ∩ [a, b)`, then `∫_a^b f Δt ≤ ∫_a^b g Δt`. -/
theorem deltaIntegral_mono_on (T : TimeScale) {f g : ℝ → ℝ} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T)
    (hab : a ≤ b)
    (hf : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, T.IsRdContinuousAt f t)
    (hg : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, T.IsRdContinuousAt g t)
    (hle : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, f t ≤ g t) :
    T.deltaIntegral f a b ≤ T.deltaIntegral g a b := by
  let T' := T.restrictIcc ha hab
  have ha' : a ∈ T' := ⟨ha, le_rfl, hab⟩
  have hb' : b ∈ T' := ⟨hb, hab, le_rfl⟩
  obtain ⟨f1, hf1rd, hf1eq⟩ := T.exists_isRdContinuous_restrictIcc ha hb hab
    (fun t ht ↦ hf t ⟨ht.1, Ico_subset_Icc_self ht.2⟩)
    (fun hld ↦ (hf b ⟨hb, hab, le_rfl⟩).exists_left_limit hld)
  obtain ⟨g1, hg1rd, hg1eq⟩ := T.exists_isRdContinuous_restrictIcc ha hb hab
    (fun t ht ↦ hg t ⟨ht.1, Ico_subset_Icc_self ht.2⟩)
    (fun hld ↦ (hg b ⟨hb, hab, le_rfl⟩).exists_left_limit hld)
  have hf_eq : T.deltaIntegral f a b = T'.deltaIntegral f1 a b := by
    rw [← T.deltaIntegral_restrictIcc_eq ha hb hab]
    exact T'.deltaIntegral_congr_Ico fun t ht ↦ by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hf1eq t ⟨ht.1.1, ht.2⟩).symm
  have hg_eq : T.deltaIntegral g a b = T'.deltaIntegral g1 a b := by
    rw [← T.deltaIntegral_restrictIcc_eq ha hb hab]
    exact T'.deltaIntegral_congr_Ico fun t ht ↦ by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact (hg1eq t ⟨ht.1.1, ht.2⟩).symm
  rw [hf_eq, hg_eq]
  refine T'.deltaIntegral_mono hf1rd hg1rd ha' hb' hab fun t ht ↦ ?_
  rw [hf1eq t ⟨ht.1.1, ht.2⟩, hg1eq t ⟨ht.1.1, ht.2⟩]
  exact hle t ⟨ht.1.1, ht.2⟩

/-- **Interval-local Fundamental Theorem of Calculus, Part II**: if `f` is pointwise rd-continuous
on `T ∩ [a, b]`, `F^Δ = f` on `T ∩ [a, b)`, and `F` is continuous within `T` at `b` whenever `b`
is left-dense, then `∫_a^b f(t) Δt = F(b) - F(a)`. -/
theorem deltaIntegral_eq_sub_of_hasDeltaDerivAt_on [CompleteSpace E] (T : TimeScale)
    {F f : ℝ → E} {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (hf : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, T.IsRdContinuousAt f t)
    (hF : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.HasDeltaDerivAt F (f t) t)
    (hcont_b : T.IsLeftDense b → ContinuousWithinAt F (T : Set ℝ) b) :
    T.deltaIntegral f a b = F b - F a := by
  let T' := T.restrictIcc ha hab
  have ha' : a ∈ T' := ⟨ha, le_rfl, hab⟩
  have hb' : b ∈ T' := ⟨hb, hab, le_rfl⟩
  obtain ⟨f1, hf1rd, hf1eq⟩ := T.exists_isRdContinuous_restrictIcc ha hb hab
    (fun t ht ↦ hf t ⟨ht.1, Ico_subset_Icc_self ht.2⟩)
    (fun hld ↦ (hf b ⟨hb, hab, le_rfl⟩).exists_left_limit hld)
  let G : ℝ → E := fun u ↦ T'.deltaIntegral f1 a u
  have hnorm : ‖(G b - F b) - (G a - F a)‖ ≤ 0 * (b - a) := by
    refine T'.norm_sub_le_of_hasDeltaDerivAt (f := fun u ↦ G u - F u) ha' hb' hab ?_ ?_
    · intro t ht hat htb
      have hG : T'.HasDeltaDerivAt G (f1 t) t := T'.hasDeltaDerivAt_deltaIntegral hf1rd ha' ht
      have hFt : T'.HasDeltaDerivAt F (f t) t := by
        have hT := hF t ⟨ht.1, hat, htb⟩
        have hσ : T'.σ t = T.σ t := T.sigma_restrictIcc_eq ha hb hab ⟨ht.1, hat, htb⟩
        intro ε hε
        filter_upwards [(hT ε hε).filter_mono
          (nhdsWithin_mono t (show (T' : Set ℝ) ⊆ (T : Set ℝ) from fun _ h ↦ h.1))] with s hs
        rwa [hσ]
      refine ⟨0, ?_, by simp⟩
      rw [hf1eq t ⟨ht.1, hat, htb⟩] at hG
      simpa only [sub_self] using hG.sub hFt
    · intro hld'
      have hld : T.IsLeftDense b := by
        rw [T.isLeftDense_iff hb]
        intro ε hε
        obtain ⟨s, hs', h1, h2⟩ := (T'.isLeftDense_iff hb').mp hld' ε hε
        exact ⟨s, hs'.1, h1, h2⟩
      have hGc : ContinuousWithinAt G (T' : Set ℝ) b :=
        (T'.hasDeltaDerivAt_deltaIntegral hf1rd ha' hb').continuousWithinAt hb'
      have hFc : ContinuousWithinAt F (T' : Set ℝ) b :=
        (hcont_b hld).mono (fun _ h ↦ h.1)
      exact hGc.sub hFc
  rw [zero_mul] at hnorm
  have heq : (G b - F b) - (G a - F a) = 0 :=
    norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  have hGa : G a = 0 := T'.deltaIntegral_self f1 a
  have hGb : G b = T.deltaIntegral f a b := by
    change T'.deltaIntegral f1 a b = T.deltaIntegral f a b
    rw [← T.deltaIntegral_restrictIcc_eq ha hb hab]
    exact T'.deltaIntegral_congr_Ico fun t ht ↦ by
      rw [min_eq_left hab, max_eq_right hab] at ht
      exact hf1eq t ⟨ht.1.1, ht.2⟩
  rw [hGa, hGb, zero_sub] at heq
  exact eq_sub_of_add_eq (by rw [← sub_eq_zero]; convert heq using 1; abel)

/-- **Interval-local monotonicity from nonnegative `Δ`-derivative**: if `f'` is pointwise
rd-continuous on `T ∩ [a, b]`, `f^Δ = f'` and `0 ≤ f'` on `T ∩ [a, b)`, and `f` is continuous
within `T` at `b` whenever `b` is left-dense, then `f` is nondecreasing on `T ∩ [a, b]`. -/
theorem monotoneOn_Icc_of_deltaDeriv_nonneg (T : TimeScale) {f f' : ℝ → ℝ} {a b : ℝ}
    (hf' : ∀ t ∈ (T : Set ℝ) ∩ Icc a b, T.IsRdContinuousAt f' t)
    (hderiv : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, T.HasDeltaDerivAt f (f' t) t)
    (hcont_b : T.IsLeftDense b → ContinuousWithinAt f (T : Set ℝ) b)
    (hnonneg : ∀ t ∈ (T : Set ℝ) ∩ Ico a b, 0 ≤ f' t) :
    MonotoneOn f ((T : Set ℝ) ∩ Icc a b) := by
  intro x hx y hy hxy
  have hsub_Icc : (T : Set ℝ) ∩ Icc x y ⊆ (T : Set ℝ) ∩ Icc a b := fun t ht ↦
    ⟨ht.1, hx.2.1.trans ht.2.1, ht.2.2.trans hy.2.2⟩
  have hsub_Ico : (T : Set ℝ) ∩ Ico x y ⊆ (T : Set ℝ) ∩ Ico a b := fun t ht ↦
    ⟨ht.1, hx.2.1.trans ht.2.1, lt_of_lt_of_le ht.2.2 hy.2.2⟩
  have hcont_y : T.IsLeftDense y → ContinuousWithinAt f (T : Set ℝ) y := by
    intro hld
    rcases eq_or_lt_of_le hy.2.2 with rfl | hyb
    · exact hcont_b hld
    · exact (hderiv y ⟨hy.1, hy.2.1, hyb⟩).continuousWithinAt hy.1
  have hftc := T.deltaIntegral_eq_sub_of_hasDeltaDerivAt_on hx.1 hy.1 hxy
    (fun t ht ↦ hf' t (hsub_Icc ht)) (fun t ht ↦ hderiv t (hsub_Ico ht)) hcont_y
  have hmono := T.deltaIntegral_mono_on hx.1 hy.1 hxy
    (fun t _ ↦ T.isRdContinuousAt_const (0 : ℝ) t)
    (fun t ht ↦ hf' t (hsub_Icc ht))
    (fun t ht ↦ hnonneg t (hsub_Ico ht))
  rw [T.deltaIntegral_const hx.1 hy.1 (0 : ℝ), smul_zero, hftc] at hmono
  linarith

end IntervalLocal

/-! ### Specializations to `T = ℝ` and `T = ℤ` -/

section Specializations

/-- On `T = ℝ`, the `Δ`-measure is standard Lebesgue `volume`. -/
@[simp]
theorem deltaMeasure_reals : reals.deltaMeasure = volume := by
  unfold deltaMeasure
  rw [coe_reals, Measure.restrict_univ]
  have hempty : IsEmpty reals.rightScatteredSet := by
    refine ⟨fun ⟨t, ht⟩ ↦ ?_⟩
    have hlt := ht.lt_sigma
    rw [sigma_reals] at hlt
    exact lt_irrefl t hlt
  have hzero : Measure.sum (fun t : reals.rightScatteredSet ↦
      ENNReal.ofReal (reals.μ t) • Measure.dirac (t : ℝ)) = 0 := by
    ext s hs
    rw [Measure.sum_apply _ hs]
    simp
  rw [hzero, add_zero]

/-- On `T = ℝ`, `Δ`-integration coincides with Mathlib's `intervalIntegral`. -/
theorem reals_deltaIntegral_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (a b : ℝ) :
    reals.deltaIntegral f a b = ∫ t in a..b, f t := by
  rcases le_total a b with hab | hba
  · rw [reals.deltaIntegral_of_le f hab, deltaMeasure_reals,
      intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_Ico_eq_integral_Ioo]
  · rw [reals.deltaIntegral_symm f b a, reals.deltaIntegral_of_le f hba, deltaMeasure_reals,
      intervalIntegral.integral_symm, intervalIntegral.integral_of_le hba,
      integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]

/-- On `T = ℤ`, the `Δ`-integral from `m` to `n` (`m ≤ n`) is the finite sum
`∑ k ∈ Finset.Ico m n, f k` (Bohner & Peterson, Example 1.76). -/
theorem integers_deltaIntegral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (f : ℝ → E) {m n : ℤ} (hmn : m ≤ n) :
    integers.deltaIntegral f (m : ℝ) (n : ℝ) = ∑ k ∈ Finset.Ico m n, f (k : ℝ) := by
  have hfrd : integers.IsRdContinuous f := by
    refine ⟨fun t ⟨k, hk⟩ hσ ↦ ?_, fun t hld ↦ ?_⟩
    · subst hk
      exact continuousWithinAt_integers f k
    · obtain ⟨k, rfl⟩ := hld.mem
      exact absurd hld.rho_eq (ne_of_lt (isLeftScattered_integers k).rho_lt)
  -- Induction on `d = (n - m).toNat`.
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  subst hd
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hstep : integers.deltaIntegral f (m : ℝ) (((m + (k + 1 : ℕ) : ℤ) : ℝ)) =
        integers.deltaIntegral f (m : ℝ) (((m + (k : ℕ) : ℤ) : ℝ)) +
        integers.deltaIntegral f (((m + (k : ℕ) : ℤ) : ℝ)) (((m + (k + 1 : ℕ) : ℤ) : ℝ)) :=
      (integers.deltaIntegral_add_adjacent hfrd (intCast_mem_integers m)
        (intCast_mem_integers (m + k)) (intCast_mem_integers (m + (k + 1 : ℕ)))).symm
    rw [hstep, ih (by omega)]
    have hσeq : (((m + (k + 1 : ℕ) : ℤ) : ℝ)) = integers.σ (((m + (k : ℕ) : ℤ) : ℝ)) := by
      rw [sigma_integers]
      push_cast
      ring
    rw [hσeq, integers.deltaIntegral_sigma f (intCast_mem_integers (m + k)),
      mu_integers, one_smul]
    have hfin : Finset.Ico m (m + ↑(k + 1)) = insert (m + ↑k) (Finset.Ico m (m + ↑k)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hfin, Finset.sum_insert (by simp), add_comm]

/-- On the uniform lattice `hℤ`, the delta integral is the step size times the
corresponding finite sum. -/
theorem hIntegers_deltaIntegral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {h : ℝ} (hh : 0 < h) (f : ℝ → E) {m n : ℤ} (hmn : m ≤ n) :
    (hIntegers h hh).deltaIntegral f (h * (m : ℝ)) (h * (n : ℝ)) =
      h • ∑ k ∈ Finset.Ico m n, f (h * (k : ℝ)) := by
  let T := hIntegers h hh
  have hfrd : T.IsRdContinuous f := by
    refine ⟨?_, ?_⟩
    · intro t ht hσ
      obtain ⟨k, rfl⟩ := ht
      have hrs : T.IsRightScattered (h * (k : ℝ)) :=
        ⟨mul_intCast_mem_hIntegers hh k, by rw [sigma_hIntegers hh k]; linarith⟩
      exact False.elim ((ne_of_lt hrs.lt_sigma) hσ.symm)
    · intro t hld
      obtain ⟨k, rfl⟩ := hld.mem
      have hls : T.IsLeftScattered (h * (k : ℝ)) :=
        ⟨mul_intCast_mem_hIntegers hh k, by rw [rho_hIntegers hh k]; linarith⟩
      exact absurd hld.rho_eq (ne_of_lt hls.rho_lt)
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n = m + d := ⟨(n - m).toNat, by omega⟩
  subst hd
  induction d with
  | zero =>
      simp
  | succ k ih =>
      have hstep : T.deltaIntegral f (h * (m : ℝ))
          (h * (m + (k + 1 : ℕ) : ℤ)) =
          T.deltaIntegral f (h * (m : ℝ)) (h * (m + (k : ℕ) : ℤ)) +
          T.deltaIntegral f (h * (m + (k : ℕ) : ℤ))
            (h * (m + (k + 1 : ℕ) : ℤ)) := by
        exact (T.deltaIntegral_add_adjacent hfrd (mul_intCast_mem_hIntegers hh m)
          (mul_intCast_mem_hIntegers hh (m + k))
          (mul_intCast_mem_hIntegers hh (m + (k + 1 : ℕ)))).symm
      rw [hstep, ih (by omega)]
      have hσ : h * (m + (k + 1 : ℕ) : ℤ) =
          T.σ (h * (m + (k : ℕ) : ℤ)) := by
        rw [sigma_hIntegers hh]
        push_cast
        ring
      rw [hσ, T.deltaIntegral_sigma f (mul_intCast_mem_hIntegers hh (m + k)),
        mu_hIntegers hh (m + k)]
      calc
        h • ∑ j ∈ Finset.Ico m (m + ↑k), f (h * (j : ℝ)) +
            h • f (h * ((m + (k : ℕ) : ℤ) : ℝ)) =
            h • (∑ j ∈ Finset.Ico m (m + ↑k), f (h * (j : ℝ)) +
              f (h * ((m + (k : ℕ) : ℤ) : ℝ))) := by rw [smul_add]
        _ = h • ∑ j ∈ Finset.Ico m (m + (↑k + 1)), f (h * (j : ℝ)) := by
          congr 1
          have hfin : Finset.Ico m (m + (↑k + 1)) =
              insert (m + ↑k) (Finset.Ico m (m + ↑k)) := by
            ext x
            simp only [Finset.mem_Ico, Finset.mem_insert]
            omega
          rw [hfin, Finset.sum_insert (by simp)]
          have harg : h * ((m + (k : ℕ) : ℤ) : ℝ) =
              h * ((m : ℝ) + (k : ℝ)) := by push_cast; ring
          rw [harg]
          abel

end Specializations

end TimeScale
