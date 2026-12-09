/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.RoundaboutPicone
public import TimeScales.Systems.Matrix.Eigenvalues

/-!
# Reid's roundabout theorem: positivity implies disconjugacy (Bohner & Peterson, Theorem 7.43)

The implication (i) ⇒ (ii) of the Reid roundabout theorem (Theorem 7.43): if the quadratic
functional `ℱ` of Definition 7.41 is positive definite, then (7.2) is disconjugate on `[a, b]`
(Definition 7.39). The book gives no proof and refers to Hilscher (2001, Theorem 1).

The three conditions of `HasNoFocalPoints` for the principal solution `(X̂; Û)` at `a` come from
admissible test pairs built out of `(X̂ c; Û c)`:

* **Invertibility at dense points** (`isUnit_principalSol_of_isPosDefSymp`): if `X̂(t) c = 0`, cut
  `X̂ c` off at `t`. Then `ℱ = 0`, so `X̂ c = 0` on `[a, t]`, and dense normality gives `c = 0`.
* **Kernel condition** (`ker_subset_principalSol_of_isPosDefSymp`): the same cutoff at `σ(t)`.
* **Positive semidefiniteness at right-scattered points**
  (`posSemidef_principalSol_of_isPosDefSymp`): by Lemma 7.33, `X̂(σ(t)) c = μ(t) B(t) d` is
  solvable for every `d`. The pair `x = X̂ c` on `[a, t]`, `x = 0` on `[σ(t), b]`, with the jump
  `u(t) = Û(t) c - d`, is admissible (`exists_jump_principal`) and has
  `ℱ = Re d* X̂(t) c = μ(t) Re d* X̂(t) X̂†(σ(t)) B(t) d`. The matrix `X̂ X̂†(σ) B` is Hermitian
  there (`isHermitian_mul_pinv_mul_of_ker`, from (7.9)–(7.10) for a normalized partner).

At right-dense points `X̂(σ(t)) = X̂(t)`, and positivity of `ℱ` yields `X̂ X̂† B ≥ 0` only through a
Legendre-type argument. The theorem `isDisconjugate_of_isPosDefSymp` here takes that condition as a
hypothesis; `TimeScales/Symplectic/RoundaboutLegendre.lean` proves it when (7.2) is also normal at
right-dense points (see `FORMALIZATION_NOTES.md`, Ch. 7 note 97). The implication (ii) ⇒ (iii) is
not formalized.

## Main results

* `TimeScale.Symplectic.exists_cutoff_solution`, `TimeScale.Symplectic.exists_jump_principal`
* `TimeScale.Symplectic.isUnit_principalSol_of_isPosDefSymp`
* `TimeScale.Symplectic.ker_subset_principalSol_of_isPosDefSymp`
* `TimeScale.Symplectic.isHermitian_mul_pinv_mul_of_ker`
* `TimeScale.Symplectic.posSemidef_principalSol_of_isPosDefSymp`
* `TimeScale.Symplectic.isDisconjugate_of_isPosDefSymp` (Theorem 7.43, (i) ⇒ (ii))
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {A B C D : ℝ → Matrix n n 𝕂}

/-! ### The functional along solutions -/

theorem fromRows_conjTranspose_Mmat_mul {m : Type*} (x u : Matrix n m 𝕂) :
    (fromRows x u)ᴴ * Mmat n 𝕂 * fromRows x u = uᴴ * x := by
  simp [Mmat, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromBlocks,
    fromCols_mul_fromRows]

/-- Along a solution `z = (x; u)` of (7.2), the integrand of `ℱ` is rd-continuous and
`∫_s^e z* (S* ℳ + ℳ S + μ S* ℳ S) z Δt = u* x |_s^e` (Theorem 7.40, real part). -/
theorem deltaIntegral_sympIntegrand_of_isMSolution
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {x u : ℝ → Matrix n Unit 𝕂}
    (hz : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (x t) (u t)))
    {s e : ℝ} (hs : s ∈ T) (he : e ∈ T) (hse : s ≤ e) :
    T.IsRdContinuous (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) ∧
    T.deltaIntegral (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) s e =
      RCLike.re (((u e)ᴴ * x e) () ()) - RCLike.re (((u s)ᴴ * x s) () ()) := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hZc : ContinuousOn (fun t ↦ fromRows (x t) (u t)) (T : Set ℝ) := hz.continuousOn
  have hzr := IsRdContinuous.of_continuousOn hZc
  have hW : T.IsRdContinuous (fun t ↦ symW (T.μ t) (S t)) := by
    have hSr := hS.rdContinuous
    exact ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).add
      ((isRdContinuous_const T _).matrix_mul hSr)).add (T.isRdContinuous_mu.smul
        ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).matrix_mul hSr))
  have hI : T.IsRdContinuous (sympIntegrand T S x u) :=
    ((hzr.conjTranspose'.matrix_mul hW).matrix_mul hzr).reEntry
  refine ⟨hI, ?_⟩
  rw [SelfAdjoint.deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico
    (F := fun t ↦ RCLike.re (((fromRows (x t) (u t))ᴴ * Mmat n 𝕂 * fromRows (x t) (u t)) () ()))
    hI hs he hse ?_ ?_]
  · simp only [fromRows_conjTranspose_Mmat_mul]
  · intro r hr _ h2
    exact HasMDerivAt.re_entry
      (hasMDerivAt_conjTranspose_mul_mul (Mmat n 𝕂) hz hz (T.mem_kappa_of_lt hr he h2))
  · exact continuous_reEntry.continuousAt.comp_continuousWithinAt
      (((hZc e he).conjTranspose'.matrix_mul' continuousWithinAt_const).matrix_mul' (hZc e he))

theorem sympIntegrand_zero_apply (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (t : ℝ) :
    sympIntegrand T S (fun _ ↦ (0 : Matrix n Unit 𝕂)) (fun _ ↦ 0) t = 0 := by
  simp [sympIntegrand]

/-- **Cutting off a solution.** If `z = (x; u)` solves (7.2) and `x(s) = 0`, then `z` on `[a, s)`
and `0` on `[s, b]` is admissible, with `ℱ = -Re u(a)* x(a)`. -/
theorem exists_cutoff_solution
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {x u : ℝ → Matrix n Unit 𝕂}
    (hz : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (x t) (u t)))
    {a b s : ℝ} (ha : a ∈ T) (hs : s ∈ T) (hb : b ∈ T) (has : a ≤ s) (hsb : s ≤ b)
    (hxs : x s = 0) :
    ∃ x' : ℝ → Matrix n Unit 𝕂,
      IsAdmissibleSymp T A B a b (fun t ↦ if t < s then x t else 0) x'
        (fun t ↦ if t < s then u t else 0) ∧
      sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b
        (fun t ↦ if t < s then x t else 0) (fun t ↦ if t < s then u t else 0) =
        -RCLike.re (((u a)ᴴ * x a) () ()) := by
  classical
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hsol := isMSolution_fromRows_iff.mp hz
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hxc := continuousOn_of_hasMDerivAt_kappa (fun t ht ↦ (hsol t ht).1)
  have huc := continuousOn_of_hasMDerivAt_kappa (fun t ht ↦ (hsol t ht).2)
  have hx_rd := IsRdContinuous.of_continuousOn hxc
  have hu_rd := IsRdContinuous.of_continuousOn huc
  set xd : ℝ → Matrix n Unit 𝕂 := fun t ↦ A t * x t + B t * u t with hxd
  refine ⟨fun t ↦ if t < s then xd t else 0,
    ⟨⟨2, fun k ↦ if k = 0 then a else if k = 1 then s else b,
    fun i ↦ if i = 0 then x else fun _ ↦ 0, fun i ↦ if i = 0 then xd else fun _ ↦ 0,
    fun i ↦ if i = 0 then u else fun _ ↦ 0, by simp, by simp, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i hi
    interval_cases i <;> simp [ha, hs, hb]
  · intro i hi
    interval_cases i <;> simp [has, hsb]
  · intro i hi
    interval_cases i
    · simp only [ite_true]
      refine ⟨(hA.matrix_mul hx_rd).add (hB.matrix_mul hu_rd), fun t ht ↦ (hsol t ht).1, hu_rd,
        fun t _ _ h2 ↦ ?_, fun t _ _ h2 ↦ ?_⟩
      · have h2' : t ≤ s := by simpa using h2
        rcases h2'.lt_or_eq with h | rfl
        · simp [h]
        · simp [hxs]
      · have h2' : t < s := by simpa using h2
        simp [h2']
    · simp only [one_ne_zero, ite_false]
      refine ⟨isRdContinuous_const T _, fun t _ ↦ hasMDerivAt_const _, isRdContinuous_const T _,
        fun t _ h1 _ ↦ ?_, fun t _ h1 _ ↦ ?_⟩
      · have h1' : s ≤ t := by simpa using h1
        simp [not_lt.mpr h1']
      · have h1' : s ≤ t := by simpa using h1
        simp [not_lt.mpr h1']
  · intro t _ _ _
    by_cases h : t < s <;> simp [h, xd]
  · -- the value of `ℱ`
    obtain ⟨hI, hval⟩ := deltaIntegral_sympIntegrand_of_isMSolution hS hz ha hs has
    obtain ⟨i1, e1⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
      (f := sympIntegrand T S (fun t ↦ if t < s then x t else 0)
        (fun t ↦ if t < s then u t else 0)) ha hs has hI measure_empty
      (fun t _ _ h2 _ ↦ by simp only [sympIntegrand, h2, ite_true]; rfl)
    obtain ⟨i2, e2⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
      (f := sympIntegrand T S (fun t ↦ if t < s then x t else 0)
        (fun t ↦ if t < s then u t else 0)) (g := fun _ ↦ (0 : ℝ)) hs hb hsb
      (isRdContinuous_const T _) measure_empty
      (fun t _ h1 _ _ ↦ by simp [sympIntegrand, not_lt.mpr h1])
    simp only [sympFunctional]
    rw [← (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn has hsb i1 i2).2, e1, e2, hval,
      deltaIntegral_zero' s b hsb, hxs]
    simp

/-! ### Positivity and the principal solution -/

/-- If `ℱ > 0` and an admissible `z` with `x(a) = x(b) = 0` has `ℱ(z) = 0`, then `x = 0`. -/
theorem IsPosDefSymp.eq_zero_of_eq_zero {a b : ℝ} (hF : IsPosDefSymp T A B C D a b)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) (hxa : x a = 0)
    (hxb : x b = 0)
    (h0 : sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u = 0) :
    ∀ t ∈ T, a ≤ t → t ≤ b → x t = 0 := by
  by_contra h
  push Not at h
  have := hF x x' u hadm hxa hxb h
  linarith

/-- `X̂ c`, `Û c` is a vector solution, where `(X̂; Û)` is the principal solution at `a`. -/
theorem isMSolution_principalSol_mul
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a : ℝ} (ha : a ∈ T) (c : Matrix n Unit 𝕂) :
    IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows
        ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ * c)
        ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₂ * c)) := by
  intro t ht
  have e : ∀ s, fromRows
      ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s).toRows₁ * c)
      ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s).toRows₂ * c) =
      principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s * c := fun s ↦ by
    rw [← fromRows_mul, fromRows_toRows]
  have h := (isMSolution_principalSol hS ha t ht).mul_const c (T.kappa_subset ht)
  simp only [e, Matrix.mul_assoc] at h ⊢
  exact h

theorem principalSol_toRows_self
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a : ℝ} (ha : a ∈ T) :
    (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a a).toRows₁ = 0 ∧
      (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a a).toRows₂ = -1 := by
  rw [(principalSol_self hS ha).1]
  simp

/-- A vector `c` as an `n × 1` matrix. -/
def colOf (c : n → 𝕂) : Matrix n Unit 𝕂 := Matrix.of fun i _ ↦ c i

omit [DecidableEq n] in
theorem mulVec_eq_zero_iff {m : Type*} (M : Matrix m n 𝕂) (c : n → 𝕂) :
    M *ᵥ c = 0 ↔ M * colOf c = 0 := by
  constructor
  · intro h
    ext i j
    simpa [colOf, Matrix.mul_apply, mulVec, dotProduct] using congrFun h i
  · intro h
    funext i
    simpa [colOf, Matrix.mul_apply, mulVec, dotProduct] using congrFun (congrFun h i) ()

omit [Fintype n] [DecidableEq n] in
theorem colOf_eq_zero_iff (c : n → 𝕂) : colOf c = 0 ↔ c = 0 := by
  constructor
  · intro h; funext i; simpa [colOf] using congrFun (congrFun h i) ()
  · rintro rfl; ext; simp [colOf]

variable {a b : ℝ}

/-- **Theorem 7.43, (i) ⇒ (ii), invertibility.** If `ℱ > 0` and (7.2) is dense normal on
`[a, t]`, then the principal solution at `a` has `X̂(t)` invertible. -/
theorem isUnit_principalSol_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b) {t : ℝ} (ht : t ∈ T)
    (hat : a ≤ t) (htb : t ≤ b)
    (hN : IsDenseNormal T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t) :
    IsUnit (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  set X : ℝ → Matrix n n 𝕂 := fun s ↦ (principalSol T S a s).toRows₁ with hX
  set U : ℝ → Matrix n n 𝕂 := fun s ↦ (principalSol T S a s).toRows₂ with hU
  by_contra hnu
  obtain ⟨d, hd0, hXd⟩ := exists_ne_zero_mul_eq_zero hnu
  have hz := isMSolution_principalSol_mul hS ha d
  obtain ⟨hXa, hUa⟩ := principalSol_toRows_self hS ha
  obtain ⟨x', hadm, hval⟩ := exists_cutoff_solution hS hz ha ht hb hat htb hXd
  have h0 := hF.eq_zero_of_eq_zero hadm (by split_ifs <;> simp [hXa])
    (by simp [not_lt.mpr htb]) (by rw [hval]; simp [hXa])
  have hxz : ∀ r ∈ T, a ≤ r → r < t → X r * d = 0 := fun r hr h1 h2 ↦ by
    have := h0 r hr h1 (h2.le.trans htb)
    simpa [h2] using this
  have := (hN (fun s ↦ X s * d) (fun s ↦ U s * d) hz hxz a ha).2
  have hUa' : U a = -1 := hUa
  rw [hUa', Matrix.neg_mul, Matrix.one_mul, neg_eq_zero] at this
  exact hd0 this

/-- **Theorem 7.43, (i) ⇒ (ii), kernel condition.** If `ℱ > 0`, then the principal solution at
`a` has `Ker X̂^σ(t) ⊆ Ker X̂(t)` for `t ∈ [a, b)`. -/
theorem ker_subset_principalSol_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b) {t : ℝ} (ht : t ∈ T)
    (hat : a ≤ t) (htb : t < b) (c : n → 𝕂)
    (hc : (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a (T.σ t)).toRows₁ *ᵥ c
      = 0) :
    (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ *ᵥ c = 0 := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  rw [mulVec_eq_zero_iff] at hc ⊢
  rcases (T.le_sigma t).lt_or_eq with hlt | heq
  · have hz := isMSolution_principalSol_mul hS ha (colOf c)
    obtain ⟨hXa, -⟩ := principalSol_toRows_self hS ha
    have hσb := T.sigma_le_of_lt hb htb
    obtain ⟨x', hadm, hval⟩ := exists_cutoff_solution hS hz ha (T.sigma_mem ht) hb
      (hat.trans (T.le_sigma t)) hσb hc
    have h0 := hF.eq_zero_of_eq_zero hadm (by split_ifs <;> simp [hXa])
      (by simp [not_lt.mpr hσb]) (by rw [hval]; simp [hXa])
    simpa [hlt] using h0 t ht hat htb.le
  · rw [← heq] at hc; exact hc

/-- At a right-scattered `t` with `Ker X(σ(t)) ⊆ Ker X(t)`, the matrix `X(t) X†(σ(t)) B(t)` of a
conjoined basis is Hermitian. -/
theorem isHermitian_mul_pinv_mul_of_ker {X U : ℝ → Matrix n n 𝕂}
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (hZ : IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)))
    {t : ℝ} (ht : t ∈ T.kappa) (hμ : T.μ t ≠ 0)
    (hker : ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0) :
    (X t * (X (T.σ t))† * B t).IsHermitian := by
  obtain ⟨Z', hN⟩ := hZ.exists_isNormalized hS
  set X' := fun s ↦ (Z' s).toRows₁
  set U' := fun s ↦ (Z' s).toRows₂
  rw [eq_fromRows Z'] at hN
  have htT := T.kappa_subset ht
  have hσT := T.sigma_mem htT
  have hsymp := (isNormalized_iff_isSymplectic hN.left.isMSolution hN.right.isMSolution).mp hN
  have h79σ := (formulas_7_9 (hsymp _ hσT)).2.2.1
  have h79 := (formulas_7_9 (hsymp t htT)).2.2.1
  have h710 := formulas_7_10 hN.left.isMSolution hN.right.isMSolution ht (hsymp t htT)
  rw [fromBlocks_multiply, fromBlocks_inj] at h710
  obtain ⟨-, h12, -, -⟩ := h710
  set M := X (T.σ t) with hM
  have hXM : X t * M† * M = X t := mul_pinv_mul_of_ker_subset hker
  have hXMh : Mᴴ * ((M†)ᴴ * (X t)ᴴ) = (X t)ᴴ := by
    rw [← conjTranspose_mul, ← conjTranspose_mul, hXM]
  have hH : M * (X' (T.σ t))ᴴ = X' (T.σ t) * Mᴴ := by
    have := h79σ
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this.symm
  have hHσ : (X' (T.σ t) * Mᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hH]
  have key : T.μ t • (X t * M† * B t) =
      (X t * M†) * (X' (T.σ t) * Mᴴ) * (X t * M†)ᴴ - X t * (X' t)ᴴ := by
    rw [← Matrix.mul_smul, ← h12, conjTranspose_mul]
    have e1 : X t * M† * (M * -(X' t)ᴴ) = -(X t * (X' t)ᴴ) := by
      rw [← Matrix.mul_assoc, hXM, Matrix.mul_neg]
    have e2 : X t * M† * (X' (T.σ t) * Mᴴ) * ((M†)ᴴ * (X t)ᴴ) =
        X t * M† * (X' (T.σ t) * (X t)ᴴ) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc (X' (T.σ t)), hXMh]
    rw [Matrix.mul_add, e1, e2]; abel
  have hK := (isHermitian_mul_mul_conjTranspose (X t * M†) hHσ).sub h79
  have := hK.eq
  rw [← key, conjTranspose_smul, star_trivial] at this
  exact smul_right_injective _ hμ this

/-- **The jump construction.** Let `(x̂; û)` solve (7.2). At a right-scattered `t ∈ [a, b)`, if
`x̂(σ(t)) = μ(t) B(t) d`, then `x = x̂` on `[a, t]`, `x = 0` on `[σ(t), b]`, with `u = û - d` at
`t`, is admissible and `ℱ = Re d* x̂(t) - Re û(a)* x̂(a)`. -/
theorem exists_jump_solution
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) {t : ℝ} (ht : t ∈ T) (hat : a ≤ t) (htb : t < b)
    (hμ : T.μ t ≠ 0) {xs us : ℝ → Matrix n Unit 𝕂}
    (hz : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (xs t) (us t)))
    (d : Matrix n Unit 𝕂) (hc : xs (T.σ t) = T.μ t • (B t * d)) :
    ∃ x x' u : ℝ → Matrix n Unit 𝕂, IsAdmissibleSymp T A B a b x x' u ∧
      (∀ s ∈ T, a ≤ s → s ≤ t → x s = xs s) ∧ x b = 0 ∧ x t = xs t ∧
      sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u =
        RCLike.re ((dᴴ * xs t) () ()) - RCLike.re (((us a)ᴴ * xs a) () ()) := by
  classical
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  have hsol := isMSolution_fromRows_iff.mp hz
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  have hxc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have huc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
  have hx_rd := IsRdContinuous.of_continuousOn hxc
  have hu_rd := IsRdContinuous.of_continuousOn huc
  have hσT := T.sigma_mem ht
  have hσb : T.σ t ≤ b := T.sigma_le_of_lt hb htb
  have htσ : t < T.σ t := lt_of_le_of_ne (T.le_sigma t) (fun h ↦ hμ (by simp [μ, ← h]))
  have htκ := T.mem_kappa_of_lt ht hb htb
  -- points of `T` in `[t, σ(t)]`
  have hpts : ∀ s ∈ T, t < s → T.σ t ≤ s := fun s hs h ↦ T.sigma_le_of_lt hs h
  set α := xs t with hα
  set W : Matrix n Unit 𝕂 := -(T.μ t)⁻¹ • α with hW
  set C0 : Matrix n Unit 𝕂 := α - t • W with hC0
  -- the relation at `t`
  have hrel : A t * α + B t * (us t - d) = W := by
    have h1 : xs (T.σ t) = α + T.μ t • (A t * α + B t * (us t)) :=
      (hsol t htκ).1.sigma ht
    have h2 : T.μ t • (A t * α + B t * (us t - d)) = -α := by
      have h3 : α + T.μ t • (A t * α + B t * (us t)) = T.μ t • (B t * d) := h1.symm.trans hc
      rw [Matrix.mul_sub, ← add_sub_assoc, smul_sub, ← h3]; abel
    calc A t * α + B t * (us t - d)
        = (T.μ t)⁻¹ • (T.μ t • (A t * α + B t * (us t - d))) := by
          rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = W := by rw [h2, hW, smul_neg, neg_smul]
  set xt : ℝ → Matrix n Unit 𝕂 := fun s ↦ if s ≤ t then xs s else 0 with hxt
  set ut : ℝ → Matrix n Unit 𝕂 := fun s ↦
    if s < t then us s else if s = t then us t - d else 0 with hut
  set xt' : ℝ → Matrix n Unit 𝕂 := fun s ↦
    if s < t then A s * (xs s) + B s * (us s) else if s = t then W else 0 with hxt'
  refine ⟨xt, xt', ut, ⟨⟨3, fun k ↦ if k = 0 then a else if k = 1 then t else
      if k = 2 then T.σ t else b,
    fun i ↦ if i = 0 then xs else if i = 1 then (fun s ↦ s • W + C0) else 0,
    fun i ↦ if i = 0 then (fun s ↦ A s * (xs s) + B s * (us s)) else
      if i = 1 then (fun _ ↦ W) else 0,
    fun i ↦ if i = 0 then us else if i = 1 then (fun _ ↦ us t - d) else 0,
    by simp, by simp, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> simp [ha, ht, hσT, hb]
  · intro i hi
    interval_cases i <;> simp [hat, (T.le_sigma t), hσb]
  · intro i hi
    interval_cases i
    · simp only [ite_true]
      refine ⟨(hA.matrix_mul hx_rd).add (hB.matrix_mul hu_rd), fun s hs ↦ (hsol s hs).1, hu_rd,
        fun s _ _ h2 ↦ ?_, fun s _ _ h2 ↦ ?_⟩
      · have h2' : s ≤ t := by simpa using h2
        simp [xt, h2']
      · have h2' : s < t := by simpa using h2
        simp [xt', ut, h2']
    · simp only [one_ne_zero, ite_false, ite_true]
      refine ⟨isRdContinuous_const T _, fun s _ ↦ hasMDerivAt_affine W C0,
        isRdContinuous_const T _, fun s hs h1 h2 ↦ ?_, fun s hs h1 h2 ↦ ?_⟩
      · have h1' : t ≤ s := by simpa using h1
        rcases h1'.lt_or_eq with h | rfl
        · have hs' : s = T.σ t := le_antisymm (by simpa using h2) (hpts s hs h)
          simp only [xt, not_le.mpr h, ite_false]
          rw [hs']
          have hμd : T.σ t - t = T.μ t := rfl
          calc (0 : Matrix n Unit 𝕂) = (T.σ t - t) • W + α := by
                rw [hμd, hW, smul_smul, mul_neg, mul_inv_cancel₀ hμ, neg_smul, one_smul,
                  neg_add_cancel]
            _ = T.σ t • W + C0 := by rw [hC0, sub_smul]; abel
        · simp [xt, hC0, hα]
      · have h1' : t ≤ s := by simpa using h1
        have h2' : s < T.σ t := by simpa using h2
        have hst : s = t := le_antisymm (not_lt.mp fun h ↦ (hpts s hs h).not_gt h2') h1'
        subst hst
        simp [xt', ut]
    · simp only [OfNat.ofNat_ne_zero, ite_false, OfNat.ofNat_ne_one]
      refine ⟨isRdContinuous_const T _, fun s _ ↦ hasMDerivAt_const _, isRdContinuous_const T _,
        fun s _ h1 _ ↦ ?_, fun s _ h1 _ ↦ ?_⟩
      · have h1' : T.σ t ≤ s := by simpa using h1
        simp [xt, not_le.mpr (htσ.trans_le h1')]
      · have h1' : T.σ t ≤ s := by simpa using h1
        have hts := htσ.trans_le h1'
        simp [xt', ut, not_lt.mpr hts.le, hts.ne']
  · intro s _ _ _
    rcases lt_trichotomy s t with h | rfl | h
    · simp [xt, xt', ut, h, h.le]
    · simp only [xt, xt', ut, lt_irrefl, le_refl, ite_true, ite_false]; exact hrel.symm
    · simp [xt, xt', ut, not_le.mpr h, not_lt.mpr h.le, h.ne']
  · intro s _ _ h2; simp [xt, h2]
  · simp [xt, not_le.mpr htb]
  · simp [xt, hα]
  · -- the value of `ℱ`
    have hαW : α + T.μ t • W = 0 := by
      rw [hW, smul_smul, mul_neg, mul_inv_cancel₀ hμ, neg_smul, one_smul, add_neg_cancel]
    obtain ⟨hI, hval⟩ := deltaIntegral_sympIntegrand_of_isMSolution hS hz ha ht hat
    obtain ⟨i1, e1⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
      (f := sympIntegrand T S xt ut) ha ht hat hI measure_empty
      (fun s _ _ h2 _ ↦ by simp only [sympIntegrand, xt, ut, h2, h2.le, ite_true]; rfl)
    obtain ⟨i2, e2⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
      (f := sympIntegrand T S xt ut) (g := fun _ ↦ sympIntegrand T S xt ut t) ht hσT
      (T.le_sigma t) (isRdContinuous_const T _) measure_empty
      (fun s hs h1 h2 _ ↦ by
        have hst : s = t := le_antisymm (not_lt.mp fun h ↦ (hpts s hs h).not_gt h2) h1
        rw [hst])
    obtain ⟨i3, e3⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
      (f := sympIntegrand T S xt ut) (g := fun _ ↦ (0 : ℝ)) hσT hb hσb
      (isRdContinuous_const T _) measure_empty
      (fun s _ h1 _ _ ↦ by
        have hts := htσ.trans_le h1
        simp [sympIntegrand, xt, ut, not_le.mpr hts, not_lt.mpr hts.le, hts.ne'])
    have hmid : T.μ t * sympIntegrand T S xt ut t =
        -RCLike.re (((us t - d)ᴴ * α) () ()) := by
      simp only [sympIntegrand, xt, ut, le_refl, lt_irrefl, ite_true, ite_false, S,
        fromRows_conjTranspose_symW_mul]
      rw [hrel, hαW, Matrix.mul_zero, add_zero]
      have hW' : T.μ t • W = -α := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm, hαW]
      rw [← RCLike.smul_re, ← Matrix.smul_apply, ← Matrix.mul_smul, hW', Matrix.mul_neg,
        Matrix.neg_apply, map_neg]
    have h12 := SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn hat (T.le_sigma t) i1 i2
    simp only [sympFunctional]
    rw [← (SelfAdjoint.deltaIntegral_add_adjacent_of_integrableOn (hat.trans (T.le_sigma t)) hσb
      h12.1 i3).2, ← h12.2, e1, e2, e3, hval, deltaIntegral_zero' _ _ hσb,
      T.deltaIntegral_sigma (fun _ ↦ sympIntegrand T S xt ut t) ht, smul_eq_mul, hmid]
    simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_apply, map_sub]
    ring


/-- **The jump construction** for the principal solution: at a right-scattered `t ∈ [a, b)`, if
`X̂(σ(t)) c = μ(t) B(t) d`, then `x = X̂ c` on `[a, t]`, `x = 0` on `[σ(t), b]`, with
`u = Û c - d` at `t`, is admissible and `ℱ = Re d* X̂(t) c`. -/
theorem exists_jump_principal
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) {t : ℝ} (ht : t ∈ T) (hat : a ≤ t) (htb : t < b)
    (hμ : T.μ t ≠ 0) (c d : Matrix n Unit 𝕂)
    (hc : (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a (T.σ t)).toRows₁ * c =
      T.μ t • (B t * d)) :
    ∃ x x' u : ℝ → Matrix n Unit 𝕂, IsAdmissibleSymp T A B a b x x' u ∧ x a = 0 ∧ x b = 0 ∧
      x t = (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ * c ∧
      sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u =
        RCLike.re ((dᴴ * ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a
          t).toRows₁ * c)) () ()) := by
  obtain ⟨hXa, -⟩ := principalSol_toRows_self hS ha
  obtain ⟨x, x', u, hadm, hxa, hxb, hxt, hval⟩ :=
    exists_jump_solution hS ha hb ht hat htb hμ (isMSolution_principalSol_mul hS ha c) d hc
  refine ⟨x, x', u, hadm, ?_, hxb, hxt, ?_⟩
  · rw [hxa a ha le_rfl hat, hXa, Matrix.zero_mul]
  · rw [hval, hXa]; simp

/-- **(i) ⇒ (ii) at right-scattered points.** If `ℱ > 0` and `t ∈ [a, b)` is right-scattered,
then `X̂(t) X̂†(σ(t)) B(t) ≥ 0`. -/
theorem posSemidef_principalSol_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b) {t : ℝ} (ht : t ∈ T)
    (hat : a ≤ t) (htb : t < b) (hμ : T.μ t ≠ 0) :
    ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ *
      ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a (T.σ t)).toRows₁)† *
      B t).PosSemidef := by
  classical
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  set X : ℝ → Matrix n n 𝕂 := fun s ↦ (principalSol T S a s).toRows₁ with hX
  have htκ := T.mem_kappa_of_lt ht hb htb
  have hker : ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0 := fun c hc ↦
    ker_subset_principalSol_of_isPosDefSymp hS ha hb hF ht hat htb c hc
  have hZ : IsConjoinedBasis T S (fun s ↦ fromRows (X s) ((principalSol T S a s).toRows₂)) := by
    have := (isNormalized_principalSol hS ha).left
    rwa [eq_fromRows (principalSol T S a)] at this
  have hμpos : 0 < T.μ t := lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
  refine posSemidef_of_re_nonneg (isHermitian_mul_pinv_mul_of_ker hS hZ htκ hμ hker)
    fun v ↦ ?_
  set M := X (T.σ t) with hM
  have hMM : M * M† * (T.μ t • B t) = T.μ t • B t :=
    mul_pinv_mul_of_ker_conjTranspose_subset (ker_conjTranspose_sigma_subset hS hZ htκ hker)
  set c := M† * (T.μ t • B t) * colOf v with hcdef
  have hc : M * c = T.μ t • (B t * colOf v) := by
    rw [hcdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, Matrix.smul_mul]
  have hXc : X t * c = T.μ t • (X t * M† * B t * colOf v) := by
    simp only [hcdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨x, x', u, hadm, hxa, hxb, hxt, hval⟩ :=
    exists_jump_principal hS ha hb ht hat htb hμ c (colOf v) hc
  have hq := quad_entry_eq (X t * M† * B t) (colOf v)
  simp only [colOf, Matrix.of_apply] at hq
  rw [← hq, Matrix.mul_assoc]
  by_cases h0 : X t * c = 0
  · rw [hXc, smul_eq_zero] at h0
    rcases h0 with h | h
    · exact absurd h hμ
    · simp only [colOf] at h; simp [h]
  · have hpos := hF x x' u hadm hxa hxb ⟨t, ht, hat, htb.le, by rw [hxt]; exact h0⟩
    rw [hval] at hpos
    change 0 < RCLike.re (((colOf v)ᴴ * (X t * c)) () ()) at hpos
    rw [hXc, Matrix.mul_smul, Matrix.smul_apply, RCLike.smul_re] at hpos
    exact (pos_of_mul_pos_right hpos hμpos.le).le

/-- **Theorem 7.43, (i) ⇒ (ii)** (Reid roundabout theorem, partial). Suppose (7.2) is dense
normal on `[a, s]` for every dense `s ∈ (a, b]`. If `ℱ` is positive definite on `[a, b]` and
the principal solution at `a` satisfies `X̂ X̂†(σ) B ≥ 0` at the right-dense points of `(a, b)`
(there `X̂(σ(t)) = X̂(t)`, so this is the Legendre-type condition `X̂ X̂† B ≥ 0`), then (7.2) is
disconjugate on `[a, b]`. At right-scattered points the positive semidefiniteness is proved. -/
theorem isDisconjugate_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hF : IsPosDefSymp T A B C D a b)
    (hN : ∀ s ∈ T, a < s → s ≤ b → T.IsDense s →
      IsDenseNormal T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a s)
    (hLeg : ∀ t ∈ T, a < t → t < b → T.σ t = t →
      ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a t).toRows₁ *
        ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a (T.σ t)).toRows₁)† *
        B t).PosSemidef) :
    IsDisconjugate T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b where
  isUnit_of_isDense t ht hat htb hd :=
    isUnit_principalSol_of_isPosDefSymp hS ha hb hF ht hat.le htb (hN t ht hat htb hd)
  ker_subset t ht hat htb c hc := ker_subset_principalSol_of_isPosDefSymp hS ha hb hF ht hat.le
    htb c hc
  posSemidef t ht hat htb := by
    simp only [toBlocks_fromBlocks₁₂]
    by_cases hμ : T.μ t = 0
    · exact hLeg t ht hat htb ((T.mu_eq_zero_iff t).mp hμ)
    · exact posSemidef_principalSol_of_isPosDefSymp hS ha hb hF ht hat.le htb hμ

end TimeScale.Symplectic
