/-
Copyright (c) 2026 TimeScales Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: TimeScales Contributors
-/
module

public import TimeScales.Symplectic.RoundaboutLegendre

/-!
# Reid's roundabout theorem: positivity gives a conjoined basis (Bohner & Peterson, Theorem 7.43)

The implication (i) ⇒ (iii) of Reid's roundabout theorem (Theorem 7.43): if the quadratic
functional `ℱ` of Definition 7.41 is positive definite on `[a, b]`, then (7.2) has a conjoined
basis `(X; U)` with `X` invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`. With
Picone's identity ((iii) ⇒ (i)) this gives (i) ⇔ (iii) (`reid_i_iff_iii`), and no normality
assumption is needed.

Hilscher (2001, Theorem 7) proves (ii) ⇒ (iii) by perturbing the principal solution to the
conjoined basis with `X(a) = ε I`, `U(a) = I`, using positivity results for functionals with
general boundary conditions whose proofs rest on the extended Picone identity with Moore–Penrose
inverses. Starting from (i) instead of (ii), we can avoid that identity:

* **Bilinear identity** (`deltaIntegral_sympBil`). The matrix `W = S* ℳ + ℳ S + μ S* ℳ S` is
  Hermitian for symplectic `S` (`isHermitian_symW`), and for a solution `ẑ` and an admissible `z`,
  `∫_a^b Re ẑ* W z = Re û* x |_a^b`.
* **Reachability** (`conjTranspose_mul_eq_zero_of_reach`). Let `Ž` be the principal solution at
  `b`. If `X̌(a)* η = 0`, then every admissible `z` with `x(b) = 0` has `η* x(a) = 0`. Indeed, by
  the Wronskian identity the principal solution at `a` times `η` vanishes at `b`, hence on `[a, b]`
  since `ℱ > 0`, and the bilinear identity then gives `η* x(a) = 0`.
* **Free left end** (`exists_isPosDefSympEps`). Write `x(a) = X̌(a) c` and subtract `Ž c`. Then
  `ℱ(z) = ℱ(z - Ž c) + ℱ(Ž c) ≥ -K |x(a)|²`, so `ℱ(z) + |x(a)|² / ε > 0` for small `ε`.
* **The perturbed basis** (`exists_conjoinedBasis_of_isPosDefSymp`). For the conjoined basis with
  `X(a) = ε I`, `U(a) = I`, cutting off `X c` at a zero of `X(t) c` gives value `0` for the
  perturbed functional, so `X` is invertible on `[a, b]`. The jump construction
  (`exists_jump_solution`) gives `X (X^σ)⁻¹ B ≥ 0` at right-scattered points, and the Legendre
  condition (`posSemidef_B_of_isPosDefSymp`) gives `B ≥ 0` at right-dense points.

## Main results

* `TimeScale.Symplectic.deltaIntegral_sympBil`
* `TimeScale.Symplectic.conjTranspose_mul_eq_zero_of_reach`
* `TimeScale.Symplectic.exists_isPosDefSympEps`
* `TimeScale.Symplectic.exists_conjoinedBasis_of_isPosDefSymp`: Theorem 7.43, (i) ⇒ (iii)
* `TimeScale.Symplectic.reid_i_iff_iii`: Theorem 7.43, (i) ⇔ (iii)
-/

@[expose] public section

open Set Filter Topology Matrix MeasureTheory
open scoped ComplexOrder

namespace TimeScale.Symplectic

open TimeScale TimeScale.Systems

variable {𝕂 : Type*} [RCLike 𝕂] {n : Type*} [Fintype n] [DecidableEq n] {T : TimeScale}
variable {A B C D : ℝ → Matrix n n 𝕂}

/-! ### The bilinear form of `ℱ` -/

section Bilinear

omit [Fintype n] in
theorem Mmat_conjTranspose : (Mmat n 𝕂)ᴴ = Mmat n 𝕂 + Jmat n 𝕂 := by
  simp only [Mmat, Jmat, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_one,
    fromBlocks_add, zero_add, add_zero, add_neg_cancel]

/-- For a symplectic `S`, the matrix `S* ℳ + ℳ S + μ S* ℳ S` is Hermitian. -/
theorem isHermitian_symW {μ : ℝ} {S : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (hS : IsSymplecticWrt μ S) :
    (symW μ S).IsHermitian := by
  have h : Sᴴ * Jmat n 𝕂 + Jmat n 𝕂 * S + μ • (Sᴴ * Jmat n 𝕂 * S) = 0 := hS
  rw [IsHermitian, symW]
  simp only [conjTranspose_add, conjTranspose_mul, conjTranspose_smul, star_trivial,
    conjTranspose_conjTranspose, Mmat_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    smul_add, Matrix.mul_assoc]
  rw [← sub_eq_zero, ← h]
  simp only [Matrix.mul_assoc]
  abel

/-- In block form, `(xh; uh)* (S* ℳ + ℳ S + μ S* ℳ S) (x; u) =
uh* (A x + B u) + (C xh + D uh)* (x + μ (A x + B u))`. -/
theorem fromRows_conjTranspose_symW_mul' {m : Type*} (μ : ℝ) (A B C D : Matrix n n 𝕂)
    (xh uh x u : Matrix n m 𝕂) :
    (fromRows xh uh)ᴴ * symW μ (fromBlocks A B C D) * fromRows x u =
      uhᴴ * (A * x + B * u) + (C * xh + D * uh)ᴴ * (x + μ • (A * x + B * u)) := by
  simp only [symW, Mmat, fromBlocks_conjTranspose, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromBlocks_multiply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    fromCols_mul_fromBlocks, fromCols_mul_fromRows, fromBlocks_add,
    fromBlocks_smul, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero,
    zero_add, conjTranspose_add, conjTranspose_mul, Matrix.mul_assoc, smul_add]
  abel

variable (T) in
/-- The bilinear form `Re zh* (S* ℳ + ℳ S + μ S* ℳ S) z` behind `ℱ`. -/
noncomputable def sympBil (S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂) (xh uh x u : ℝ → Matrix n Unit 𝕂)
    (t : ℝ) : ℝ :=
  RCLike.re (((fromRows (xh t) (uh t))ᴴ * symW (T.μ t) (S t) * fromRows (x t) (u t)) () ())

omit [DecidableEq n] in
theorem re_bil_comm {W : Matrix (n ⊕ n) (n ⊕ n) 𝕂} (hW : W.IsHermitian)
    (y z : Matrix (n ⊕ n) Unit 𝕂) :
    RCLike.re ((yᴴ * W * z) () ()) = RCLike.re ((zᴴ * W * y) () ()) := by
  have : yᴴ * W * z = (zᴴ * W * y)ᴴ := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hW.eq,
      Matrix.mul_assoc]
  rw [this, conjTranspose_apply, RCLike.star_def, RCLike.conj_re]

/-- Expanding the integrand of `ℱ` at a sum, where `S` is symplectic. -/
theorem sympIntegrand_add (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {t : ℝ} (ht : t ∈ T.kappa) (x u xh uh : ℝ → Matrix n Unit 𝕂) :
    sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) (fun s ↦ x s + xh s)
      (fun s ↦ u s + uh s) t =
      sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u t +
      sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) xh uh t +
      2 * sympBil T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) xh uh x u t := by
  set W := symW (T.μ t) (fromBlocks (A t) (B t) (C t) (D t))
  have hW : W.IsHermitian := isHermitian_symW (hS.symplectic t ht)
  set z := fromRows (x t) (u t)
  set zh := fromRows (xh t) (uh t)
  have hsum : fromRows (x t + xh t) (u t + uh t) = z + zh := by
    ext (i | i) j <;> simp [z, zh]
  have hsw : RCLike.re ((zᴴ * W * zh) () ()) = RCLike.re ((zhᴴ * W * z) () ()) := by
    have : zᴴ * W * zh = (zhᴴ * W * z)ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hW.eq,
        Matrix.mul_assoc]
    rw [this, conjTranspose_apply, RCLike.star_def, RCLike.conj_re]
  simp only [sympIntegrand, sympBil]
  change RCLike.re (((fromRows (x t + xh t) (u t + uh t))ᴴ * W *
    fromRows (x t + xh t) (u t + uh t)) () ()) = _
  rw [hsum]
  simp only [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_apply, map_add]
  change _ = RCLike.re ((zᴴ * W * z) () ()) + RCLike.re ((zhᴴ * W * zh) () ()) +
    2 * RCLike.re ((zhᴴ * W * z) () ())
  rw [hsw]; ring

/-- **The bilinear identity.** If `ẑ = (x̂; û)` solves (7.2) and `z = (x; u)` is admissible on
`[a, b]`, then `∫_a^b Re ẑ* (S* ℳ + ℳ S + μ S* ℳ S) z Δt = Re û* x |_a^b`. -/
theorem deltaIntegral_sympBil
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {xh uh : ℝ → Matrix n Unit 𝕂}
    (hz : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (xh t) (uh t)))
    {a b : ℝ} {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) :
    IntegrableOn (sympBil T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) xh uh x u) (Ico a b)
      T.deltaMeasure ∧
    T.deltaIntegral (sympBil T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) xh uh x u) a b =
      RCLike.re (((uh b)ᴴ * x b) () ()) - RCLike.re (((uh a)ᴴ * x a) () ()) := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, hrel⟩ := hadm
  have hI : ∀ k ≤ N, a ≤ τ k ∧ τ k ≤ b := fun k hk ↦
    ⟨h0 ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩
  have hsol := isMSolution_fromRows_iff.mp hz
  have hxc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have huc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
  have hZr := IsRdContinuous.of_continuousOn hz.continuousOn
  have hW : T.IsRdContinuous (fun t ↦ symW (T.μ t) (S t)) := by
    have hSr := hS.rdContinuous
    exact ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).add
      ((isRdContinuous_const T _).matrix_mul hSr)).add (T.isRdContinuous_mu.smul
        ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).matrix_mul hSr))
  have hpiece : ∀ i < N,
      IntegrableOn (sympBil T S xh uh x u) (Ico (τ i) (τ (i + 1))) T.deltaMeasure ∧
      T.deltaIntegral (sympBil T S xh uh x u) (τ i) (τ (i + 1)) =
        RCLike.re (((uh (τ (i + 1)))ᴴ * x (τ (i + 1))) () ()) -
          RCLike.re (((uh (τ i))ᴴ * x (τ i)) () ()) := by
    intro i hi
    obtain ⟨hv'r, hd, hwr, hxv, hxw⟩ := hp i hi
    have hs := hT i hi.le
    have he := hT (i + 1) hi
    have hse := hmono i hi
    have hvc := continuousOn_of_hasMDerivAt_kappa hd
    have hvr := IsRdContinuous.of_continuousOn hvc
    set g : ℝ → ℝ := fun r ↦ RCLike.re (((fromRows (xh r) (uh r))ᴴ * symW (T.μ r) (S r) *
      fromRows (v i r) (w i r)) () ()) with hg
    have hgr : T.IsRdContinuous g :=
      ((hZr.conjTranspose'.matrix_mul hW).matrix_mul (isRdContinuous_fromRows hvr hwr)).reEntry
    have hrel' : ∀ r ∈ T, τ i ≤ r → r < τ (i + 1) → v' i r = A r * v i r + B r * w i r := by
      intro r hr h1 h2
      obtain ⟨e1, e2⟩ := hxw r hr h1 h2
      rw [← e1, ← e2, ← hxv r hr h1 h2.le]
      exact hrel r hr ((hI i hi.le).1.trans h1) (h2.trans_le (hI (i + 1) hi).2)
    have hFTC : T.deltaIntegral g (τ i) (τ (i + 1)) =
        RCLike.re (((uh (τ (i + 1)))ᴴ * v i (τ (i + 1))) () ()) -
          RCLike.re (((uh (τ i))ᴴ * v i (τ i)) () ()) := by
      refine SelfAdjoint.deltaIntegral_eq_sub_of_hasDeltaDerivAt_Ico
        (F := fun r ↦ RCLike.re (((uh r)ᴴ * v i r) () ())) hgr hs he hse ?_ ?_
      · intro r hr h1 h2
        have hκ := T.mem_kappa_of_lt hr he h2
        have hd' := ((hsol r hκ).2.conjTranspose).mul (hd r hκ) hr
        convert HasMDerivAt.re_entry hd' using 1
        rw [hg]
        dsimp only
        rw [(hsol r hκ).2.sigma hr, hrel' r hr h1 h2, fromRows_conjTranspose_symW_mul']
        simp only [conjTranspose_add, conjTranspose_smul, star_trivial, Matrix.add_mul,
          Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_apply, map_add, smul_add]
        ring
      · exact continuous_reEntry.continuousAt.comp_continuousWithinAt
          ((huc _ he).conjTranspose'.matrix_mul' (hvc _ he))
    obtain ⟨iF, eF⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := sympBil T S xh uh x u) hs he
      hse hgr measure_empty (fun r hr h1 h2 _ ↦ by
        simp only [sympBil, g]
        rw [hxv r hr h1 h2.le, (hxw r hr h1 h2).2])
    refine ⟨iF, ?_⟩
    rw [eF, hFTC, hxv _ he hse le_rfl, hxv _ hs le_rfl hse]
  have hall := deltaIntegral_telescope (g := sympBil T S xh uh x u)
    (G := fun t ↦ RCLike.re (((uh t)ᴴ * x t) () ())) hmono hpiece
  rw [h0, hN] at hall
  exact hall

end Bilinear

/-! ### Admissible pairs: subtracting solutions, integrability, `x ≡ 0` -/

section Admissible

/-- Subtracting a solution from an admissible pair keeps it admissible. -/
theorem IsAdmissibleSymp.sub_sol {a b : ℝ} {x x' u xh uh : ℝ → Matrix n Unit 𝕂}
    (h : IsAdmissibleSymp T A B a b x x' u)
    (hz : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (xh t) (uh t)))
    (hA : T.IsRdContinuous A) (hB : T.IsRdContinuous B) :
    IsAdmissibleSymp T A B a b (fun t ↦ x t - xh t) (fun t ↦ x' t - (A t * xh t + B t * uh t))
      (fun t ↦ u t - uh t) := by
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, hrel⟩ := h
  have hsol := isMSolution_fromRows_iff.mp hz
  have hxc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).1)
  have huc := continuousOn_of_hasMDerivAt_kappa (fun s hs ↦ (hsol s hs).2)
  have hxr := IsRdContinuous.of_continuousOn hxc
  have hur := IsRdContinuous.of_continuousOn huc
  refine ⟨⟨N, τ, fun i t ↦ v i t - xh t, fun i t ↦ v' i t - (A t * xh t + B t * uh t),
    fun i t ↦ w i t - uh t, h0, hN, hT, hmono, fun i hi ↦ ?_⟩, fun t ht h1 h2 ↦ ?_⟩
  · obtain ⟨hv'r, hd, hwr, hxv, hxw⟩ := hp i hi
    refine ⟨hv'r.sub ((hA.matrix_mul hxr).add (hB.matrix_mul hur)),
      fun t ht ↦ (hd t ht).sub (hsol t ht).1, hwr.sub hur, fun t ht h1 h2 ↦ ?_,
      fun t ht h1 h2 ↦ ?_⟩
    · simp only [hxv t ht h1 h2]
    · simp only [(hxw t ht h1 h2).1, (hxw t ht h1 h2).2, and_self]
  · simp only [hrel t ht h1 h2, Matrix.mul_sub]; abel

/-- The integrand of `ℱ` is integrable for admissible pairs. -/
theorem IsAdmissibleSymp.integrableOn
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    {a b : ℝ} {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) :
    IntegrableOn (sympIntegrand T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) x u) (Ico a b)
      T.deltaMeasure := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, -⟩ := hadm
  have hW : T.IsRdContinuous (fun t ↦ symW (T.μ t) (S t)) := by
    have hSr := hS.rdContinuous
    exact ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).add
      ((isRdContinuous_const T _).matrix_mul hSr)).add (T.isRdContinuous_mu.smul
        ((hSr.conjTranspose'.matrix_mul (isRdContinuous_const T _)).matrix_mul hSr))
  have h := integrableOn_partition (g := sympIntegrand T S x u) hmono fun i hi ↦ by
    obtain ⟨-, hd, hwr, hxv, hxw⟩ := hp i hi
    have hvr := IsRdContinuous.of_continuousOn (continuousOn_of_hasMDerivAt_kappa hd)
    have hzr := isRdContinuous_fromRows hvr hwr
    exact (SelfAdjoint.deltaIntegral_congr_Ico_ae (f := sympIntegrand T S x u)
      (hT i hi.le) (hT (i + 1) hi) (hmono i hi)
      ((hzr.conjTranspose'.matrix_mul hW).matrix_mul hzr).reEntry measure_empty
      (fun r hr h1 h2 _ ↦ by
        simp only [sympIntegrand]
        rw [hxv r hr h1 h2.le, (hxw r hr h1 h2).2])).1
  rwa [h0, hN] at h

/-- An admissible pair with `x ≡ 0` on `[a, b]` has `ℱ = 0`. -/
theorem IsAdmissibleSymp.sympFunctional_eq_zero
    {a b : ℝ} {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u)
    (hx : ∀ t ∈ T, a ≤ t → t ≤ b → x t = 0) :
    sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u = 0 := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨⟨N, τ, v, v', w, h0, hN, hT, hmono, hp⟩, hrel⟩ := hadm
  have hI : ∀ k ≤ N, a ≤ τ k ∧ τ k ≤ b := fun k hk ↦
    ⟨h0 ▸ mono_of_step hmono (Nat.zero_le k) hk, hN ▸ mono_of_step hmono hk le_rfl⟩
  have hall := deltaIntegral_telescope (g := sympIntegrand T S x u) (G := fun _ ↦ 0) hmono
    fun i hi ↦ by
      obtain ⟨-, hd, -, hxv, hxw⟩ := hp i hi
      have hs := hT i hi.le
      have he := hT (i + 1) hi
      have h0' : ∀ r ∈ T, τ i ≤ r → r < τ (i + 1) → sympIntegrand T S x u r = 0 := by
        intro r hr h1 h2
        have hxr : x r = 0 := hx r hr ((hI i hi.le).1.trans h1) (h2.le.trans (hI (i + 1) hi).2)
        have hv0 : v' i r = 0 := (hd r (T.mem_kappa_of_lt hr he h2)).eq_zero_of_eq_zero_right hr
          he h2 fun s hs h1' h2' ↦ by
            rw [← hxv s hs (h1.trans h1') h2']
            exact hx s hs ((hI i hi.le).1.trans (h1.trans h1')) (h2'.trans (hI (i + 1) hi).2)
        have hBu : B r * u r = 0 := by
          have := hrel r hr ((hI i hi.le).1.trans h1) (h2.trans_le (hI (i + 1) hi).2)
          rw [(hxw r hr h1 h2).1, hv0, hxr, Matrix.mul_zero, zero_add] at this
          exact this.symm
        simp only [sympIntegrand, S, fromRows_conjTranspose_symW_mul, hxr, hBu, Matrix.mul_zero,
          add_zero, zero_add, smul_zero, Matrix.add_apply, Matrix.zero_apply, map_zero]
      obtain ⟨i1, e1⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae (f := sympIntegrand T S x u)
        (g := fun _ ↦ (0 : ℝ)) hs he (hmono i hi) (isRdContinuous_const T _) measure_empty
        (fun r hr h1 h2 _ ↦ h0' r hr h1 h2)
      exact ⟨i1, by rw [e1, deltaIntegral_zero' _ _ (hmono i hi)]; ring⟩
  rw [h0, hN] at hall
  simpa [sympFunctional] using hall.2

end Admissible

/-! ### Reachable values `x(a)` when `x(b) = 0` -/

section Reach

variable {a b : ℝ}

/-- **Reachability.** If `ℱ > 0`, `Ž` is the principal solution at `b` and `X̌(a)* η = 0`, then
every admissible `z` with `x(b) = 0` has `Re η* x(a) = 0`. The solution `ẑ = Ẑ η` (principal at
`a`) has `x̂(b) = 0` by the Wronskian identity, hence `x̂ ≡ 0`, and the bilinear identity gives
`Re η* x(a) = ∫ Re ẑ* W z = 0`. -/
theorem re_conjTranspose_mul_eq_zero_of_reach
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hF : IsPosDefSymp T A B C D a b)
    {η : Matrix n Unit 𝕂}
    (hη : ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) b a).toRows₁)ᴴ * η = 0)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) (hxb : x b = 0) :
    RCLike.re ((ηᴴ * x a) () ()) = 0 := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  set Xa : ℝ → Matrix n n 𝕂 := fun s ↦ (principalSol T S a s).toRows₁ with hXa
  set Ua : ℝ → Matrix n n 𝕂 := fun s ↦ (principalSol T S a s).toRows₂ with hUa
  have hy := isMSolution_principalSol_mul hS ha η
  obtain ⟨hXa0, hUa0⟩ := principalSol_toRows_self hS ha
  obtain ⟨hXb0, hUb0⟩ := principalSol_toRows_self hS hb
  -- `x̂(b) = 0` by the Wronskian identity with the principal solution at `b`
  have hW := wronskian_eq hS hy (isMSolution_principalSol hS hb) ha hb
  rw [← fromRows_toRows (principalSol T S b a), ← fromRows_toRows (principalSol T S b b),
    fromRows_conjTranspose_mul_Jmat_mul, fromRows_conjTranspose_mul_Jmat_mul] at hW
  have hyb : Xa b * η = 0 := by
    have h1 : ((Xa a * η)ᴴ * (principalSol T S b a).toRows₂ -
        (Ua a * η)ᴴ * (principalSol T S b a).toRows₁) = 0 := by
      have hXa' : Xa a = 0 := hXa0
      have hUa' : Ua a = -1 := hUa0
      rw [hXa', hUa', Matrix.zero_mul, conjTranspose_zero, Matrix.zero_mul, zero_sub,
        Matrix.neg_mul, Matrix.one_mul, conjTranspose_neg, Matrix.neg_mul, neg_neg]
      rw [← conjTranspose_conjTranspose ((principalSol T S b a).toRows₁), ← conjTranspose_mul,
        hη, conjTranspose_zero]
    change (Xa a * η)ᴴ * (principalSol T S b a).toRows₂ -
      (Ua a * η)ᴴ * (principalSol T S b a).toRows₁ = (Xa b * η)ᴴ * (principalSol T S b b).toRows₂ -
      (Ua b * η)ᴴ * (principalSol T S b b).toRows₁ at hW
    rw [h1, hXb0, hUb0, Matrix.mul_zero, sub_zero, Matrix.mul_neg, Matrix.mul_one,
      eq_comm, neg_eq_zero] at hW
    rw [← conjTranspose_conjTranspose (Xa b * η), hW, conjTranspose_zero]
  -- hence `x̂ ≡ 0` on `[a, b]`
  obtain ⟨x'', hcut, hval⟩ := exists_cutoff_solution hS hy ha hb hb hab le_rfl hyb
  have hXa' : Xa a = 0 := hXa0
  have h0 := hF.eq_zero_of_eq_zero hcut (by split_ifs <;> simp [hXa0])
    (by simp) (by rw [hval]; simp [hXa0])
  have hy0 : ∀ r ∈ T, a ≤ r → r ≤ b → Xa r * η = 0 := fun r hr h1 h2 ↦ by
    rcases h2.lt_or_eq with h2 | rfl
    · simpa [h2] using h0 r hr h1 h2.le
    · exact hyb
  -- the bilinear identity
  obtain ⟨-, hBI⟩ := deltaIntegral_sympBil hS hy hadm
  have hsol := isMSolution_fromRows_iff.mp hy
  obtain ⟨-, e0⟩ := SelfAdjoint.deltaIntegral_congr_Ico_ae
    (f := sympBil T S (fun t ↦ Xa t * η) (fun t ↦ Ua t * η) x u) (g := fun _ ↦ (0 : ℝ))
    ha hb hab (isRdContinuous_const T _) measure_empty (fun r hr h1 h2 _ ↦ by
      have hκ := T.mem_kappa_of_lt hr hb h2
      have hBu : B r * (Ua r * η) = 0 := by
        have hd := (hsol r hκ).1.eq_zero_of_eq_zero_right hr hb h2
          fun s hs h1' h2' ↦ hy0 s hs (h1.trans h1') h2'
        rwa [hy0 r hr h1 h2.le, Matrix.mul_zero, zero_add] at hd
      simp only [sympBil]
      rw [re_bil_comm (isHermitian_symW (hS.symplectic r hκ)), hSdef]
      dsimp only
      rw [fromRows_conjTranspose_symW_mul', hy0 r hr h1 h2.le, hBu]
      simp)
  rw [e0, deltaIntegral_zero' _ _ hab, hxb] at hBI
  simp only [hUa0, Matrix.neg_mul, Matrix.one_mul, conjTranspose_neg, Matrix.mul_zero,
    Matrix.zero_apply, map_zero, zero_sub, Matrix.neg_apply, map_neg, neg_neg] at hBI
  exact hBI.symm

/-- The complex form of `re_conjTranspose_mul_eq_zero_of_reach`: `η* x(a) = 0`. -/
theorem conjTranspose_mul_eq_zero_of_reach
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hF : IsPosDefSymp T A B C D a b)
    {η : Matrix n Unit 𝕂}
    (hη : ((principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) b a).toRows₁)ᴴ * η = 0)
    {x x' u : ℝ → Matrix n Unit 𝕂} (hadm : IsAdmissibleSymp T A B a b x x' u) (hxb : x b = 0) :
    ηᴴ * x a = 0 := by
  set s := (ηᴴ * x a) () ()
  have h := re_conjTranspose_mul_eq_zero_of_reach hS ha hb hab hF (η := s • η)
    (by rw [Matrix.mul_smul, hη, smul_zero]) hadm hxb
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RCLike.star_def,
    RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re] at h
  have hs : s = 0 := by simpa using h
  ext i j
  cases i; cases j
  exact hs

end Reach

/-! ### The perturbed functional -/

section Eps

variable {a b : ℝ}

omit [DecidableEq n] in
theorem col_entry_eq_dotProduct (y z : Matrix n Unit 𝕂) :
    (yᴴ * z) () () = star (vecOf y) ⬝ᵥ vecOf z := by
  simp [Matrix.mul_apply, dotProduct, vecOf]

omit [DecidableEq n] in
theorem re_col_self_nonneg (y : Matrix n Unit 𝕂) : 0 ≤ RCLike.re ((yᴴ * y) () ()) := by
  rw [col_entry_eq_dotProduct]
  exact RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg _) |>.1

/-- `2 Re (N ξ)* ξ ≤ (1 + |Re tr N* N|) |ξ|²`. -/
theorem two_re_mul_le (N : Matrix n n 𝕂) (ξ : Matrix n Unit 𝕂) :
    2 * RCLike.re (((N * ξ)ᴴ * ξ) () ()) ≤
      (1 + |RCLike.re (trace (Nᴴ * N))|) * RCLike.re ((ξᴴ * ξ) () ()) := by
  have h0 := re_col_self_nonneg (ξ - N * ξ)
  have hc : RCLike.re ((ξᴴ * (N * ξ)) () ()) = RCLike.re (((N * ξ)ᴴ * ξ) () ()) := by
    rw [← RCLike.conj_re, ← RCLike.star_def, ← conjTranspose_apply, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hN : RCLike.re (((N * ξ)ᴴ * (N * ξ)) () ()) ≤
      RCLike.re (trace (Nᴴ * N)) * RCLike.re ((ξᴴ * ξ) () ()) := by
    have := (posSemidef_conjTranspose_mul_self N).re_dotProduct_le_trace (vecOf ξ)
    rw [col_entry_eq_dotProduct, col_entry_eq_dotProduct, vecOf_mul, star_mulVec,
      ← dotProduct_mulVec]
    rw [← mulVec_mulVec] at this
    simpa [vecOf] using this
  have hξ := re_col_self_nonneg ξ
  simp only [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_apply,
    map_sub] at h0
  nlinarith [le_abs_self (RCLike.re (trace (Nᴴ * N)))]

variable (T) in
/-- The perturbed functional `ℱ(z) + |x(a)|² / ε` is positive for admissible `z` with
`x(b) = 0` and `x ≢ 0` (the functional `F` in the proof of Hilscher's Theorem 7). -/
def IsPosDefSympEps (A B C D : ℝ → Matrix n n 𝕂) (a b ε : ℝ) : Prop :=
  ∀ x x' u, IsAdmissibleSymp T A B a b x x' u → x b = 0 →
    (∃ t ∈ T, a ≤ t ∧ t ≤ b ∧ x t ≠ 0) →
    0 < sympFunctional T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) a b x u +
      ε⁻¹ * RCLike.re (((x a)ᴴ * x a) () ())

/-- **Positivity with a free left end.** If `ℱ > 0`, then `ℱ(z) + |x(a)|² / ε > 0` for small
`ε > 0`. Write `x(a) = X̌(a) c` (reachability) with `Ž` the principal solution at `b` and
subtract `Ž c`: by the bilinear identity `ℱ(z) = ℱ(z - Ž c) + ℱ(Ž c)`, the first term is `≥ 0`
and the second is `≥ -K |x(a)|²`. -/
theorem exists_isPosDefSympEps
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hF : IsPosDefSymp T A B C D a b) :
    ∃ ε > 0, IsPosDefSympEps T A B C D a b ε := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨hA, hB, -, -⟩ := isRdContinuous_toBlocks hS.rdContinuous
  set M := (principalSol T S b a).toRows₁ with hM
  set N := (principalSol T S b a).toRows₂ * M† with hN
  set K := (1 + |RCLike.re (trace (Nᴴ * N))|) / 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨(K + 1)⁻¹, by positivity, fun x x' u hadm hxb hne ↦ ?_⟩
  rw [inv_inv]
  set ξ := x a with hξ
  -- reachability: `ξ = M M† ξ`
  have hreach : M * (M† * ξ) = ξ := by
    set η := ξ - M * (M† * ξ) with hη
    have hMη : Mᴴ * η = 0 := by
      rw [hη, Matrix.mul_sub, ← Matrix.mul_assoc Mᴴ M, ← Matrix.mul_assoc, Matrix.mul_assoc Mᴴ,
        conjTranspose_mul_mul_pinv, sub_self]
    have h1 := conjTranspose_mul_eq_zero_of_reach hS ha hb hab hF hMη hadm hxb
    have h2 : ηᴴ * η = 0 := by
      conv_lhs => rw [hη]
      rw [Matrix.mul_sub, h1, ← Matrix.mul_assoc, ← conjTranspose_conjTranspose M,
        ← conjTranspose_mul, conjTranspose_conjTranspose, hMη, conjTranspose_zero,
        Matrix.zero_mul, sub_zero]
    have := conjTranspose_mul_self_eq_zero.mp h2
    rw [hη, sub_eq_zero] at this
    exact this.symm
  -- the solution `ẑ = Ž c`
  set c := M† * ξ with hc
  have hy := isMSolution_principalSol_mul hS hb c
  set xh : ℝ → Matrix n Unit 𝕂 := fun t ↦ (principalSol T S b t).toRows₁ * c with hxh
  set uh : ℝ → Matrix n Unit 𝕂 := fun t ↦ (principalSol T S b t).toRows₂ * c with huh
  obtain ⟨hXb0, -⟩ := principalSol_toRows_self hS hb
  have hxha : xh a = ξ := hreach
  have hxhb : xh b = 0 := by
    change (principalSol T S b b).toRows₁ * c = 0
    rw [show (principalSol T S b b).toRows₁ = 0 from hXb0, Matrix.zero_mul]
  have hadm₁ := hadm.sub_sol hy hA hB
  set x₁ : ℝ → Matrix n Unit 𝕂 := fun t ↦ x t - xh t with hx₁
  set u₁ : ℝ → Matrix n Unit 𝕂 := fun t ↦ u t - uh t with hu₁
  have hx₁a : x₁ a = 0 := by simp [x₁, hxha, ξ]
  have hx₁b : x₁ b = 0 := by simp [x₁, hxhb, hxb]
  -- splitting `ℱ(z)`
  have hsplit : ∀ r ∈ T, a ≤ r → r < b → sympIntegrand T S x u r =
      sympIntegrand T S x₁ u₁ r + sympIntegrand T S xh uh r + 2 * sympBil T S xh uh x₁ u₁ r := by
    intro r hr _ h2
    have h := sympIntegrand_add hS (T.mem_kappa_of_lt hr hb h2) x₁ u₁ xh uh
    have ex : (fun s ↦ x₁ s + xh s) = x := funext fun s ↦ sub_add_cancel _ _
    have eu : (fun s ↦ u₁ s + uh s) = u := funext fun s ↦ sub_add_cancel _ _
    rw [ex, eu] at h
    exact h
  have i1 := hadm₁.integrableOn hS
  obtain ⟨hIh, hFh⟩ := deltaIntegral_sympIntegrand_of_isMSolution hS hy ha hb hab
  have i2 := hIh.integrableOn_Ico ha hb
  obtain ⟨i3, hBI⟩ := deltaIntegral_sympBil hS hy hadm₁
  rw [hx₁a, hx₁b] at hBI
  simp only [Matrix.mul_zero, Matrix.zero_apply, map_zero, sub_zero] at hBI
  have hFz : sympFunctional T S a b x u =
      sympFunctional T S a b x₁ u₁ - RCLike.re (((uh a)ᴴ * ξ) () ()) := by
    simp only [sympFunctional]
    rw [T.deltaIntegral_of_le _ hab, T.deltaIntegral_of_le _ hab]
    rw [setIntegral_congr_ae measurableSet_Ico (g := fun r ↦ sympIntegrand T S x₁ u₁ r +
      sympIntegrand T S xh uh r + 2 * sympBil T S xh uh x₁ u₁ r) (by
        filter_upwards [T.ae_mem_deltaMeasure] with r hr hrI
        exact hsplit r hr hrI.1 hrI.2)]
    have e1 := integral_add (μ := T.deltaMeasure.restrict (Ico a b)) (i1.add i2)
      (i3.const_mul 2)
    have e2 := integral_add (μ := T.deltaMeasure.restrict (Ico a b)) i1 i2
    simp only [Pi.add_apply] at e1 e2
    rw [e1, e2, integral_const_mul, ← T.deltaIntegral_of_le _ hab, ← T.deltaIntegral_of_le _ hab,
      ← T.deltaIntegral_of_le _ hab, hBI, hFh]
    have hxha' : (principalSol T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)) b a).toRows₁ * c =
      ξ := hxha
    simp only [hXb0, hxha', Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_apply, map_zero,
      zero_sub, mul_zero, add_zero]
    rfl
  -- `ℱ(z - ẑ) ≥ 0`
  have hF₁ : 0 ≤ sympFunctional T S a b x₁ u₁ := by
    by_cases h : ∃ t ∈ T, a ≤ t ∧ t ≤ b ∧ x₁ t ≠ 0
    · exact (hF _ _ _ hadm₁ hx₁a hx₁b h).le
    · push Not at h
      exact (hadm₁.sympFunctional_eq_zero h).ge
  -- the bound on `ℱ(ẑ)`
  have huha : uh a = N * ξ := by simp only [uh, N, c, Matrix.mul_assoc]
  have hbound := two_re_mul_le N ξ
  rw [← huha] at hbound
  have hξ0 := re_col_self_nonneg ξ
  rw [hFz]
  rcases hξ0.lt_or_eq with hpos | hzero
  · nlinarith
  · -- `ξ = 0`: then `ẑ = 0` and `x₁ = x`
    have hξz : ξ = 0 := by
      rw [col_entry_eq_dotProduct] at hzero
      have hnn := RCLike.nonneg_iff.mp (dotProduct_star_self_nonneg (vecOf ξ))
      have h0 : star (vecOf ξ) ⬝ᵥ vecOf ξ = 0 :=
        RCLike.ext (by simpa using hzero.symm) (by simpa using hnn.2)
      exact vecOf_eq_zero_iff.mp (dotProduct_star_self_eq_zero.mp h0)
    have hc0 : c = 0 := by simp [c, hξz]
    have hx₁x : x₁ = x := funext fun t ↦ by simp [x₁, xh, hc0]
    have hu₁u : u₁ = u := funext fun t ↦ by simp [u₁, uh, hc0]
    have hpos := hF _ _ _ hadm₁ hx₁a hx₁b (hx₁x ▸ hne)
    rw [← hzero]
    simp only [hξz, Matrix.mul_zero, Matrix.zero_apply, map_zero, sub_zero,
      mul_zero, add_zero] at hpos ⊢
    exact hpos

end Eps

/-! ### The perturbed conjoined basis and (i) ⇒ (iii) -/

section Basis

variable {a b : ℝ}

omit [DecidableEq n] in
theorem IsMSolution.fromRows_mul_col {X U : ℝ → Matrix n n 𝕂}
    (hZ : IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t))) (c : Matrix n Unit 𝕂) :
    IsMSolution T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t * c) (U t * c)) := by
  intro t ht
  have h := (hZ t ht).mul_const c (T.kappa_subset ht)
  simp only [← fromRows_mul, Matrix.mul_assoc] at h ⊢
  exact h

/-- The conjoined basis with `X(a) = ε I`, `U(a) = I`. -/
theorem exists_conjoinedBasis_eps
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))) (ha : a ∈ T)
    (ε : ℝ) :
    ∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)) ∧ X a = (ε : 𝕂) • 1 ∧ U a = 1 := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨⟨Z, hZ, hZa⟩, -⟩ :=
    hS.existsUnique_mSolution ha (fromRows ((ε : 𝕂) • (1 : Matrix n n 𝕂)) 1)
  obtain ⟨⟨Z', hZ', hZ'a⟩, -⟩ := hS.existsUnique_mSolution ha
    (fromRows (-1 : Matrix n n 𝕂) 0)
  have hZr : (fun t ↦ fromRows (Z t).toRows₁ (Z t).toRows₂) = Z := (eq_fromRows Z).symm
  refine ⟨fun t ↦ (Z t).toRows₁, fun t ↦ (Z t).toRows₂, ?_, by simp [hZa], by simp [hZa]⟩
  rw [hZr]
  refine ⟨⟨hZ, fun t ht ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [← wronskian_eq hS hZ hZ ha ht, hZa, fromRows_conjTranspose_mul_Jmat_mul]
    simp [conjTranspose_smul]
  · refine rank_eq_card_of_mul_eq_one (Z' := Z' t) ?_
    rw [← wronskian_eq hS hZ hZ' ha ht, hZa, hZ'a, fromRows_conjTranspose_mul_Jmat_mul]
    simp

/-- **Theorem 7.43, (i) ⇒ (iii).** If `ℱ > 0` on `[a, b]`, then (7.2) has a conjoined basis
`(X; U)` with `X` invertible on `[a, b]` and `X (X^σ)⁻¹ B ≥ 0` on `[a, b)`: for small `ε > 0`,
the one with `X(a) = ε I`, `U(a) = I` (Hilscher, Theorems 6 and 7). -/
theorem exists_conjoinedBasis_of_isPosDefSymp
    (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) (hF : IsPosDefSymp T A B C D a b) :
    ∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
      (fun t ↦ fromRows (X t) (U t)) ∧ HasNoFocalPointsIcc T B X a b := by
  set S : ℝ → Matrix (n ⊕ n) (n ⊕ n) 𝕂 := fun t ↦ fromBlocks (A t) (B t) (C t) (D t) with hSdef
  obtain ⟨ε, hε, hFε⟩ := exists_isPosDefSympEps hS ha hb hab hF
  obtain ⟨X, U, hZ, hXa, hUa⟩ := exists_conjoinedBasis_eps hS ha ε
  have hzc := IsMSolution.fromRows_mul_col hZ.isMSolution
  -- `|ε c|² / ε = ε |c|²`
  have hεc : ∀ c : Matrix n Unit 𝕂, ε⁻¹ * RCLike.re (((X a * c)ᴴ * (X a * c)) () ()) =
      RCLike.re (((U a * c)ᴴ * (X a * c)) () ()) := fun c ↦ by
    rw [hXa, hUa]
    simp only [Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul, Matrix.mul_smul,
      Matrix.smul_apply, smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal, ← mul_assoc,
      ← RCLike.ofReal_mul, RCLike.re_ofReal_mul]
    field_simp
  have hunit : ∀ t ∈ T, a ≤ t → t ≤ b → IsUnit (X t) := by
    intro t ht hat htb
    by_contra hnu
    obtain ⟨d, hd0, hXd⟩ := exists_ne_zero_mul_eq_zero hnu
    obtain ⟨x', hadm, hval⟩ := exists_cutoff_solution hS (hzc d) ha ht hb hat htb hXd
    have hεd : X a * d ≠ 0 := by
      rw [hXa, Matrix.smul_mul, Matrix.one_mul]
      exact smul_ne_zero (by exact_mod_cast hε.ne') hd0
    rcases hat.lt_or_eq with hlt | rfl
    · by_cases hx : ∃ s ∈ T, a ≤ s ∧ s ≤ b ∧ (if s < t then X s * d else 0) ≠ 0
      · have := hFε _ _ _ hadm (by simp [not_lt.mpr htb]) hx
        rw [hval] at this
        simp only [hlt, ite_true] at this
        rw [hεc] at this
        linarith
      · push Not at hx
        exact hεd (by simpa [hlt] using hx a ha le_rfl hab)
    · exact hεd hXd
  have hpsd : ∀ t ∈ T, a ≤ t → t < b → (X t * (X (T.σ t))⁻¹ * B t).PosSemidef := by
    intro t ht hat htb
    have htκ := T.mem_kappa_of_lt ht hb htb
    have hσT := T.sigma_mem ht
    have hσb := T.sigma_le_of_lt hb htb
    have hXσ := hunit _ hσT (hat.trans (T.le_sigma t)) hσb
    have hXσd := (Matrix.isUnit_iff_isUnit_det _).mp hXσ
    by_cases hμ : T.μ t = 0
    · have hσ : T.σ t = t := (T.mu_eq_zero_iff t).mp hμ
      rw [hσ, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp
        (hunit t ht hat htb.le)), Matrix.one_mul]
      exact posSemidef_B_of_isPosDefSymp hS hZ ha hb hF ht hat htb hσ (hunit t ht hat htb.le)
    · have hker : ∀ c, X (T.σ t) *ᵥ c = 0 → X t *ᵥ c = 0 := fun c hc ↦ by
        have : c = 0 := by
          have := congrArg (fun v ↦ (X (T.σ t))⁻¹ *ᵥ v) hc
          simpa [mulVec_mulVec, Matrix.nonsing_inv_mul _ hXσd] using this
        rw [this, mulVec_zero]
      have hH := isHermitian_mul_pinv_mul_of_ker hS hZ htκ hμ hker
      rw [pinv_eq_inv hXσ] at hH
      refine posSemidef_of_re_nonneg hH fun v ↦ ?_
      set d := colOf v
      set c := (X (T.σ t))⁻¹ * (T.μ t • (B t * d)) with hc
      have hXc : X (T.σ t) * c = T.μ t • (B t * d) := by
        rw [hc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXσd, Matrix.one_mul]
      obtain ⟨x, x', u, hadm, hxs, hxb, hxt, hval⟩ :=
        exists_jump_solution hS ha hb ht hat htb hμ (hzc c) d hXc
      have hμpos : 0 < T.μ t := lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
      have key : 0 ≤ RCLike.re ((dᴴ * (X t * c)) () ()) := by
        by_cases hx : ∃ s ∈ T, a ≤ s ∧ s ≤ b ∧ x s ≠ 0
        · have := hFε _ _ _ hadm hxb hx
          rw [hval, hxs a ha le_rfl hat, ← hεc] at this
          linarith
        · push Not at hx
          rw [← hxt, hx t ht hat htb.le]
          simp
      have e : RCLike.re ((dᴴ * (X t * c)) () ()) =
          T.μ t * RCLike.re (star v ⬝ᵥ (X t * (X (T.σ t))⁻¹ * B t) *ᵥ v) := by
        rw [← vecOf_colOf v, ← entry_eq_dotProduct, hc]
        simp only [Matrix.mul_smul, Matrix.mul_assoc]
        rw [Matrix.smul_apply, RCLike.smul_re]
      rw [e] at key
      exact (mul_nonneg_iff_of_pos_left hμpos).mp key
  exact ⟨X, U, hZ, ⟨hunit, hpsd⟩⟩

/-- **Theorem 7.43, (i) ⇔ (iii).** -/
theorem reid_i_iff_iii (hS : IsSymplecticSys T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t)))
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    IsPosDefSymp T A B C D a b ↔
      ∃ X U : ℝ → Matrix n n 𝕂, IsConjoinedBasis T (fun t ↦ fromBlocks (A t) (B t) (C t) (D t))
        (fun t ↦ fromRows (X t) (U t)) ∧ HasNoFocalPointsIcc T B X a b :=
  ⟨exists_conjoinedBasis_of_isPosDefSymp hS ha hb hab,
    fun ⟨_, _, hZ, hX⟩ ↦ isPosDefSymp_of_conjoinedBasis hS hZ ha hb hX⟩

end Basis

end TimeScale.Symplectic
