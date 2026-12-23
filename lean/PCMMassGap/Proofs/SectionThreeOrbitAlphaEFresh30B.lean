-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaEGauss30B
import all PCMMassGap.Proofs.PhysicalOrder2LayerTelescope30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the fresh part of the mean

* `ale_delta_mean`: the mean of `stepSchurDelta` at the field `P_h Y + Z`.
* `ale_fresh_smul`: its quadratic part is homogeneous.
* `ale_fresh_trace`: the trace of the quadratic part over the colors is the list `S2_fresh`, up to a winding error.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ}

/-- The quadratic part of the mean of `stepSchurDelta`. -/
noncomputable def aleFresh (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (Y : TorusSite n → Fin M.dim → ℝ) : ℝ :=
  stepSchurFreshQuad M T fam n (h + 1) 0 (fun y => colMat T (Y y))

/-- The mean of `stepSchurDelta` on any layer, in the coordinates of `Fin N`. -/
lemma ale_delta_layer (H : TorCtx M T L fam spec τ) (m s : ℕ) [NeZero m] (r : Fin s) {N : ℕ}
    (e : TorusSite (torusDim m L r.castSucc.val * L) × Fin M.dim ≃ Fin N)
    (Y : TorusSite (torusDim m L r.castSucc.val) → Fin M.dim → ℝ) :
    HasE (centeredGaussProb (colorDiagMat e (torusCondPrec fam (s - 1 - r.val) (torusDim m L r.castSucc.val))))
      (fun v => stepSchurDelta M fam m s r (fun y => colMat T (Y y)) (fun i =>
        (∑ y, (torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℂ) • colMat T (Y y)) + gaussLieField T e v i))
      (stepSchurConst M T fam m s r + stepSchurFreshQuad M T fam m s r (fun y => colMat T (Y y)) +
        stepSchurFreshQuart M fam m s r (fun y => colMat T (Y y))) := by
  have hp := (isPrec_colorCov H.six fam H.hhist (s - 1 - r.val) (torusDim m L r.castSucc.val) M.dim).reindex e
  have hint : Integrable (fun v => stepSchurDelta M fam m s r (fun y => colMat T (Y y)) (fun i =>
        (∑ y, (torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℂ) • colMat T (Y y)) + gaussLieField T e v i))
      (centeredGaussProb (colorDiagMat e (torusCondPrec fam (s - 1 - r.val) (torusDim m L r.castSucc.val)))) := by
    refine PolyGrowth.integrable (Q := colorDiagMat e (torusCondPrec fam (s - 1 - r.val) (torusDim m L r.castSucc.val)))
      hp.herm hp.pos hp.lower (stepSchurDelta_growth M fam m s r (fun y i j => PolyGrowth.const 1 _) fun x => ?_)
    refine MatGrowth.add (fun i j => PolyGrowth.const 1 _) ?_
    unfold gaussLieField
    refine MatGrowth.sum _ fun a i j => ?_
    simp only [Matrix.smul_apply, smul_eq_mul]
    simpa using (PolyGrowth.coord (e (x, a))).ofReal.mul (PolyGrowth.const 0 (T a i j))
  refine ⟨hint, ?_⟩
  have hmem : ∀ y, colMat T (Y y) ∈ Submodule.span ℝ (Set.range T) := fun y => by
    unfold colMat
    refine Submodule.sum_mem _ fun a _ => ?_
    have : ((Y y a : ℝ) : ℂ) • T a = (Y y a) • T a := by
      ext p q; simp [Matrix.smul_apply, Complex.real_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hA1 : (torusCondPrec fam (s - 1 - r.val) (torusDim m L r.castSucc.val)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext x y
    exact torusCondPrec_symm H.six fam _ _ y x
  have hlo : ∀ v : TorusSite (torusDim m L r.castSucc.val * L) → ℝ, (1 / (1215000 * (L : ℝ) ^ 2)) * (∑ i, v i ^ 2) ≤
      dotProduct v (torusCondPrec fam (s - 1 - r.val) (torusDim m L r.castSucc.val) *ᵥ v) := fun v => by
    rw [one_div]
    exact torusCondPrec_lower H.six fam H.hhist _ _ v
  exact stepSchurDelta_inner_expect_plt M H.six fam T H.frame.skew H.frame.orth H.frame.closed H.frame.simple
    H.frame.casimir m s r e (fun y => colMat T (Y y)) hmem hA1 hlo (torusCondPrec_mul H.six fam _ _) hint

/-- The mean of `stepSchurDelta` at the field `P_h Y + Z`. -/
lemma ale_delta_mean (H : TorCtx M T L fam spec τ) (h n : ℕ) [NeZero n] {N : ℕ}
    (e : TorusSite (n * L) × Fin M.dim ≃ Fin N) (Y : TorusSite n → Fin M.dim → ℝ) :
    HasE (aleMu fam h n e) (fun z => stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y))
        (fun x => colMat T (fun a => alpPred fam h n Y x a + aleZ n e z x a)))
      (stepSchurConst M T fam n (h + 1) 0 + aleFresh T fam h n Y +
        evalTorusQuart n (liftColorQuart T (S4_fresh H.six fam h)) Y) := by
  have hX : ∀ z : Fin N → ℝ, (fun x => colMat T (fun a => alpPred fam h n Y x a + aleZ n e z x a)) =
      fun i => (∑ y : TorusSite n, (torusP fam h n i y : ℂ) • colMat T (Y y)) + gaussLieField T e z i := fun z => by
    funext x
    rw [← colMat_sum_sff]
    unfold colMat gaussLieField
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    unfold alpPred aleZ
    push_cast
    rw [add_smul]
  have h1 := ale_delta_layer H n (h + 1) (0 : Fin (h + 1)) e Y
  have h2 := stepSchurFreshQuart_eq_evalTorusQuart_S4_fresh M T H.six fam n (h + 1) 0 Y
  refine h1.congr (fun z => ?_) ?_
  · exact congrArg (stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y))) (hX z)
  · exact congrArg (fun q => stepSchurConst M T fam n (h + 1) 0 + aleFresh T fam h n Y + q) h2.symm

/-- The quadratic part of any layer is homogeneous. -/
lemma ale_fresh_smul_layer (m s : ℕ) [NeZero m] (r : Fin s) (t : ℝ)
    (V : TorusSite (torusDim m L r.castSucc.val) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    stepSchurFreshQuad M T fam m s r (fun y => (t : ℂ) • V y) = t ^ 2 * stepSchurFreshQuad M T fam m s r V := by
  have hsmul_sq : ∀ (t : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      ((t : ℂ) • A) ^ 2 = ((t ^ 2 : ℝ) : ℂ) • A ^ 2 := fun t A => by
    rw [smul_pow]; push_cast; rfl
  have hanti_sc : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      lieAnticommBilin T ((t : ℂ) • A) ((t : ℂ) • B) = t ^ 2 * lieAnticommBilin T A B := fun A B => by
    unfold lieAnticommBilin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      frobInner_smul_left_sff, frobInner_smul_right_sff]; ring
  unfold stepSchurFreshQuad
  dsimp only
  have hY_sc : ∀ i : TorusSite (torusDim m L r.castSucc.val * L),
      (∑ y : TorusSite (torusDim m L r.castSucc.val), (torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℂ) •
        ((t : ℂ) • V y)) = (t : ℂ) • (∑ y : TorusSite (torusDim m L r.castSucc.val),
          (torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) i y : ℂ) • V y) := fun i => by
    simp_rw [smul_comm _ (t : ℂ), ← Finset.smul_sum]
  simp_rw [hY_sc, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), smul_comm _ (t : ℂ), ← Finset.smul_sum,
    ← smul_sub, hsmul_sq, smul_comm _ ((t ^ 2 : ℝ) : ℂ), ← Finset.smul_sum,
    frobInner_smul_left_sff, hanti_sc]
  have hpull2 : ∀ a b : ℝ, a * (t ^ 2 * b) = t ^ 2 * (a * b) := fun a b => by ring
  simp only [hpull2, ← Finset.mul_sum, ← mul_sub, ← mul_add]
  ring

/-- The quadratic part is homogeneous. -/
lemma ale_fresh_smul (h n : ℕ) [NeZero n] (t : ℝ) (Y : TorusSite n → Fin M.dim → ℝ) :
    aleFresh T fam h n (fun x a => t * Y x a) = t ^ 2 * aleFresh T fam h n Y := by
  have hc : (fun y => colMat T (fun a => t * Y y a)) = fun y => (t : ℂ) • colMat T (Y y) := funext fun y => by
    unfold colMat
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => by push_cast; rw [mul_smul]
  exact (congrArg (stepSchurFreshQuad M T fam n (h + 1) 0) hc).trans
    (ale_fresh_smul_layer n (h + 1) 0 t fun y => colMat T (Y y))

/-- **Color trace of the fresh part.** -/
lemma ale_fresh_trace (hL : 6 ≤ L) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {lam : ℝ} (hlam : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2)
    (hlam_op : lam ≤ fam.m_op / 4) (n : ℕ) [NeZero n] (f : TorusSite n → ℝ) (F : ℝ) (hf : ∀ x, |f x| ≤ F) :
    |∑ a, aleFresh T fam h n (fun x b => if b = a then f x else 0) -
        M.dim * evalTorusQuadRaw n (S2_fresh M T hL fam h) f| ≤
      freshCmpConst fam (lieCasimirSqNorm T) (lieAnticommSqSum T) lam * (n : ℝ) ^ 2 * F ^ 2 * Real.exp (-lam * n) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0)
  have hFs : ∀ y, ‖f y‖ ≤ F := hf
  have hFv : ∀ y, ‖f y‖ ^ 2 ≤ F ^ 2 := fun y => pow_le_pow_left₀ (norm_nonneg _) (hf y) 2
  set J : ℝ := lieCasimirSqNorm T with hJ
  set W : ℝ := lieAnticommSqSum T with hW
  -- the trace over the colors is a mean over the counting measure of the colors
  have hE1 : ∑ a, aleFresh T fam h n (fun x b => if b = a then f x else 0) = torusFreshQuadForm fam h n J W f := by
    have h1 := (hasE_stepSchurFreshQuad_sff M T fam n (h + 1) 0 (μ := (Measure.count : Measure (Fin M.dim)))
      (fun (a : Fin M.dim) (y : TorusSite n) (b : Fin M.dim) => if b = a then f y else 0) f fun y z a b => by
        refine ⟨Integrable.of_finite, ?_⟩
        rw [integral_count]
        by_cases hab : a = b
        · subst hab
          rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (fun h => absurd (Finset.mem_univ _) h)]
          simp [mul_comm]
        · rw [ite_eq_right hab]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hac : a = c
          · have : b ≠ c := fun hbc => hab (hac.trans hbc.symm)
            simp [this]
          · simp [hac]).2
    rw [integral_count] at h1
    exact h1
  have hdR : (M.dim : ℝ) ≠ 0 := by exact_mod_cast M.dim_pos.ne'
  have hE2 : M.dim * evalTorusQuadRaw n (S2_fresh M T hL fam h) f = ∑ O : TorusSite n,
      freshCore (blockAnchorSites L (0, 0)) (J / 4) (W / 16)
        (blockAvgKernel smoothL5Profile1D L (0, 0)) (bulkA fam h) (fun i => fam.P h i (0, 0))
        (bulkT fam h) (bulkU fam h) (bulkX fam h n f O)
        (fun o => torD fam h n f (blkSite L n O o))
        (fun o => inner ℝ (torY fam h n f (blkSite L n O o) - torAvg fam h n f O)
          (torY fam h n f (blkSite L n O o) - torAvg fam h n f O))
        (fun o => inner ℝ (f O - torAvg fam h n f O)
          (torY fam h n f (blkSite L n O o) - torAvg fam h n f O))
        (inner ℝ (f O - torAvg fam h n f O) (f O - torAvg fam h n f O)) := by
    unfold evalTorusQuadRaw
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    have h1 := (qrep_S2_fresh_sff fam h n hL M T hFs O).tsum_eq
    have h2 : (∑' rs : LatticeSite × LatticeSite, (S2_fresh M T hL fam h).coeff rs *
        ((f (O + projTorus n rs.1) - f O) * (f (O + projTorus n rs.2) - f O))) =
        ∑' p : LatticeSite × LatticeSite, S2_fresh_coeff M T fam h p *
          inner ℝ (f (O + projTorus n p.1) - f O) (f (O + projTorus n p.2) - f O) :=
      tsum_congr fun p => by
        congr 1
        exact mul_comm _ _
    rw [h2, h1]
    dsimp only [freshCore]
    have e1 : J / (4 * (M.dim : ℝ)) = (J / 4) / (M.dim : ℝ) := by rw [div_div]
    have e2 : W / (16 * (M.dim : ℝ)) = (W / 16) / (M.dim : ℝ) := by rw [div_div]
    rw [← hJ, ← hW, e1, e2, mul_sub, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hdR, mul_div_cancel₀ _ hdR]
  rw [hE1, hE2]
  exact torusFreshQuad_cmp_sff hL fam h n hlam hlam_C (hlam_op.trans (by linarith [fam.hm_op])) J W f (sq_nonneg F) hFv

end PCMMassGap
