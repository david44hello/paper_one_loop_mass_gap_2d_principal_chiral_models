-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the fluctuation in coordinates

* `ale_law`: a mean over the fluctuation as a mean over `Fin N → ℝ` with the density of the precision `K_h + Q*Q`.
* `ale_even`: the mean of a function is the mean of its even part.
* `ale_fiber`: a series whose terms depend on the index only through a finite set is a finite sum.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. The measure in coordinates -/

section Gauss

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] {d N : ℕ}
  (e : TorusSite (n * L) × Fin d ≃ Fin N)

/-- The law of the fluctuation in the coordinates of `Fin N`. -/
noncomputable def aleMu : Measure (Fin N → ℝ) := centeredGaussProb (colorDiagMat e (torusCondPrec fam h n))

/-- The fluctuation as a field on the fine torus. -/
def aleZ (z : Fin N → ℝ) (x : TorusSite (n * L)) (a : Fin d) : ℝ := z (e (x, a))

variable {fam n}

lemma ale_prec (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) :
    IsPrec (colorDiagMat e (Matrix.of (torusC fam h n))) (colorDiagMat e (torusCondPrec fam h n)) (holePrecLowerConst L) :=
  (isPrec_colorCov hL fam hhist h n d).reindex e

lemma ale_prob (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) :
    IsProbabilityMeasure (aleMu fam h n e) :=
  centeredGaussProb_isProb _ (ale_prec h e hL hhist).herm _ (ale_prec h e hL hhist).pos (ale_prec h e hL hhist).lower

/-- Polynomials of degree four are integrable. -/
lemma ale_integrable (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) {f : (Fin N → ℝ) → ℝ}
    (hf : PolyGrowth 4 f) : Integrable f (aleMu fam h n e) :=
  PolyGrowth.integrable (ale_prec h e hL hhist).herm (ale_prec h e hL hhist).pos (ale_prec h e hL hhist).lower hf

/-- Second moments of the fluctuation. -/
lemma ale_second (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (x y : TorusSite (n * L)) (a b : Fin d) :
    HasE (aleMu fam h n e) (fun z => aleZ n e z x a * aleZ n e z y b) (if a = b then torusC fam h n x y else 0) := by
  have hp := ale_prec (fam := fam) h e hL hhist
  have h1 := (centeredGaussProb_wick_moments _ _ hp.herm _ hp.pos hp.lower hp.inv).2.1 (e (x, a)) (e (y, b))
  refine ⟨h1.1, h1.2.trans ?_⟩
  simp [colorDiagMat]

/-- A mean over the fluctuation in the coordinates of `Fin N`. -/
lemma ale_law {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (spec : GroupObsSpec M L) {σ : ℝ}
    (l : CanonLists M σ) (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (e : TorusSite (n * L) × Fin M.dim ≃ Fin N) (f : (TorusSite (n * L) → Fin M.dim → ℝ) → ℝ) :
    ∫ Z, f (fun x a => Z (x, a)) ∂((fullModel T fam spec h l).law n) = ∫ z, f (aleZ n e z) ∂(aleMu fam h n e) := by
  rw [law_full (T := T) (fam := fam) (spec := spec) h l n]
  exact (isPrec_colorCov hL fam hhist h n M.dim).integral_eq e fun Z => f fun x a => Z (x, a)

omit [NeZero L] [NeZero n] in
lemma aleZ_neg (z : Fin N → ℝ) (x : TorusSite (n * L)) (a : Fin d) : aleZ n e (-z) x a = -aleZ n e z x a := rfl

omit [NeZero L] [NeZero n] in
lemma aleZ_growth (x : TorusSite (n * L)) (a : Fin d) : PolyGrowth 1 (fun z => aleZ n e z x a) := PolyGrowth.coord _

end Gauss

/-! ### 2. Even parts -/

/-- The centered Gaussian is invariant under `z ↦ -z`. -/
lemma ale_measurePreserving_neg {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    MeasurePreserving (fun z : Fin N → ℝ => -z) (centeredGaussProb Q) (centeredGaussProb Q) := by
  have hvol_mp : MeasurePreserving (fun z : Fin N → ℝ => -z) (volume : Measure (Fin N → ℝ)) volume :=
    Measure.measurePreserving_neg volume
  have hdens_even : ∀ z : Fin N → ℝ, gaussDensity Q (-z) = gaussDensity Q z := by
    intro z; unfold gaussDensity
    rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply measurable_neg hs]
  unfold centeredGaussProb
  rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
  have hcomp := hvol_mp.lintegral_comp
    (f := Set.indicator s (fun z => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)))
    (hmeas_d.indicator hs)
  rw [← hcomp]
  refine lintegral_congr fun z => ?_
  by_cases hz : -z ∈ s
  · rw [Set.indicator_of_mem (show z ∈ (fun x : Fin N → ℝ => -x) ⁻¹' s from hz),
      Set.indicator_of_mem hz, hdens_even z]
  · rw [Set.indicator_of_notMem (show z ∉ (fun x : Fin N → ℝ => -x) ⁻¹' s from hz), Set.indicator_of_notMem hz]

/-- The mean of a function is the mean of its even part. -/
lemma ale_even {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} {f g : (Fin N → ℝ) → ℝ} {v : ℝ}
    (hf : Integrable f (centeredGaussProb Q)) (hg : HasE (centeredGaussProb Q) g v)
    (hfg : ∀ z, f z + f (-z) = 2 * g z) : HasE (centeredGaussProb Q) f v := by
  refine ⟨hf, ?_⟩
  have hmp := ale_measurePreserving_neg Q
  have hemb : MeasurableEmbedding (fun z : Fin N → ℝ => -z) := (MeasurableEquiv.neg (Fin N → ℝ)).measurableEmbedding
  have h1 : ∫ z, f (-z) ∂(centeredGaussProb Q) = ∫ z, f z ∂(centeredGaussProb Q) := hmp.integral_comp hemb f
  have h2 : Integrable (fun z => f (-z)) (centeredGaussProb Q) := (hmp.integrable_comp_emb hemb).mpr hf
  have h3 := (hg.const_mul 2).2
  simp only [← hfg] at h3
  rw [integral_add hf h2, h1] at h3
  linarith

/-! ### 3. Series over a finite set of values -/

section Fiber

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ] {c : ι → ℝ}

omit [DecidableEq κ] in
lemma ale_fiber_summable (hc : Summable fun i => |c i|) (π : ι → κ) (g : κ → ℝ) : Summable fun i => c i * g (π i) := by
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) (hc.mul_right (∑ k, |g k|)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k => |g k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (π i))) (abs_nonneg _)

/-- A series whose terms depend on the index only through a finite set is a finite sum. -/
lemma ale_fiber (hc : Summable fun i => |c i|) (π : ι → κ) (g : κ → ℝ) :
    ∑' i, c i * g (π i) = ∑ k, (∑' i, if π i = k then c i else 0) * g k := by
  have h1 : ∀ k, Summable fun i => (if π i = k then c i else 0) * g k := fun k =>
    ((ale_fiber_summable hc π fun k' => if k' = k then 1 else 0).mul_right (g k)).congr fun i => by simp
  simp only [← tsum_mul_right]
  rw [← Summable.tsum_finsetSum fun k _ => h1 k]
  exact tsum_congr fun i => by simp

/-- The mean of such a series. -/
lemma ale_fiber_hasE {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hc : Summable fun i => |c i|) (π : ι → κ)
    {g : κ → Ω → ℝ} {v : κ → ℝ} (hg : ∀ k, HasE μ (g k) (v k)) :
    HasE μ (fun ω => ∑' i, c i * g (π i) ω) (∑' i, c i * v (π i)) :=
  (HasE.sum Finset.univ fun k _ => (hg k).const_mul (∑' i, if π i = k then c i else 0)).congr
    (fun ω => ale_fiber hc π fun k => g k ω) (ale_fiber hc π v)

end Fiber

end PCMMassGap
