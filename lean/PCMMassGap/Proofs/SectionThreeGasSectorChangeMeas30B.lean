-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import Mathlib

/-!
# Change of variables on the exterior, part 3: measurability

* `sech_meas_haar`: the density of the Haar measure in the chart is measurable.
* `sech_meas_mean`: the predicted angles are measurable in the frozen spins.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal Topology
open MeasureTheory ProbabilityTheory Classical

/-- The Haar density is measurable: it is a limit of polynomials. -/
lemma sech_meas_haar {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Measurable fun w : Fin M.dim → ℝ => (dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det := by
  let Xcoord : (Fin M.dim → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun w => ∑ a : Fin M.dim, (w a : ℂ) • T a
  have hA_cont : Continuous (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    have heq : (fun w : Fin M.dim → ℝ => adBasisMat T (Xcoord w) a b) =
        fun w => ∑ c : Fin M.dim, w c * frobInner (T a) (matAd (T c) (T b)) := by
      funext w; dsimp only [adBasisMat, Xcoord]
      have hm : matAd (∑ c : Fin M.dim, (w c : ℂ) • T c) (T b) =
          ∑ c : Fin M.dim, (w c : ℂ) • matAd (T c) (T b) := by
        unfold matAd; rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [hm]; unfold frobInner
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [heq]
    exact continuous_finsetSum _ fun c _ => (continuous_apply c).mul continuous_const
  have hdexp_meas : Measurable (fun w : Fin M.dim → ℝ => dexpBasisMat T (Xcoord w) 1) := by
    refine Measurable.of_eval fun a => Measurable.of_eval fun b => ?_
    have hlim : ∀ w : Fin M.dim → ℝ,
        Filter.Tendsto (fun N : ℕ =>
          (∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ k) a b)
          Filter.atTop (𝓝 ((dexpBasisMat T (Xcoord w) 1) a b)) := by
      intro w
      let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
      have hsumm : Summable (fun k : ℕ =>
          ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) • (adBasisMat T (Xcoord w)) ^ k) := by
        have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
        refine Summable.of_norm_bounded
          (g := fun k : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ)) ?_ fun k => ?_
        · have h1 := Real.summable_pow_div_factorial ‖adBasisMat T (Xcoord w)‖
          have h2 := Real.summable_pow_div_factorial (1 : ℝ)
          have heq : (fun k : ℕ => (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ)) =
              fun k => ‖adBasisMat T (Xcoord w)‖ ^ k / (k.factorial : ℝ) +
                (1 : ℝ) ^ k / (k.factorial : ℝ) := by funext k; simp [add_div]
          rw [heq]; exact h1.add h2
        · rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
            abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + 1) : (0 : ℝ) < ((k + 1).factorial : ℝ))]
          have hpow : ‖(adBasisMat T (Xcoord w)) ^ k‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ k + 1 := by
            cases k with
            | zero =>
              simp only [pow_zero]; rw [Matrix.linfty_opNorm_def]
              have h1 : (Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) ≤ 1 := by
                refine Finset.sup_le fun r _ => ?_
                rw [Finset.sum_eq_single r]; · simp
                · intro c _ hcr; simp [Ne.symm hcr]
                · intro hr; exact absurd (Finset.mem_univ r) hr
              have h1r : (((Finset.univ : Finset (Fin M.dim)).sup
                  (fun r : Fin M.dim => ∑ c : Fin M.dim, ‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ) r c‖₊) : NNReal) : ℝ) ≤ 1 :=
                NNReal.coe_le_one.mpr h1
              linarith
            | succ k' =>
              have hle : ‖(adBasisMat T (Xcoord w)) ^ (k' + 1)‖ ≤ ‖adBasisMat T (Xcoord w)‖ ^ (k' + 1) :=
                norm_pow_le' (a := adBasisMat T (Xcoord w)) (Nat.succ_pos k')
              linarith
          have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
          calc (1 / ((k + 1).factorial : ℝ)) * ‖(adBasisMat T (Xcoord w)) ^ k‖
              = ‖(adBasisMat T (Xcoord w)) ^ k‖ / ((k + 1).factorial : ℝ) := by ring
            _ ≤ (‖adBasisMat T (Xcoord w)‖ ^ k + 1) / (k.factorial : ℝ) :=
              div_le_div₀ (by positivity) hpow (by exact_mod_cast Nat.factorial_pos k) hfac
      have hts := hsumm.hasSum.tendsto_sum_nat
      have heval : Continuous (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A a b) :=
        (continuous_apply b).comp (continuous_apply a)
      simpa only [dexpBasisMat, dexpSeries, one_smul, Function.comp_def] using (heval.tendsto _).comp hts
    refine measurable_of_tendsto_metrizable (fun N => ?_) (tendsto_pi_nhds.mpr hlim)
    have hcontN : Continuous (fun w : Fin M.dim → ℝ =>
        (∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
          (adBasisMat T (Xcoord w)) ^ k) a b) := by
      have hmat : Continuous (fun w : Fin M.dim → ℝ =>
          ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / ((k + 1).factorial : ℝ)) •
            (adBasisMat T (Xcoord w)) ^ k) :=
        continuous_finsetSum _ fun k _ => continuous_pi fun i => continuous_pi fun j =>
          continuous_const.mul ((continuous_apply j).comp ((continuous_apply i).comp (hA_cont.pow k)))
      exact ((continuous_apply b).comp (continuous_apply a)).comp hmat
    exact hcontN.measurable
  exact (Continuous.matrix_det continuous_id).measurable.comp hdexp_meas

lemma sech_meas_cut {d : ℕ} (ρ : ℝ) : Continuous (StepModel.angleCut (d := d) ρ) := by
  unfold StepModel.angleCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma sech_meas_frz (v : M.G) (a : Fin M.dim) : Measurable fun u : M.G => 𝒟.frzAngle u v a := by
  have h1 : Measurable fun u : M.G => u * v⁻¹ := (continuous_id.mul continuous_const).measurable
  have h2 : Measurable fun u : M.G => 𝒟.chart.psi (u * v⁻¹) := 𝒟.chart.psi_meas.comp h1
  unfold GasData.frzAngle
  refine Measurable.ite (h1 𝒟.chart.W₀_open.measurableSet) ?_ measurable_const
  exact ((sech_meas_cut _).measurable.comp h2).mul ((measurable_pi_apply a).comp h2)

lemma sech_meas_holeAngle (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.holeAngle m Pt V u x a := by
  unfold GasData.holeAngle
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (𝒟.sech_meas_frz _ a).comp (measurable_pi_apply x)
  · simp only [h, ite_false]
    exact measurable_const

/-- The predicted angles are measurable in the frozen spins. -/
lemma sech_meas_mean (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.mean m Pt V u x a := by
  have hlin : ∀ i : Row m 𝒟.L, Measurable fun u : TorusConfig M (m * 𝒟.L) =>
      𝒟.linRow m (𝒟.holeAngle m Pt V u) i a := by
    rintro (f | o)
    · simp only [GasData.linRow, StepModel.linF]
      exact measurable_const.mul (Finset.measurable_sum _ fun y _ =>
        measurable_const.mul (𝒟.sech_meas_holeAngle m Pt V _ a))
    · simp only [GasData.linRow, StepModel.linO]
      exact (measurable_const.mul (Finset.measurable_sum _ fun y _ =>
        measurable_const.mul (𝒟.sech_meas_holeAngle m Pt V _ a))).neg
  unfold GasData.mean GasData.gradRow
  refine (Finset.measurable_sum _ fun y _ => measurable_const.mul
    (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)).neg
  by_cases h : 𝒟.selRow m Pt i
  · simp only [h, ite_true]
    exact measurable_const.add (hlin i)
  · simp only [h, ite_false]
    exact measurable_const

end GasData

end PCMMassGap
