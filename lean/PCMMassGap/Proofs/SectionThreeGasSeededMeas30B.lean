-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
import Mathlib

/-!
# Section 3, families with seeds: angles, spins and the new field are measurable

`v1.tex` lines 1088-1098. For fixed output spins the predicted angles, the angles and the fine spins are measurable in the
frozen spins and the field. So are the field with prescribed spins and the density of the change of variables.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- A sum of a series of measurable functions is measurable. No bound is needed: where the series does not converge
absolutely, its value is zero. -/
lemma seem_tsum {Ω : Type*} [MeasurableSpace Ω] {F : ℕ → Ω → ℝ} (hF : ∀ s, Measurable (F s)) :
    Measurable fun ω => ∑' s, F s ω := by
  let S : Set Ω := {ω | Summable fun s => F s ω}
  have hS : MeasurableSet S := by
    have h1 : S = ⋃ B : ℕ, ⋂ n : ℕ, {ω | ∑ s ∈ Finset.range n, |F s ω| ≤ B} := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
      constructor
      · intro h
        obtain ⟨B, hB⟩ := exists_nat_ge (∑' s, |F s ω|)
        exact ⟨B, fun n => (h.abs.sum_le_tsum _ fun s _ => abs_nonneg _).trans hB⟩
      · rintro ⟨B, hB⟩
        exact (summable_of_sum_range_le (fun s => abs_nonneg (F s ω)) hB).of_abs
    rw [h1]
    exact MeasurableSet.iUnion fun B => MeasurableSet.iInter fun n =>
      measurableSet_le (Finset.measurable_fun_sum _ fun s _ => (hF s).abs) measurable_const
  have h2 : (fun ω => ∑' s, F s ω) = fun ω => ∑' s, S.indicator (F s) ω := by
    funext ω
    by_cases h : ω ∈ S
    · exact tsum_congr fun s => (Set.indicator_of_mem h _).symm
    · rw [tsum_eq_zero_of_not_summable h]
      simp [Set.indicator_of_notMem h]
  rw [h2]
  refine measurable_of_tendsto_metrizable (f := fun n ω => ∑ s ∈ Finset.range n, S.indicator (F s) ω)
    (fun n => Finset.measurable_fun_sum _ fun s _ => (hF s).indicator hS) (tendsto_pi_nhds.2 fun ω => ?_)
  have h3 : Summable fun s => S.indicator (F s) ω := by
    by_cases h : ω ∈ S
    · exact (show Summable fun s => F s ω from h).congr fun s => (Set.indicator_of_mem h _).symm
    · simp [Set.indicator_of_notMem h]
  exact h3.hasSum.tendsto_sum_nat

/-- The Haar density is continuous. -/
lemma seem_haar_cont {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous fun w : Fin M.dim → ℝ => (dexpBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) 1).det := by
  have hA : Continuous fun w : Fin M.dim → ℝ => adBasisMat T (∑ a : Fin M.dim, (w a : ℂ) • T a) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    unfold adBasisMat frobInner matAd
    have hX : Continuous fun w : Fin M.dim → ℝ => ∑ c : Fin M.dim, (w c : ℂ) • T c :=
      continuous_finsetSum _ fun c _ => (Complex.continuous_ofReal.comp (continuous_apply c)).smul continuous_const
    exact Complex.continuous_re.comp ((continuous_const.matrix_mul ((hX.matrix_mul continuous_const).sub (continuous_const.matrix_mul hX))).matrix_trace)
  have hS : Continuous fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => dexpSeries M.dim A 1 := by
    let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
    have : CompleteSpace (Matrix (Fin M.dim) (Fin M.dim) ℝ) := FiniteDimensional.complete ℝ _
    unfold dexpSeries
    rw [continuous_iff_continuousAt]
    intro A₀
    have hball : ContinuousOn (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ =>
        ∑' k : ℕ, ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) (Metric.ball 0 (‖A₀‖ + 1)) := by
      refine continuousOn_tsum (u := fun k => ((‖A₀‖ + 1) ^ k * (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1)) /
        (k.factorial : ℝ)) (fun k => ((continuous_pow k).const_smul ((-(1 : ℝ)) ^ k / ((k + 1).factorial : ℝ))).continuousOn) ?_ fun k A hA => ?_
      · have h1 := (Real.summable_pow_div_factorial (‖A₀‖ + 1)).mul_right
          (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1)
        refine h1.congr fun k => by ring
      · rw [mem_ball_zero_iff] at hA
        have h1 : ‖A ^ k‖ ≤ (‖A₀‖ + 1) ^ k * (‖(1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)‖ + 1) := by
          have h0 := norm_nonneg (1 : Matrix (Fin M.dim) (Fin M.dim) ℝ)
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · refine (norm_pow_le' A hk).trans ?_
            refine (pow_le_pow_left₀ (norm_nonneg _) hA.le k).trans (le_mul_of_one_le_right (by positivity) ?_)
            linarith
        have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
        have hf' : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (hf.trans_le hf'), one_div_mul_eq_div]
        exact div_le_div₀ (by positivity) h1 hf hf'
    exact hball.continuousAt (Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
  exact (hS.comp hA).matrix_det

lemma seem_cut_cont {d : ℕ} (ρ : ℝ) : Continuous (StepModel.angleCut (d := d) ρ) := by
  unfold StepModel.angleCut
  exact Real.smoothTransition.continuous.comp (by fun_prop)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

lemma seem_frz (v : M.G) (a : Fin M.dim) : Measurable fun u : M.G => 𝒟.frzAngle u v a := by
  have h1 : Measurable fun u : M.G => u * v⁻¹ := (continuous_id.mul continuous_const).measurable
  have h2 : Measurable fun u : M.G => 𝒟.chart.psi (u * v⁻¹) := 𝒟.chart.psi_meas.comp h1
  unfold GasData.frzAngle
  refine Measurable.ite (h1 𝒟.chart.W₀_open.measurableSet) ?_ measurable_const
  exact ((seem_cut_cont _).measurable.comp h2).mul ((measurable_pi_apply a).comp h2)

lemma seem_holeAngle (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.holeAngle m Pt V u x a := by
  unfold GasData.holeAngle
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (seem_frz _ a).comp (measurable_pi_apply x)
  · simp only [h, ite_false]
    exact measurable_const

/-- The predicted angles are measurable in the frozen spins. -/
lemma seem_mean (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L))
    (a : Fin M.dim) : Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.mean m Pt V u x a := by
  have hlin : ∀ i : Row m 𝒟.L, Measurable fun u : TorusConfig M (m * 𝒟.L) =>
      𝒟.linRow m (𝒟.holeAngle m Pt V u) i a := by
    rintro (f | o)
    · simp only [GasData.linRow, StepModel.linF]
      exact measurable_const.mul (Finset.measurable_sum _ fun y _ =>
        measurable_const.mul (seem_holeAngle Pt V _ a))
    · simp only [GasData.linRow, StepModel.linO]
      exact (measurable_const.mul (Finset.measurable_sum _ fun y _ =>
        measurable_const.mul (seem_holeAngle Pt V _ a))).neg
  unfold GasData.mean GasData.gradRow
  refine (Finset.measurable_sum _ fun y _ => measurable_const.mul
    (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)).neg
  by_cases h : 𝒟.selRow m Pt i
  · simp only [h, ite_true]
    exact measurable_const.add (hlin i)
  · simp only [h, ite_false]
    exact measurable_const

omit [NeZero m] in
lemma seem_field (p : TorusSite (m * 𝒟.L) × Fin M.dim) : Measurable fun Z : Field M m 𝒟.L => Z p := by
  fun_prop

/-- The angles are measurable in the frozen spins and the field. -/
lemma seem_ang (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.ang m Pt V ω.1 ω.2 x a := by
  unfold ang
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (seem_holeAngle Pt V x a).comp measurable_fst
  · simp only [h, ite_false]
    exact ((seem_mean Pt V x a).comp measurable_fst).add
      (measurable_const.mul ((seem_field (x, a)).comp measurable_snd))

/-- The fine spins are measurable in the frozen spins and the field. -/
lemma seem_spins (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.spins m Pt V ω.1 ω.2 := by
  refine measurable_pi_iff.2 fun x => ?_
  unfold spins
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
    exact (measurable_pi_apply x).comp measurable_fst
  · simp only [h, ite_false]
    exact (𝒟.chart.exp_cont.measurable.comp (measurable_pi_iff.2 fun a => seem_ang Pt V x a)).mul_const _

omit [NeZero m] in
lemma seem_seeSpin (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.seeSpin m V ω.1 x := by
  unfold seeSpin
  exact ((measurable_pi_apply x).comp measurable_fst).mul_const _

lemma seem_seePsi (V : TorusConfig M m) (x : TorusSite (m * 𝒟.L)) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L => 𝒟.chart.psi (𝒟.seeSpin m V ω.1 x) :=
  𝒟.chart.psi_meas.comp (seem_seeSpin V x)

end GasData

section

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ}

/-- The angles are measurable in the frozen spins and the field. -/
lemma see_meas_ang (m : ℕ) [NeZero m] (h : SeeReg K 𝒟) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.ang m Pt V ω.1 ω.2 x a :=
  GasData.seem_ang Pt V x a

/-- The new field and the density are measurable. -/
theorem see_meas_fld (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))
    (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m) :
    (Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.seeFld m Pt A V ω.1 ω.2) ∧
      Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L => 𝒟.seeWgt m Pt A V ω.1 ω.2 := by
  have h1 : Measurable fun ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L =>
      𝒟.seeFld m Pt A V ω.1 ω.2 := by
    unfold GasData.seeFld
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun xa => ?_)
    refine Measurable.ite (MeasurableSet.const _) measurable_const (Measurable.ite (MeasurableSet.const _) ?_ ?_)
    · exact measurable_const.mul (((measurable_pi_apply xa.2).comp (GasData.seem_seePsi V xa.1)).sub
        ((GasData.seem_mean Pt V xa.1 xa.2).comp measurable_fst))
    · exact (GasData.seem_field xa).comp measurable_snd
  refine ⟨h1, ?_⟩
  have h2 : Measurable fun Z : GasData.Field M m 𝒟.L => 𝒟.seeQuad m Pt Z := by
    unfold GasData.seeQuad GasData.seePrec
    exact Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun a _ =>
      (GasData.seem_field (x, a)).mul (Finset.measurable_fun_sum _ fun y _ =>
        measurable_const.mul (GasData.seem_field (y, a)))
  unfold GasData.seeWgt
  refine Measurable.ite ?_ (Measurable.mul (Measurable.inv (Finset.measurable_fun_prod _ fun x _ => ?_))
    (Real.measurable_exp.comp ((measurable_const.mul (h2.comp h1)).add (Measurable.div_const
      (Finset.measurable_fun_sum _ fun x _ => Finset.measurable_fun_sum _ fun a _ => ?_) _)))) measurable_const
  · have h3 : {ω : TorusConfig M (m * 𝒟.L) × GasData.Field M m 𝒟.L | ∀ x ∈ A, 𝒟.seeSpin m V ω.1 x ∈ 𝒟.chart.W₀} =
        ⋂ x ∈ A, {ω | 𝒟.seeSpin m V ω.1 x ∈ 𝒟.chart.W₀} := by ext ω; simp
    rw [h3]
    exact Finset.measurableSet_biInter _ fun x _ => GasData.seem_seeSpin V x 𝒟.chart.W₀_open.measurableSet
  · exact (seem_haar_cont 𝒟.T).measurable.comp (GasData.seem_seePsi V x)
  · exact ((GasData.seem_field (x, a)).comp measurable_snd).pow_const 2

end

end PCMMassGap
