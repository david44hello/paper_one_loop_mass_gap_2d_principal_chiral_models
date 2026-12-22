-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import PCMMassGap.Proofs.LaplaceFirstCorrectionProofGauss
import Mathlib

/-!
# The first correction in the method of Laplace: the scaled integral

In a chart, with the action `T(y) = q(y) + P₄(y) + O(‖y‖⁵)` and the relative density
`j(y) = 1 + J₂(y) + O(‖y‖⁴)` on a ball, the integral of `exp(-s⁻² T(s z)) j(s z)` over the scaled ball is
`∫ exp(-q) + s² ∫ (J₂ - P₄) exp(-q) + o(s²)` as `s → 0+` (`scaled_limit`). The proof is dominated convergence:
`scaled_bound` gives a dominating function that does not depend on `s`, `scaled_pointwise` the limit.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace LaplaceFirst

/-! ### The scaled integral -/

/-- `|exp(-a) - exp(-b)| ≤ |a - b| exp(-m)` if `m` is a lower bound of `a` and `b`. -/
lemma abs_exp_neg_sub_le {a b m : ℝ} (ha : m ≤ a) (hb : m ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| * Real.exp (-m) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (a - b) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : a - b + 1 ≤ Real.exp (a - b) := Real.add_one_le_exp _
  have h3 : Real.exp (-a) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  calc Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (a - b)) := by rw [h1]; ring
    _ ≤ Real.exp (-a) * (b - a) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ ≤ Real.exp (-m) * (b - a) := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = _ := by ring

section Scaled

variable {k : ℕ}

/-- The data of the scaled integral in the chart: the action `T`, the relative density `j`, their
Taylor polynomials with remainder bounds, and the lower bounds of `T` and `q`. -/
structure ChartData (q P4 J2 T j : (Fin k → ℝ) → ℝ) (r c CS CJ : ℝ) : Prop where
  hr : 0 < r
  hc : 0 < c
  hCS : 0 ≤ CS
  hCJ : 0 ≤ CJ
  q_cont : Continuous q
  P4_cont : Continuous P4
  J2_cont : Continuous J2
  q_hom : ∀ (t : ℝ) (y : Fin k → ℝ), q (t • y) = t ^ 2 * q y
  P4_hom : ∀ (t : ℝ) (y : Fin k → ℝ), P4 (t • y) = t ^ 4 * P4 y
  J2_hom : ∀ (t : ℝ) (y : Fin k → ℝ), J2 (t • y) = t ^ 2 * J2 y
  T_meas : Measurable T
  j_meas : Measurable j
  q_lower : ∀ y, c * ‖y‖ ^ 2 ≤ q y
  T_lower : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r, c * ‖y‖ ^ 2 ≤ T y
  T_rem : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r, |T y - (q y + P4 y)| ≤ CS * ‖y‖ ^ 5
  j_rem : ∀ y ∈ Metric.ball (0 : Fin k → ℝ) r, |j y - (1 + J2 y)| ≤ CJ * ‖y‖ ^ 4

/-- The integrand in the chart at the coupling `s⁻²`. -/
noncomputable def chartFun (T j : (Fin k → ℝ) → ℝ) (r s : ℝ) : (Fin k → ℝ) → ℝ :=
  (Metric.ball (0 : Fin k → ℝ) r).indicator fun y => Real.exp (-((s ^ 2)⁻¹ * T y)) * j y

variable {q P4 J2 T j : (Fin k → ℝ) → ℝ} {r c CS CJ : ℝ}

/-- The difference quotient of the scaled integrand has a dominating function that does not depend on
the scale. -/
lemma scaled_bound (h : ChartData q P4 J2 T j r c CS CJ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → ∀ z : Fin k → ℝ,
      |(chartFun T j r s (s • z) - Real.exp (-q z)) / s ^ 2| ≤
        C * ((‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2)) := by
  obtain ⟨C4, hC4, hP4⟩ := hom_abs_le (by norm_num) h.P4_cont h.P4_hom
  obtain ⟨C2, hC2, hJ2⟩ := hom_abs_le (by norm_num) h.J2_cont h.J2_hom
  have hr := h.hr
  have hCS := h.hCS
  have hCJ := h.hCJ
  set K : ℝ := C4 + CS * r with hK
  set L : ℝ := C2 + CJ * r ^ 2 with hL
  have hK0 : 0 ≤ K := by positivity
  have hL0 : 0 ≤ L := by positivity
  refine ⟨(1 + L * r ^ 2) * K + L + (r ^ 2)⁻¹, by positivity, fun s hs z => ?_⟩
  have hz := norm_nonneg z
  have hnorm : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hs2 : 0 < s ^ 2 := by positivity
  have hqexp : Real.exp (-q z) ≤ Real.exp (-c * ‖z‖ ^ 2) :=
    Real.exp_le_exp.2 (by linarith [h.q_lower z])
  rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
  by_cases hmem : s • z ∈ Metric.ball (0 : Fin k → ℝ) r
  · have hlt : s * ‖z‖ < r := by rwa [mem_ball_zero_iff, hnorm] at hmem
    have hsz : 0 ≤ s * ‖z‖ := by positivity
    unfold chartFun
    rw [Set.indicator_of_mem hmem]
    have hT : |(s ^ 2)⁻¹ * T (s • z) - q z| ≤ s ^ 2 * (K * ‖z‖ ^ 4) := by
      have h1 := h.T_rem _ hmem
      have h2 := hP4 (s • z)
      rw [h.q_hom] at h1
      rw [hnorm] at h1 h2
      have h3 : (s ^ 2)⁻¹ * T (s • z) - q z = (s ^ 2)⁻¹ * (T (s • z) - s ^ 2 * q z) := by
        field_simp
      rw [h3, abs_mul, abs_of_pos (inv_pos.2 hs2), inv_mul_le_iff₀ hs2]
      have h4 : |T (s • z) - s ^ 2 * q z| ≤ CS * (s * ‖z‖) ^ 5 + C4 * (s * ‖z‖) ^ 4 := by
        have h5 : T (s • z) - s ^ 2 * q z =
            (T (s • z) - (s ^ 2 * q z + P4 (s • z))) + P4 (s • z) := by ring
        rw [h5]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have h6 : CS * (s * ‖z‖) ^ 5 ≤ CS * (r * (s * ‖z‖) ^ 4) := by
        rw [pow_succ']
        gcongr
      calc _ ≤ _ := h4
        _ ≤ CS * (r * (s * ‖z‖) ^ 4) + C4 * (s * ‖z‖) ^ 4 := by linarith
        _ = s ^ 2 * (s ^ 2 * (K * ‖z‖ ^ 4)) := by rw [hK]; ring
    have hj : |j (s • z) - 1| ≤ s ^ 2 * (L * ‖z‖ ^ 2) := by
      have h1 := h.j_rem _ hmem
      have h2 := hJ2 (s • z)
      rw [hnorm] at h1 h2
      have h4 : |j (s • z) - 1| ≤ CJ * (s * ‖z‖) ^ 4 + C2 * (s * ‖z‖) ^ 2 := by
        have h5 : j (s • z) - 1 = (j (s • z) - (1 + J2 (s • z))) + J2 (s • z) := by ring
        rw [h5]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have h6 : CJ * (s * ‖z‖) ^ 4 ≤ CJ * (r ^ 2 * (s * ‖z‖) ^ 2) := by
        have : (s * ‖z‖) ^ 4 = (s * ‖z‖) ^ 2 * (s * ‖z‖) ^ 2 := by ring
        rw [this]
        gcongr
      calc _ ≤ _ := h4
        _ ≤ CJ * (r ^ 2 * (s * ‖z‖) ^ 2) + C2 * (s * ‖z‖) ^ 2 := by linarith
        _ = s ^ 2 * (L * ‖z‖ ^ 2) := by rw [hL]; ring
    have hjabs : |j (s • z)| ≤ 1 + L * r ^ 2 := by
      have h1 : s ^ 2 * (L * ‖z‖ ^ 2) ≤ L * r ^ 2 := by
        have h2 : (s * ‖z‖) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hsz hlt.le 2
        calc s ^ 2 * (L * ‖z‖ ^ 2) = L * (s * ‖z‖) ^ 2 := by ring
          _ ≤ L * r ^ 2 := by gcongr
      have h2 : |j (s • z)| ≤ |j (s • z) - 1| + 1 := by
        have := abs_add_le (j (s • z) - 1) 1
        simpa using this
      linarith
    have hTl : c * ‖z‖ ^ 2 ≤ (s ^ 2)⁻¹ * T (s • z) := by
      have h1 := h.T_lower _ hmem
      rw [hnorm] at h1
      rw [← div_eq_inv_mul, le_div_iff₀ hs2]
      linarith [h1, (by ring : c * ‖z‖ ^ 2 * s ^ 2 = c * (s * ‖z‖) ^ 2)]
    have hE := abs_exp_neg_sub_le hTl (h.q_lower z)
    rw [show -(c * ‖z‖ ^ 2) = -c * ‖z‖ ^ 2 by ring] at hE
    have hE0 := Real.exp_pos (-c * ‖z‖ ^ 2)
    have hdec : Real.exp (-((s ^ 2)⁻¹ * T (s • z))) * j (s • z) - Real.exp (-q z) =
        (Real.exp (-((s ^ 2)⁻¹ * T (s • z))) - Real.exp (-q z)) * j (s • z) +
          Real.exp (-q z) * (j (s • z) - 1) := by ring
    rw [hdec]
    have hA : |(Real.exp (-((s ^ 2)⁻¹ * T (s • z))) - Real.exp (-q z)) * j (s • z)| ≤
        (s ^ 2 * (K * ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2)) * (1 + L * r ^ 2) := by
      rw [abs_mul]
      have h1 := hE.trans (mul_le_mul_of_nonneg_right hT hE0.le)
      exact mul_le_mul h1 hjabs (abs_nonneg _) (by positivity)
    have hB : |Real.exp (-q z) * (j (s • z) - 1)| ≤
        Real.exp (-c * ‖z‖ ^ 2) * (s ^ 2 * (L * ‖z‖ ^ 2)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hqexp hj (abs_nonneg _) hE0.le
    refine ((abs_add_le _ _).trans (add_le_add hA hB)).trans ?_
    have hfin : (((1 + L * r ^ 2) * K + L + (r ^ 2)⁻¹) *
        ((‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2))) * s ^ 2 -
        ((s ^ 2 * (K * ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2)) * (1 + L * r ^ 2) +
          Real.exp (-c * ‖z‖ ^ 2) * (s ^ 2 * (L * ‖z‖ ^ 2))) =
        s ^ 2 * Real.exp (-c * ‖z‖ ^ 2) * ((1 + L * r ^ 2) * K * ‖z‖ ^ 2 + L * ‖z‖ ^ 4 +
          (r ^ 2)⁻¹ * (‖z‖ ^ 2 + ‖z‖ ^ 4)) := by ring
    have hfin2 : 0 ≤ s ^ 2 * Real.exp (-c * ‖z‖ ^ 2) * ((1 + L * r ^ 2) * K * ‖z‖ ^ 2 +
        L * ‖z‖ ^ 4 + (r ^ 2)⁻¹ * (‖z‖ ^ 2 + ‖z‖ ^ 4)) := by positivity
    linarith
  · have hge : r ≤ s * ‖z‖ := by
      rw [mem_ball_zero_iff, hnorm] at hmem
      exact not_lt.1 hmem
    unfold chartFun
    rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    have h1 : 1 ≤ (r ^ 2)⁻¹ * (s * ‖z‖) ^ 2 := by
      rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ hr.le hge 2
    have hE0 := Real.exp_pos (-c * ‖z‖ ^ 2)
    calc Real.exp (-q z) ≤ Real.exp (-c * ‖z‖ ^ 2) := hqexp
      _ ≤ ((r ^ 2)⁻¹ * (s * ‖z‖) ^ 2) * Real.exp (-c * ‖z‖ ^ 2) := by
          nlinarith
      _ = ((r ^ 2)⁻¹ * (‖z‖ ^ 2 * Real.exp (-c * ‖z‖ ^ 2))) * s ^ 2 := by ring
      _ ≤ _ := by
          gcongr
          · have : 0 ≤ (1 + L * r ^ 2) * K + L := by positivity
            linarith
          · have : 0 ≤ ‖z‖ ^ 4 := by positivity
            linarith

/-- The pointwise limit of the difference quotient. -/
lemma scaled_pointwise (h : ChartData q P4 J2 T j r c CS CJ) (z : Fin k → ℝ) :
    Tendsto (fun s : ℝ => (chartFun T j r s (s • z) - Real.exp (-q z)) / s ^ 2) (𝓝[>] 0)
      (𝓝 ((J2 z - P4 z) * Real.exp (-q z))) := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
  have hball : ∀ᶠ s : ℝ in 𝓝[>] 0, s • z ∈ Metric.ball (0 : Fin k → ℝ) r := by
    have h1 : Tendsto (fun s : ℝ => s • z) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.smul_const z
    exact h1.eventually (Metric.ball_mem_nhds _ h.hr)
  have hnorm : ∀ s : ℝ, 0 < s → ‖s • z‖ = s * ‖z‖ := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  -- the scaled correction of the action
  set u : ℝ → ℝ := fun s => ((s ^ 2)⁻¹ * T (s • z) - q z) / s ^ 2 with hu
  have hulim : Tendsto u (𝓝[>] 0) (𝓝 (P4 z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun s => s * (CS * ‖z‖ ^ 5)) ?_ (by simpa using hid.mul_const (CS * ‖z‖ ^ 5))
    filter_upwards [hpos, hball] with s hs hmem
    have h1 := h.T_rem _ hmem
    rw [h.q_hom, h.P4_hom, hnorm s hs] at h1
    have h2 : u s - P4 z = (s ^ 4)⁻¹ * (T (s • z) - (s ^ 2 * q z + s ^ 4 * P4 z)) := by
      rw [hu]; field_simp; ring
    rw [Real.norm_eq_abs, h2, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by ring
  set v : ℝ → ℝ := fun s => (j (s • z) - 1) / s ^ 2 with hv
  have hvlim : Tendsto v (𝓝[>] 0) (𝓝 (J2 z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun s => s ^ 2 * (CJ * ‖z‖ ^ 4)) ?_
      (by simpa using (hid.pow 2).mul_const (CJ * ‖z‖ ^ 4))
    filter_upwards [hpos, hball] with s hs hmem
    have h1 := h.j_rem _ hmem
    rw [h.J2_hom, hnorm s hs] at h1
    have h2 : v s - J2 z = (s ^ 2)⁻¹ * (j (s • z) - (1 + s ^ 2 * J2 z)) := by
      rw [hv]; field_simp; ring
    rw [Real.norm_eq_abs, h2, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hs2 : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by simpa using hid.pow 2
  have hw : Tendsto (fun s => s ^ 2 * u s) (𝓝[>] 0) (𝓝 0) := by simpa using hs2.mul hulim
  have hwlim : Tendsto (fun s => (Real.exp (-(s ^ 2 * u s)) - 1) / s ^ 2) (𝓝[>] 0)
      (𝓝 (-P4 z)) := by
    have h1 : Tendsto (fun s => (Real.exp (-(s ^ 2 * u s)) - 1) / s ^ 2 + u s) (𝓝[>] 0)
        (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => u s ^ 2 * s ^ 2) ?_
        (by simpa using (hulim.pow 2).mul hs2)
      have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), |s ^ 2 * u s| ≤ 1 := by
        have h2 := hw.abs
        rw [abs_zero] at h2
        exact h2.eventually_le_const one_pos
      filter_upwards [hpos, hsmall] with s hs hle
      have h2 := Real.abs_exp_sub_one_sub_id_le (x := -(s ^ 2 * u s)) (by rwa [abs_neg])
      have h3 : (Real.exp (-(s ^ 2 * u s)) - 1) / s ^ 2 + u s =
          (s ^ 2)⁻¹ * (Real.exp (-(s ^ 2 * u s)) - 1 - -(s ^ 2 * u s)) := by
        field_simp; ring
      rw [Real.norm_eq_abs, h3, abs_mul, abs_of_pos (by positivity),
        inv_mul_le_iff₀ (by positivity)]
      calc _ ≤ _ := h2
        _ = _ := by ring
    simpa using h1.sub hulim
  have hmain : Tendsto (fun s => Real.exp (-q z) *
      ((Real.exp (-(s ^ 2 * u s)) - 1) / s ^ 2 * (1 + s ^ 2 * v s) + v s)) (𝓝[>] 0)
      (𝓝 (Real.exp (-q z) * (-P4 z * (1 + 0 * J2 z) + J2 z))) :=
    ((hwlim.mul ((hs2.mul hvlim).const_add 1)).add hvlim).const_mul _
  have hval : Real.exp (-q z) * (-P4 z * (1 + 0 * J2 z) + J2 z) =
      (J2 z - P4 z) * Real.exp (-q z) := by ring
  rw [hval] at hmain
  refine hmain.congr' ?_
  filter_upwards [hpos, hball] with s hs hmem
  unfold chartFun
  rw [Set.indicator_of_mem hmem]
  have hsne : s ≠ 0 := hs.ne'
  have h1 : (s ^ 2)⁻¹ * T (s • z) = q z + s ^ 2 * u s := by rw [hu]; field_simp; ring
  have h2 : j (s • z) = 1 + s ^ 2 * v s := by rw [hv]; field_simp; ring
  rw [h1, neg_add, Real.exp_add, h2]
  field_simp
  ring

lemma chartFun_measurable (h : ChartData q P4 J2 T j r c CS CJ) (s : ℝ) :
    Measurable (chartFun T j r s) := by
  have h1 := h.T_meas
  have h2 := h.j_meas
  unfold chartFun
  exact Measurable.indicator (by fun_prop) measurableSet_ball

lemma bound_integrable (h : ChartData q P4 J2 T j r c CS CJ) (C : ℝ) :
    Integrable fun z : Fin k → ℝ => C * ((‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2)) := by
  refine (((integrable_pow_mul_exp 2 h.hc).add (integrable_pow_mul_exp 4 h.hc)).const_mul C).congr
    (Eventually.of_forall fun z => ?_)
  simp only [Pi.add_apply]
  ring

lemma weight_integrable (h : ChartData q P4 J2 T j r c CS CJ) :
    Integrable fun z : Fin k → ℝ => Real.exp (-q z) := by
  simpa using integrable_mul_weight (g := fun _ => 1) (C := 1) 0 h.hc h.q_cont h.q_lower
    continuous_const (by simp)

/-- The scaled integral is `∫ exp(-q) + s² ∫ (J₂ - P₄) exp(-q) + o(s²)`. -/
lemma scaled_limit (h : ChartData q P4 J2 T j r c CS CJ) :
    Tendsto (fun s : ℝ => ((∫ z, chartFun T j r s (s • z)) - ∫ z, Real.exp (-q z)) / s ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z, (J2 z - P4 z) * Real.exp (-q z))) := by
  obtain ⟨C, _, hC⟩ := scaled_bound h
  have hw := weight_integrable h
  have hmeas : ∀ s : ℝ, Measurable fun z : Fin k → ℝ =>
      (chartFun T j r s (s • z) - Real.exp (-q z)) / s ^ 2 := fun s => by
    have h1 := (chartFun_measurable h s).comp (measurable_const_smul s)
    have h2 := h.q_cont.measurable
    exact (h1.sub (by fun_prop)).div_const _
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Fin k → ℝ))) (l := 𝓝[>] (0 : ℝ))
    (F := fun s z => (chartFun T j r s (s • z) - Real.exp (-q z)) / s ^ 2)
    (f := fun z => (J2 z - P4 z) * Real.exp (-q z))
    (fun z => C * ((‖z‖ ^ 2 + ‖z‖ ^ 4) * Real.exp (-c * ‖z‖ ^ 2)))
    (Eventually.of_forall fun s => (hmeas s).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall fun z => hC s hs z)
    (bound_integrable h C) (Eventually.of_forall fun z => scaled_pointwise h z)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : (0 : ℝ) < s := hs
  have hFi : Integrable fun z : Fin k → ℝ =>
      (chartFun T j r s (s • z) - Real.exp (-q z)) / s ^ 2 :=
    (bound_integrable h C).mono' (hmeas s).aestronglyMeasurable
      (Eventually.of_forall fun z => hC s hs z)
  have hgi : Integrable fun z : Fin k → ℝ => chartFun T j r s (s • z) := by
    refine ((hFi.mul_const (s ^ 2)).add hw).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [integral_div, integral_sub hgi hw]

end Scaled

end LaplaceFirst

end PCMMassGap
