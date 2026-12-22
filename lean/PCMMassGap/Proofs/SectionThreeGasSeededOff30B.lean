-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeomFacts30B
import Mathlib

/-!
# Section 3, families with seeds: spins outside of the chart

A relative spin that is not in the chart with an angle of size at most `√2 R t` stays outside of the open set of the
smaller angles under small moves. The images of the closed balls of the chart are compact.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (m : ℕ) [NeZero m]

/-- The angles of the profiles are small against the chart. -/
lemma seeh_chart_small (h : SeeReg K 𝒟) (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) :
    2 * (𝒟.R * 𝒟.t) ^ 2 < 𝒟.chart.r₀ ^ 2 := by
  have hr₀ : 0 < 𝒟.chart.r₀ := 𝒟.chart.r₀_pos
  have hell : 100 ≤ 𝒟.ell := h.ell_ge
  have he0 : 0 < 𝒟.ell := by linarith
  have hp1 : 1 ≤ 𝒟.p := (one_le_pow₀ (by linarith)).trans h.p_lo
  have hp2 : 𝒟.p ≤ Real.exp (𝒟.ell / 100) := (le_self_pow₀ hp1 (by norm_num)).trans h.p_hi
  -- the powers of `ell` are at most `p`
  have hp3 : 8 * 𝒟.ell ^ 6 ≤ 𝒟.p := by
    refine le_trans ?_ h.p_lo
    calc 8 * 𝒟.ell ^ 6 ≤ 𝒟.ell * 𝒟.ell ^ 6 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 𝒟.ell ^ 7 := by ring
      _ ≤ 𝒟.ell ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h1 : 1 ≤ 𝒟.ell * 𝒟.chart.r₀ := by
    have := mul_le_mul_of_nonneg_right hr hr₀.le
    rwa [inv_mul_cancel₀ hr₀.ne'] at this
  have hE : Real.exp (-(𝒟.ell / 2)) ^ 2 * Real.exp (𝒟.ell / 100) ^ 3 < 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    refine (Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero
    push_cast; linarith
  have h2 : 2 * (𝒟.R * 𝒟.t) ^ 2 * 𝒟.ell ^ 2 < 1 := by
    have h3 : (𝒟.R : ℝ) ^ 2 ≤ (2 * 𝒟.ell ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h.R_hi 2
    have hx : 0 ≤ Real.exp (-(𝒟.ell / 2)) ^ 2 := by positivity
    calc 2 * (𝒟.R * 𝒟.t) ^ 2 * 𝒟.ell ^ 2
        = (𝒟.R : ℝ) ^ 2 * (2 * 𝒟.ell ^ 2 * (Real.exp (-(𝒟.ell / 2)) ^ 2 * 𝒟.p ^ 2)) := by rw [h.t_eq]; ring
      _ ≤ (2 * 𝒟.ell ^ 2) ^ 2 * (2 * 𝒟.ell ^ 2 * (Real.exp (-(𝒟.ell / 2)) ^ 2 * 𝒟.p ^ 2)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = Real.exp (-(𝒟.ell / 2)) ^ 2 * (𝒟.p ^ 2 * (8 * 𝒟.ell ^ 6)) := by ring
      _ ≤ Real.exp (-(𝒟.ell / 2)) ^ 2 * (𝒟.p ^ 2 * 𝒟.p) := by gcongr
      _ = Real.exp (-(𝒟.ell / 2)) ^ 2 * 𝒟.p ^ 3 := by ring
      _ ≤ Real.exp (-(𝒟.ell / 2)) ^ 2 * Real.exp (𝒟.ell / 100) ^ 3 := by gcongr
      _ < 1 := hE
  have h4 : 1 ≤ 𝒟.ell ^ 2 * 𝒟.chart.r₀ ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ h1
  by_contra hcon
  push Not at hcon
  have h5 := mul_le_mul_of_nonneg_right hcon (sq_nonneg 𝒟.ell)
  linarith

/-- A point whose coordinates have a small sum of squares lies in the ball of the chart. -/
lemma seeh_mem_ball {d : ℕ} {ρ r₀ : ℝ} (hr₀ : 0 < r₀) (hρ : ρ < r₀ ^ 2) {y : Fin d → ℝ} (hy : ∑ a, y a ^ 2 ≤ ρ) :
    y ∈ Metric.ball (0 : Fin d → ℝ) r₀ := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]
  intro a
  rw [Real.norm_eq_abs]
  have h1 : y a ^ 2 ≤ ∑ a, y a ^ 2 := Finset.single_le_sum (f := fun a => y a ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ a)
  exact abs_lt_of_sq_lt_sq (by linarith) hr₀.le

/-- A spin that is not in the chart with a small angle stays outside of the open set of smaller angles, if the radius of
the chart is at least `1 / log H`. -/
lemma seeh_off_near (h : SeeReg K 𝒟) (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) {V : TorusConfig M m}
    {u : TorusConfig M (m * 𝒟.L)} {x : TorusSite (m * 𝒟.L)} (hx : ¬𝒟.SeeOnA m {x} V u) {r : ℕ}
    (v : Fin r → TorusSite m → Fin M.dim → ℝ) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x ∈ 𝒟.chart.W₀ →
      2 * (𝒟.R * 𝒟.t) ^ 2 ≤ ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a ^ 2 := by
  have hsmall := seeh_chart_small h hr
  set ρ : ℝ := 2 * (𝒟.R * 𝒟.t) ^ 2 with hρ
  have hcont : Continuous fun θ : Fin r → ℝ => 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x := by
    unfold GasData.seeSpin moveCfg
    exact continuous_const.mul ((𝒟.chart.exp_cont.comp (by fun_prop)).mul continuous_const).inv
  have hzero : 𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x = 𝒟.seeSpin m V u x := by rw [moveCfg_zero]
  by_cases hW : 𝒟.seeSpin m V u x ∈ 𝒟.chart.W₀
  · have h1 : ρ < ∑ a, 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2 := by
      by_contra hle
      push Not at hle
      refine hx fun y hy => ?_
      rw [Finset.mem_singleton.1 hy]
      exact ⟨hW, hle⟩
    have h2 : ContinuousAt (fun g => ∑ a, 𝒟.chart.psi g a ^ 2) (𝒟.seeSpin m V u x) := by
      have h3 := 𝒟.chart.psi_cont.continuousAt (𝒟.chart.W₀_open.mem_nhds hW)
      exact tendsto_finsetSum _ fun a _ => ((continuous_apply a).continuousAt.comp h3).pow 2
    have h4 : ContinuousAt (fun θ : Fin r → ℝ =>
        ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a ^ 2) 0 :=
      ContinuousAt.comp (f := fun θ : Fin r → ℝ => 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x)
        (g := fun g => ∑ a, 𝒟.chart.psi g a ^ 2) (by rw [hzero]; exact h2) hcont.continuousAt
    have h5 : ρ < ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x) a ^ 2 := by rw [hzero]; exact h1
    filter_upwards [continuousAt_const.eventually_lt h4 h5] with θ hθ _ using hθ.le
  · -- the closed ball of angles has a compact image inside the chart
    set S : Set (Fin M.dim → ℝ) := {y | ∑ a, y a ^ 2 ≤ ρ} with hS
    have hSball : S ⊆ Metric.ball 0 𝒟.chart.r₀ := fun y hy => seeh_mem_ball 𝒟.chart.r₀_pos hsmall hy
    have hSclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
    have hScomp : IsCompact S := (isCompact_closedBall (0 : Fin M.dim → ℝ) 𝒟.chart.r₀).of_isClosed_subset hSclosed
      (hSball.trans Metric.ball_subset_closedBall)
    have hC : IsClosed (expG M 𝒟.T '' S) := (hScomp.image 𝒟.chart.exp_cont).isClosed
    have h0 : 𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x ∈ (expG M 𝒟.T '' S)ᶜ := by
      rw [hzero]
      rintro ⟨y, hy, hyx⟩
      exact hW (hyx ▸ (𝒟.chart.psi_exp y (hSball hy)).1)
    filter_upwards [hcont.continuousAt.eventually_mem (hC.isOpen_compl.mem_nhds h0)] with θ hθ hmem
    by_contra hlt
    push Not at hlt
    exact hθ ⟨_, hlt.le, (𝒟.chart.exp_psi _ hmem).2⟩

/-- A spin that is not in the chart with a small angle stays outside of the open set of smaller angles. -/
lemma see_off_near (h : SeeReg K 𝒟) {V : TorusConfig M m} {u : TorusConfig M (m * 𝒟.L)}
    {x : TorusSite (m * 𝒟.L)} (hx : ¬𝒟.SeeOnA m {x} V u) {r : ℕ} (v : Fin r → TorusSite m → Fin M.dim → ℝ) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), 𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x ∈ 𝒟.chart.W₀ →
      2 * (𝒟.R * 𝒟.t) ^ 2 ≤ ∑ a, 𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a ^ 2 :=
  seeh_off_near m h (GasData.seeh_chart_rad h) hx v

end PCMMassGap
