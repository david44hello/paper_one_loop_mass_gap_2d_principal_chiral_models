-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Minimizers that depend smoothly on a parameter

`projs_argmin`: let `h (B, y)` be nine times differentiable and let `y ↦ h (B₀, y)` grow at least like `c |y|²` around
its minimum at `0`. Then all local minimizers near `0` for parameters near `B₀` are the values of one function of
the parameter, which is eight times differentiable. This is the implicit function theorem for the critical
equation. The growth makes the second derivative at the minimum invertible.
-/

@[expose] public section

namespace PCMMassGap

open Filter
open scoped Topology ContDiff

/-- A function with quadratic growth at a minimum has a nonzero second derivative. -/
lemma projs_second_ne {φ φ' : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (h1 : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt φ (φ' t) t)
    (h0 : φ' 0 = 0) (h2 : HasDerivAt φ' 0 0) (hg : ∀ᶠ t in 𝓝 (0 : ℝ), φ 0 + c * t ^ 2 ≤ φ t) : False := by
  -- the difference quotient of `φ'` tends to zero, so `|φ' t| ≤ (c / 2) |t|` near zero
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), |φ' t| ≤ c / 2 * |t| := by
    have h4 := (hasDerivAt_iff_isLittleO_nhds_zero.mp h2).bound (half_pos hc)
    filter_upwards [h4] with t ht
    simpa [h0] using ht
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h1.and (h3.and hg))
  have hhalf : ∀ t ∈ Set.Icc (0 : ℝ) (r / 2), t ∈ Metric.ball (0 : ℝ) r := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]; linarith [ht.2]
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  have h5 := (convex_Icc (0 : ℝ) (r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ) (f' := φ')
    (C := c / 2 * (r / 2)) (fun t ht => (hball t (hhalf t ht)).1.hasDerivWithinAt) (fun t ht => by
      refine ((hball t (hhalf t ht)).2.1).trans ?_
      rw [abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 (half_pos hc).le)
    (Set.left_mem_Icc.mpr hr2.le) (Set.right_mem_Icc.mpr hr2.le)
  have h6 := (hball (r / 2) (hhalf _ (Set.right_mem_Icc.mpr hr2.le))).2.2
  rw [Real.norm_eq_abs, sub_zero, Real.norm_of_nonneg hr2.le] at h5
  have h7 := (le_abs_self _).trans h5
  nlinarith [mul_pos hc (mul_pos hr2 hr2)]

/-- An injective linear map from a finite-dimensional space to its dual is invertible. -/
lemma projs_invertible {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : F →L[ℝ] (F →L[ℝ] ℝ)) (hA : Function.Injective A) : A.IsInvertible := by
  have h1 : Module.finrank ℝ F = Module.finrank ℝ (F →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := ℝ)).finrank_eq]
    exact (Subspace.dual_finrank_eq (K := ℝ) (V := F)).symm
  let e : F ≃ₗ[ℝ] (F →L[ℝ] ℝ) := LinearEquiv.ofInjectiveOfFinrankEq (A : F →ₗ[ℝ] (F →L[ℝ] ℝ)) hA h1
  exact ⟨e.toContinuousLinearEquiv, by ext x; rfl⟩

/-- **Local minimizers depend smoothly on the parameter.** -/
theorem projs_argmin {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {h : E × F → ℝ} {B₀ : E}
    (hs : ContDiff ℝ ω h) {c : ℝ} (hc : 0 < c)
    (hg : ∀ᶠ y in 𝓝 (0 : F), h (B₀, 0) + c * ‖y‖ ^ 2 ≤ h (B₀, y)) :
    ∃ G : E → F, ContDiffAt ℝ 8 G B₀ ∧ G B₀ = 0 ∧
      ∀ᶠ p in 𝓝 (B₀, (0 : F)), IsLocalMin (fun y => h (p.1, y)) p.2 → G p.1 = p.2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hdiff : Differentiable ℝ h := hs.differentiable (by simp)
  let f : E × F → (F →L[ℝ] ℝ) := fun p => (fderiv ℝ h p).comp (ContinuousLinearMap.inr ℝ E F)
  have hf : ContDiff ℝ 8 f := (hs.fderiv_right (m := 8) (by exact le_top)).clm_comp contDiff_const
  have hpart : ∀ p : E × F, HasFDerivAt (fun y => h (p.1, y)) (f p) p.2 := fun p =>
    (hdiff p).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hcrit : ∀ p : E × F, IsLocalMin (fun y => h (p.1, y)) p.2 → f p = 0 := fun p hp =>
    hp.hasFDerivAt_eq_zero (hpart p)
  have hmin0 : f (B₀, 0) = 0 := hcrit (B₀, 0) (by
    filter_upwards [hg] with y hy
    have : 0 ≤ c * ‖y‖ ^ 2 := by positivity
    linarith)
  have hu : ContDiffAt ℝ 8 f (B₀, (0 : F)) := hf.contDiffAt
  have hinj : Function.Injective (fderiv ℝ f (B₀, 0) ∘L ContinuousLinearMap.inr ℝ E F) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hne
    have hline : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t • v) v t := fun t => by
      simpa using (hasDerivAt_id t).smul_const v
    refine projs_second_ne (φ := fun t => h (B₀, t • v)) (φ' := fun t => f (B₀, t • v) v)
      (c := c * ‖v‖ ^ 2) (by positivity) (Eventually.of_forall fun t => ?_) (by simp [hmin0]) ?_ ?_
    · exact HasFDerivAt.comp_hasDerivAt (l := fun y : F => h (B₀, y)) t (hpart (B₀, t • v)) (hline t)
    · have h1 : HasFDerivAt f (fderiv ℝ f (B₀, 0)) (B₀, (0 : ℝ) • v) := by
        rw [zero_smul]; exact (hu.differentiableAt (by norm_num)).hasFDerivAt
      have h2 : HasDerivAt (fun t : ℝ => (B₀, t • v)) ((0 : E), v) 0 :=
        (hasDerivAt_const (0 : ℝ) B₀).prodMk (hline 0)
      have h3 := h1.comp_hasDerivAt (0 : ℝ) h2
      have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) v)
      have h5 : fderiv ℝ f (B₀, 0) ((0 : E), v) = 0 := hv
      simpa [h5] using h4
    · have h1 : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
        have := (hline 0).continuousAt.tendsto
        simpa using this
      filter_upwards [h1.eventually hg] with t ht
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at ht
      simp only [zero_smul]
      linarith
  have hinv := projs_invertible _ hinj
  refine ⟨hu.implicitFunction (by norm_num) hinv, hu.contDiffAt_implicitFunction (by norm_num) hinv,
    hu.implicitFunction_apply_self (by norm_num) hinv, ?_⟩
  filter_upwards [hu.eventually_apply_eq_iff_implicitFunction (by norm_num) hinv] with p hp hmin
  exact hp.mp ((hcrit p hmin).trans hmin0.symm)

end PCMMassGap
