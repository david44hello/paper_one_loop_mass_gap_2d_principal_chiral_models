-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldBase30B
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib

/-!
# Section 3, the gas of one step: derivatives under the integral, second moments of the field

* `old_local`: a function with `C8Bound` has bounded derivatives near each base point, with a constant that does not
  depend on the function.
* `old_integral`: `C8Bound` of an integral.
* `old_moment`: the second moment of the field on a set of fine sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ContDiff Topology
open MeasureTheory Classical Filter

/-! ### 1. Differentiation under the integral, on an open set -/

section Param

variable {r : ℕ} {G Ω : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace Ω]
  {μ : Measure Ω} {U : Set (Fin r → ℝ)}

/-- The derivative in finitely many parameters is a limit of difference quotients, so it is measurable. -/
lemma old_meas_fderiv {Φ : (Fin r → ℝ) → Ω → G} (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (Φ θ) μ)
    {θ₀ : Fin r → ℝ} (h0 : θ₀ ∈ U) (hd : ∀ w, DifferentiableAt ℝ (fun θ => Φ θ w) θ₀) :
    AEStronglyMeasurable (fun w => fderiv ℝ (fun θ => Φ θ w) θ₀) μ := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU θ₀ h0
  let e : Fin r → Fin r → ℝ := fun i => Pi.single i 1
  let cc : ℕ → ℝ := fun n => 2 * (n + 1) / δ
  have hcpos : ∀ n, 0 < cc n := fun n => by positivity
  have hct : Tendsto (fun n => ‖cc n‖) atTop atTop := by
    have h1 : Tendsto (fun n : ℕ => (2 / δ) * ((n : ℝ) + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    refine h1.congr fun n => ?_
    rw [Real.norm_of_nonneg (hcpos n).le]; ring
  have hin : ∀ i n, θ₀ + (cc n)⁻¹ • e i ∈ U := fun i n => hδU (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg (hcpos n).le]
    have h1 : ‖e i‖ ≤ 1 := by simp [e, Pi.norm_single]
    have h2 : (cc n)⁻¹ ≤ δ / 2 := by
      rw [inv_le_comm₀ (hcpos n) (by positivity)]
      simp only [cc]
      rw [inv_div]
      exact div_le_div_of_nonneg_right (by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hδ.le
    calc (cc n)⁻¹ * ‖e i‖ ≤ δ / 2 * 1 := mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ < δ := by linarith)
  have hdir : ∀ i, AEStronglyMeasurable (fun w => fderiv ℝ (fun θ => Φ θ w) θ₀ (e i)) μ := fun i =>
    aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n w => cc n • (Φ (θ₀ + (cc n)⁻¹ • e i) w - Φ θ₀ w))
      (fun n => ((hm _ (hin i n)).sub (hm _ h0)).const_smul (cc n))
      (Eventually.of_forall fun w => (hd w).hasFDerivAt.lim (e i) hct)
  have hsum : ∀ w, fderiv ℝ (fun θ => Φ θ w) θ₀ = ∑ i, ContinuousLinearMap.smulRightL ℝ (Fin r → ℝ) G
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i) (fderiv ℝ (fun θ => Φ θ w) θ₀ (e i)) := by
    intro w
    ext θ
    have h1 : θ = ∑ i, θ i • e i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp only [Pi.smul_apply, e, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro i _ hij
        simp only [Pi.smul_apply, e, Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    conv_lhs => rw [h1, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  refine AEStronglyMeasurable.congr ?_ (Eventually.of_forall fun w => (hsum w).symm)
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact (ContinuousLinearMap.continuous _).comp_aestronglyMeasurable (hdir i)

variable [CompleteSpace G] {F : (Fin r → ℝ) → Ω → G} {B : Ω → ℝ}

/-- Measurability of all derivatives. -/
lemma old_meas_deriv (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (F θ) μ)
    (hf : ∀ w, ContDiffOn ℝ 8 (fun θ => F θ w) U) {k : ℕ} (hk : k ≤ 8) :
    ∀ θ ∈ U, AEStronglyMeasurable (fun w => iteratedFDeriv ℝ k (fun θ => F θ w) θ) μ := by
  induction k with
  | zero =>
    intro θ hθ
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ (Fin r → ℝ) G).symm.continuous).comp_aestronglyMeasurable (hm θ hθ)
  | succ k ih =>
    intro θ hθ
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    refine ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin r → ℝ)
      G).symm.continuous).comp_aestronglyMeasurable ?_
    refine old_meas_fderiv (Φ := fun θ w => iteratedFDeriv ℝ k (fun θ => F θ w) θ) hU (ih (by omega)) hθ fun w => ?_
    exact ((hf w).contDiffAt (hU.mem_nhds hθ)).differentiableAt_iteratedFDeriv (by exact_mod_cast hk)

/-- One step of differentiation under the integral. -/
lemma old_step (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (F θ) μ)
    (hf : ∀ w, ContDiffOn ℝ 8 (fun θ => F θ w) U) (hB : Integrable B μ)
    (hbd : ∀ w, ∀ k : ℕ, k ≤ 8 → ∀ θ ∈ U, ‖iteratedFDeriv ℝ k (fun θ => F θ w) θ‖ ≤ B w) {k : ℕ} (hk : k < 8)
    {θ : Fin r → ℝ} (hθ : θ ∈ U) :
    HasFDerivAt (fun θ => ∫ w, iteratedFDeriv ℝ k (fun θ => F θ w) θ ∂μ)
      (∫ w, fderiv ℝ (iteratedFDeriv ℝ k (fun θ => F θ w)) θ ∂μ) θ := by
  have hd : ∀ w, ∀ θ ∈ U, DifferentiableAt ℝ (iteratedFDeriv ℝ k fun θ => F θ w) θ := fun w θ hθ =>
    ((hf w).contDiffAt (hU.mem_nhds hθ)).differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
  have hmk := old_meas_deriv hU hm hf hk.le
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hθ) (bound := B)
    (Filter.eventually_of_mem (hU.mem_nhds hθ) hmk) ?_ ?_ (Eventually.of_forall fun w θ' hθ' => ?_) hB
    (Eventually.of_forall fun w θ' hθ' => (hd w θ' hθ').hasFDerivAt)
  · exact hB.mono' (hmk θ hθ) (Eventually.of_forall fun w => hbd w k hk.le θ hθ)
  · exact old_meas_fderiv (Φ := fun θ w => iteratedFDeriv ℝ k (fun θ => F θ w) θ) hU hmk hθ fun w => hd w θ hθ
  · rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hbd w (k + 1) hk θ' hθ'

/-- All derivatives under the integral. -/
lemma old_deriv_integral (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (F θ) μ)
    (hf : ∀ w, ContDiffOn ℝ 8 (fun θ => F θ w) U) (hB : Integrable B μ)
    (hbd : ∀ w, ∀ k : ℕ, k ≤ 8 → ∀ θ ∈ U, ‖iteratedFDeriv ℝ k (fun θ => F θ w) θ‖ ≤ B w) {k : ℕ} (hk : k ≤ 8) :
    ∀ θ ∈ U, iteratedFDeriv ℝ k (fun θ => ∫ w, F θ w ∂μ) θ = ∫ w, iteratedFDeriv ℝ k (fun θ => F θ w) θ ∂μ := by
  induction k with
  | zero =>
    intro θ _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ (Fin r → ℝ) G).symm.toContinuousLinearEquiv.integral_comp_comm
      (F θ)).symm
  | succ k ih =>
    intro θ hθ
    have h1 := old_step hU hm hf hB hbd (Nat.lt_of_succ_le hk) hθ
    have h2 : iteratedFDeriv ℝ k (fun θ => ∫ w, F θ w ∂μ) =ᶠ[𝓝 θ]
        fun θ => ∫ w, iteratedFDeriv ℝ k (fun θ => F θ w) θ ∂μ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hθ) (ih (Nat.le_of_succ_le hk))
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [h2.fderiv_eq, h1.fderiv]
    let Λ := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Fin r → ℝ) G).symm.toContinuousLinearEquiv
    have h3 := ContinuousLinearEquiv.integral_comp_comm (μ := μ) (𝕜 := ℝ) Λ
      fun w => fderiv ℝ (iteratedFDeriv ℝ k fun θ => F θ w) θ
    exact h3.symm

/-- The integral is smooth. -/
lemma old_smooth_integral (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (F θ) μ)
    (hf : ∀ w, ContDiffOn ℝ 8 (fun θ => F θ w) U) (hB : Integrable B μ)
    (hbd : ∀ w, ∀ k : ℕ, k ≤ 8 → ∀ θ ∈ U, ‖iteratedFDeriv ℝ k (fun θ => F θ w) θ‖ ≤ B w) :
    ContDiffOn ℝ 8 (fun θ => ∫ w, F θ w ∂μ) U := by
  have hw : ∀ k : ℕ, k ≤ 8 → Set.EqOn (iteratedFDerivWithin ℝ k (fun θ => ∫ w, F θ w ∂μ) U)
      (fun θ => ∫ w, iteratedFDeriv ℝ k (fun θ => F θ w) θ ∂μ) U := fun k hk θ hθ =>
    (iteratedFDerivWithin_of_isOpen k hU hθ).trans (old_deriv_integral hU hm hf hB hbd hk θ hθ)
  refine contDiffOn_of_continuousOn_differentiableOn (n := 8) (fun k hk => ?_) fun k hk => ?_
  · have hk' : k ≤ 8 := by exact_mod_cast hk
    refine ContinuousOn.congr (fun θ hθ => ContinuousAt.continuousWithinAt ?_) (hw k hk')
    refine continuousAt_of_dominated (bound := B)
      (Filter.eventually_of_mem (hU.mem_nhds hθ) (old_meas_deriv hU hm hf hk'))
      (Filter.eventually_of_mem (hU.mem_nhds hθ) fun θ' hθ' => Eventually.of_forall fun w => hbd w k hk' θ' hθ') hB
      (Eventually.of_forall fun w => ?_)
    exact ((hf w).contDiffAt (hU.mem_nhds hθ)).continuousAt_iteratedFDeriv (by exact_mod_cast hk')
  · have hk' : k < 8 := by exact_mod_cast hk
    refine DifferentiableOn.congr (fun θ hθ => ?_) (hw k hk'.le)
    exact (old_step hU hm hf hB hbd hk' hθ).differentiableAt.differentiableWithinAt

end Param

/-! ### 2. Uniform local bounds -/

/-- Derivatives of a linear map. -/
lemma old_clm_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : E →L[ℝ] F) (x : E) {D s : ℝ} (hD : 0 ≤ D) (hs : 0 ≤ s) (hJ : ‖J‖ ≤ D * s) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y => J y) x‖ ≤ D ^ i * s := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have h2 : fderiv ℝ (fun y => J y) = fun _ => J := by funext y; exact J.fderiv
  rw [← norm_iteratedFDeriv_fderiv, h2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]; exact hJ
  · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]; positivity

section Local

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {S : Type}
  {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)}

/-- **Uniform local bounds.** -/
theorem old_local (hT : IsLieFrame M T) (ht : 0 < t) (X : Finset S) (hdist : ∀ x ∈ X, 0 ≤ dist x) {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) (q : S → M.G) (hq : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (f : (S → M.G) → ℝ) (K : ℝ), C8Bound M T dist t dom f K → DependsOnSites X f →
      ContDiffOn ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) (Metric.ball 0 ρ) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ,
        ‖iteratedFDeriv ℝ n (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) θ‖ ≤ C * K := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hlog⟩ := LogCurve.exists_log_curve hT
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp hq
  let J : S → (Fin r → ℝ) →L[ℝ] (Fin M.dim → ℝ) := fun x => ∑ i : Fin r,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight (v i x)
  have hJ : ∀ θ x, moveCfg M T v θ q x = expG M T (J x θ) * q x := fun θ x => by
    unfold moveCfg
    congr 2
    funext a
    simp [J, Finset.sum_apply]
  let w : S → ℝ := fun x => min 1 (t * (1 + dist x) ^ 8)
  have hw : ∀ x ∈ X, 0 < w x := fun x hx => by
    have := hdist x hx
    exact lt_min one_pos (by positivity)
  set D : ℝ := 1 + ∑ x ∈ X, ‖J x‖ / w x with hD
  have hsn : ∀ x ∈ X, 0 ≤ ‖J x‖ / w x := fun x hx => div_nonneg (norm_nonneg _) (hw x hx).le
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg hsn)
  have hJD : ∀ x ∈ X, ‖J x‖ ≤ D * w x := fun x hx => by
    rw [← div_le_iff₀ (hw x hx)]
    have := Finset.single_le_sum hsn hx
    linarith
  set Q : ℝ := 1 + ∑ x ∈ X, ‖J x‖ with hQ
  have hQ1 : 1 ≤ Q := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hJQ : ∀ x ∈ X, ‖J x‖ ≤ Q := fun x hx => by
    have := Finset.single_le_sum (f := fun x => ‖J x‖) (fun _ _ => norm_nonneg _) hx
    linarith
  have hE1 : 1 ≤ C₁ * D := one_le_mul_of_one_le_of_one_le hC₁ hD1
  refine ⟨min ρ₁ (r₁ / Q), (8 : ℕ).factorial * (C₁ * D) ^ 8, lt_min hρ₁ (by positivity), by positivity,
    fun f K hf hX => ?_⟩
  have key : ∀ θ₀ ∈ Metric.ball (0 : Fin r → ℝ) (min ρ₁ (r₁ / Q)),
      ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) θ₀ ∧ ∀ n : ℕ, n ≤ 8 →
        ‖iteratedFDeriv ℝ n (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) θ₀‖ ≤
          (8 : ℕ).factorial * (C₁ * D) ^ 8 * K := by
    intro θ₀ hθ₀
    have hq₀ : moveCfg M T v θ₀ q ∈ dom := hball θ₀ (Metric.ball_subset_ball (min_le_left _ _) hθ₀)
    have hθn : ‖θ₀‖ < r₁ / Q := by
      rw [mem_ball_zero_iff] at hθ₀; exact hθ₀.trans_le (min_le_right _ _)
    have hex : ∀ x ∈ X, ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y θ₀ ∧ y θ₀ = 0 ∧
        (∀ᶠ θ in 𝓝 θ₀, expG M T (J x θ) * expG M T (0 : Fin M.dim → ℝ) =
          expG M T (y θ) * expG M T (J x θ₀)) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y θ₀‖ ≤ (C₁ * D) ^ i * w x := by
      intro x hx
      refine hlog θ₀ (fun θ => J x θ) (fun _ => 0) (J x).contDiff.contDiffAt contDiffAt_const ?_ rfl D (w x)
        (by linarith) (hw x hx) (min_le_left _ _) (fun i hi _ => old_clm_deriv (J x) θ₀ (by linarith) (hw x hx).le
          (hJD x hx) hi) fun i hi _ => ?_
      · calc ‖J x θ₀‖ ≤ Q * (r₁ / Q) := ((J x).le_opNorm θ₀).trans
              (mul_le_mul (hJQ x hx) hθn.le (norm_nonneg _) (by linarith))
          _ = r₁ := by field_simp
      · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
        have := (hw x hx).le
        positivity
    choose! y hy1 hy2 hy3 hy4 using hex
    have hal := hf.along hX ht hdist hq₀ (θ₀ := θ₀) (y := fun θ x => y x θ) (fun x hx => hy1 x hx)
      (fun x hx => hy2 x hx) (D := C₁ * D) (by linarith) fun x hx i hi1 hi => (hy4 x hx i hi1 hi).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
    have hev : (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) =ᶠ[𝓝 θ₀]
        fun θ => f fun x => expG M T (y x θ) * moveCfg M T v θ₀ q x := by
      have h1 : ∀ᶠ θ in 𝓝 θ₀, ∀ x ∈ X, expG M T (J x θ) * expG M T (0 : Fin M.dim → ℝ) =
          expG M T (y x θ) * expG M T (J x θ₀) := (Filter.eventually_all_finset X).mpr fun x hx => hy3 x hx
      filter_upwards [h1] with θ hθ
      refine hX _ _ fun x hx => ?_
      have h2 := hθ x hx
      rw [expG_zero, mul_one] at h2
      rw [hJ, hJ, h2, mul_assoc]
    have hK := hf.nonneg hq₀
    refine ⟨hal.1.congr_of_eventuallyEq hev, fun n hn => ?_⟩
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (hal.2 n hn).trans ?_
    have h3 : (n.factorial : ℝ) ≤ (8 : ℕ).factorial := by exact_mod_cast Nat.factorial_le hn
    have h4 : (C₁ * D) ^ n ≤ (C₁ * D) ^ 8 := pow_le_pow_right₀ hE1 hn
    calc (n.factorial : ℝ) * K * (C₁ * D) ^ n ≤ (8 : ℕ).factorial * K * (C₁ * D) ^ 8 := by gcongr
      _ = _ := by ring
  exact ⟨fun θ hθ => (key θ hθ).1.contDiffWithinAt, fun n hn θ hθ => (key θ hθ).2 n hn⟩

/-- **`C8Bound` of an integral.** -/
theorem old_integral (hT : IsLieFrame M T) (ht : 0 < t) (X : Finset S) (hdist : ∀ x ∈ X, 0 ≤ dist x)
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ q ∈ dom,
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {G : (S → M.G) → Ω → ℝ} {K : Ω → ℝ}
    (hG : ∀ w, C8Bound M T dist t dom (fun q => G q w) (K w)) (hX : ∀ w, DependsOnSites X fun q => G q w)
    (hm : ∀ q ∈ dom, AEStronglyMeasurable (G q) μ) (hK : Integrable K μ) :
    C8Bound M T dist t dom (fun q => ∫ w, G q w ∂μ) (∫ w, K w ∂μ) := by
  intro r v hv q hq
  obtain ⟨ρ₀, C, hρ₀, hC, h⟩ := old_local hT ht X hdist v q (hdom r v q hq)
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hdom r v q hq)
  set ρ := min ρ₀ ρ₁ with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hsub : Metric.ball (0 : Fin r → ℝ) ρ ⊆ Metric.ball 0 ρ₀ := Metric.ball_subset_ball (min_le_left _ _)
  have h0 : (0 : Fin r → ℝ) ∈ Metric.ball (0 : Fin r → ℝ) ρ := Metric.mem_ball_self hρ
  have hU := Metric.isOpen_ball (x := (0 : Fin r → ℝ)) (ε := ρ)
  have hm' : ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ, AEStronglyMeasurable (fun w => G (moveCfg M T v θ q) w) μ :=
    fun θ hθ => hm _ (hball θ (Metric.ball_subset_ball (min_le_right _ _) hθ))
  have hf := fun w => (h (fun q => G q w) (K w) (hG w) (hX w)).1.mono hsub
  have hbd := fun w n hn θ hθ => (h (fun q => G q w) (K w) (hG w) (hX w)).2 n hn θ (hsub hθ)
  have hB : Integrable (fun w => C * K w) μ := hK.const_mul C
  refine ⟨(old_smooth_integral hU hm' hf hB hbd).contDiffAt (hU.mem_nhds h0), fun hr => ?_⟩
  rw [old_deriv_integral hU hm' hf hB hbd hr 0 h0]
  have hint : Integrable (fun w => iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => G (moveCfg M T v θ q) w) 0) μ :=
    hB.mono' (old_meas_deriv hU hm' hf hr 0 h0) (Eventually.of_forall fun w => hbd w r hr 0 h0)
  have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => Fin r → ℝ) ℝ
    (fun i => Pi.single i 1)).integral_comp_comm hint
  have h2 : (∫ w, iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => G (moveCfg M T v θ q) w) 0 ∂μ)
      (fun i => Pi.single i 1) = ∫ w, iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => G (moveCfg M T v θ q) w) 0
        (fun i => Pi.single i 1) ∂μ := h1.symm
  rw [h2, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hK (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact (hG w r v hv q hq).2 hr

end Local

/-- Sum of the squares of the field over a set of fine sites. -/
noncomputable def oldSq {M : PCMGroupRep} {m L : ℕ} (B : Finset (TorusSite (m * L))) (Z : GasData.Field M m L) : ℝ :=
  ∑ y ∈ B, ‖oldZ Z y‖ ^ 2

/-- **Second moment of the field.** If the window covariance is not positive the law is a point mass at zero. -/
theorem old_moment {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {K : ℝ} (hK : 0 ≤ K)
    (hcov : ∀ y, 𝒟.winCov m ∅ y y ≤ K) (B : Finset (TorusSite (m * 𝒟.L))) :
    Integrable (fun Z => oldSq B Z) (𝒟.law m ∅) ∧ ∫ Z, oldSq B Z ∂(𝒟.law m ∅) ≤ B.card * (M.dim * K) := by
  have hform : ∀ Z : GasData.Field M m 𝒟.L, oldSq B Z = ∑ y ∈ B, ∑ a, Z (y, a) ^ 2 := fun Z => by
    unfold oldSq
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]; rfl
  set Sg : Matrix (TorusSite (m * 𝒟.L) × Fin M.dim) (TorusSite (m * 𝒟.L) × Fin M.dim) ℝ :=
    Matrix.of fun a a' => if a.2 = a'.2 then 𝒟.winCov m ∅ a.1 a'.1 else 0 with hSg
  have hlaw : 𝒟.law m ∅ = ProbabilityTheory.multivariateGaussian 0 Sg := rfl
  by_cases hS : Sg.PosSemidef
  · have hone : ∀ p : TorusSite (m * 𝒟.L) × Fin M.dim, Integrable (fun Z : GasData.Field M m 𝒟.L => Z p ^ 2)
        (𝒟.law m ∅) ∧ ∫ Z, Z p ^ 2 ∂(𝒟.law m ∅) ≤ K := by
      intro p
      have hmp := ProbabilityTheory.measurePreserving_eval_multivariateGaussian
        (μ := (0 : GasData.Field M m 𝒟.L)) hS (i := p)
      rw [← hlaw] at hmp
      have hL2 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal ((0 : GasData.Field M m 𝒟.L) p)
        (Sg p p).toNNReal) := ProbabilityTheory.memLp_id_gaussianReal 2
      have hsq : Integrable (fun x : ℝ => x ^ 2) (ProbabilityTheory.gaussianReal ((0 : GasData.Field M m 𝒟.L) p)
        (Sg p p).toNNReal) := hL2.integrable_sq
      refine ⟨hmp.integrable_comp_of_integrable hsq, ?_⟩
      have h1 : ∫ Z, Z p ^ 2 ∂(𝒟.law m ∅) = ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal
          ((0 : GasData.Field M m 𝒟.L) p) (Sg p p).toNNReal) := by
        rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (by fun_prop)]
      have h2 : ∫ x, x ^ 2 ∂(ProbabilityTheory.gaussianReal ((0 : GasData.Field M m 𝒟.L) p) (Sg p p).toNNReal) =
          (Sg p p).toNNReal := by
        have h3 := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : GasData.Field M m 𝒟.L) p)
          (v := (Sg p p).toNNReal)
        rw [ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id
          (by simp [ProbabilityTheory.integral_id_gaussianReal])] at h3
        simpa using h3
      rw [h1, h2, Real.coe_toNNReal', hSg]
      simp only [Matrix.of_apply, ite_true]
      exact max_le (hcov p.1) hK
    have hint : ∀ y ∈ B, Integrable (fun Z : GasData.Field M m 𝒟.L => ∑ a, Z (y, a) ^ 2) (𝒟.law m ∅) :=
      fun y _ => integrable_finsetSum _ fun a _ => (hone (y, a)).1
    simp_rw [hform]
    refine ⟨integrable_finsetSum _ hint, ?_⟩
    rw [integral_finsetSum _ hint]
    calc _ ≤ ∑ _y ∈ B, (M.dim : ℝ) * K := Finset.sum_le_sum fun y _ => by
          rw [integral_finsetSum _ fun a _ => (hone (y, a)).1]
          refine (Finset.sum_le_sum fun a _ => (hone (y, a)).2).trans (le_of_eq ?_)
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  · rw [hlaw, ProbabilityTheory.multivariateGaussian_of_not_posSemidef _ hS]
    have h0 : oldSq B (0 : GasData.Field M m 𝒟.L) = 0 := by rw [hform]; simp
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, h0]; positivity

end PCMMassGap
