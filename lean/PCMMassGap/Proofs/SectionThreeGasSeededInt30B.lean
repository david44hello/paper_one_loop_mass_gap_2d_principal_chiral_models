-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededJet30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
import Mathlib

/-!
# Section 3, families with seeds: eight derivatives under the integral

* `see_contDiff_integral`: a dominated integral of functions with eight derivatives has eight derivatives, and they
  are the integrals of the derivatives.
* `see_c8_integral`: the same for `C8Bound`. The dominating function may be crude, only the bound at the base point enters the
  result.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

section General

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a family of measurable functions is measurable. -/
lemma see_aesm_fderiv {f : E → Ω → F} {U : Set E} (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (f θ) μ)
    (hd : ∀ ω, ∀ θ ∈ U, DifferentiableAt ℝ (fun θ => f θ ω) θ) {θ : E} (hθ : θ ∈ U) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (fun θ => f θ ω) θ) μ := by
  -- directional derivatives are limits of difference quotients
  have hdir : ∀ e : E, AEStronglyMeasurable (fun ω => fderiv ℝ (fun θ => f θ ω) θ e) μ := by
    intro e
    let c : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hc : Filter.Tendsto (fun n => (c n)⁻¹) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa [c, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hin : ∀ᶠ n in Filter.atTop, θ + (c n)⁻¹ • e ∈ U := by
      have h1 : Filter.Tendsto (fun n => θ + (c n)⁻¹ • e) Filter.atTop (𝓝 θ) := by
        simpa using (hc.smul_const e).const_add θ
      exact h1.eventually (hU.mem_nhds hθ)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp hin
    refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (f := fun n ω => c (n + n₀) • (f (θ + (c (n + n₀))⁻¹ • e) ω - f θ ω))
      (fun n => ((hm _ (hn₀ _ (Nat.le_add_left _ _))).sub (hm θ hθ)).const_smul _) ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    have hc' : Filter.Tendsto (fun n => ‖c n‖) Filter.atTop Filter.atTop := by
      have h3 : ∀ n, ‖c n‖ = (n : ℝ) + 1 := fun n => Real.norm_of_nonneg (by positivity)
      simp_rw [h3]
      exact Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact ((hd ω θ hθ).hasFDerivAt.lim e hc').comp (Filter.tendsto_add_atTop_nat n₀)
  -- a linear map is a finite combination of its values on a basis
  let B := Module.finBasis ℝ E
  let Φ : Fin (Module.finrank ℝ E) → F →L[ℝ] (E →L[ℝ] F) := fun i =>
    ContinuousLinearMap.smulRightL ℝ E F (LinearMap.toContinuousLinearMap (B.coord i))
  have hΦ : ∀ L : E →L[ℝ] F, ∑ i, Φ i (L (B i)) = L := by
    intro L
    refine ContinuousLinearMap.coe_injective (B.ext fun j => ?_)
    have h3 : ∀ i, (Φ i (L (B i))) (B j) = (B.repr (B j) i) • L (B i) := fun i => rfl
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, _root_.sum_apply]
    simp only [h3, B.repr_self]
    rw [Finset.sum_eq_single j (fun i _ hij => by rw [Finsupp.single_eq_of_ne hij, zero_smul])
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same, one_smul]
  have h4 : (fun ω => fderiv ℝ (fun θ => f θ ω) θ) = fun ω => ∑ i, Φ i (fderiv ℝ (fun θ => f θ ω) θ (B i)) := by
    funext ω; exact (hΦ _).symm
  rw [h4]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (Φ i).continuous.comp_aestronglyMeasurable (hdir (B i))

/-- The derivatives of a family of measurable functions are measurable. -/
lemma see_aesm_iter {f : E → Ω → F} {U : Set E} (hU : IsOpen U) (hm : ∀ θ ∈ U, AEStronglyMeasurable (f θ) μ)
    (hd : ∀ ω, ∀ θ ∈ U, ContDiffAt ℝ 8 (fun θ => f θ ω) θ) (j : ℕ) (hj : j ≤ 8) :
    ∀ θ ∈ U, AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ j (fun θ => f θ ω) θ) μ := by
  induction j with
  | zero =>
    intro θ hθ
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.comp_aestronglyMeasurable (hm θ hθ)
  | succ j ih =>
    intro θ hθ
    have h1 := see_aesm_fderiv (f := fun θ ω => iteratedFDeriv ℝ j (fun θ => f θ ω) θ) hU
      (ih (Nat.le_of_succ_le hj)) (fun ω θ hθ => (hd ω θ hθ).differentiableAt_iteratedFDeriv
        (by exact_mod_cast hj)) hθ
    simp_rw [iteratedFDeriv_succ_eq_comp_left]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => E) F).symm.continuous.comp_aestronglyMeasurable
      h1

variable [CompleteSpace F]

omit [CompleteSpace F] in
/-- One step of differentiation under the integral. -/
lemma see_hasFDerivAt_iter {f : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hm : ∀ θ ∈ U, AEStronglyMeasurable (f θ) μ) (hd : ∀ ω, ∀ θ ∈ U, ContDiffAt ℝ 8 (fun θ => f θ ω) θ)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ ω, ∀ θ ∈ U, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ => f θ ω) θ‖ ≤ g ω) {j : ℕ} (hj : j < 8) {θ : E}
    (hθ : θ ∈ U) :
    HasFDerivAt (fun θ => ∫ ω, iteratedFDeriv ℝ j (fun θ => f θ ω) θ ∂μ)
      (∫ ω, fderiv ℝ (iteratedFDeriv ℝ j (fun θ => f θ ω)) θ ∂μ) θ := by
  have hsm := see_aesm_iter hU hm hd
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hθ) (bound := g)
    (F' := fun θ ω => fderiv ℝ (iteratedFDeriv ℝ j (fun θ => f θ ω)) θ) ?_ ?_ ?_ ?_ hg ?_
  · exact Filter.eventually_of_mem (hU.mem_nhds hθ) fun θ' h => hsm j hj.le θ' h
  · exact hg.mono' (hsm j hj.le θ hθ) (Filter.Eventually.of_forall fun ω => hb ω θ hθ j hj.le)
  · exact see_aesm_fderiv (f := fun θ ω => iteratedFDeriv ℝ j (fun θ => f θ ω) θ) hU (hsm j hj.le)
      (fun ω θ hθ => (hd ω θ hθ).differentiableAt_iteratedFDeriv (by exact_mod_cast hj)) hθ
  · refine Filter.Eventually.of_forall fun ω θ' h => ?_
    rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
    exact hb ω θ' h (j + 1) hj
  · exact Filter.Eventually.of_forall fun ω θ' h =>
      ((hd ω θ' h).differentiableAt_iteratedFDeriv (by exact_mod_cast hj)).hasFDerivAt

omit [CompleteSpace F] in
/-- The derivatives of the integral are the integrals of the derivatives. -/
lemma see_iter_integral {f : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hm : ∀ θ ∈ U, AEStronglyMeasurable (f θ) μ) (hd : ∀ ω, ∀ θ ∈ U, ContDiffAt ℝ 8 (fun θ => f θ ω) θ)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ ω, ∀ θ ∈ U, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ => f θ ω) θ‖ ≤ g ω) (j : ℕ) (hj : j ≤ 8) :
    ∀ θ ∈ U, iteratedFDeriv ℝ j (fun θ => ∫ ω, f θ ω ∂μ) θ = ∫ ω, iteratedFDeriv ℝ j (fun θ => f θ ω) θ ∂μ := by
  induction j with
  | zero =>
    intro θ _
    simp_rw [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.integral_comp_comm _).symm
  | succ j ih =>
    intro θ hθ
    have h1 := see_hasFDerivAt_iter hU hm hd hg hb (Nat.lt_of_succ_le hj) hθ
    have h2 : iteratedFDeriv ℝ j (fun θ => ∫ ω, f θ ω ∂μ) =ᶠ[𝓝 θ]
        fun θ => ∫ ω, iteratedFDeriv ℝ j (fun θ => f θ ω) θ ∂μ :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hθ) (ih (Nat.le_of_succ_le hj))
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    rw [h2.fderiv_eq, h1.fderiv]
    exact (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ) (E := E →L[ℝ] (E [×j]→L[ℝ] F))
      (F := E [×(j + 1)]→L[ℝ] F) (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).symm.toContinuousLinearEquiv
      (fun ω => fderiv ℝ (iteratedFDeriv ℝ j fun θ => f θ ω) θ)).symm

/-- **Eight derivatives under the integral.** -/
theorem see_contDiff_integral {f : E → Ω → F} {U : Set E} (hU : IsOpen U)
    (hm : ∀ θ ∈ U, AEStronglyMeasurable (f θ) μ) (hd : ∀ ω, ∀ θ ∈ U, ContDiffAt ℝ 8 (fun θ => f θ ω) θ)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hb : ∀ ω, ∀ θ ∈ U, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ => f θ ω) θ‖ ≤ g ω) :
    ContDiffOn ℝ 8 (fun θ => ∫ ω, f θ ω ∂μ) U := by
  have hw : ∀ j ≤ 8, Set.EqOn (iteratedFDerivWithin ℝ j (fun θ => ∫ ω, f θ ω ∂μ) U)
      (fun θ => ∫ ω, iteratedFDeriv ℝ j (fun θ => f θ ω) θ ∂μ) U := fun j hj θ hθ =>
    (iteratedFDerivWithin_of_isOpen j hU hθ).trans (see_iter_integral hU hm hd hg hb j hj θ hθ)
  refine contDiffOn_of_continuousOn_differentiableOn (n := 8) (fun j hj => ?_) fun j hj => ?_
  · have hj' : j ≤ 8 := by exact_mod_cast hj
    refine ContinuousOn.congr (fun θ hθ => ?_) (hw j hj')
    refine (continuousAt_of_dominated (bound := g) ?_ ?_ hg ?_).continuousWithinAt
    · exact Filter.eventually_of_mem (hU.mem_nhds hθ) fun θ' h => see_aesm_iter hU hm hd j hj' θ' h
    · exact Filter.eventually_of_mem (hU.mem_nhds hθ) fun θ' h =>
        Filter.Eventually.of_forall fun ω => hb ω θ' h j hj'
    · exact Filter.Eventually.of_forall fun ω => (hd ω θ hθ).continuousAt_iteratedFDeriv (by exact_mod_cast hj)
  · have hj' : j < 8 := by exact_mod_cast hj
    refine DifferentiableOn.congr (fun θ hθ => ?_) (hw j hj'.le)
    exact (see_hasFDerivAt_iter hU hm hd hg hb hj' hθ).differentiableAt.differentiableWithinAt

end General

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- A function with `C8Bound` near `q` has bounded derivatives along `moveCfg` at all small parameters, not only
at `0`. The constant depends on the directions only. -/
lemma see_c8_nearby (hT : IsLieFrame M T) {S : Type*} [Fintype S] {dist : S → ℝ} {t : ℝ} (ht : 0 < t)
    (hdist : ∀ x, 0 ≤ dist x) {r : ℕ} (v : Fin r → S → Fin M.dim → ℝ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ (dom : Set (S → M.G)) (f : (S → M.G) → ℝ) (K : ℝ), C8Bound M T dist t dom f K →
      ∀ q : S → M.G, ∀ θ₀ ∈ Metric.ball (0 : Fin r → ℝ) ρ, moveCfg M T v θ₀ q ∈ dom →
        ContDiffAt ℝ 8 (fun θ => f (moveCfg M T v θ q)) θ₀ ∧
        ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ => f (moveCfg M T v θ q)) θ₀‖ ≤ C * K := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hlog⟩ := LogCurve.exists_log_curve hT
  -- the exponents as linear functions of the parameters
  let ξ : S → (Fin r → ℝ) → Fin M.dim → ℝ := fun x θ a => ∑ i, θ i * v i x a
  have hξs : ∀ x, ContDiff ℝ 8 (ξ x) := fun x => contDiff_pi.mpr fun a => by
    simp only [ξ]; fun_prop
  have hξ0 : ∀ x, ξ x 0 = 0 := fun x => by funext a; simp [ξ]
  have hsmall : ∀ x : S, ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), ‖ξ x θ‖ < r₁ := fun x => by
    have h1 : Filter.Tendsto (fun θ => ‖ξ x θ‖) (𝓝 0) (𝓝 0) := by
      have h2 := ((hξs x).continuous.norm).tendsto (0 : Fin r → ℝ)
      rwa [hξ0, norm_zero] at h2
    exact h1.eventually (gt_mem_nhds hr₁)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (Filter.eventually_all.mpr hsmall)
  have hbd : ∀ x : S, ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Metric.closedBall (0 : Fin r → ℝ) 1, ∀ j ≤ 8,
      ‖iteratedFDeriv ℝ j (ξ x) θ‖ ≤ C := fun x =>
    see_compact_bound isOpen_univ (hξs x).contDiffOn (isCompact_closedBall _ _) (Set.subset_univ _)
  choose Cx hCx0 hCx using hbd
  set D : ℝ := 1 + ∑ x, Cx x with hDdef
  have hsum0 : 0 ≤ ∑ x, Cx x := Finset.sum_nonneg fun x _ => hCx0 x
  have hD1 : 1 ≤ D := by linarith
  set D' : ℝ := C₁ * D * (1 + t⁻¹) with hD'def
  have ht' : 0 < t⁻¹ := inv_pos.mpr ht
  have hCD : 0 ≤ C₁ * D := by positivity
  have hD'0 : 0 ≤ D' := by positivity
  refine ⟨min ρ 1, 40320 * (1 + D') ^ 8, lt_min hρ one_pos, by positivity, fun dom f K hf q θ₀ hθ₀ hq => ?_⟩
  have hθρ : θ₀ ∈ Metric.ball (0 : Fin r → ℝ) ρ := Metric.ball_subset_ball (min_le_left _ _) hθ₀
  have hθ1 : θ₀ ∈ Metric.closedBall (0 : Fin r → ℝ) 1 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) hθ₀)
  have hex : ∀ x : S, ∃ y : (Fin r → ℝ) → EuclideanSpace ℝ (Fin M.dim), ContDiffAt ℝ 8 y θ₀ ∧ y θ₀ = 0 ∧
      (∀ᶠ θ in 𝓝 θ₀, expG M T (ξ x θ) * expG M T ((fun _ => 0) θ : Fin M.dim → ℝ) =
        expG M T (y θ) * expG M T (ξ x θ₀)) ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ 8 → ‖iteratedFDeriv ℝ i y θ₀‖ ≤ (C₁ * D) ^ i * 1 := by
    intro x
    refine hlog θ₀ (ξ x) (fun _ => 0) (hξs x).contDiffAt contDiffAt_const (hball θ₀ hθρ x).le rfl D 1
      (by linarith) one_pos le_rfl (fun i hi1 hi => ?_) fun i hi1 _ => ?_
    · rw [mul_one]
      calc ‖iteratedFDeriv ℝ i (ξ x) θ₀‖ ≤ Cx x := hCx x θ₀ hθ1 i hi
        _ ≤ D := by
            have := Finset.single_le_sum (fun x _ => hCx0 x) (Finset.mem_univ x); linarith
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp only [Pi.zero_apply, norm_zero]
      positivity
  choose y hy1 hy2 hy3 hy4 using hex
  have hcurve : (fun θ => f (moveCfg M T v θ q)) =ᶠ[𝓝 θ₀]
      fun θ => f fun x => expG M T (y x θ) * moveCfg M T v θ₀ q x := by
    filter_upwards [Filter.eventually_all.mpr hy3] with θ hθ
    congr 1
    funext x
    have h1 := hθ x
    have h2 : expG M T (0 : Fin M.dim → ℝ) = 1 := expG_zero M T
    rw [h2, mul_one] at h1
    show expG M T (ξ x θ) * q x = expG M T (y x θ) * (expG M T (ξ x θ₀) * q x)
    rw [h1, mul_assoc]
  have hal := hf.along (X := Finset.univ) (fun q q' h => congrArg f (funext fun x => h x (Finset.mem_univ x))) ht
    (fun x _ => hdist x) hq (θ₀ := θ₀) (y := fun θ x => y x θ) (fun x _ => hy1 x) (fun x _ => hy2 x) hD'0
    fun x _ i hi1 hi => by
      refine (hy4 x i hi1 hi).trans ?_
      have h1 : 1 ≤ (1 + t⁻¹) ^ i * t := by
        calc 1 ≤ (1 + t⁻¹) * t := by rw [add_mul, inv_mul_cancel₀ ht.ne']; linarith
          _ ≤ (1 + t⁻¹) ^ i * t := by
              gcongr; exact le_self_pow₀ (by linarith) (by omega)
      have h2 : t ≤ t * (1 + dist x) ^ 8 := le_mul_of_one_le_right ht.le (one_le_pow₀ (by linarith [hdist x]))
      calc (C₁ * D) ^ i * 1 ≤ (C₁ * D) ^ i * ((1 + t⁻¹) ^ i * t) := by gcongr
        _ = D' ^ i * t := by rw [hD'def, mul_pow (C₁ * D)]; ring
        _ ≤ _ := by gcongr
  refine ⟨hal.1.congr_of_eventuallyEq hcurve, fun j hj => ?_⟩
  rw [(hcurve.iteratedFDeriv ℝ j).eq_of_nhds]
  have hK : 0 ≤ K := hf.nonneg hq
  refine (hal.2 j hj).trans ?_
  have h3 : (j.factorial : ℝ) ≤ 40320 := by exact_mod_cast (Nat.factorial_le hj : j.factorial ≤ Nat.factorial 8)
  calc (j.factorial : ℝ) * K * D' ^ j ≤ 40320 * K * (1 + D') ^ 8 := by
        have h4 : D' ^ j ≤ (1 + D') ^ 8 := (pow_le_pow_left₀ hD'0 (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) hj)
        gcongr
    _ = _ := by ring

/-- **`C8Bound` under the integral.** Near the base point `V₀` the integrand has `C8Bound` with an integrable
dominating function `g₁`. At `V₀` itself it has the bound `g₀`. Then the integral has the bound `∫ g₀` at `V₀`. -/
theorem see_c8_integral (hT : IsLieFrame M T) {S : Type*} [Fintype S] {dist : S → ℝ} {t : ℝ} (ht : 0 < t)
    (hdist : ∀ x, 0 ≤ dist x) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : (S → M.G) → Ω → ℝ}
    {dom : Set (S → M.G)} {V₀ : S → M.G}
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ V₀ ∈ dom)
    (hm : ∀ V ∈ dom, AEStronglyMeasurable (f V) μ) {g₀ g₁ : Ω → ℝ}
    (h1 : ∀ ω, C8Bound M T dist t dom (fun V => f V ω) (g₁ ω)) (hg₁ : Integrable g₁ μ)
    (h0 : ∀ ω, C8Bound M T dist t {V₀} (fun V => f V ω) (g₀ ω)) (hg₀ : Integrable g₀ μ) :
    C8Bound M T dist t {V₀} (fun V => ∫ ω, f V ω ∂μ) (∫ ω, g₀ ω ∂μ) := by
  rintro r v hv q rfl
  obtain ⟨ρ, C, hρ, hC0, hC⟩ := see_c8_nearby hT ht hdist v
  obtain ⟨ρ', hρ', hin⟩ := Metric.eventually_nhds_iff_ball.mp (hdom r v)
  let U : Set (Fin r → ℝ) := Metric.ball 0 (min ρ ρ')
  have hU : IsOpen U := Metric.isOpen_ball
  have hU0 : (0 : Fin r → ℝ) ∈ U := Metric.mem_ball_self (lt_min hρ hρ')
  have hUd : ∀ θ ∈ U, moveCfg M T v θ q ∈ dom := fun θ hθ => hin θ (Metric.ball_subset_ball (min_le_right _ _) hθ)
  have hUρ : ∀ θ ∈ U, θ ∈ Metric.ball (0 : Fin r → ℝ) ρ := fun θ hθ =>
    Metric.ball_subset_ball (min_le_left _ _) hθ
  have hmU : ∀ θ ∈ U, AEStronglyMeasurable (f (moveCfg M T v θ q)) μ := fun θ hθ => hm _ (hUd θ hθ)
  have hdU : ∀ ω, ∀ θ ∈ U, ContDiffAt ℝ 8 (fun θ => f (moveCfg M T v θ q) ω) θ := fun ω θ hθ =>
    (hC dom _ _ (h1 ω) q θ (hUρ θ hθ) (hUd θ hθ)).1
  have hbU : ∀ ω, ∀ θ ∈ U, ∀ j ≤ 8, ‖iteratedFDeriv ℝ j (fun θ => f (moveCfg M T v θ q) ω) θ‖ ≤ C * g₁ ω :=
    fun ω θ hθ => (hC dom _ _ (h1 ω) q θ (hUρ θ hθ) (hUd θ hθ)).2
  have hsm := see_contDiff_integral (f := fun θ ω => f (moveCfg M T v θ q) ω) hU hmU hdU (hg₁.const_mul C) hbU
  refine ⟨hsm.contDiffAt (hU.mem_nhds hU0), fun hr => ?_⟩
  rw [see_iter_integral (f := fun θ ω => f (moveCfg M T v θ q) ω) hU hmU hdU (hg₁.const_mul C) hbU r hr 0 hU0]
  have hint : Integrable (fun ω => iteratedFDeriv ℝ r (fun θ => f (moveCfg M T v θ q) ω) 0) μ :=
    (hg₁.const_mul C).mono' (see_aesm_iter (f := fun θ ω => f (moveCfg M T v θ q) ω) hU hmU hdU r hr 0 hU0)
      (Filter.Eventually.of_forall fun ω => hbU ω 0 hU0 r hr)
  rw [ContinuousMultilinearMap.integral_apply hint, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hg₀ (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (h0 ω r v hv q rfl).2 hr

end PCMMassGap
