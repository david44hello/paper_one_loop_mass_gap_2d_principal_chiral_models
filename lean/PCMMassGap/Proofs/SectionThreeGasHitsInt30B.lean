-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeC8Curve30B
public import PCMMassGap.Proofs.SectionThreeLogCurve30B
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib

/-!
# Section 3, the gas of one step: eight derivatives of an integral

`C8Bound` controls the derivatives at the base point only. To differentiate an integral one needs bounds near
the base point, uniform in the variable of integration.

* `hit_iterated_integral`: iterated differentiation under the integral on an open set.
* `hit_c8_near`: `C8Bound` at all points near a base point gives bounds of the derivatives along one family of
  directions in a ball. The ball and the constant do not depend on the function. This uses
  `LogCurve.exists_log_curve` and `C8Bound.along`.
* `hit_c8_integral`: the rule for `C8Bound` of an integral.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-! ### 1. Iterated differentiation under the integral -/

section Param

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a measurable family is measurable. -/
lemma hit_meas_fderiv {f : Ω → E → F} {x : E} (hm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun ω => f ω y) μ)
    (hd : ∀ ω, DifferentiableAt ℝ (f ω) x) : AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) x) μ := by
  let bs := Module.finBasis ℝ E
  -- each directional derivative is a limit of difference quotients
  have hdir : ∀ v : E, AEStronglyMeasurable (fun ω => fderiv ℝ (f ω) x v) μ := by
    intro v
    have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop), Eventually.of_forall fun n => ?_⟩
      have : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact this.ne'
    have hev : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun ω => f ω (x + ((n : ℝ) + 1)⁻¹ • v)) μ := by
      have h1 : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
        have h2 : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 (x + (0 : ℝ) • v)) :=
          tendsto_const_nhds.add ((ht.mono_right nhdsWithin_le_nhds).smul_const v)
        simpa using h2
      exact h1.eventually hm
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun (n : ℕ) ω => (((n + n₀ : ℕ) : ℝ) + 1) • (f ω (x + (((n + n₀ : ℕ) : ℝ) + 1)⁻¹ • v) - f ω x))
      (fun n => ((hn₀ _ (Nat.le_add_left _ _)).sub hm.self_of_nhds).const_smul _)
      (Eventually.of_forall fun ω => ?_)
    have h3 := ((hd ω).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp
      (ht.comp (tendsto_add_atTop_nat n₀))
    refine h3.congr fun n => ?_
    simp [Function.comp]
  have hsum : (fun ω => fderiv ℝ (f ω) x) = fun ω =>
      ∑ i, (LinearMap.toContinuousLinearMap (bs.coord i)).smulRight (fderiv ℝ (f ω) x (bs i)) := by
    funext ω
    ext v
    conv_lhs => rw [← bs.sum_repr v, map_sum]
    simp [_root_.sum_apply]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℝ E F
    (LinearMap.toContinuousLinearMap (bs.coord i))).continuous).comp_aestronglyMeasurable (hdir (bs i))

omit [FiniteDimensional ℝ E] in
/-- An isometry commutes with the integral of a family of derivatives. -/
lemma hit_integral_fderiv {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] (J : (E →L[ℝ] F) ≃ₗᵢ[ℝ] F')
    (φ : Ω → E → F) (x : E) : ∫ ω, J (fderiv ℝ (φ ω) x) ∂μ = J (∫ ω, fderiv ℝ (φ ω) x ∂μ) :=
  J.toContinuousLinearEquiv.integral_comp_comm fun ω => fderiv ℝ (φ ω) x

variable {f : Ω → E → ℝ} {s : Set E} {B : Ω → ℝ}

/-- **Iterated differentiation under the integral** on an open set, with one integrable bound for all
derivatives through order eight. -/
lemma hit_iterated_integral (hs : IsOpen s) (hf : ∀ ω, ContDiffOn ℝ 8 (f ω) s)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (fun ω => f ω x) μ) (hB : Integrable B μ)
    (hbd : ∀ ω, ∀ k : ℕ, k ≤ 8 → ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f ω) x‖ ≤ B ω) {k : ℕ} (hk : k ≤ 8) :
    (∀ x ∈ s, AEStronglyMeasurable (fun ω => iteratedFDeriv ℝ k (f ω) x) μ) ∧
      ∀ x ∈ s, iteratedFDeriv ℝ k (fun y => ∫ ω, f ω y ∂μ) x = ∫ ω, iteratedFDeriv ℝ k (f ω) x ∂μ := by
  have hat : ∀ ω, ∀ x ∈ s, ContDiffAt ℝ 8 (f ω) x := fun ω x hx => (hf ω).contDiffAt (hs.mem_nhds hx)
  induction k with
  | zero =>
    constructor
    · intro x hx
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact (continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.comp_aestronglyMeasurable (hm x hx)
    · intro x _
      simp_rw [iteratedFDeriv_zero_eq_comp]
      exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun ω => f ω x)).symm
  | succ k ih =>
    obtain ⟨ihm, ihe⟩ := ih (Nat.le_of_succ_le hk)
    have hk' : k < 8 := Nat.lt_of_succ_le hk
    have hdiff : ∀ ω, ∀ x ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f ω)) x := fun ω x hx =>
      (hat ω x hx).differentiableAt_iteratedFDeriv (by exact_mod_cast hk')
    have hmeas : ∀ x ∈ s, AEStronglyMeasurable (fun ω => fderiv ℝ (iteratedFDeriv ℝ k (f ω)) x) μ :=
      fun x hx => hit_meas_fderiv (eventually_of_mem (hs.mem_nhds hx) ihm) fun ω => hdiff ω x hx
    have hbd' : ∀ ω, ∀ x ∈ s, ‖fderiv ℝ (iteratedFDeriv ℝ k (f ω)) x‖ ≤ B ω := fun ω x hx => by
      rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact hbd ω (k + 1) hk x hx
    constructor
    · intro x hx
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (k + 1) => E) ℝ).symm.continuous.comp_aestronglyMeasurable (hmeas x hx)
    · intro x hx
      have h1 : HasFDerivAt (fun y => ∫ ω, iteratedFDeriv ℝ k (f ω) y ∂μ)
          (∫ ω, fderiv ℝ (iteratedFDeriv ℝ k (f ω)) x ∂μ) x := by
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le (hs.mem_nhds hx)
          (eventually_of_mem (hs.mem_nhds hx) ihm) ?_ (hmeas x hx) (Eventually.of_forall hbd') hB
          (Eventually.of_forall fun ω y hy => (hdiff ω y hy).hasFDerivAt)
        exact hB.mono' (ihm x hx) (Eventually.of_forall fun ω => hbd ω k hk'.le x hx)
      have h2 : iteratedFDeriv ℝ k (fun y => ∫ ω, f ω y ∂μ) =ᶠ[𝓝 x]
          fun y => ∫ ω, iteratedFDeriv ℝ k (f ω) y ∂μ := eventuallyEq_of_mem (hs.mem_nhds hx) ihe
      simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      rw [h2.fderiv_eq, h1.fderiv]
      exact (hit_integral_fderiv (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) ℝ).symm
        (fun ω => iteratedFDeriv ℝ k (f ω)) x).symm

/-- The integral is eight times differentiable. -/
lemma hit_contDiffOn_integral (hs : IsOpen s) (hf : ∀ ω, ContDiffOn ℝ 8 (f ω) s)
    (hm : ∀ x ∈ s, AEStronglyMeasurable (fun ω => f ω x) μ) (hB : Integrable B μ)
    (hbd : ∀ ω, ∀ k : ℕ, k ≤ 8 → ∀ x ∈ s, ‖iteratedFDeriv ℝ k (f ω) x‖ ≤ B ω) :
    ContDiffOn ℝ 8 (fun y => ∫ ω, f ω y ∂μ) s := by
  have hat : ∀ ω, ∀ x ∈ s, ContDiffAt ℝ 8 (f ω) x := fun ω x hx => (hf ω).contDiffAt (hs.mem_nhds hx)
  have h := fun k (hk : k ≤ 8) => hit_iterated_integral hs hf hm hB hbd hk
  have hw : ∀ k : ℕ, k ≤ 8 → Set.EqOn
      (fun x => iteratedFDerivWithin ℝ k (fun y => ∫ ω, f ω y ∂μ) s x)
      (fun x => ∫ ω, iteratedFDeriv ℝ k (f ω) x ∂μ) s := fun k hk x hx =>
    (iteratedFDerivWithin_of_isOpen k hs hx).trans ((h k hk).2 x hx)
  refine contDiffOn_of_continuousOn_differentiableOn (n := 8) (fun k hk => ?_) fun k hk => ?_
  · have hk' : k ≤ 8 := by exact_mod_cast hk
    refine ContinuousOn.congr (fun x hx => ?_) (hw k hk')
    refine (continuousAt_of_dominated (eventually_of_mem (hs.mem_nhds hx) (h k hk').1)
      (eventually_of_mem (hs.mem_nhds hx) fun y hy => Eventually.of_forall fun ω => hbd ω k hk' y hy) hB
      (Eventually.of_forall fun ω => ?_)).continuousWithinAt
    exact (hat ω x hx).continuousAt_iteratedFDeriv (by exact_mod_cast hk)
  · have hk' : k < 8 := by exact_mod_cast hk
    refine DifferentiableOn.congr (fun x hx => ?_) (hw k hk'.le)
    have hdiff : ∀ ω, ∀ y ∈ s, DifferentiableAt ℝ (iteratedFDeriv ℝ k (f ω)) y := fun ω y hy =>
      (hat ω y hy).differentiableAt_iteratedFDeriv (by exact_mod_cast hk')
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (hs.mem_nhds hx)
      (eventually_of_mem (hs.mem_nhds hx) (h k hk'.le).1) ?_
      (hit_meas_fderiv (eventually_of_mem (hs.mem_nhds hx) (h k hk'.le).1) fun ω => hdiff ω x hx)
      (Eventually.of_forall fun ω y hy => ?_) hB
      (Eventually.of_forall fun ω y hy => (hdiff ω y hy).hasFDerivAt)).differentiableAt.differentiableWithinAt
    · exact hB.mono' ((h k hk'.le).1 x hx) (Eventually.of_forall fun ω => hbd ω k hk'.le x hx)
    · rw [fderiv_iteratedFDeriv, Function.comp_apply, LinearIsometryEquiv.norm_map]
      exact hbd ω (k + 1) hk' y hy

end Param

/-! ### 2. `C8Bound` near a base point -/

section Near

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
  {S : Type*} [Fintype S] {dist : S → ℝ} {t : ℝ} {dom : Set (S → M.G)}

/-- The derivatives along one family of directions are bounded in a ball, with a ball and a constant that
do not depend on the function. -/
lemma hit_c8_near (hT : IsLieFrame M T) (ht : 0 < t) (hdist : ∀ x, 0 ≤ dist x) {r : ℕ}
    (v : Fin r → S → Fin M.dim → ℝ) {q : S → M.G}
    (hdom : ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 1 ≤ C ∧ (∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ, moveCfg M T v θ q ∈ dom) ∧
      ∀ (f : (S → M.G) → ℝ) (K : ℝ), C8Bound M T dist t dom f K → ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ,
        ContDiffAt ℝ 8 (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) θ ∧
        ∀ k : ℕ, k ≤ 8 → ‖iteratedFDeriv ℝ k (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) θ‖ ≤ C * K := by
  obtain ⟨r₁, C₁, hr₁, hC₁, hlog⟩ := LogCurve.exists_log_curve hT
  -- the exponents, linear in the parameters
  let ξ : S → (Fin r → ℝ) →L[ℝ] (Fin M.dim → ℝ) := fun x =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r => ℝ) i).smulRight (v i x)
  have hξ : ∀ x θ, ξ x θ = fun a => ∑ i, θ i * v i x a := fun x θ => by
    funext a; simp [ξ, Finset.sum_apply]
  let V : ℝ := ∑ x, ‖ξ x‖
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun x _ => norm_nonneg _
  have hVx : ∀ x, ‖ξ x‖ ≤ V := fun x =>
    Finset.single_le_sum (f := fun x => ‖ξ x‖) (fun x _ => norm_nonneg _) (Finset.mem_univ x)
  have hder : ∀ x (θ : Fin r → ℝ) (i : ℕ), 1 ≤ i → ‖iteratedFDeriv ℝ i (fun θ => ξ x θ) θ‖ ≤ V ^ i * 1 := by
    intro x θ i hi
    obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
    rw [← norm_iteratedFDeriv_fderiv, mul_one]
    have hc : fderiv ℝ (fun θ => ξ x θ) = fun _ => ξ x := by funext θ; exact (ξ x).fderiv
    rw [hc]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [norm_iteratedFDeriv_zero, zero_add, pow_one]; exact hVx x
    · rw [iteratedFDeriv_const_of_ne hn.ne', Pi.zero_apply, norm_zero]; positivity
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hdom
  let τ : ℝ := max 1 t⁻¹
  have hτ1 : 1 ≤ τ := le_max_left _ _
  have hτt : 1 ≤ τ * t := by
    calc 1 = t⁻¹ * t := (inv_mul_cancel₀ ht.ne').symm
      _ ≤ τ * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  let D : ℝ := C₁ * V * τ
  have hD0 : 0 ≤ D := by positivity
  have hD1 : 1 ≤ 1 + D := by linarith
  refine ⟨min ρ₀ (r₁ / (V + 1)), (Nat.factorial 8 : ℝ) * (1 + D) ^ 8, lt_min hρ₀ (by positivity), ?_,
    fun θ hθ => hball θ (Metric.ball_subset_ball (min_le_left _ _) hθ), ?_⟩
  · have h1 : (1 : ℝ) ≤ (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_pos 8
    nlinarith [one_le_pow₀ (n := 8) hD1]
  intro f K hfK θ₁ hθ₁
  have hq₁ : moveCfg M T v θ₁ q ∈ dom := hball θ₁ (Metric.ball_subset_ball (min_le_left _ _) hθ₁)
  have hK0 : 0 ≤ K := hfK.nonneg hq₁
  have hsmall : ∀ x, ‖ξ x θ₁‖ ≤ r₁ := by
    intro x
    have h1 : ‖θ₁‖ ≤ r₁ / (V + 1) := by
      have := mem_ball_zero_iff.1 hθ₁
      exact this.le.trans (min_le_right _ _)
    calc ‖ξ x θ₁‖ ≤ ‖ξ x‖ * ‖θ₁‖ := (ξ x).le_opNorm θ₁
      _ ≤ (V + 1) * (r₁ / (V + 1)) := by
          have := hVx x
          gcongr
          linarith
      _ = r₁ := by field_simp
  have hcurve := fun x => hlog θ₁ (fun θ => ξ x θ) (fun _ => 0) (ξ x).contDiff.contDiffAt contDiffAt_const
    (hsmall x) rfl V 1 hV0 one_pos le_rfl (fun i hi _ => hder x θ₁ i hi) fun i hi _ => by
      rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]; positivity
  choose y hy hy0 hyeq hyD using hcurve
  have halong := hfK.along (X := Finset.univ) (fun q q' h => by
      rw [show q = q' from funext fun x => h x (Finset.mem_univ x)]) ht (fun x _ => hdist x) hq₁
    (y := fun θ x => y x θ) (fun x _ => hy x) (fun x _ => hy0 x) hD0 fun x _ i hi1 hi8 => by
      refine (hyD x i hi1 hi8).trans ?_
      have h1 : 1 ≤ (1 + dist x) ^ 8 := one_le_pow₀ (by linarith [hdist x])
      have h2 : 1 ≤ τ ^ i * (t * (1 + dist x) ^ 8) := by
        have h3 : τ ≤ τ ^ i := le_self_pow₀ hτ1 (by omega)
        calc (1 : ℝ) ≤ τ * t * 1 := by rw [mul_one]; exact hτt
          _ ≤ τ ^ i * t * (1 + dist x) ^ 8 := by gcongr
          _ = _ := by ring
      calc (C₁ * V) ^ i * 1 ≤ (C₁ * V) ^ i * (τ ^ i * (t * (1 + dist x) ^ 8)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = D ^ i * (t * (1 + dist x) ^ 8) := by simp only [D]; rw [mul_pow (C₁ * V) τ]; ring
  have heq : (fun θ : Fin r → ℝ => f (moveCfg M T v θ q)) =ᶠ[𝓝 θ₁]
      fun θ => f fun x => expG M T (y x θ) * moveCfg M T v θ₁ q x := by
    filter_upwards [eventually_all.2 hyeq] with θ hθ
    congr 1
    funext x
    have h1 := hθ x
    rw [expG_zero, mul_one] at h1
    unfold moveCfg
    rw [← hξ x θ, ← hξ x θ₁, h1, mul_assoc]
  refine ⟨halong.1.congr_of_eventuallyEq heq, fun k hk => ?_⟩
  rw [(heq.iteratedFDeriv ℝ k).self_of_nhds]
  refine (halong.2 k hk).trans ?_
  have h1 : (k.factorial : ℝ) ≤ (Nat.factorial 8 : ℝ) := by exact_mod_cast Nat.factorial_le hk
  have h2 : D ^ k ≤ (1 + D) ^ 8 :=
    (pow_le_pow_left₀ hD0 (by linarith) k).trans (pow_le_pow_right₀ hD1 hk)
  calc (k.factorial : ℝ) * K * D ^ k ≤ (Nat.factorial 8 : ℝ) * K * (1 + D) ^ 8 := by gcongr
    _ = _ := by ring

/-- **`C8Bound` of an integral.** -/
theorem hit_c8_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (hT : IsLieFrame M T) (ht : 0 < t)
    (hdist : ∀ x, 0 ≤ dist x)
    (hdom : ∀ (r : ℕ) (v : Fin r → S → Fin M.dim → ℝ), ∀ q ∈ dom,
      ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), moveCfg M T v θ q ∈ dom)
    {g : Ω → (S → M.G) → ℝ} {K : Ω → ℝ} (hg : ∀ ω, C8Bound M T dist t dom (g ω) (K ω))
    (hK : Integrable K μ) (hm : ∀ q ∈ dom, AEStronglyMeasurable (fun ω => g ω q) μ) :
    C8Bound M T dist t dom (fun q => ∫ ω, g ω q ∂μ) (∫ ω, K ω ∂μ) := by
  intro r v hv q hq
  obtain ⟨ρ, C, hρ, hC, hball, hnear⟩ := hit_c8_near hT ht hdist v (hdom r v q hq)
  have h0 : (0 : Fin r → ℝ) ∈ Metric.ball (0 : Fin r → ℝ) ρ := Metric.mem_ball_self hρ
  have hs := Metric.isOpen_ball (x := (0 : Fin r → ℝ)) (ε := ρ)
  have hf : ∀ ω, ContDiffOn ℝ 8 (fun θ : Fin r → ℝ => g ω (moveCfg M T v θ q)) (Metric.ball 0 ρ) :=
    fun ω θ hθ => (hnear _ _ (hg ω) θ hθ).1.contDiffWithinAt
  have hbd : ∀ ω, ∀ k : ℕ, k ≤ 8 → ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ,
      ‖iteratedFDeriv ℝ k (fun θ : Fin r → ℝ => g ω (moveCfg M T v θ q)) θ‖ ≤ C * K ω :=
    fun ω k hk θ hθ => (hnear _ _ (hg ω) θ hθ).2 k hk
  have hB : Integrable (fun ω => C * K ω) μ := hK.const_mul C
  have hmeas : ∀ θ ∈ Metric.ball (0 : Fin r → ℝ) ρ,
      AEStronglyMeasurable (fun ω => g ω (moveCfg M T v θ q)) μ := fun θ hθ => hm _ (hball θ hθ)
  refine ⟨(hit_contDiffOn_integral hs hf hmeas hB hbd).contDiffAt (hs.mem_nhds h0), fun hr => ?_⟩
  obtain ⟨h1, h2⟩ := hit_iterated_integral hs hf hmeas hB hbd hr
  rw [h2 0 h0]
  have hint : Integrable (fun ω => iteratedFDeriv ℝ r (fun θ : Fin r → ℝ => g ω (moveCfg M T v θ q)) 0) μ :=
    hB.mono' (h1 0 h0) (Eventually.of_forall fun ω => hbd ω r hr 0 h0)
  have h3 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => (Fin r → ℝ)) ℝ
    (fun i => Pi.single i 1)).integral_comp_comm hint
  simp only [ContinuousMultilinearMap.apply_apply] at h3
  rw [← h3, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hK (Eventually.of_forall fun ω => ((hg ω) r v hv q hq).2 hr)

end Near

end PCMMassGap
