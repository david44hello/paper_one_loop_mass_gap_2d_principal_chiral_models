-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaBHaar30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaBGauss30B
public import PCMMassGap.Proofs.SectionThreeOrbitLow30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the two charts

The integral over the fluctuation in the chart `q = exp(ξ) V` with `V = exp(g Y)` equals the integral in the chart
`q = exp(g (P Y + Z))`. The region of integration changes, but stays between two balls.

* `alb_mean_small`: the predicted angles are small at small fields.
* `alb_two`: the integrals in the charts with the base points `V` and `1` agree, by `alb_box` for both.
* `alp_chart`: the change of the chart for the law of the fluctuation, with `alb_flat`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- The predicted angles are small at small fields. -/
lemma alb_mean_small (H : TorCtx M T L fam spec τ) (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g : ℝ in 𝓝 0, ∀ x a,
      |(fullModel T fam spec h l).predMean n (cfgOf T fun x a => g * Y x a) x a| < ε := by
  refine Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun a => ?_
  obtain ⟨r, hr, -, h1⟩ := (ordMu (D := fun _ => True) (fam := fam) (spec := spec) h H.toStepCtx a).small le_rfl hε
  have h2 : ∀ᶠ g : ℝ in 𝓝 0, ∀ y b, |g * Y y b| < r := by
    refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun g : ℝ => |g * Y y b| := (continuous_id.mul continuous_const).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [h2] with g hgY
  have h3 := predMean_eq (fam := fam) (spec := spec) h l n H.frame (fun x a => g * Y x a) (fun _ _ => 0) H.six
    (liftSite x) a
  rw [projTorus_liftSite_sff] at h3
  rw [h3]
  refine h1 _ _ trivial fun l => ?_
  rcases l with p | p
  · exact (hgY _ _).le
  · change |(0 : ℝ)| ≤ r
    rw [abs_zero]; exact hr.le

/-- **The two charts have the same integrals.** `V` is the block field on the fine torus. -/
lemma alb_two (c : AlbChart M T) (n : ℕ) [NeZero n] (V : TorusSite (n * L) → M.G)
    {A : Set (TorusSite (n * L) → Fin M.dim → ℝ)} (hA : MeasurableSet A) (hAb : ∀ y ∈ A, ∀ x, ‖y x‖ < c.r₀)
    (hAV : ∀ y ∈ A, ∀ x, expG M T (y x) * V x ∈ c.W₀)
    (F : (TorusSite (n * L) → M.G) → ℝ) (hF : Measurable F) :
    ∫ y in A, F (fun x => expG M T (y x) * V x) * Real.exp (-∑ x, logHaar M T (y x)) =
      ∫ y in {y : TorusSite (n * L) → Fin M.dim → ℝ |
          (∀ x, ‖y x‖ < c.r₀) ∧ (fun x => expG M T (y x)) ∈ albImg c V A},
        F (fun x => expG M T (y x)) * Real.exp (-∑ x, logHaar M T (y x)) := by
  set B : Set (TorusSite (n * L) → Fin M.dim → ℝ) :=
    {y | (∀ x, ‖y x‖ < c.r₀) ∧ (fun x => expG M T (y x)) ∈ albImg c V A} with hB
  have hBm : MeasurableSet B := by
    refine MeasurableSet.inter ?_ ?_
    · have : {y : TorusSite (n * L) → Fin M.dim → ℝ | ∀ x, ‖y x‖ < c.r₀} = ⋂ x, {y | ‖y x‖ < c.r₀} := by ext y; simp
      change MeasurableSet {y : TorusSite (n * L) → Fin M.dim → ℝ | ∀ x, ‖y x‖ < c.r₀}
      rw [this]
      exact MeasurableSet.iInter fun x => measurableSet_lt (measurable_pi_apply x).norm measurable_const
    · exact (measurable_pi_iff.2 fun x => c.exp_cont.measurable.comp (measurable_pi_apply x)) (alb_img_meas c V hA)
  have himg : albImg c (fun _ => (1 : M.G)) B = albImg c V A := by
    ext U
    simp only [albImg, inv_one, mul_one, Set.mem_ofPred_eq, hB]
    constructor
    · rintro ⟨h1, -, h2⟩
      have h3 : (fun x => expG M T (c.psi (U x))) = U := funext fun x => (c.exp_psi _ (h1 x)).2
      simpa only [(c.exp_psi _ (h1 _)).2] using h2
    · rintro ⟨h1, h2⟩
      have h3 : ∀ x, U x ∈ c.W₀ := fun x => by
        have h4 := hAV _ h2 x
        rwa [(c.exp_psi _ (h1 x)).2, inv_mul_cancel_right] at h4
      refine ⟨h3, fun x => mem_ball_zero_iff.1 (c.exp_psi _ (h3 x)).1, ?_⟩
      simp only [(c.exp_psi _ (h3 _)).2]
      exact ⟨h1, h2⟩
  have e1 := alb_box c n V hA hAb F hF
  have e2 := alb_box c n (fun _ => (1 : M.G)) hBm (fun y hy => hy.1) F hF
  rw [himg, e1] at e2
  have e3 := mul_left_cancel₀ (pow_ne_zero _ c.c₀_pos.ne') e2
  have e4 : ∀ (v : TorusSite (n * L) → M.G) (A' : Set (TorusSite (n * L) → Fin M.dim → ℝ)), MeasurableSet A' →
      (∀ y ∈ A', ∀ x, ‖y x‖ < c.r₀) →
      ∫ y in A', F (fun x => expG M T (y x) * v x) * Real.exp (-∑ x, logHaar M T (y x)) =
        ∫ y in A', (∏ x, albJ T (y x)) * F (fun x => expG M T (y x) * v x) := fun v A' hA' hb =>
    setIntegral_congr_fun hA' fun y hy => by
      rw [alb_exp_log c (hb y hy), mul_comm]
  have e5 := e4 (fun _ => 1) B hBm fun y hy => hy.1
  rw [e4 V A hA hAb, e3, ← e5]
  simp only [mul_one]

/-- **Change of the chart.** -/
theorem alp_chart (H : TorCtx M T L fam spec τ) (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r₁, 0 < r₁ → r₁ ≤ r₀ → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g, 0 < g → g ≤ g₀ →
      ∃ D : Set (EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)), MeasurableSet D ∧
        (∀ Z, (∀ p, |g * Z p| ≤ r₁ / 4) → Z ∈ D) ∧ (∀ Z ∈ D, ∀ p, |g * Z p| ≤ 4 * r₁) ∧
        ∀ F : TorusConfig M (n * L) → ℝ, Measurable F →
          ∫ Z in {Z | ∀ p, |g * Z p| ≤ r₁},
              F ((fullModel T fam spec h l).spin n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z) *
                Real.exp (-∑ x, logHaar M T
                  ((fullModel T fam spec h l).angle n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z x)) *
                Real.exp (alpGauss fam h n fun x a => Z (x, a)) ∂((fullModel T fam spec h l).law n) =
            ∫ Z in D, F (cfgOf T fun x a => g * (alpPred fam h n Y x a + Z (x, a))) *
                Real.exp (-∑ x, logHaar M T fun a => g * (alpPred fam h n Y x a + Z (x, a))) *
                Real.exp (alpGauss fam h n fun x a => Z (x, a)) ∂((fullModel T fam spec h l).law n) := by
  obtain ⟨c⟩ := alb_exists_chart H.frame
  refine ⟨c.r₀ / 4, by linarith [c.r₀_pos], fun r₁ hr₁ hr => ?_⟩
  have hc0 := c.r₀_pos
  -- the block field is near the identity, prediction and mean are small
  have hV : ∀ y, Filter.Tendsto (fun g : ℝ => cfgOf T (fun x a => g * Y x a) y) (𝓝 0) (𝓝 (1 : M.G)) := fun y => by
    have h1 : Continuous fun g : ℝ => cfgOf T (fun x a => g * Y x a) y :=
      c.exp_cont.comp (continuous_pi fun a => continuous_id.mul continuous_const)
    have h2 := h1.tendsto 0
    have h3 : cfgOf T (fun x a => (0 : ℝ) * Y x a) y = 1 := by
      unfold cfgOf
      simp only [zero_mul]
      exact expG_zero M T
    rwa [h3] at h2
  have hnear := alb_near c (r := c.r₀ / 2) (ε := r₁ / 4) (by linarith) (by linarith)
  have ev1 : ∀ᶠ g : ℝ in 𝓝 0, ∀ y, ∀ ξ : Fin M.dim → ℝ, ‖ξ‖ ≤ c.r₀ / 2 →
      expG M T ξ * cfgOf T (fun x a => g * Y x a) y ∈ c.W₀ ∧
        ‖c.psi (expG M T ξ * cfgOf T (fun x a => g * Y x a) y) - ξ‖ < r₁ / 4 :=
    Filter.eventually_all.2 fun y => (hV y).eventually hnear
  have ev2 : ∀ᶠ g : ℝ in 𝓝 0, ∀ y, ∀ ξ : Fin M.dim → ℝ, ‖ξ‖ ≤ c.r₀ / 2 →
      expG M T ξ * (cfgOf T (fun x a => g * Y x a) y)⁻¹ ∈ c.W₀ ∧
        ‖c.psi (expG M T ξ * (cfgOf T (fun x a => g * Y x a) y)⁻¹) - ξ‖ < r₁ / 4 :=
    Filter.eventually_all.2 fun y => by
      have h1 := (hV y).inv
      rw [inv_one] at h1
      exact h1.eventually hnear
  have ev3 := alb_mean_small H h l n Y (ε := r₁ / 8) (by linarith)
  have ev4 : ∀ᶠ g : ℝ in 𝓝 0, ∀ x a, |g * alpPred fam h n Y x a| < r₁ / 8 := by
    refine Filter.eventually_all.2 fun y => Filter.eventually_all.2 fun b => ?_
    have hc : Continuous fun g : ℝ => |g * alpPred fam h n Y y b| := (continuous_id.mul continuous_const).abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using by linarith))
  obtain ⟨δ, hδ, hall⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and ev4)))
  refine ⟨δ / 2, by linarith, fun g hg hgδ => ?_⟩
  obtain ⟨n1, n2, n3, n4⟩ := hall (y := g) (by rw [Real.dist_eq, sub_zero, abs_of_pos hg]; linarith)
  clear hall ev1 ev2 ev3 ev4 hnear hV
  set V₀ : TorusConfig M n := cfgOf T fun x a => g * Y x a with hV₀
  set μ := (fullModel T fam spec h l).predMean n V₀ with hμ
  let V : TorusSite (n * L) → M.G := fun x => V₀ (blockOfFine n L x)
  let A : Set (TorusSite (n * L) → Fin M.dim → ℝ) := {y | ∀ x a, |y x a - μ x a| ≤ r₁}
  have hA : MeasurableSet A := by
    have : A = ⋂ x, ⋂ a, {y | |y x a - μ x a| ≤ r₁} := by ext y; simp [A]
    rw [this]
    refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun a => measurableSet_le ?_ measurable_const
    exact (((measurable_pi_apply a).comp (measurable_pi_apply x)).sub_const _).abs
  have hAn : ∀ y ∈ A, ∀ x a, |y x a| ≤ 9 / 8 * r₁ := fun y hy x a => by
    have h1 := abs_le.1 (hy x a)
    have h2 := abs_lt.1 (n3 x a)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hAn' : ∀ y ∈ A, ∀ x, ‖y x‖ ≤ 9 / 8 * r₁ := fun y hy x =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => hAn y hy x a
  let B : Set (TorusSite (n * L) → Fin M.dim → ℝ) :=
    {y | (∀ x, ‖y x‖ < c.r₀) ∧ (fun x => expG M T (y x)) ∈ albImg c V A}
  have hB : MeasurableSet B := by
    refine MeasurableSet.inter ?_ ?_
    · have : {y : TorusSite (n * L) → Fin M.dim → ℝ | ∀ x, ‖y x‖ < c.r₀} = ⋂ x, {y | ‖y x‖ < c.r₀} := by ext y; simp
      change MeasurableSet {y : TorusSite (n * L) → Fin M.dim → ℝ | ∀ x, ‖y x‖ < c.r₀}
      rw [this]
      exact MeasurableSet.iInter fun x => measurableSet_lt (measurable_pi_apply x).norm measurable_const
    · exact (measurable_pi_iff.2 fun x => c.exp_cont.measurable.comp (measurable_pi_apply x)) (alb_img_meas c V hA)
  let shift (b : TorusSite (n * L) → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) :
      TorusSite (n * L) → Fin M.dim → ℝ := fun x a => b x a + g * Z (x, a)
  have hshift : ∀ b, Measurable (shift b) := fun b =>
    (continuous_pi fun x => continuous_pi fun a => by fun_prop : Continuous (shift b)).measurable
  let b₂ : TorusSite (n * L) → Fin M.dim → ℝ := fun x a => g * alpPred fam h n Y x a
  have hb₂ : ∀ Z x a, g * (alpPred fam h n Y x a + Z (x, a)) = shift b₂ Z x a := fun Z x a => mul_add _ _ _
  refine ⟨shift b₂ ⁻¹' B, hshift b₂ hB, fun Z hZ => ?_, fun Z hZ p => ?_, fun F hF => ?_⟩
  · -- small fluctuations lie in the region
    have h1 : ∀ x a, |shift b₂ Z x a| ≤ 3 / 8 * r₁ := fun x a => by
      have h2 := abs_lt.1 (n4 x a)
      have h3 := abs_le.1 (hZ (x, a))
      change |g * alpPred fam h n Y x a + g * Z (x, a)| ≤ _
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : ∀ x, ‖shift b₂ Z x‖ ≤ 3 / 8 * r₁ := fun x =>
      (pi_norm_le_iff_of_nonneg (by linarith)).2 fun a => h1 x a
    refine ⟨fun x => (h2 x).trans_lt (by linarith), fun x => (n2 _ _ ((h2 x).trans (by linarith))).1, fun x a => ?_⟩
    have h3 := (n2 (blockOfFine n L x) _ ((h2 x).trans (by linarith))).2
    have h4 := abs_lt.1 ((norm_le_pi_norm _ a).trans_lt h3)
    have h5 := abs_le.1 (h1 x a)
    have h6 := abs_lt.1 (n3 x a)
    change |c.psi (expG M T (shift b₂ Z x) * (V₀ (blockOfFine n L x))⁻¹) a - μ x a| ≤ r₁
    simp only [Pi.sub_apply] at h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- the region is small
    obtain ⟨x, a⟩ := p
    obtain ⟨h1, h2, h3⟩ := hZ
    set ξ := fun x => c.psi (expG M T (shift b₂ Z x) * (V x)⁻¹) with hξ
    have h4 := (n1 (blockOfFine n L x) (ξ x) ((hAn' ξ h3 x).trans (by linarith))).2
    have h5 : expG M T (ξ x) * V₀ (blockOfFine n L x) = expG M T (shift b₂ Z x) := by
      have h6 := (c.exp_psi _ (h2 x)).2
      change expG M T (ξ x) = expG M T (shift b₂ Z x) * (V₀ (blockOfFine n L x))⁻¹ at h6
      rw [h6, inv_mul_cancel_right]
    rw [h5, (c.psi_exp _ (mem_ball_zero_iff.2 (h1 x))).2] at h4
    have h6 := abs_lt.1 ((norm_le_pi_norm _ a).trans_lt h4)
    have h7 := abs_le.1 (hAn ξ h3 x a)
    have h8 := abs_lt.1 (n4 x a)
    simp only [Pi.sub_apply] at h6
    change -(r₁ / 4) < g * alpPred fam h n Y x a + g * Z (x, a) - ξ x a ∧
      g * alpPred fam h n Y x a + g * Z (x, a) - ξ x a < r₁ / 4 at h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · -- the two integrals
    obtain ⟨κ, hκ⟩ := alb_flat T fam spec H.six H.hhist h l n hg
    let φ₁ : (TorusSite (n * L) → Fin M.dim → ℝ) → ℝ :=
      A.indicator fun y => F (fun x => expG M T (y x) * V x) * Real.exp (-∑ x, logHaar M T (y x))
    let φ₂ : (TorusSite (n * L) → Fin M.dim → ℝ) → ℝ :=
      B.indicator fun y => F (fun x => expG M T (y x)) * Real.exp (-∑ x, logHaar M T (y x))
    have hang : ∀ Z, (fullModel T fam spec h l).angle n (g ^ 2)⁻¹ V₀ Z = shift μ Z := fun Z => by
      funext x a
      unfold StepModel.angle
      rw [sqrt_coupling hg]
    have hmain := alb_two c n V hA (fun y hy x => (hAn' y hy x).trans_lt (by linarith))
      (fun y hy x => (n1 _ _ ((hAn' y hy x).trans (by linarith))).1) F hF
    rw [← integral_indicator hA, ← integral_indicator hB] at hmain
    have e1 := hκ μ φ₁
    have e2 := hκ b₂ φ₂
    have hset : {Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim) | ∀ p, |g * Z p| ≤ r₁} = shift μ ⁻¹' A := by
      ext Z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, shift, add_sub_cancel_left, Prod.forall]
    rw [hset, ← integral_indicator (hshift μ hA), ← integral_indicator (hshift b₂ hB)]
    refine Eq.trans ?_ ((e1.trans (congrArg (κ * ·) hmain)).trans (e2.symm.trans ?_))
    · refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      beta_reduce
      by_cases hZ : shift μ Z ∈ A
      · rw [Set.indicator_of_mem (show Z ∈ shift μ ⁻¹' A from hZ)]
        have h1 : φ₁ (fun x a => μ x a + g * Z (x, a)) = _ := Set.indicator_of_mem hZ _
        rw [h1]
        unfold StepModel.spin
        simp only [hang]
        rfl
      · rw [Set.indicator_of_notMem (show Z ∉ shift μ ⁻¹' A from hZ)]
        have h1 : φ₁ (fun x a => μ x a + g * Z (x, a)) = 0 := Set.indicator_of_notMem hZ _
        rw [h1, zero_mul]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      beta_reduce
      by_cases hZ : shift b₂ Z ∈ B
      · rw [Set.indicator_of_mem (show Z ∈ shift b₂ ⁻¹' B from hZ)]
        have h1 : φ₂ (fun x a => b₂ x a + g * Z (x, a)) = _ := Set.indicator_of_mem hZ _
        rw [h1]
        simp only [hb₂]
        rfl
      · rw [Set.indicator_of_notMem (show Z ∉ shift b₂ ⁻¹' B from hZ)]
        have h1 : φ₂ (fun x a => b₂ x a + g * Z (x, a)) = 0 := Set.indicator_of_notMem hZ _
        rw [h1, zero_mul]

end PCMMassGap
