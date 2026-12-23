-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import Mathlib

/-!
# Change of variables on the exterior, part 2: the Haar chart

* `sech_glue`: a configuration may be put together from its frozen spins and independent new exterior spins.
* `sech_shift`: shift and scaling of the exterior angles, where the shift depends on the frozen spins.
* `sech_chart_int`: the density of the Haar measure is integrable on the chart ball.
* `sech_chart`: the integral of a function that is supported near the output spins, in the chart.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Resampling the exterior spins -/

/-- The configuration `u` with the values on `S` replaced by `U`. -/
noncomputable def sechGlue {A G : Type*} (S : Finset A) (u : A → G) (U : {z // z ∈ S} → G) (x : A) : G :=
  if h : x ∈ S then U ⟨x, h⟩ else u x

lemma sech_meas_glue {A G : Type*} [MeasurableSpace G] (S : Finset A) :
    Measurable fun p : (A → G) × ({z // z ∈ S} → G) => sechGlue S p.1 p.2 := by
  refine Measurable.of_eval fun x => ?_
  by_cases h : x ∈ S
  · simp only [sechGlue, h, dite_eq_left]; fun_prop
  · simp only [sechGlue, h, dite_eq_right, not_false_eq_true]; fun_prop

lemma sech_glue {A G : Type*} [Fintype A] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (S : Finset A) :
    MeasurePreserving (fun p : (A → G) × ({z // z ∈ S} → G) => sechGlue S p.1 p.2)
      ((Measure.pi fun _ : A => μ).prod (Measure.pi fun _ : {z // z ∈ S} => μ))
      (Measure.pi fun _ : A => μ) := by
  refine ⟨sech_meas_glue S, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sech_meas_glue S) (MeasurableSet.univ_pi hs)]
  have h1 : (fun p : (A → G) × ({z // z ∈ S} → G) => sechGlue S p.1 p.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun x => if x ∈ S then Set.univ else s x) ×ˢ
        (Set.univ.pi fun x : {z // z ∈ S} => s x.1) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun x => ?_, fun x => ?_⟩
      · by_cases hx : x ∈ S
        · simp [hx]
        · have := h x; simp only [sechGlue, hx, dite_eq_right, not_false_eq_true] at this; simpa [hx] using this
      · have := h x.1; simpa only [sechGlue, x.2, dite_eq_left] using this
    · rintro ⟨h, h'⟩ x
      by_cases hx : x ∈ S
      · simp only [sechGlue, hx, dite_eq_left]; exact h' ⟨x, hx⟩
      · have := h x; simp only [sechGlue, hx, dite_eq_right, not_false_eq_true]; simpa [hx] using this
  rw [h1, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    Finset.prod_coe_sort S (fun x => μ (s x)), ← Finset.prod_ite_mem_eq S, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> simp [hx]

/-! ### 2. Shift and scaling -/

lemma sech_shift {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SigmaFinite ν]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (lam : Measure E) [lam.IsAddHaarMeasure] {μ : Ω → E} (hμ : Measurable μ)
    {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun p : Ω × E => (p.1, μ p.1 + r • p.2)) (ν.prod lam)
      (ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ • ν.prod lam) := by
  have h := (MeasurePreserving.id ν).skew_product (μc := lam)
    (μd := ENNReal.ofReal (r ^ Module.finrank ℝ E)⁻¹ • lam) (g := fun a y => μ a + r • y)
    ((hμ.comp measurable_fst).add (measurable_snd.const_smul r)) (Filter.Eventually.of_forall fun a => ?_)
  · rwa [Measure.prod_smul_right] at h
  · have h1 : (fun y : E => μ a + r • y) = (fun y => μ a + y) ∘ (fun y => r • y) := rfl
    rw [h1, ← Measure.map_map (measurable_const_add _) (measurable_const_smul r),
      Measure.map_addHaar_smul lam hr.ne', Measure.map_smul, map_add_left_eq_self,
      abs_of_pos (inv_pos.mpr (pow_pos hr _))]
    exact (measurable_const_add _).aemeasurable

/-! ### 3. The chart -/

section Chart

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The density of the Haar measure at `y`. -/
noncomputable def sechJ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) : ℝ :=
  (dexpBasisMat T (∑ a, (y a : ℂ) • T a) 1).det

/-- The Haar density is integrable on the chart ball, since its integral there is a positive number. -/
lemma sech_chart_int (c : LieChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m]
    (Hole : Finset (TorusSite (m * L))) :
    Integrable (fun y : {x // x ∈ holeExteriorSites m L Hole} → Fin M.dim → ℝ => ∏ x, sechJ T (y x))
      ((Measure.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} => (volume : Measure (Fin M.dim → ℝ))).restrict
        (Set.univ.pi fun _ => Metric.ball (0 : Fin M.dim → ℝ) c.r₀)) := by
  by_contra hn
  have h := c.haar m Hole (fun _ => 1) (fun _ => 1) measurable_const
  simp only [mul_one] at h
  rw [show (∫ y in Set.univ.pi (fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
      Metric.ball (0 : Fin M.dim → ℝ) c.r₀), ∏ x, (dexpBasisMat T (∑ a : Fin M.dim, (y x a : ℂ) • T a) 1).det
      ∂(Measure.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} => (volume : Measure (Fin M.dim → ℝ)))) = 0
    from integral_undef hn, mul_zero] at h
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  have hopen : IsOpen (Set.univ.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
      (fun g : M.G => g) '' c.W₀) := by
    simp only [Set.image_id']
    exact isOpen_set_pi Set.finite_univ fun _ _ => c.W₀_open
  have hne : (Set.univ.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} =>
      (fun g : M.G => g) '' c.W₀).Nonempty := ⟨fun _ => 1, fun _ _ => ⟨1, c.one_mem, rfl⟩⟩
  have hpos : 0 < M.productHaar {x // x ∈ holeExteriorSites m L Hole}
      (Set.univ.pi fun _ : {x // x ∈ holeExteriorSites m L Hole} => (fun g : M.G => g) '' c.W₀) := by
    unfold PCMGroupRep.productHaar
    exact hopen.measure_pos _ hne
  have := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
  exact hpos.ne' this

/-- The cutoff is `1` on the smaller ball. -/
lemma sech_cut_one {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : ∑ a, ξ a ^ 2 ≤ ρ ^ 2) :
    StepModel.angleCut ρ ξ = 1 := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.one_of_one_le ?_
  have : (∑ a, ξ a ^ 2) / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h
  linarith

/-- The cutoff at half the radius vanishes off the chart ball. -/
lemma sech_cut_zero {d : ℕ} {r : ℝ} (hr : 0 < r) {ξ : Fin d → ℝ}
    (h : ξ ∉ Metric.ball (0 : Fin d → ℝ) r) : StepModel.angleCut (r / 2) ξ = 0 := by
  unfold StepModel.angleCut
  refine Real.smoothTransition.zero_of_nonpos ?_
  rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  have h1 : r ^ 2 ≤ ξ a ^ 2 := by
    rw [← sq_abs (ξ a)]
    exact pow_le_pow_left₀ hr.le (by simpa [Real.norm_eq_abs] using ha) 2
  have h2 : ξ a ^ 2 ≤ ∑ a, ξ a ^ 2 :=
    Finset.single_le_sum (f := fun a => ξ a ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h3 : 2 ≤ (∑ a, ξ a ^ 2) / (r / 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg r]
  linarith

/-- **The integral in the chart.** `G` vanishes unless every exterior spin is close to its reference spin.
The frozen spins stay integrated against the Haar measure. -/
lemma sech_chart (c : LieChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (Hole : Finset (TorusSite (m * L)))
    (q0 : TorusSite (m * L) → M.G) (G : TorusConfig M (m * L) → ℝ) (hG : Measurable G)
    (hb : ∃ B, ∀ q, |G q| ≤ B)
    (hs : ∀ q, G q ≠ 0 → ∀ x ∉ Hole, q x * (q0 x)⁻¹ ∈ c.W₀ ∧
      ∑ a, c.psi (q x * (q0 x)⁻¹) a ^ 2 ≤ (c.r₀ / 2) ^ 2) :
    ∫ p : TorusConfig M (m * L) × ({x // x ∈ holeExteriorSites m L Hole} → Fin M.dim → ℝ),
        (∏ x, StepModel.angleCut (c.r₀ / 2) (p.2 x) * sechJ T (p.2 x)) *
          G (sechGlue (holeExteriorSites m L Hole) p.1 fun x => expG M T (p.2 x) * q0 x.1)
        ∂((M.productHaar (TorusSite (m * L))).prod volume) =
      (c.c₀ ^ (holeExteriorSites m L Hole).card)⁻¹ * ∫ q, G q ∂(M.productHaar (TorusSite (m * L))) := by
  obtain ⟨Bd, hBd⟩ := hb
  set S := holeExteriorSites m L Hole with hS
  have hmem : ∀ x, x ∈ S ↔ x ∉ Hole := fun x => by simp [hS, holeExteriorSites]
  set W : Set ({x // x ∈ S} → M.G) := Set.univ.pi fun x => (fun g => g * q0 x.1) '' c.W₀ with hW
  set Ball : Set ({x // x ∈ S} → Fin M.dim → ℝ) :=
    Set.univ.pi fun _ => Metric.ball (0 : Fin M.dim → ℝ) c.r₀ with hBall
  have hBm : MeasurableSet Ball := MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  -- the spins as a function of the angles
  let E : ({x // x ∈ S} → Fin M.dim → ℝ) → {x // x ∈ S} → M.G := fun y x => expG M T (y x) * q0 x.1
  have hE : Measurable E := (continuous_pi fun x =>
    (c.exp_cont.comp (continuous_apply x)).mul continuous_const).measurable
  have hGm : Measurable fun p : TorusConfig M (m * L) × ({x // x ∈ S} → Fin M.dim → ℝ) =>
      G (sechGlue S p.1 (E p.2)) :=
    hG.comp ((sech_meas_glue S).comp (measurable_fst.prodMk (hE.comp measurable_snd)))
  -- the cutoff is redundant on the ball, and the integrand vanishes off the ball
  have hind : ∀ p : TorusConfig M (m * L) × ({x // x ∈ S} → Fin M.dim → ℝ),
      (∏ x, StepModel.angleCut (c.r₀ / 2) (p.2 x) * sechJ T (p.2 x)) * G (sechGlue S p.1 (E p.2)) =
        (Set.univ ×ˢ Ball).indicator (fun p => (∏ x, sechJ T (p.2 x)) * G (sechGlue S p.1 (E p.2))) p := by
    intro p
    by_cases hp : p.2 ∈ Ball
    · rw [Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hp)]
      by_cases hz : G (sechGlue S p.1 (E p.2)) = 0
      · rw [hz, mul_zero, mul_zero]
      · rw [Finset.prod_mul_distrib, Finset.prod_eq_one, one_mul]
        intro x _
        have h1 := (hs _ hz x.1 ((hmem _).mp x.2)).2
        have h2 : sechGlue S p.1 (E p.2) x.1 * (q0 x.1)⁻¹ = expG M T (p.2 x) := by
          simp only [sechGlue, x.2, dite_eq_left, E, mul_inv_cancel_right]
        rw [h2, (c.psi_exp _ (hp x (Set.mem_univ _))).2] at h1
        exact sech_cut_one (half_pos c.r₀_pos) h1
    · rw [Set.indicator_of_notMem (fun h => hp h.2)]
      obtain ⟨x, hx⟩ : ∃ x, p.2 x ∉ Metric.ball (0 : Fin M.dim → ℝ) c.r₀ := by
        by_contra hcon
        push Not at hcon
        exact hp fun x _ => hcon x
      rw [Finset.prod_eq_zero (Finset.mem_univ x), zero_mul]
      rw [sech_cut_zero c.r₀_pos hx, zero_mul]
  have hmeas : ((M.productHaar (TorusSite (m * L))).prod
      (volume : Measure ({x // x ∈ S} → Fin M.dim → ℝ))).restrict (Set.univ ×ˢ Ball) =
        (M.productHaar (TorusSite (m * L))).prod
          ((volume : Measure ({x // x ∈ S} → Fin M.dim → ℝ)).restrict Ball) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hJ : Integrable (fun y : {x // x ∈ S} → Fin M.dim → ℝ => ∏ x, sechJ T (y x))
      ((volume : Measure ({x // x ∈ S} → Fin M.dim → ℝ)).restrict Ball) := sech_chart_int c m Hole
  have hint : Integrable (fun p : TorusConfig M (m * L) × ({x // x ∈ S} → Fin M.dim → ℝ) =>
      (∏ x, sechJ T (p.2 x)) * G (sechGlue S p.1 (E p.2)))
      ((M.productHaar (TorusSite (m * L))).prod
        ((volume : Measure ({x // x ∈ S} → Fin M.dim → ℝ)).restrict Ball)) :=
    (hJ.comp_snd (M.productHaar (TorusSite (m * L)))).mul_bdd (c := Bd) hGm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hBd _)
  -- the integral over the exterior at fixed frozen spins
  have hinner : ∀ u : TorusConfig M (m * L),
      ∫ y in Ball, (∏ x, sechJ T (y x)) * G (sechGlue S u (E y)) =
        (c.c₀ ^ S.card)⁻¹ * ∫ U, G (sechGlue S u U) ∂(M.productHaar {x // x ∈ S}) := by
    intro u
    have h1 := c.haar m Hole (fun x => q0 x.1) (fun U => G (sechGlue S u U))
      (hG.comp ((sech_meas_glue S).comp (measurable_const.prodMk measurable_id)))
    have h2 : ∫ U in W, G (sechGlue S u U) ∂(M.productHaar {x // x ∈ S}) =
        ∫ U, G (sechGlue S u U) ∂(M.productHaar {x // x ∈ S}) := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun U hU => ?_
      by_contra hz
      refine hU fun x _ => ⟨U x * (q0 x.1)⁻¹, ?_, by simp⟩
      have h3 := (hs _ hz x.1 ((hmem _).mp x.2)).1
      simpa only [sechGlue, x.2, dite_eq_left] using h3
    rw [← h2]
    have h4 : (∫ U in W, G (sechGlue S u U) ∂(M.productHaar {x // x ∈ S})) =
        c.c₀ ^ S.card * ∫ y in Ball, (∏ x, sechJ T (y x)) * G (sechGlue S u (E y)) := by
      rw [← Fintype.card_coe S]
      exact h1
    rw [h4, inv_mul_cancel_left₀ (pow_ne_zero _ c.c₀_pos.ne')]
  calc _ = ∫ p, (Set.univ ×ˢ Ball).indicator
          (fun p => (∏ x, sechJ T (p.2 x)) * G (sechGlue S p.1 (E p.2))) p
          ∂((M.productHaar (TorusSite (m * L))).prod volume) := integral_congr_ae
            (Filter.Eventually.of_forall hind)
    _ = ∫ p, (∏ x, sechJ T (p.2 x)) * G (sechGlue S p.1 (E p.2))
          ∂((M.productHaar (TorusSite (m * L))).prod
            ((volume : Measure ({x // x ∈ S} → Fin M.dim → ℝ)).restrict Ball)) := by
        rw [integral_indicator (MeasurableSet.univ.prod hBm), hmeas]
    _ = ∫ u, (c.c₀ ^ S.card)⁻¹ * ∫ U, G (sechGlue S u U) ∂(M.productHaar {x // x ∈ S})
          ∂(M.productHaar (TorusSite (m * L))) := by
        rw [integral_prod _ hint]
        exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = _ := by
        rw [integral_const_mul]
        congr 1
        have hg : MeasurePreserving (fun p : TorusConfig M (m * L) × ({x // x ∈ S} → M.G) =>
            sechGlue S p.1 p.2) ((M.productHaar (TorusSite (m * L))).prod (M.productHaar {x // x ∈ S}))
            (M.productHaar (TorusSite (m * L))) := sech_glue M.haarProb S
        have hgi : Integrable (fun p : TorusConfig M (m * L) × ({x // x ∈ S} → M.G) =>
            G (sechGlue S p.1 p.2))
            ((M.productHaar (TorusSite (m * L))).prod (M.productHaar {x // x ∈ S})) :=
          Integrable.of_bound (hG.comp hg.measurable).aestronglyMeasurable Bd
            (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hBd _)
        have hm := integral_map (μ := (M.productHaar (TorusSite (m * L))).prod (M.productHaar {x // x ∈ S}))
          hg.measurable.aemeasurable (f := G) hG.aestronglyMeasurable
        rw [hg.map_eq] at hm
        exact (integral_prod _ hgi).symm.trans hm.symm

end Chart

end PCMMassGap
