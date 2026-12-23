-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMeas30B
import Mathlib

/-!
# Section 3, families with seeds: change of variables, part 2

The spins on a set `A` of sites in the exponential chart, `v1.tex` lines 1088-1098.

* `seex_haar_lint`: the formula of the chart for functions with values in `[0, ∞]`.
* `seex_chart`: the spins on `A`, weighted with the inverse Haar density, are the angles on `A` with their volume, shifted
  and scaled.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory Classical

section Chart

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The density of the Haar measure at `y`. -/
noncomputable def seexJ (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y : Fin M.dim → ℝ) : ℝ :=
  (dexpBasisMat T (∑ a, (y a : ℂ) • T a) 1).det

lemma seex_J_cont : Continuous (seexJ T) := seem_haar_cont T

/-- The formula of the chart on a set `A` of sites. -/
lemma seex_haar (c : LieChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (A : Finset (TorusSite (m * L)))
    (q0 : {x // x ∈ A} → M.G) (F : ({x // x ∈ A} → M.G) → ℝ) (hF : Measurable F) :
    ∫ U in Set.univ.pi (fun x : {x // x ∈ A} => (fun g => g * q0 x) '' c.W₀), F U ∂(M.productHaar {x // x ∈ A}) =
      c.c₀ ^ Fintype.card {x // x ∈ A} *
        ∫ y in Set.univ.pi (fun _ : {x // x ∈ A} => Metric.ball (0 : Fin M.dim → ℝ) c.r₀),
          (∏ x, seexJ T (y x)) * F (fun x => expG M T (y x) * q0 x)
          ∂(Measure.pi fun _ : {x // x ∈ A} => (volume : Measure (Fin M.dim → ℝ))) := by
  have h := @LieChart.haar M T c L _ m _ (Finset.univ \ A)
  have hA : holeExteriorSites m L (Finset.univ \ A) = A := by
    ext x; simp [holeExteriorSites]
  rw [hA] at h
  exact h q0 F hF

/-- The chart region of the spins on `A`. -/
lemma seex_mem_region (c : LieChart M T) {ι : Type*} (v : ι → M.G) (U : ι → M.G) :
    U ∈ Set.univ.pi (fun x : ι => (fun g => g * v x) '' c.W₀) ↔ ∀ x, U x * (v x)⁻¹ ∈ c.W₀ := by
  simp only [Set.mem_univ_pi, Set.mem_image]
  refine forall_congr' fun x => ⟨?_, fun h => ⟨_, h, by simp⟩⟩
  rintro ⟨g, hg, hgx⟩
  rw [← hgx, mul_inv_cancel_right]
  exact hg

lemma seex_region_meas (c : LieChart M T) {ι : Type*} [Fintype ι] (v : ι → M.G) :
    MeasurableSet (Set.univ.pi fun x : ι => (fun g => g * v x) '' c.W₀) := by
  have h : (Set.univ.pi fun x : ι => (fun g => g * v x) '' c.W₀) = Set.univ.pi fun x => {g | g * (v x)⁻¹ ∈ c.W₀} := by
    ext U
    rw [seex_mem_region]
    simp
  rw [h]
  exact MeasurableSet.univ_pi fun x =>
    (c.W₀_open.preimage (continuous_id.mul continuous_const : Continuous fun g : M.G => g * (v x)⁻¹)).measurableSet

/-- The formula of the chart for functions with values in `[0, ∞]`. -/
lemma seex_haar_lint (c : LieChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (A : Finset (TorusSite (m * L)))
    (v : {x // x ∈ A} → M.G) {f : ({x // x ∈ A} → M.G) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ U in Set.univ.pi (fun x : {x // x ∈ A} => (fun g => g * v x) '' c.W₀), f U ∂(M.productHaar {x // x ∈ A}) =
      ENNReal.ofReal (c.c₀ ^ Fintype.card {x // x ∈ A}) *
        ∫⁻ y in Set.univ.pi (fun _ : {x // x ∈ A} => Metric.ball (0 : Fin M.dim → ℝ) c.r₀),
          ENNReal.ofReal (∏ x, seexJ T (y x)) * f (fun x => expG M T (y x) * v x)
          ∂(Measure.pi fun _ : {x // x ∈ A} => (volume : Measure (Fin M.dim → ℝ))) := by
  set W : Set ({x // x ∈ A} → M.G) := Set.univ.pi fun x => (fun g => g * v x) '' c.W₀ with hW
  set Ball : Set ({x // x ∈ A} → Fin M.dim → ℝ) :=
    Set.univ.pi fun _ => Metric.ball (0 : Fin M.dim → ℝ) c.r₀ with hBall
  let lam : Measure ({x // x ∈ A} → Fin M.dim → ℝ) := Measure.pi fun _ => volume
  let J : ({x // x ∈ A} → Fin M.dim → ℝ) → ℝ := fun y => ∏ x, seexJ T (y x)
  let e : ({x // x ∈ A} → Fin M.dim → ℝ) → {x // x ∈ A} → M.G := fun y x => expG M T (y x) * v x
  have hprob : IsProbabilityMeasure (M.productHaar {x // x ∈ A}) := by
    unfold PCMGroupRep.productHaar; infer_instance
  have hBm : MeasurableSet Ball := MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  have he : Measurable e := (continuous_pi fun x =>
    (c.exp_cont.comp (continuous_apply x)).mul continuous_const).measurable
  have hJc : Continuous J := continuous_finsetProd _ fun x _ => seex_J_cont.comp (continuous_apply x)
  have hJpos : ∀ y ∈ Ball, 0 < J y := fun y hy => Finset.prod_pos fun x _ => c.det_pos _ (hy x (Set.mem_univ x))
  have hJi : IntegrableOn J Ball lam := by
    refine (hJc.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : Fin M.dim → ℝ) c.r₀)).mono_set ?_
    exact Set.pi_mono fun _ _ => Metric.ball_subset_closedBall
  have hmeas : (M.productHaar {x // x ∈ A}).restrict W =
      ENNReal.ofReal (c.c₀ ^ Fintype.card {x // x ∈ A}) •
        ((lam.restrict Ball).withDensity fun y => ENNReal.ofReal (J y)).map e := by
    refine Measure.ext fun s hs => ?_
    have h1 := seex_haar c m A v (s.indicator 1) (measurable_one.indicator hs)
    rw [integral_indicator_one hs] at h1
    have h2 : ∀ y, J y * s.indicator (1 : ({x // x ∈ A} → M.G) → ℝ) (e y) = (e ⁻¹' s).indicator J y := fun y => by
      by_cases hy : e y ∈ s
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ e ⁻¹' s from hy)]; simp
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (show y ∉ e ⁻¹' s from hy), mul_zero]
    have h3 : ((M.productHaar {x // x ∈ A}).restrict W).real s =
        c.c₀ ^ Fintype.card {x // x ∈ A} * ∫ y in Ball, (e ⁻¹' s).indicator J y ∂lam := by
      rw [h1]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall h2)
    rw [← ENNReal.ofReal_toReal (measure_ne_top ((M.productHaar {x // x ∈ A}).restrict W) s)]
    change ENNReal.ofReal (((M.productHaar {x // x ∈ A}).restrict W).real s) = _
    rw [h3, ENNReal.ofReal_mul (pow_nonneg c.c₀_pos.le _), Measure.smul_apply, smul_eq_mul,
      Measure.map_apply he hs, withDensity_apply _ (he hs)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal (Integrable.indicator hJi (he hs)), ← lintegral_indicator (he hs)]
    · refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ e ⁻¹' s
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, ENNReal.ofReal_zero]
    · refine (ae_restrict_iff' hBm).2 (Filter.Eventually.of_forall fun y hy => ?_)
      exact Set.indicator_apply_nonneg fun _ => (hJpos y hy).le
  rw [hmeas, lintegral_smul_measure, smul_eq_mul, lintegral_map hf he,
    lintegral_withDensity_eq_lintegral_mul _ hJc.measurable.ennreal_ofReal (show Measurable fun y => f (e y) from hf.comp he)]
  rfl

/-- **The spins on `A` as angles.** The angles `psi (U v⁻¹)`, shifted by `mu` and scaled by `s`, have the volume as
their law when the spins are weighted with the inverse Haar density. -/
lemma seex_chart (c : LieChart M T) {L : ℕ} [NeZero L] (m : ℕ) [NeZero m] (A : Finset (TorusSite (m * L)))
    (v : {x // x ∈ A} → M.G) (mu : {x // x ∈ A} → Fin M.dim → ℝ) {s : ℝ} (hs : 0 < s)
    {f : ({x // x ∈ A} → Fin M.dim → ℝ) → ℝ≥0∞} (hf : Measurable f)
    (hsupp : ∀ w, f w ≠ 0 → ∀ x, ‖mu x + s⁻¹ • w x‖ < c.r₀) :
    ∫⁻ U, ENNReal.ofReal (if ∀ x, U x * (v x)⁻¹ ∈ c.W₀ then (∏ x, seexJ T (c.psi (U x * (v x)⁻¹)))⁻¹ else 0) *
        f (fun x => s • (c.psi (U x * (v x)⁻¹) - mu x)) ∂(M.productHaar {x // x ∈ A}) =
      ENNReal.ofReal (c.c₀ ^ Fintype.card {x // x ∈ A}) *
        ENNReal.ofReal |(s ^ Module.finrank ℝ ({x // x ∈ A} → Fin M.dim → ℝ))⁻¹| *
        ∫⁻ w, f w ∂(Measure.pi fun _ : {x // x ∈ A} => (volume : Measure (Fin M.dim → ℝ))) := by
  set W : Set ({x // x ∈ A} → M.G) := Set.univ.pi fun x => (fun g => g * v x) '' c.W₀ with hW
  set Ball : Set ({x // x ∈ A} → Fin M.dim → ℝ) :=
    Set.univ.pi fun _ => Metric.ball (0 : Fin M.dim → ℝ) c.r₀ with hBall
  let φ : ({x // x ∈ A} → M.G) → ℝ≥0∞ := fun U => ENNReal.ofReal (∏ x, seexJ T (c.psi (U x * (v x)⁻¹)))⁻¹ *
        f (fun x => s • (c.psi (U x * (v x)⁻¹) - mu x))
  have hWm : MeasurableSet W := seex_region_meas c v
  have hBm : MeasurableSet Ball := MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  have hpsi : ∀ x : {x // x ∈ A}, Measurable fun U : {x // x ∈ A} → M.G => c.psi (U x * (v x)⁻¹) := fun x =>
    c.psi_meas.comp ((continuous_id.mul continuous_const : Continuous fun g : M.G => g * (v x)⁻¹).measurable.comp
      (measurable_pi_apply x))
  have hφ : Measurable φ := by
    refine Measurable.mul ?_ (hf.comp (measurable_pi_iff.2 fun x => ((hpsi x).sub_const _).const_smul s))
    exact (Finset.measurable_fun_prod _ fun x _ => seex_J_cont.measurable.comp (hpsi x)).inv.ennreal_ofReal
  have h1 : ∀ U, ENNReal.ofReal (if ∀ x, U x * (v x)⁻¹ ∈ c.W₀ then (∏ x, seexJ T (c.psi (U x * (v x)⁻¹)))⁻¹ else 0) *
        f (fun x => s • (c.psi (U x * (v x)⁻¹) - mu x)) = W.indicator φ U := by
    intro U
    by_cases hU : ∀ x, U x * (v x)⁻¹ ∈ c.W₀
    · rw [Set.indicator_of_mem ((seex_mem_region c v U).2 hU), ite_eq_left hU]
    · rw [Set.indicator_of_notMem fun h => hU ((seex_mem_region c v U).1 h), ite_eq_right hU, ENNReal.ofReal_zero, zero_mul]
  simp_rw [h1]
  rw [lintegral_indicator hWm, seex_haar_lint c m A v hφ, mul_assoc]
  congr 1
  have h2 : ∫⁻ y in Ball, ENNReal.ofReal (∏ x, seexJ T (y x)) * φ (fun x => expG M T (y x) * v x)
      ∂(Measure.pi fun _ : {x // x ∈ A} => (volume : Measure (Fin M.dim → ℝ))) =
      ∫⁻ y in Ball, f (s • (y - mu)) ∂(Measure.pi fun _ : {x // x ∈ A} => (volume : Measure (Fin M.dim → ℝ))) := by
    refine setLIntegral_congr_fun hBm fun y hy => ?_
    have h3 : ∀ x, c.psi (expG M T (y x) * v x * (v x)⁻¹) = y x := fun x => by
      rw [mul_inv_cancel_right]; exact (c.psi_exp _ (hy x (Set.mem_univ x))).2
    have h4 : 0 < ∏ x, seexJ T (y x) := Finset.prod_pos fun x _ => c.det_pos _ (hy x (Set.mem_univ x))
    simp only [φ, h3]
    rw [← mul_assoc, ← ENNReal.ofReal_mul h4.le, mul_inv_cancel₀ h4.ne', ENNReal.ofReal_one, one_mul]
    rfl
  rw [h2, ← lintegral_indicator hBm]
  have h5 : ∀ y, Ball.indicator (fun y => f (s • (y - mu))) y = f (s • (y - mu)) := by
    intro y
    by_cases hy : y ∈ Ball
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      by_contra hne
      refine hy fun x _ => ?_
      have h6 := hsupp _ (Ne.symm hne) x
      rw [mem_ball_zero_iff]
      rwa [Pi.smul_apply, Pi.sub_apply, smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_sub_cancel] at h6
  simp_rw [h5]
  change ∫⁻ y, f (s • (y - mu)) ∂(volume : Measure ({x // x ∈ A} → Fin M.dim → ℝ)) = _ *
    ∫⁻ w, f w ∂(volume : Measure ({x // x ∈ A} → Fin M.dim → ℝ))
  have h7 := lintegral_map (μ := (volume : Measure ({x // x ∈ A} → Fin M.dim → ℝ))) hf (measurable_const_smul s)
  rw [Measure.map_addHaar_smul volume hs.ne', lintegral_smul_measure, smul_eq_mul] at h7
  rw [lintegral_sub_right_eq_self (fun y => f (s • y)) mu, h7]

end Chart

end PCMMassGap
