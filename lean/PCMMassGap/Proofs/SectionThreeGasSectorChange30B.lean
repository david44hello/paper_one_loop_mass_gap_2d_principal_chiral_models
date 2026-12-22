-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChangeGauss30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChangeHaar30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChangeMeas30B
import Mathlib

/-!
# Sector identity: the change of variables

`[SharpO4, (5.19), Section 5.2]`. The exterior spins are written in the chart about the output spins, and the angles as
`μ + b^{-1/2} Z` with the Gaussian field of the window covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The sites that are not frozen. -/
lemma sech_mem_ext (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L)) :
    x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) ↔ x ∉ 𝒟.hole m Pt := by simp [holeExteriorSites]

/-- The law of the fluctuation, written with the covariance of the exterior. -/
lemma sech_law (Pt : Finset (Seed m 𝒟.L)) :
    𝒟.law m Pt = multivariateGaussian 0 (Matrix.of fun p p' : TorusSite (m * 𝒟.L) × Fin M.dim =>
      if p.2 = p'.2 then
        (if hx : p.1 ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) then
          if hy : p'.1 ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) then 𝒟.exCov m Pt ⟨p.1, hx⟩ ⟨p'.1, hy⟩
          else 0 else 0) else 0) := by
  unfold GasData.law
  congr 1
  ext p p'
  simp only [Matrix.of_apply]
  by_cases h : p.2 = p'.2
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hx : p.1 ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)
    · by_cases hy : p'.1 ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt)
      · rw [dite_eq_left hx, dite_eq_left hy]; rfl
      · rw [dite_eq_left hx, dite_eq_right hy]
        simp only [GasData.winCov, GasData.extend, Matrix.of_apply, hx, hy, dite_eq_left, dite_eq_right,
          not_false_eq_true]
    · rw [dite_eq_right hx]
      simp only [GasData.winCov, GasData.extend, Matrix.of_apply, hx, dite_eq_right, not_false_eq_true]
  · rw [ite_eq_right h, ite_eq_right h]

/-- The Jacobian is a product over the exterior sites. -/
lemma sech_jac (Pt : Finset (Seed m 𝒟.L)) (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) :
    𝒟.secJac m Pt ξ = ∏ x : 𝒟.SecExt m Pt,
      StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x.1) * sechJ 𝒟.T (ξ x.1) := by
  rw [Finset.prod_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt))
    (fun x => StepModel.angleCut (𝒟.chart.r₀ / 2) (ξ x) * sechJ 𝒟.T (ξ x)), ← Finset.prod_ite_mem_eq]
  unfold GasData.secJac
  refine Finset.prod_congr rfl fun x _ => ?_
  by_cases h : x ∈ 𝒟.hole m Pt
  · rw [ite_eq_left h, ite_eq_right (fun h' => (sech_mem_ext Pt x).mp h' h)]
  · rw [ite_eq_right h, ite_eq_left ((sech_mem_ext Pt x).mpr h)]; rfl

/-- The spins are glued from the frozen spins and the exponentials. -/
lemma sech_spins (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (Z : Field M m 𝒟.L) :
    𝒟.spins m Pt V u Z = sechGlue (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) u
      fun x => expG M 𝒟.T (𝒟.ang m Pt V u Z x.1) * V (blockOfFine m 𝒟.L x.1) := by
  funext x
  by_cases h : x ∈ 𝒟.hole m Pt
  · have h' : x ∉ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) := fun h' => (sech_mem_ext Pt x).mp h' h
    simp only [GasData.spins, h, ite_true, sechGlue, h', dite_eq_right, not_false_eq_true]
  · have h' : x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) := (sech_mem_ext Pt x).mpr h
    simp only [GasData.spins, h, ite_false, sechGlue, h', dite_eq_left]

/-- The normalizations cancel. -/
lemma sech_const {c b D : ℝ} (hc : 0 < c) (hb : 0 < b) (hD : 0 < D) (d n k N : ℕ) (hN : N = k + n)
    (I : ℝ) :
    (c * (2 * Real.pi / b) ^ ((d : ℝ) / 2)) ^ N * ((c * (2 * Real.pi / b) ^ ((d : ℝ) / 2)) ^ k)⁻¹ *
      Real.exp ((d : ℝ) / 2 * Real.log D) *
      (((Real.sqrt (2 * Real.pi))⁻¹ ^ (n * d) * (Real.sqrt D)⁻¹ ^ d) *
        ((Real.sqrt b⁻¹ ^ (n * d))⁻¹ * ((c ^ n)⁻¹ * I))) = I := by
  have h1 : (2 * Real.pi / b) ^ ((d : ℝ) / 2) = (Real.sqrt (2 * Real.pi) * Real.sqrt b⁻¹) ^ d := by
    rw [Real.rpow_div_two_eq_sqrt _ (by positivity), Real.rpow_natCast, div_eq_mul_inv,
      Real.sqrt_mul (by positivity)]
  have h2 : Real.exp ((d : ℝ) / 2 * Real.log D) = Real.sqrt D ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt _ hD.le, Real.rpow_def_of_pos hD, mul_comm]
  have hp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs : 0 < Real.sqrt b⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hb)
  have hD' : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  rw [h1, h2, hN]
  generalize Real.sqrt (2 * Real.pi) = p at *
  generalize Real.sqrt b⁻¹ = s at *
  generalize Real.sqrt D = r at *
  have e1 : (c * (p * s) ^ d) ^ (k + n) = (c * (p * s) ^ d) ^ k * (c ^ n * (p ^ (n * d) * s ^ (n * d))) := by
    rw [pow_add]; congr 1
    rw [mul_pow, ← pow_mul, mul_comm d n, mul_pow]
  rw [e1, inv_pow, inv_pow]
  have : (c * (p * s) ^ d) ^ k ≠ 0 := by positivity
  field_simp

/-- **Change of variables.** `G` vanishes unless every exterior spin is close to its output spin. -/
theorem sec_change_var (h : 𝒟.SecOK) (w : 𝒟.SecWin m) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (G : TorusConfig M (m * 𝒟.L) → ℝ) (hG : Measurable G) (hb : ∃ B, ∀ q, |G q| ≤ B)
    (hs : ∀ q, G q ≠ 0 → ∀ x ∉ 𝒟.hole m Pt, q x * (V (blockOfFine m 𝒟.L x))⁻¹ ∈ 𝒟.chart.W₀ ∧
      ∑ a, 𝒟.chart.psi (q x * (V (blockOfFine m 𝒟.L x))⁻¹) a ^ 2 ≤ (𝒟.chart.r₀ / 2) ^ 2) :
    ∫ q, G q ∂(M.productHaar (TorusSite (m * 𝒟.L))) =
      𝒟.secNorm ^ Fintype.card (TorusSite (m * 𝒟.L)) * (𝒟.secNorm ^ (𝒟.hole m Pt).card)⁻¹ *
        Real.exp ((M.dim : ℝ) / 2 * Real.log (𝒟.exCov m Pt).det) *
        ∫ ω, 𝒟.secJac m Pt (𝒟.ang m Pt V ω.1 ω.2) * G (𝒟.spins m Pt V ω.1 ω.2) *
          Real.exp (1 / 2 * 𝒟.exQuad m Pt ω.2)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) := by
  set S := holeExteriorSites m 𝒟.L (𝒟.hole m Pt) with hS
  have hsb : 0 < Real.sqrt 𝒟.b⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr h.b_pos)
  have hJm : Measurable (sechJ 𝒟.T) := sech_meas_haar 𝒟.T
  have hmu : ∀ x a, Measurable fun u : TorusConfig M (m * 𝒟.L) => 𝒟.mean m Pt V u x a :=
    fun x a => 𝒟.sech_meas_mean m Pt V x a
  -- the integrand in the angles
  let H : TorusConfig M (m * 𝒟.L) × (𝒟.SecExt m Pt → Fin M.dim → ℝ) → ℝ := fun p =>
    (∏ x, StepModel.angleCut (𝒟.chart.r₀ / 2) (p.2 x) * sechJ 𝒟.T (p.2 x)) *
      G (sechGlue S p.1 fun x => expG M 𝒟.T (p.2 x) * V (blockOfFine m 𝒟.L x.1))
  have hE : Measurable fun (y : 𝒟.SecExt m Pt → Fin M.dim → ℝ) (x : 𝒟.SecExt m Pt) =>
      expG M 𝒟.T (y x) * V (blockOfFine m 𝒟.L x.1) := (continuous_pi fun x =>
    (𝒟.chart.exp_cont.comp (continuous_apply x)).mul continuous_const).measurable
  have hH : Measurable H :=
    (Finset.measurable_prod _ fun x _ =>
      ((sech_meas_cut _).measurable.comp ((measurable_pi_apply x).comp measurable_snd)).mul
        (hJm.comp ((measurable_pi_apply x).comp measurable_snd))).mul
      (hG.comp ((sech_meas_glue S).comp (measurable_fst.prodMk (hE.comp measurable_snd))))
  -- the angles of the exterior as a function of the frozen spins and the field
  let A : TorusConfig M (m * 𝒟.L) × Field M m 𝒟.L → 𝒟.SecExt m Pt → Fin M.dim → ℝ :=
    fun ω x a => 𝒟.mean m Pt V ω.1 x.1 a + Real.sqrt 𝒟.b⁻¹ * ω.2 (x.1, a)
  have hA : Measurable A := Measurable.of_eval fun x => Measurable.of_eval fun a =>
    ((hmu x.1 a).comp measurable_fst).add (by fun_prop)
  have hang : ∀ ω (x : 𝒟.SecExt m Pt), 𝒟.ang m Pt V ω.1 ω.2 x.1 = A ω x := by
    intro ω x
    funext a
    have hx : x.1 ∉ 𝒟.hole m Pt := (sech_mem_ext Pt x.1).mp x.2
    simp only [GasData.ang, hx, ite_false, A]
  have hF : ∀ ω, 𝒟.secJac m Pt (𝒟.ang m Pt V ω.1 ω.2) * G (𝒟.spins m Pt V ω.1 ω.2) = H (ω.1, A ω) := by
    intro ω
    rw [sech_jac, sech_spins]
    simp only [hang, H]
    rfl
  have hFm : Measurable fun ω => H (ω.1, A ω) := hH.comp (measurable_fst.prodMk hA)
  have h1 := sech_gauss_change S M.dim (w.pos Pt) (M.productHaar (TorusSite (m * 𝒟.L)))
    (fun ω => H (ω.1, A ω)) hFm
  rw [← sech_law Pt] at h1
  -- shift and scaling
  let mu : TorusConfig M (m * 𝒟.L) → 𝒟.SecExt m Pt → Fin M.dim → ℝ := fun u x a => 𝒟.mean m Pt V u x.1 a
  have hmum : Measurable mu := Measurable.of_eval fun x => Measurable.of_eval fun a => hmu x.1 a
  have h2 := sech_shift (M.productHaar (TorusSite (m * 𝒟.L)))
    (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ)) hmum hsb
  have hrank : Module.finrank ℝ (𝒟.SecExt m Pt → Fin M.dim → ℝ) = S.card * M.dim := by
    simp [Module.finrank_pi_fintype, hS]
  have h3 : ∫ ω, H (ω.1, A (ω.1, sechExt S ω.2)) ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod
      (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ))) =
      (Real.sqrt 𝒟.b⁻¹ ^ (S.card * M.dim))⁻¹ * ∫ p, H p ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod
        (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ))) := by
    have h4 : ∀ ω : TorusConfig M (m * 𝒟.L) × (𝒟.SecExt m Pt → Fin M.dim → ℝ),
        A (ω.1, sechExt S ω.2) = mu ω.1 + Real.sqrt 𝒟.b⁻¹ • ω.2 := by
      intro ω
      funext x a
      have hx : x.1 ∈ S := x.2
      simp only [A, mu, sechExt, hx, dite_eq_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    simp_rw [h4]
    have h5 := integral_map (μ := (M.productHaar (TorusSite (m * 𝒟.L))).prod
      (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ)))
      (φ := fun p : TorusConfig M (m * 𝒟.L) × (𝒟.SecExt m Pt → Fin M.dim → ℝ) =>
      (p.1, mu p.1 + Real.sqrt 𝒟.b⁻¹ • p.2)) h2.measurable.aemeasurable (f := H) hH.aestronglyMeasurable
    rw [← h5, h2.map_eq, integral_smul_measure, hrank, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h6 : ∫ p, H p ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod
      (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ))) =
      (𝒟.chart.c₀ ^ S.card)⁻¹ * ∫ q, G q ∂(M.productHaar (TorusSite (m * 𝒟.L))) :=
    sech_chart 𝒟.chart m (𝒟.hole m Pt) (fun x => V (blockOfFine m 𝒟.L x)) G hG hb hs
  have h7 : ∫ ω, 𝒟.secJac m Pt (𝒟.ang m Pt V ω.1 ω.2) * G (𝒟.spins m Pt V ω.1 ω.2) *
          Real.exp (1 / 2 * 𝒟.exQuad m Pt ω.2)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) =
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ (S.card * M.dim) * (Real.sqrt (𝒟.exCov m Pt).det)⁻¹ ^ M.dim) *
        ∫ ω, H (ω.1, A (ω.1, sechExt S ω.2)) ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod
          (volume : Measure (𝒟.SecExt m Pt → Fin M.dim → ℝ))) := by
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [hF ω]
    rfl
  rw [h7, h3, h6]
  have hcard : Fintype.card (TorusSite (m * 𝒟.L)) = (𝒟.hole m Pt).card + S.card := by
    rw [hS, holeExteriorSites, Finset.card_univ_sdiff]
    have := Finset.card_le_univ (𝒟.hole m Pt)
    omega
  exact (sech_const 𝒟.chart.c₀_pos h.b_pos (w.pos Pt).det_pos M.dim S.card _ _ hcard _).symm

end GasData

end PCMMassGap
