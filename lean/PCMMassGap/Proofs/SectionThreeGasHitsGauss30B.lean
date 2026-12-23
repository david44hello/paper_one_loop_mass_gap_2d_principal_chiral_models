-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import Mathlib

/-!
# Section 3, the gas of one step: exponential moments of a quadratic form of a Gaussian field

* `hit_gauss_linear`: exponential moments of a linear form.
* `hit_gauss_quad`: if the covariance is at most `c` and `4 c a_i ≤ 1`, then the mean of
  `exp(∑ a_i z_i²)` is at most `exp(4 c ∑ a_i)`. Each factor is written as the mean of `exp(√(2 a_i) g_i z_i)`
  over a standard variable `g_i`, and the two means are exchanged.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-- Exponential moment of a linear form, as an integral of a nonnegative function. -/
lemma hit_gauss_linear {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hS : S.PosSemidef → ∀ v : ι → ℝ, v ⬝ᵥ S *ᵥ v ≤ c * ∑ i, v i ^ 2) (v : ι → ℝ) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, v i * z i)) ∂(multivariateGaussian 0 S) ≤
      ENNReal.ofReal (Real.exp (c / 2 * ∑ i, v i ^ 2)) := by
  by_cases hp : S.PosSemidef
  · let ℓ : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 v)
    have hℓ : ∀ z, ℓ z = ∑ i, v i * z i := fun z => by
      simp [ℓ, PiLp.inner_apply, mul_comm]
    have hmap : (multivariateGaussian 0 S).map ℓ = gaussianReal 0 (v ⬝ᵥ S *ᵥ v).toNNReal := by
      rw [IsGaussian.map_eq_gaussianReal ℓ]
      congr 1
      · rw [ℓ.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
      · congr 1
        have h1 := covarianceBilin_multivariateGaussian (μ := 0) hp (WithLp.toLp 2 v) (WithLp.toLp 2 v)
        rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id] at h1
        rw [← covariance_self (by fun_prop)]
        exact h1
    have hv0 : 0 ≤ v ⬝ᵥ S *ᵥ v := by simpa using hp.dotProduct_mulVec_nonneg v
    have hint : Integrable (fun x : ℝ => Real.exp (1 * x)) (gaussianReal 0 (v ⬝ᵥ S *ᵥ v).toNNReal) :=
      integrable_exp_mul_gaussianReal 1
    have hmgf : ∫ x, Real.exp (1 * x) ∂(gaussianReal 0 (v ⬝ᵥ S *ᵥ v).toNNReal) =
        Real.exp ((v ⬝ᵥ S *ᵥ v) / 2) := by
      have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := (v ⬝ᵥ S *ᵥ v).toNNReal)) 1
      simp only [mgf, id] at h
      rw [h, Real.coe_toNNReal _ hv0]; congr 1; ring
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, v i * z i)) ∂(multivariateGaussian 0 S)
        = ∫⁻ z, ENNReal.ofReal (Real.exp (1 * ℓ z)) ∂(multivariateGaussian 0 S) := by
          simp only [hℓ, one_mul]
      _ = ∫⁻ x, ENNReal.ofReal (Real.exp (1 * x)) ∂((multivariateGaussian 0 S).map ℓ) :=
          (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (Real.exp (1 * x))) (by fun_prop)
            ℓ.continuous.measurable).symm
      _ = ENNReal.ofReal (Real.exp ((v ⬝ᵥ S *ᵥ v) / 2)) := by
          rw [hmap, ← ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), hmgf]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [hS hp v]))
  · rw [multivariateGaussian_of_not_posSemidef _ hp, lintegral_dirac' _ (by fun_prop)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero]
    positivity

/-- One standard variable: `exp(a x²)` is the mean of `exp(√(2 a) x g)`. -/
lemma hit_gauss_one (y : ℝ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (y * g)) ∂(gaussianReal 0 1) = ENNReal.ofReal (Real.exp (y ^ 2 / 2)) := by
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) y
  simp only [mgf, id] at h
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal y)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), h]
  congr 2
  simp

/-- One standard variable: the mean of `exp(b g²)` for small `b`. -/
lemma hit_gauss_sq {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 4) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (b * g ^ 2)) ∂(gaussianReal 0 1) ≤ ENNReal.ofReal (Real.exp (2 * b)) := by
  have hβ : 0 < 1 / 2 - b := by linarith
  have h1 : ∀ g : ℝ, gaussianPDF 0 1 g * ENNReal.ofReal (Real.exp (b * g ^ 2)) =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - b) * g ^ 2)) := by
    intro g
    unfold gaussianPDF
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    congr 1
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  simp only [Pi.mul_apply, h1]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_exp_neg_mul_sq hβ).const_mul _)
    (Filter.Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 2 - b)) = Real.sqrt ((1 - 2 * b)⁻¹) := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have := Real.pi_pos.ne'
    have h3 : 1 / 2 - b ≠ 0 := hβ.ne'
    have h4 : 1 - 2 * b ≠ 0 := by intro h; apply h3; linarith
    field_simp
  rw [h2]
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  rw [← Real.exp_nat_mul]
  have h5 : 0 < 1 - 2 * b := by linarith
  rw [inv_le_iff_one_le_mul₀ h5]
  have h6 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (2 * b))
  push_cast at h6 ⊢
  nlinarith

/-- **Exponential moment of a quadratic form.** -/
theorem hit_gauss_quad {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hS : S.PosSemidef → ∀ v : ι → ℝ, v ⬝ᵥ S *ᵥ v ≤ c * ∑ i, v i ^ 2) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hac : ∀ i, 4 * c * a i ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, a i * z i ^ 2)) ∂(multivariateGaussian 0 S) ≤
      ENNReal.ofReal (Real.exp (2 * c * ∑ i, a i)) := by
  let γ : Measure (ι → ℝ) := Measure.pi fun _ : ι => gaussianReal 0 1
  let w : ι → ℝ := fun i => Real.sqrt (2 * a i)
  have hw : ∀ i, w i ^ 2 = 2 * a i := fun i => Real.sq_sqrt (by linarith [ha i])
  have hprod : ∀ (f : ι → ℝ → ℝ) (_hf : ∀ i, Measurable (f i)),
      ∫⁻ g, ENNReal.ofReal (Real.exp (∑ i, f i (g i))) ∂γ =
        ∏ i, ∫⁻ x, ENNReal.ofReal (Real.exp (f i x)) ∂(gaussianReal 0 1) := by
    intro f hf
    have hfm : ∀ i, Measurable fun x => ENNReal.ofReal (Real.exp (f i x)) := fun i => by
      have := hf i; fun_prop
    have h := lintegral_prod_eq_prod_lintegral_of_indepFun (μ := γ) Finset.univ
      (fun i (g : ι → ℝ) => ENNReal.ofReal (Real.exp (f i (g i))))
      (iIndepFun_pi fun i => (hfm i).aemeasurable) fun i => (hfm i).comp (measurable_pi_apply i)
    calc _ = ∫⁻ g, ∏ i, ENNReal.ofReal (Real.exp (f i (g i))) ∂γ := lintegral_congr fun g => by
          rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
      _ = _ := h
      _ = _ := Finset.prod_congr rfl fun i _ =>
          (measurePreserving_eval (fun _ : ι => gaussianReal 0 1) i).lintegral_comp (hfm i)
  have h1 : ∀ z : EuclideanSpace ℝ ι, ENNReal.ofReal (Real.exp (∑ i, a i * z i ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (∑ i, (w i * z i) * g i)) ∂γ := by
    intro z
    rw [hprod (fun i x => (w i * z i) * x) fun i => by fun_prop]
    simp only [hit_gauss_one]
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, hw]; congr 2; ring
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, a i * z i ^ 2)) ∂(multivariateGaussian 0 S)
      = ∫⁻ z, ∫⁻ g, ENNReal.ofReal (Real.exp (∑ i, (w i * z i) * g i)) ∂γ ∂(multivariateGaussian 0 S) :=
        lintegral_congr h1
    _ = ∫⁻ g, ∫⁻ z, ENNReal.ofReal (Real.exp (∑ i, (w i * z i) * g i)) ∂(multivariateGaussian 0 S) ∂γ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        unfold Function.uncurry
        fun_prop
    _ ≤ ∫⁻ g, ENNReal.ofReal (Real.exp (∑ i, (c * a i) * g i ^ 2)) ∂γ := by
        refine lintegral_mono fun g => ?_
        have h2 := hit_gauss_linear hc hS (fun i => w i * g i)
        refine le_trans (le_of_eq (lintegral_congr fun z => ?_)) (h2.trans (le_of_eq ?_))
        · congr 3; funext i; ring
        · congr 2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_pow, hw]; ring
    _ = ∏ i, ∫⁻ x, ENNReal.ofReal (Real.exp ((c * a i) * x ^ 2)) ∂(gaussianReal 0 1) :=
        hprod (fun i x => (c * a i) * x ^ 2) fun i => by fun_prop
    _ ≤ ∏ i, ENNReal.ofReal (Real.exp (2 * (c * a i))) :=
        Finset.prod_le_prod fun i _ => hit_gauss_sq (mul_nonneg hc (ha i)) (by linarith [hac i])
    _ = _ := by
        rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le, ← Real.exp_sum]
        congr 2
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end PCMMassGap
