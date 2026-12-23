-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsGauss30B
import Mathlib

/-!
# Section 3, families with seeds: exponential moments of a Gaussian field

* `see_gauss_exp`: the mean of `exp (∑ λ Z²)` for a centered Gaussian field with covariance at most `C`.
* `see_gauss_sq`: the same for the square of one linear form.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- A nonnegative measurable function with a finite upper integral is integrable, with the same bound. -/
lemma seeg_int_of_lintegral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal c) :
    Integrable f μ ∧ ∫ x, f x ∂μ ≤ c := by
  refine ⟨⟨hf.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hf.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hc h

section Abstract

variable {ι : Type*} [Fintype ι]

/-- **Exponential of a small diagonal quadratic form.** If the covariance is at most `C` and all rates `l` are at most
`1 / (8 C)`, then the mean of `exp (∑ l_i Z_i²)` is at most `exp (2 C ∑ l_i)`. -/
theorem see_gauss_exp {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {C : ℝ} (hC : 0 < C)
    (hSC : ∀ v : ι → ℝ, v ⬝ᵥ (S *ᵥ v) ≤ C * ∑ i, v i ^ 2) {l : ι → ℝ} (hl0 : ∀ i, 0 ≤ l i)
    (hl : ∀ i, l i ≤ 1 / (8 * C)) :
    Integrable (fun Z : EuclideanSpace ℝ ι => Real.exp (∑ i, l i * Z i ^ 2)) (multivariateGaussian 0 S) ∧
      ∫ Z : EuclideanSpace ℝ ι, Real.exp (∑ i, l i * Z i ^ 2) ∂(multivariateGaussian 0 S) ≤
        Real.exp (2 * C * ∑ i, l i) := by
  refine seeg_int_of_lintegral (by fun_prop) (fun Z => (Real.exp_pos _).le) (Real.exp_pos _).le ?_
  refine hit_gauss_quad hC.le (fun _ => hSC) hl0 fun i => ?_
  have h1 := (le_div_iff₀ (by positivity)).1 (hl i)
  nlinarith [mul_nonneg hC.le (hl0 i)]

/-- **Exponential of the square of one linear form.** -/
theorem see_gauss_sq {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (w : ι → ℝ) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : 8 * (l * (w ⬝ᵥ (S *ᵥ w))) ≤ 1) :
    Integrable (fun Z : EuclideanSpace ℝ ι => Real.exp (l * (∑ i, w i * Z i) ^ 2)) (multivariateGaussian 0 S) ∧
      ∫ Z : EuclideanSpace ℝ ι, Real.exp (l * (∑ i, w i * Z i) ^ 2) ∂(multivariateGaussian 0 S) ≤ 2 := by
  refine seeg_int_of_lintegral (by fun_prop) (fun Z => (Real.exp_pos _).le) (by norm_num) ?_
  set s : ℝ := w ⬝ᵥ S *ᵥ w with hs
  have hs0 : 0 ≤ s := by simpa using hS.dotProduct_mulVec_nonneg w
  let ℓ : StrongDual ℝ (EuclideanSpace ℝ ι) := innerSL ℝ (WithLp.toLp 2 w)
  have hℓ : ∀ z, ℓ z = ∑ i, w i * z i := fun z => by simp [ℓ, PiLp.inner_apply, mul_comm]
  have hmap : (multivariateGaussian 0 S).map ℓ = gaussianReal 0 s.toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal ℓ]
    congr 1
    · rw [ℓ.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero]
    · congr 1
      have h1 := covarianceBilin_multivariateGaussian (μ := 0) hS (WithLp.toLp 2 w) (WithLp.toLp 2 w)
      rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id] at h1
      rw [← covariance_self (by fun_prop)]
      exact h1
  have hstd : (gaussianReal 0 1).map (fun x => Real.sqrt s * x) = gaussianReal 0 s.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hs0, Real.coe_toNNReal _ hs0]
  calc ∫⁻ Z, ENNReal.ofReal (Real.exp (l * (∑ i, w i * Z i) ^ 2)) ∂(multivariateGaussian 0 S)
      = ∫⁻ Z, ENNReal.ofReal (Real.exp (l * ℓ Z ^ 2)) ∂(multivariateGaussian 0 S) := by simp only [hℓ]
    _ = ∫⁻ x, ENNReal.ofReal (Real.exp (l * x ^ 2)) ∂((multivariateGaussian 0 S).map ℓ) :=
        (lintegral_map (f := fun x : ℝ => ENNReal.ofReal (Real.exp (l * x ^ 2))) (by fun_prop)
          ℓ.continuous.measurable).symm
    _ = ∫⁻ g, ENNReal.ofReal (Real.exp (l * (Real.sqrt s * g) ^ 2)) ∂(gaussianReal 0 1) := by
        rw [hmap, ← hstd, lintegral_map (by fun_prop) (by fun_prop)]
    _ = ∫⁻ g, ENNReal.ofReal (Real.exp ((l * s) * g ^ 2)) ∂(gaussianReal 0 1) := by
        refine lintegral_congr fun g => ?_
        rw [mul_pow, Real.sq_sqrt hs0, mul_assoc]
    _ ≤ ENNReal.ofReal (Real.exp (2 * (l * s))) := hit_gauss_sq (mul_nonneg hl0 hs0) (by linarith)
    _ ≤ ENNReal.ofReal 2 := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.exp (2 * (l * s)) ≤ Real.exp (1 / 4) := Real.exp_le_exp.2 (by linarith)
          _ ≤ 1 / (1 - 1 / 4) := by
              have h1 := Real.one_sub_le_exp_neg (1 / 4 : ℝ)
              rw [Real.exp_neg] at h1
              rw [le_div_iff₀ (by norm_num)]
              have h2 := Real.exp_pos (1 / 4 : ℝ)
              calc _ ≤ Real.exp (1 / 4) * (Real.exp (1 / 4))⁻¹ := mul_le_mul_of_nonneg_left h1 h2.le
                _ = 1 := mul_inv_cancel₀ h2.ne'
          _ ≤ 2 := by norm_num

end Abstract

end PCMMassGap
