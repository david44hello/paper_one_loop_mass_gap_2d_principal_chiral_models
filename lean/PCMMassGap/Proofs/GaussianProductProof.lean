-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib

/-!
# The product bound for prepared factors under one Gaussian law

This file proves Lemma D.1 of the sharp `O(4)` paper (`[SharpO4, App D]`): the expectation of a product
of a bounded factor, failure tests, a score and ratio factors is bounded by the product of the single
envelopes, although all factors depend on the same Gaussian vector.

The proof has two steps.

1. `lintegral_exp_quadratic_le`: `E exp(∑ lam_i X_i²) ≤ exp(2 c ∑ lam_i)` if `0 ≤ lam_i` and
   `c lam_i ≤ 1/8`. The square is written as a Gaussian average of linear exponentials,
   `exp(lam x²) = E_g exp(√(2 lam) g x)`, so that only the law of the linear functionals of `X` is used.
2. Hölder's inequality with the exponents `2, 4, 4` for the failure event, the score and the product of
   the ratio envelopes.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

namespace GaussianProduct

/-- Exponential moment of a centered Gaussian variable, as a `lintegral`. -/
lemma lintegral_exp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} {v : NNReal} (hY : HasLaw Y (gaussianReal 0 v) P) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P = ENNReal.ofReal (Real.exp ((v : ℝ) / 2)) := by
  have hm := mgf_gaussianReal hY 1
  simp only [mgf, one_mul, zero_add, one_pow, mul_one] at hm
  have hint : Integrable (fun ω => Real.exp (Y ω)) P := by
    by_contra hcon
    rw [integral_undef hcon] at hm
    exact (Real.exp_pos _).ne hm
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
    hm]

/-- `exp(lam x²)` is an average of linear exponentials `exp(√(2 lam) x g)` over a standard Gaussian `g`. -/
lemma ofReal_exp_sq_eq {lam : ℝ} (hlam : 0 ≤ lam) (x : ℝ) :
    ENNReal.ofReal (Real.exp (lam * x ^ 2)) =
      ∫⁻ g, ENNReal.ofReal (Real.exp (Real.sqrt (2 * lam) * x * g)) ∂(gaussianReal 0 1) := by
  have h0 : (0 : ℝ) ≤ 2 * lam := by positivity
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal _)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (Real.sqrt (2 * lam) * x)
  simp only [mgf] at hm
  rw [hm, mul_pow, Real.sq_sqrt h0]
  congr 2
  push_cast
  ring

/-- `1/√(1 - 2a) ≤ exp(2a)` for `0 ≤ a ≤ 1/8`. -/
lemma sqrt_inv_le_exp {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 8) :
    Real.sqrt (1 / (1 - 2 * a)) ≤ Real.exp (2 * a) := by
  rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul, div_le_iff₀ (by linarith)]
  have h1 := Real.add_one_le_exp (((2 : ℕ) : ℝ) * (2 * a))
  push_cast at h1 ⊢
  nlinarith

/-- The density form of `exp(a x²)` under the standard Gaussian law. -/
lemma pdf_mul_exp_sq (a x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2) := by
  rw [gaussianPDFReal_def]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `E exp(a g²) ≤ exp(2a)` for a standard Gaussian `g` and `0 ≤ a ≤ 1/8`. -/
lemma lintegral_exp_sq_std_le {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ 1 / 8) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (a * g ^ 2)) ∂(gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (2 * a)) := by
  have hb : 0 < 1 / 2 - a := by linarith
  have hpi := Real.pi_pos
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have hpt : ∀ x : ℝ, (gaussianPDF 0 1 * fun g : ℝ => ENNReal.ofReal (Real.exp (a * g ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 - a) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x), pdf_mul_exp_sq]
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hb).const_mul _)
    (Filter.Eventually.of_forall fun _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [integral_const_mul, integral_gaussian]
  refine le_trans (le_of_eq ?_) (sqrt_inv_le_exp ha0 ha)
  rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
  congr 1
  have h1 : 1 - 2 * a ≠ 0 := by linarith
  have h2 : 1 / 2 - a ≠ 0 := hb.ne'
  field_simp

/-- Product form of the previous bound, for independent standard Gaussian variables. -/
lemma lintegral_exp_sum_sq_std_le {N : ℕ} {a : Fin N → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, a i ≤ 1 / 8) :
    ∫⁻ g : Fin N → ℝ, ENNReal.ofReal (Real.exp (∑ i, a i * g i ^ 2))
        ∂(Measure.pi fun _ => gaussianReal 0 1) ≤
      ENNReal.ofReal (Real.exp (2 * ∑ i, a i)) := by
  have hind : iIndepFun (fun (i : Fin N) (g : Fin N → ℝ) => ENNReal.ofReal (Real.exp (a i * g i ^ 2)))
      (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun i x => ENNReal.ofReal (Real.exp (a i * x ^ 2)))
      (fun i => (by fun_prop : Measurable _).aemeasurable)
  have hL : ∀ g : Fin N → ℝ, ENNReal.ofReal (Real.exp (∑ i, a i * g i ^ 2)) =
      ∏ i, ENNReal.ofReal (Real.exp (a i * g i ^ 2)) := fun g => by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  rw [lintegral_congr hL, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind (fun i => by fun_prop),
    Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [(measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).lintegral_comp
    (f := fun x => ENNReal.ofReal (Real.exp (a i * x ^ 2))) (by fun_prop)]
  exact lintegral_exp_sq_std_le (ha0 i) (ha i)

section Quadratic

variable {N : ℕ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → (Fin N → ℝ)}

omit [IsProbabilityMeasure P] in
/-- The coordinates of `X` are measurable up to a null set. -/
lemma aemeasurable_coord
    (hX : ∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P) (i : Fin N) :
    AEMeasurable (fun ω => X ω i) P := by
  obtain ⟨s, -, hs⟩ := hX (Pi.single i 1)
  simpa [Pi.single_apply] using hs.aemeasurable

/-- `E exp(v · X) ≤ exp(c |v|² / 2)`. -/
lemma lintegral_exp_linear_le
    (hX : ∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P) (v : Fin N → ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, v i * X ω i)) ∂P ≤
      ENNReal.ofReal (Real.exp (c * (∑ i, v i ^ 2) / 2)) := by
  obtain ⟨s, hs, hlaw⟩ := hX v
  rw [lintegral_exp_of_hasLaw hlaw]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- `E exp(∑ lam_i X_i²) ≤ exp(2 c ∑ lam_i)` if `0 ≤ lam_i` and `c lam_i ≤ 1/8`. -/
lemma lintegral_exp_quadratic_le (hc : 0 < c)
    (hX : ∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P)
    {lam : Fin N → ℝ} (h0 : ∀ i, 0 ≤ lam i) (h1 : ∀ i, c * lam i ≤ 1 / 8) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, lam i * X ω i ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c * ∑ i, lam i)) := by
  have hXm : ∀ i, AEMeasurable (fun ω => X ω i) P := aemeasurable_coord hX
  have hpt : ∀ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (∑ i, lam i * x i ^ 2)) =
      ∫⁻ g : Fin N → ℝ, ENNReal.ofReal (Real.exp (∑ i, Real.sqrt (2 * lam i) * g i * x i))
        ∂(Measure.pi fun _ => gaussianReal 0 1) := by
    intro x
    have hind : iIndepFun (fun (i : Fin N) (g : Fin N → ℝ) =>
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * lam i) * x i * g i)))
        (Measure.pi fun _ : Fin N => gaussianReal 0 1) :=
      iIndepFun_pi (X := fun i t => ENNReal.ofReal (Real.exp (Real.sqrt (2 * lam i) * x i * t)))
        (fun i => (by fun_prop : Measurable _).aemeasurable)
    have hR : ∀ g : Fin N → ℝ,
        ENNReal.ofReal (Real.exp (∑ i, Real.sqrt (2 * lam i) * g i * x i)) =
          ∏ i, ENNReal.ofReal (Real.exp (Real.sqrt (2 * lam i) * x i * g i)) := fun g => by
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun i _ => by rw [mul_right_comm]
    rw [lintegral_congr hR, lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind (fun i => by fun_prop),
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i).lintegral_comp
      (f := fun t => ENNReal.ofReal (Real.exp (Real.sqrt (2 * lam i) * x i * t))) (by fun_prop)]
    exact ofReal_exp_sq_eq (h0 i) (x i)
  have hjm : AEMeasurable (Function.uncurry fun (ω : Ω) (g : Fin N → ℝ) =>
      ENNReal.ofReal (Real.exp (∑ i, Real.sqrt (2 * lam i) * g i * X ω i)))
      (P.prod (Measure.pi fun _ => gaussianReal 0 1)) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable ?_)
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    refine AEMeasurable.mul (by fun_prop) ?_
    exact (hXm i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, lam i * X ω i ^ 2)) ∂P
      = ∫⁻ ω, ∫⁻ g : Fin N → ℝ,
          ENNReal.ofReal (Real.exp (∑ i, Real.sqrt (2 * lam i) * g i * X ω i))
          ∂(Measure.pi fun _ => gaussianReal 0 1) ∂P := lintegral_congr fun ω => hpt (X ω)
    _ = ∫⁻ g : Fin N → ℝ, ∫⁻ ω,
          ENNReal.ofReal (Real.exp (∑ i, Real.sqrt (2 * lam i) * g i * X ω i)) ∂P
          ∂(Measure.pi fun _ => gaussianReal 0 1) := lintegral_lintegral_swap hjm
    _ ≤ ∫⁻ g : Fin N → ℝ, ENNReal.ofReal (Real.exp (∑ i, (c * lam i) * g i ^ 2))
          ∂(Measure.pi fun _ => gaussianReal 0 1) := by
        refine lintegral_mono fun g => ?_
        refine (lintegral_exp_linear_le hX fun i => Real.sqrt (2 * lam i) * g i).trans (le_of_eq ?_)
        congr 2
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, Real.sq_sqrt (by linarith [h0 i])]
        ring
    _ ≤ ENNReal.ofReal (Real.exp (2 * ∑ i, c * lam i)) :=
        lintegral_exp_sum_sq_std_le (fun i => mul_nonneg hc.le (h0 i)) h1
    _ = ENNReal.ofReal (Real.exp (2 * c * ∑ i, lam i)) := by
        rw [← Finset.mul_sum, mul_assoc]

end Quadratic

/-- Hölder's inequality with the exponents `2, 4, 4`. -/
lemma lintegral_holder_two_four_four {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₀ f₁ f₂ : Ω → ℝ≥0∞} (h₀ : AEMeasurable f₀ P) (h₁ : AEMeasurable f₁ P) (h₂ : AEMeasurable f₂ P) :
    ∫⁻ ω, f₀ ω ^ (1 / 2 : ℝ) * f₁ ω ^ (1 / 4 : ℝ) * f₂ ω ^ (1 / 4 : ℝ) ∂P ≤
      (∫⁻ ω, f₀ ω ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, f₁ ω ∂P) ^ (1 / 4 : ℝ) *
        (∫⁻ ω, f₂ ω ∂P) ^ (1 / 4 : ℝ) := by
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := P) (Finset.univ : Finset (Fin 3))
    (f := ![f₀, f₁, f₂]) (p := ![1 / 2, 1 / 4, 1 / 4])
    (by intro i _; fin_cases i <;> simpa)
    (by simp [Fin.sum_univ_three]; norm_num)
    (by intro i _; fin_cases i <;> simp)
  simpa [Fin.prod_univ_three] using h

/-- The quadratic form of the ratio envelopes, with the two sums exchanged. -/
lemma sum_exponent_eq {N : ℕ} {ιR : Type*} [Fintype ιR] (I : ιR → Finset (Fin N)) (s : ιR → ℝ)
    (y : Fin N → ℝ) :
    ∑ α, s α * ∑ i ∈ I α, y i = ∑ i, (∑ α ∈ Finset.univ.filter (fun α => i ∈ I α), s α) * y i := by
  classical
  simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => by rw [← Finset.sum_filter]; simp

/-- One ratio factor: `√e · exp(2 √e + 4 c k √e) ≤ e^{1/4}` under condition (D.2). -/
lemma ratio_factor_le {e c k : ℝ} (he : 0 < e)
    (h : (2 + 4 * c * k) * Real.sqrt e ≤ (1 / 4 : ℝ) * Real.log (1 / e)) :
    Real.sqrt e * Real.exp ((2 + 4 * c * k) * Real.sqrt e) ≤ e ^ (1 / 4 : ℝ) := by
  have h1 : Real.sqrt e = Real.exp (Real.log e * (1 / 2)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos he]
  calc Real.sqrt e * Real.exp ((2 + 4 * c * k) * Real.sqrt e)
      ≤ Real.sqrt e * Real.exp ((1 / 4 : ℝ) * Real.log (1 / e)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h) (Real.sqrt_nonneg _)
    _ = e ^ (1 / 4 : ℝ) := by
        rw [h1, ← Real.exp_add, Real.rpow_def_of_pos he, one_div e, Real.log_inv]
        congr 1
        ring

end GaussianProduct

open GaussianProduct in
/-- **`[SharpO4, App D, Lemma D.1]`.** Let `X` be a centered Gaussian vector with `0 ≤ Cov ≤ c_* I`. The
expectation of the product of an ordinary factor bounded by `M_ord`, a failure factor supported on an
event of probability at most `exp(-τ n)`, a score with fourth moment norm at most `M_score`, and ratio
factors with the envelopes `√e_α exp(2 √e_α (1 + ∑_{i ∈ I_α} X_i²))` is at most
`M_ord M_score exp(-τ n / 2) ∏ e_α^{1/4}`, under the smallness conditions (D.1) and (D.2). -/
theorem sharpO4_appD_gaussian_product_proof :
    ∀ (N : ℕ) (c_star : ℝ), 0 < c_star →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → (Fin N → ℝ)),
      -- Genuine centered joint Gaussian with `0 ≤ Cov ≤ c_* I`
      (∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c_star * ∑ i : Fin N, (v i) ^ 2 ∧
        HasLaw (fun ω => ∑ i, v i * X ω i) (gaussianReal 0 σsq) P) →
      ∀ (ιR : Type) [Fintype ιR]
        (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ)
        (R_fac : ιR → Ω → ℝ) (ord_prod fail_prod score : Ω → ℝ)
        (E_fail : Set Ω) (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ),
        (∀ α, 0 < e_α α ∧ e_α α ≤ 1) →
        (∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤
          1 / (64 * c_star)) →
        (∀ α : ιR, (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
          (1 / 4 : ℝ) * Real.log (1 / e_α α)) →
        MeasurableSet E_fail →
        (n_fail = 0 → E_fail = Set.univ) →
        0 ≤ τ →
        (P E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
        Measurable ord_prod →
        Measurable fail_prod →
        Measurable score →
        (∀ α, Measurable (R_fac α)) →
        (∀ ω, (ω ∈ E_fail → |fail_prod ω| ≤ 1) ∧ (ω ∉ E_fail → fail_prod ω = 0)) →
        0 ≤ M_ord → 0 ≤ M_score →
        (∀ ω, |ord_prod ω| ≤ M_ord) →
        Integrable (fun ω => (score ω) ^ 4) P →
        (∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ M_score →
        (∀ α ω, |R_fac α ω| ≤ Real.sqrt (e_α α) *
          Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (X ω i) ^ 2))) →
        Integrable (fun ω => ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) P →
        |∫ ω, (ord_prod ω * fail_prod ω * score ω * ∏ α : ιR, R_fac α ω) ∂P| ≤
          M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
            ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ) := by
  intro N c hc Ω _ P _ X hX ιR _ I e R ord fail score E τ n Mo Ms he hD1 hD2 hE _ _ hPE _ _ hscm _
    hfail hMo hMs hord hsc4 hscM hR _
  -- weights of the quadratic form in the fourth power of the ratio envelopes
  set d : Fin N → ℝ := fun i => ∑ α ∈ Finset.univ.filter (fun α => i ∈ I α), Real.sqrt (e α) with hd
  have hd0 : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  set q : Ω → ℝ := fun ω => ∑ i, (8 * d i) * X ω i ^ 2 with hq
  have hXm : ∀ i, AEMeasurable (fun ω => X ω i) P := aemeasurable_coord hX
  have hqm : AEMeasurable q P :=
    Finset.aemeasurable_fun_sum _ fun i _ => ((hXm i).pow_const 2).const_mul _
  have hquad : ∫⁻ ω, ENNReal.ofReal (Real.exp (q ω)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * c * ∑ i, 8 * d i)) := by
    refine lintegral_exp_quadratic_le hc hX (fun i => by have := hd0 i; positivity) fun i => ?_
    have h1 := hD1 i
    rw [le_div_iff₀ (by positivity)] at h1
    change c * (8 * d i) ≤ 1 / 8
    change d i * (64 * c) ≤ 1 at h1
    linarith
  -- pointwise bound of the product of the ratio factors
  set K : ℝ := ∏ α, (Real.sqrt (e α) * Real.exp (2 * Real.sqrt (e α))) with hK
  have hK0 : 0 ≤ K := Finset.prod_nonneg fun α _ => by positivity
  have hRprod : ∀ ω, ∏ α, |R α ω| ≤ K * Real.exp (q ω / 4) := by
    intro ω
    have hexp : ∑ α, 2 * Real.sqrt (e α) * ∑ i ∈ I α, X ω i ^ 2 = q ω / 4 := by
      have h := sum_exponent_eq I (fun α => Real.sqrt (e α)) (fun i => X ω i ^ 2)
      simp only [mul_assoc]
      rw [← Finset.mul_sum, h, hq, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hd]; ring
    rw [← hexp, Real.exp_sum, hK, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => abs_nonneg _) fun α _ => (hR α ω).trans (le_of_eq ?_)
    rw [mul_assoc (Real.sqrt (e α)), ← Real.exp_add]
    congr 2
    ring
  -- pointwise bound of the integrand
  have hpt : ∀ ω, ENNReal.ofReal ‖ord ω * fail ω * score ω * ∏ α, R α ω‖ ≤
      ENNReal.ofReal (Mo * K) * (E.indicator 1 ω ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (score ω ^ 4) ^ (1 / 4 : ℝ) * ENNReal.ofReal (Real.exp (q ω)) ^ (1 / 4 : ℝ)) := by
    intro ω
    by_cases hω : ω ∈ E
    · have hs : ENNReal.ofReal (score ω ^ 4) ^ (1 / 4 : ℝ) = ENNReal.ofReal |score ω| := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [← Even.pow_abs (by decide : Even 4), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        norm_num
      have hg : ENNReal.ofReal (Real.exp (q ω)) ^ (1 / 4 : ℝ) = ENNReal.ofReal (Real.exp (q ω / 4)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
        congr 2
        ring
      rw [hs, hg, Set.indicator_of_mem hω, Pi.one_apply, ENNReal.one_rpow, one_mul,
        ← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg hMo hK0)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod]
      have h1 : |ord ω| * |fail ω| ≤ Mo := by
        have := mul_le_mul (hord ω) ((hfail ω).1 hω) (abs_nonneg _) hMo
        rwa [mul_one] at this
      calc |ord ω| * |fail ω| * |score ω| * ∏ α, |R α ω|
          ≤ Mo * |score ω| * (K * Real.exp (q ω / 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (hRprod ω)
              (Finset.prod_nonneg fun α _ => abs_nonneg _) (by positivity)
        _ = Mo * K * (|score ω| * Real.exp (q ω / 4)) := by ring
    · rw [(hfail ω).2 hω]
      simp
  -- the three factors of the Hölder bound
  have hA : (∫⁻ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ∂P) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (-(τ * (n : ℝ)) / 2)) := by
    rw [lintegral_indicator_one hE]
    have h1 : P E ≤ ENNReal.ofReal (Real.exp (-τ * (n : ℝ))) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
      exact ENNReal.ofReal_le_ofReal hPE
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
    congr 2
    ring
  have hB : (∫⁻ ω, ENNReal.ofReal (score ω ^ 4) ∂P) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal Ms := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsc4 (Filter.Eventually.of_forall fun ω => by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun ω => by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hscM
  have hC : (∫⁻ ω, ENNReal.ofReal (Real.exp (q ω)) ∂P) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Real.exp (4 * c * ∑ i, d i)) := by
    refine (ENNReal.rpow_le_rpow hquad (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul,
      ← Finset.mul_sum]
    congr 2
    ring
  -- condition (D.2) absorbs the constants
  have hKe : K * Real.exp (4 * c * ∑ i, d i) ≤ ∏ α, (e α) ^ (1 / 4 : ℝ) := by
    have hsum : 4 * c * ∑ i, d i = ∑ α, 4 * c * ((I α).card : ℝ) * Real.sqrt (e α) := by
      have h := sum_exponent_eq I (fun α => Real.sqrt (e α)) (fun _ => (1 : ℝ))
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
      change _ = ∑ i, d i at h
      rw [← h, Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hsum, Real.exp_sum, hK, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    refine le_trans (le_of_eq ?_) (ratio_factor_le (he α).1 (hD2 α))
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  -- conclusion
  have hfin : ∫⁻ ω, ENNReal.ofReal ‖ord ω * fail ω * score ω * ∏ α, R α ω‖ ∂P ≤
      ENNReal.ofReal (Mo * Ms * Real.exp (-(τ * (n : ℝ)) / 2) * ∏ α, (e α) ^ (1 / 4 : ℝ)) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hH := lintegral_holder_two_four_four (P := P)
      (f₀ := E.indicator 1) (f₁ := fun ω => ENNReal.ofReal (score ω ^ 4))
      (f₂ := fun ω => ENNReal.ofReal (Real.exp (q ω)))
      ((measurable_one.indicator hE).aemeasurable) (by fun_prop) (by fun_prop)
    refine (mul_le_mul_right (hH.trans (mul_le_mul' (mul_le_mul' hA hB) hC)) _).trans ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg hMo hK0)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Mo * K * (Real.exp (-(τ * (n : ℝ)) / 2) * Ms * Real.exp (4 * c * ∑ i, d i))
        = Mo * Ms * Real.exp (-(τ * (n : ℝ)) / 2) * (K * Real.exp (4 * c * ∑ i, d i)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKe (by positivity)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans ?_
  refine ENNReal.toReal_le_of_le_ofReal ?_ hfin
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun α _ => Real.rpow_nonneg (he α).1.le _)

end PCMMassGap
