-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLaplaceMain30B
import Mathlib

/-!
# Section 3, the canonical orbit: the expansion through order four, conclusion

The numerator and the denominator of the mean at the parameter `λ` are compared with their polynomials, the
quotient is expanded, and the result is integrated over `λ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω]

namespace LaplaceData

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {N q : Ω → ℝ} {M : ℕ} {C g₀ R : ℝ}
  {sm : ℝ → Set Ω} {v w : ℝ → Ω → ℝ} {vc wc : Fin 4 → Ω → ℝ}

/-- Numerator and denominator at the parameter `λ`, up to an error of order `g⁵`. The constant is the same for all
data with the same bounds. -/
lemma num_den (h₀ : LaplaceData μ N q M C g₀ R sm v w vc wc) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {v w : ℝ → Ω → ℝ} {vc wc : Fin 4 → Ω → ℝ},
      LaplaceData μ N q M C g₀ R sm v w vc wc → ∀ g, 0 < g → g ≤ g₀ → ∀ lam, 0 ≤ lam → lam ≤ 1 →
      |∫ ω in sm g, v g ω * Real.exp (-lam * w g ω) ∂μ -
        ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * ∫ ω, poly vc g ω * poly wc g ω ^ n ∂μ| ≤
          C₂ * g ^ 5 ∧
      |∫ ω in sm g, Real.exp (-lam * w g ω) ∂μ -
        ∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * ∫ ω, poly wc g ω ^ n ∂μ| ≤ C₂ * g ^ 5 := by
  have hC := h₀.C_nonneg
  set C₄ : ℝ := 4 * C with hC₄
  have hC₄0 : 0 ≤ C₄ := by positivity
  obtain ⟨C₁, hC₁, hpt⟩ := pointwise_expansion hC₄0 M
  -- bound of the polynomial terms
  set K : ℝ := 5 * (C₄ + 1) ^ 4 with hK
  have hK0 : 0 ≤ K := by positivity
  let X : Ω → ℝ := fun ω => C₁ * (N ω ^ (9 * M) * Real.exp (q ω)) + K * R ^ 5 * N ω ^ (4 * M + 5)
  have hXint : Integrable X μ :=
    ((h₀.int (9 * M)).const_mul C₁).add ((h₀.int_pow (4 * M + 5)).const_mul (K * R ^ 5))
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (h₀.N_one ω)
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => by
    have := hN0 ω
    have := h₀.R_nonneg
    positivity
  refine ⟨∫ ω, X ω ∂μ, integral_nonneg hX0, fun {v w vc wc} h g hg hgg lam hl hl1 => ?_⟩
  have hg1 : g ≤ 1 := hgg.trans h.g₀_le
  have hP := fun ω => abs_poly_le (N := N) h.vc_le hg.le hg1 hC h.N_one ω
  have hW := fun ω => abs_poly_le (N := N) h.wc_le hg.le hg1 hC h.N_one ω
  have hPm := aesm_poly h.vc_meas g
  have hWm := aesm_poly h.wc_meas g
  -- the polynomials are integrable
  have hbdP : ∀ ω, |poly vc g ω| ≤ C₄ * N ω ^ M := fun ω => (hP ω).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg (hN0 ω) M) hg1) hC₄0)
  have hbdW : ∀ ω, |poly wc g ω| ≤ C₄ * N ω ^ M := fun ω => (hW ω).trans
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg (hN0 ω) M) hg1) hC₄0)
  have hWn : ∀ n ω, |poly wc g ω ^ n| ≤ C₄ ^ n * N ω ^ (M * n) := fun n ω => by
    rw [abs_pow, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdW ω) n
  have hintW : ∀ n, Integrable (fun ω => poly wc g ω ^ n) μ := fun n =>
    ((h.int_pow (M * n)).const_mul (C₄ ^ n)).mono' (hWm.pow n) (Filter.Eventually.of_forall (hWn n))
  have hintP : ∀ n, Integrable (fun ω => poly vc g ω * poly wc g ω ^ n) μ := fun n =>
    ((h.int_pow (M + M * n)).const_mul (C₄ * C₄ ^ n)).mono' (hPm.mul (hWm.pow n))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_mul, pow_add]
        calc _ ≤ (C₄ * N ω ^ M) * (C₄ ^ n * N ω ^ (M * n)) :=
              mul_le_mul (hbdP ω) (hWn n ω) (abs_nonneg _) (mul_nonneg hC₄0 (pow_nonneg (hN0 ω) M))
          _ = _ := by ring)
  -- size of the polynomials
  have hS1 : ∀ ω, 1 ≤ (C₄ + 1) * N ω ^ M := fun ω =>
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (h.N_one ω))
  have hterm : ∀ (n : ℕ) (ω : Ω), n ≤ 4 →
      |(-lam) ^ n / n.factorial * poly wc g ω ^ n| ≤ ((C₄ + 1) * N ω ^ M) ^ n := fun n ω _ => by
    rw [abs_mul, abs_div, abs_pow, abs_neg, abs_of_nonneg hl, abs_pow, Nat.abs_cast]
    have h1 : lam ^ n / n.factorial ≤ 1 := (div_le_self (pow_nonneg hl n)
      (by exact_mod_cast n.factorial_pos)).trans (pow_le_one₀ hl hl1)
    have h2 : |poly wc g ω| ^ n ≤ ((C₄ + 1) * N ω ^ M) ^ n := pow_le_pow_left₀ (abs_nonneg _)
      ((hbdW ω).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hN0 ω) M))) n
    calc _ ≤ 1 * ((C₄ + 1) * N ω ^ M) ^ n := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  have hsum4 : ∀ ω, |poly vc g ω * ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * poly wc g ω ^ n| ≤
      K * N ω ^ (4 * M) := fun ω => by
    rw [abs_mul]
    have h1 : |∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * poly wc g ω ^ n| ≤
        4 * ((C₄ + 1) * N ω ^ M) ^ 3 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _n ∈ Finset.range 4, ((C₄ + 1) * N ω ^ M) ^ 3 := Finset.sum_le_sum fun n hn => by
            have := Finset.mem_range.mp hn
            exact (hterm n ω (by omega)).trans (pow_le_pow_right₀ (hS1 ω) (by omega))
        _ = _ := by simp
    have h2 : |poly vc g ω| ≤ (C₄ + 1) * N ω ^ M :=
      (hbdP ω).trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hN0 ω) M))
    calc _ ≤ ((C₄ + 1) * N ω ^ M) * (4 * ((C₄ + 1) * N ω ^ M) ^ 3) :=
          mul_le_mul h2 h1 (abs_nonneg _) (by linarith [hS1 ω])
      _ = 4 * (C₄ + 1) ^ 4 * N ω ^ (4 * M) := by
          rw [mul_comm 4 M, pow_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hK]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ C₄ + 1) 4])
          (pow_nonneg (hN0 ω) _)
  have hsum5 : ∀ ω, |∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * poly wc g ω ^ n| ≤
      K * N ω ^ (4 * M) := fun ω => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.range 5, ((C₄ + 1) * N ω ^ M) ^ 4 := Finset.sum_le_sum fun n hn => by
          have := Finset.mem_range.mp hn
          exact (hterm n ω (by omega)).trans (pow_le_pow_right₀ (hS1 ω) (by omega))
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  rw [hK, mul_comm 4 M, pow_mul]; push_cast; ring
  -- off the region the fluctuation is large
  have hoff : ∀ ω ∉ sm g, ∀ y : ℝ, |y| ≤ K * N ω ^ (4 * M) → |y| ≤ g ^ 5 * X ω := fun ω hω y hy => by
    have h1 := h.sm_far g hg hgg ω hω
    have h2 : 1 ≤ (R * (g * N ω)) ^ 5 := one_le_pow₀ h1
    have h3 : 0 ≤ K * N ω ^ (4 * M) := mul_nonneg hK0 (pow_nonneg (hN0 ω) _)
    calc |y| ≤ K * N ω ^ (4 * M) * (R * (g * N ω)) ^ 5 := hy.trans (le_mul_of_one_le_right h3 h2)
      _ = g ^ 5 * (K * R ^ 5 * N ω ^ (4 * M + 5)) := by rw [pow_add]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : 0 ≤ C₁ * (N ω ^ (9 * M) * Real.exp (q ω)) := by have := hN0 ω; positivity
          simp only [X]; linarith
  have hon : ∀ ω ∈ sm g, _ := fun ω hω => hpt (g := g) (N := N ω) (lam := lam) (v := v g ω)
    (w := w g ω) (P := poly vc g ω) (W := poly wc g ω) (q := q ω) hg.le hg1 (h.N_one ω) hl hl1
    (h.q_nonneg ω) (hP ω) (hW ω)
    ((h.v_exp g hg hgg ω hω).trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (pow_nonneg (hN0 ω) M))))
    ((h.w_exp g hg hgg ω hω).trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (pow_nonneg (hN0 ω) M))))
    ((h.w_le g hg hgg ω hω).trans (by linarith))
  have hXle : ∀ ω, C₁ * g ^ 5 * (N ω ^ (9 * M) * Real.exp (q ω)) ≤ g ^ 5 * X ω := fun ω => by
    have : 0 ≤ K * R ^ 5 * N ω ^ (4 * M + 5) := by
      have := hN0 ω; have := h.R_nonneg; positivity
    calc _ = g ^ 5 * (C₁ * (N ω ^ (9 * M) * Real.exp (q ω))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simp only [X]; linarith) (by positivity)
  have hexpm : AEStronglyMeasurable (fun ω => Real.exp (-lam * w g ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable ((h.w_meas g hg hgg).const_mul _)
  have hgX : Integrable (fun ω => g ^ 5 * X ω) μ := hXint.const_mul _
  constructor
  · have hF : Integrable (fun ω => poly vc g ω *
        ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * poly wc g ω ^ n) μ := by
      simp only [Finset.mul_sum]
      refine integrable_finsetSum _ fun n _ => ?_
      refine ((hintP n).const_mul ((-lam) ^ n / n.factorial)).congr
        (Filter.Eventually.of_forall fun ω => ?_)
      simp only; ring
    have h1 := (setIntegral_compare (h.sm_meas g) ((h.v_meas g hg hgg).mul hexpm) hF hgX
      (fun ω hω => ((hon ω hω).1).trans (hXle ω)) fun ω hω => hoff ω hω _ (hsum4 ω)).2
    rw [integral_const_mul] at h1
    have h2 : ∫ ω, poly vc g ω * ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * poly wc g ω ^ n ∂μ =
        ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * ∫ ω, poly vc g ω * poly wc g ω ^ n ∂μ := by
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun n _ => ((hintP n).const_mul ((-lam) ^ n / n.factorial)).congr
        (Filter.Eventually.of_forall fun ω => by simp only; ring)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by simp only; ring)
    rw [h2] at h1
    exact h1.trans (le_of_eq (mul_comm _ _))
  · have hF : Integrable (fun ω =>
        ∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * poly wc g ω ^ n) μ :=
      integrable_finsetSum _ fun n _ => (hintW n).const_mul _
    have h1 := (setIntegral_compare (h.sm_meas g) hexpm hF hgX
      (fun ω hω => ((hon ω hω).2.1).trans (hXle ω)) fun ω hω => hoff ω hω _ (hsum5 ω)).2
    rw [integral_const_mul] at h1
    rw [integral_finsetSum _ fun n _ => (hintW n).const_mul _] at h1
    simp only [integral_const_mul] at h1
    exact h1.trans (le_of_eq (mul_comm _ _))

/-- The numerator and the denominator are continuous in `λ`. -/
lemma continuousOn_num_den (h : LaplaceData μ N q M C g₀ R sm v w vc wc) {g : ℝ} (hg : 0 < g)
    (hgg : g ≤ g₀) :
    ContinuousOn (fun lam => ∫ ω in sm g, v g ω * Real.exp (-lam * w g ω) ∂μ) (Set.Icc 0 1) ∧
    ContinuousOn (fun lam => ∫ ω in sm g, Real.exp (-lam * w g ω) ∂μ) (Set.Icc 0 1) := by
  have hC := h.C_nonneg
  have hC₄0 : 0 ≤ 4 * C := by positivity
  obtain ⟨C₁, hC₁, hpt⟩ := pointwise_expansion hC₄0 M
  have hg1 : g ≤ 1 := hgg.trans h.g₀_le
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (h.N_one ω)
  have hon : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ ω ∈ sm g, _ := fun lam hl ω hω => hpt (g := g) (N := N ω)
    (lam := lam) (v := v g ω) (w := w g ω) (P := poly vc g ω) (W := poly wc g ω) (q := q ω) hg.le hg1
    (h.N_one ω) hl.1 hl.2 (h.q_nonneg ω) (abs_poly_le (N := N) h.vc_le hg.le hg1 hC h.N_one ω)
    (abs_poly_le (N := N) h.wc_le hg.le hg1 hC h.N_one ω)
    ((h.v_exp g hg hgg ω hω).trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (pow_nonneg (hN0 ω) M))))
    ((h.w_exp g hg hgg ω hω).trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (by positivity) (pow_nonneg (hN0 ω) M))))
    ((h.w_le g hg hgg ω hω).trans (by linarith))
  have hbound : Integrable (fun ω => C₁ * (N ω ^ (9 * M) * Real.exp (q ω))) (μ.restrict (sm g)) :=
    ((h.int (9 * M)).const_mul C₁).restrict
  have hexpm : ∀ lam : ℝ, AEStronglyMeasurable (fun ω => Real.exp (-lam * w g ω)) (μ.restrict (sm g)) :=
    fun lam => (Real.continuous_exp.comp_aestronglyMeasurable
      ((h.w_meas g hg hgg).const_mul _)).restrict
  constructor
  · refine continuousOn_of_dominated (fun lam _ => (h.v_meas g hg hgg).restrict.mul (hexpm lam))
      (fun lam hl => (ae_restrict_iff' (h.sm_meas g)).mpr (Filter.Eventually.of_forall fun ω hω =>
        (hon lam hl ω hω).2.2.1)) hbound (Filter.Eventually.of_forall fun ω => ?_)
    exact (continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).continuousOn
  · refine continuousOn_of_dominated (fun lam _ => hexpm lam)
      (fun lam hl => (ae_restrict_iff' (h.sm_meas g)).mpr (Filter.Eventually.of_forall fun ω hω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (hon lam hl ω hω).2.2.2)) hbound (Filter.Eventually.of_forall fun ω => ?_)
    exact (Real.continuous_exp.comp (by fun_prop)).continuousOn

lemma integral_neg_pow_div (n : ℕ) :
    ∫ lam in (0 : ℝ)..1, (-lam) ^ n / n.factorial = (-1) ^ n / (n + 1).factorial := by
  have h1 : ∀ lam : ℝ, (-lam) ^ n / n.factorial = ((-1) ^ n / n.factorial) * lam ^ n := fun lam => by
    rw [neg_pow]; ring
  rw [intervalIntegral.integral_congr fun lam _ => h1 lam, intervalIntegral.integral_const_mul,
    integral_pow, Nat.factorial_succ]
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [one_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.cast_mul, Nat.cast_succ,
    div_mul_div_comm, mul_one, mul_comm (n.factorial : ℝ)]

/-- Bound of the connected expectations of the coefficients, the same for all data with the same bounds. -/
lemma cexp_pick_bound (h₀ : LaplaceData μ N q M C g₀ R sm v w vc wc) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {v w : ℝ → Ω → ℝ} {vc wc : Fin 4 → Ω → ℝ},
      LaplaceData μ N q M C g₀ R sm v w vc wc → ∀ js : Fin (n + 1) → Fin 4,
        |cexp μ (pickVW vc wc js)| ≤ B := by
  have hC := h₀.C_nonneg
  set H : Ω → ℝ := fun ω => (4 * C + 1) * N ω ^ M with hH
  have hN0 : ∀ ω, 1 ≤ N ω ^ M := fun ω => one_le_pow₀ (h₀.N_one ω)
  have hH1 : ∀ ω, 1 ≤ H ω := fun ω => one_le_mul_of_one_le_of_one_le (by linarith) (hN0 ω)
  have hHint : Integrable (fun ω => H ω ^ (n + 1)) μ := by
    have h2 := (h₀.int_pow (M * (n + 1))).const_mul ((4 * C + 1) ^ (n + 1))
    refine h2.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [H, mul_pow, pow_mul]
  obtain ⟨B, hB⟩ := exists_cexp_bound (n := n) hH1 hHint
  refine ⟨|B|, abs_nonneg B, fun {v w vc wc} h js => (hB _ fun t => ?_).trans (le_abs_self B)⟩
  have hcoef : ∀ {c : Fin 4 → Ω → ℝ}, (∀ j, AEStronglyMeasurable (c j) μ) →
      (∀ j ω, |c j ω| ≤ C * N ω ^ M) → ∀ j, c j ∈ BddBy μ H := fun {c} hcm hc j =>
    ⟨hcm j, fun ω => (hc j ω).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hN0 ω]))⟩
  refine Fin.cases ?_ (fun t => ?_) t
  · exact hcoef h.vc_meas h.vc_le (js 0)
  · exact hcoef h.wc_meas h.wc_le (js t.succ)

/-- **Expansion of the logarithm at a fixed period.** The constants are the same for all data with the same bounds. -/
theorem laplace_expansion (h₀ : LaplaceData μ N q M C g₀ R sm v w vc wc) :
    ∃ C' g₁ : ℝ, 0 ≤ C' ∧ 0 < g₁ ∧ g₁ ≤ g₀ ∧ ∀ {v w : ℝ → Ω → ℝ} {vc wc : Fin 4 → Ω → ℝ},
      LaplaceData μ N q M C g₀ R sm v w vc wc → ∀ g, 0 < g → g ≤ g₁ →
      |(∫ lam in (0 : ℝ)..1, (∫ ω in sm g, v g ω * Real.exp (-lam * w g ω) ∂μ) /
          ∫ ω in sm g, Real.exp (-lam * w g ω) ∂μ) -
        ∑ k ∈ Finset.Icc 1 4, g ^ k * expCoef μ vc wc k| ≤ C' * g ^ 5 := by
  have hC := h₀.C_nonneg
  obtain ⟨C₂, hC₂, hnd⟩ := h₀.num_den
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (h₀.N_one ω)
  set K : ℝ := (4 * C + 1) ^ 5 * ∫ ω, N ω ^ (M * 5) ∂μ with hK
  have hI5 : 0 ≤ ∫ ω, N ω ^ (M * 5) ∂μ := integral_nonneg fun ω => pow_nonneg (hN0 ω) _
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨C₃, hC₃, hquot⟩ := quotient_bound K
  obtain ⟨C₅, hC₅, hur⟩ := cardUrsell_bound K
  choose Bc hBc0 hBc using fun n => h₀.cexp_pick_bound n
  -- the denominator stays away from zero
  set g₁ : ℝ := min g₀ (1 / (2 * (C₂ + 4 * K + 1))) with hg₁
  have hden : 0 < 2 * (C₂ + 4 * K + 1) := by positivity
  have hg₁0 : 0 < g₁ := lt_min h₀.g₀_pos (by positivity)
  let E : ℝ := ∑ n ∈ Finset.range 4, ∑ _js : Fin (n + 1) → Fin 4, Bc n
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun js _ => hBc0 n
  refine ⟨2 * (C₂ + 4 * C₅ * C₂ + C₃) + E, g₁, by positivity, hg₁0, min_le_left _ _,
    fun {v w vc wc} h g hg hgg => ?_⟩
  -- normalized moments
  let a : ℝ → ℕ → ℝ := fun g k => ∫ ω, poly vc g ω * poly wc g ω ^ k ∂μ
  let b : ℝ → ℕ → ℝ := fun g k => ∫ ω, poly wc g ω ^ k ∂μ
  have hmom : ∀ (g : ℝ), 0 < g → g ≤ g₀ → ∀ (F : Ω → ℝ) (n : ℕ), n ≤ 5 →
      (∀ ω, |F ω| ≤ (4 * C * (g * N ω ^ M)) ^ n) → |∫ ω, F ω ∂μ| ≤ K * g ^ n := by
    intro g hg _ F n hn hF
    have h1 : ∀ ω, |F ω| ≤ (4 * C + 1) ^ 5 * g ^ n * N ω ^ (M * 5) := fun ω => by
      refine (hF ω).trans ?_
      have h2 : (4 * C) ^ n ≤ (4 * C + 1) ^ 5 :=
        (pow_le_pow_left₀ (by positivity) (by linarith) n).trans
          (pow_le_pow_right₀ (by linarith) hn)
      have h3 : N ω ^ (M * n) ≤ N ω ^ (M * 5) :=
        pow_le_pow_right₀ (h.N_one ω) (Nat.mul_le_mul_left M hn)
      calc _ = (4 * C) ^ n * g ^ n * N ω ^ (M * n) := by rw [mul_pow, mul_pow, pow_mul]; ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) h3
            (pow_nonneg (hN0 ω) _) (by positivity)
    have h4 := norm_integral_le_of_norm_le (f := F)
      ((h.int_pow (M * 5)).const_mul ((4 * C + 1) ^ 5 * g ^ n)) (Filter.Eventually.of_forall h1)
    rw [integral_const_mul] at h4
    exact h4.trans (le_of_eq (by rw [hK]; ring))
  have ha : ∀ g, 0 < g → g ≤ g₀ → ∀ n < 4, |a g n| ≤ K * g ^ (n + 1) := fun g hg hgg n hn =>
    hmom g hg hgg _ (n + 1) (by omega) fun ω => by
      rw [abs_mul, abs_pow, pow_succ']
      exact mul_le_mul (abs_poly_le h.vc_le hg.le (hgg.trans h.g₀_le) hC h.N_one ω)
        (pow_le_pow_left₀ (abs_nonneg _)
          (abs_poly_le h.wc_le hg.le (hgg.trans h.g₀_le) hC h.N_one ω) n)
        (by positivity) (by have := pow_nonneg (hN0 ω) M; positivity)
  have hb : ∀ g, 0 < g → g ≤ g₀ → ∀ n < 5, |b g n| ≤ K * g ^ n := fun g hg hgg n hn =>
    hmom g hg hgg _ n (by omega) fun ω => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_poly_le h.wc_le hg.le (hgg.trans h.g₀_le) hC h.N_one ω) n
  have hb0 : ∀ g, b g 0 = 1 := fun g => by simp [b]
  have hgg0 : g ≤ g₀ := hgg.trans (min_le_left _ _)
  have hg1 : g ≤ 1 := hgg0.trans h.g₀_le
  have hg5 : 0 ≤ g ^ 5 := by positivity
  have hg5g : g ^ 5 ≤ g := (pow_le_pow_of_le_one hg.le hg1 (by norm_num : 1 ≤ 5)).trans (by simp)
  let Nl : ℝ → ℝ := fun lam => ∫ ω in sm g, v g ω * Real.exp (-lam * w g ω) ∂μ
  let Dl : ℝ → ℝ := fun lam => ∫ ω in sm g, Real.exp (-lam * w g ω) ∂μ
  let Rl : ℝ → ℝ := fun lam =>
    ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * cardUrsell (a g) (b g) n
  have hfacle : ∀ (lam : ℝ), 0 ≤ lam → lam ≤ 1 → ∀ n : ℕ, |(-lam) ^ n / n.factorial| ≤ 1 :=
    fun lam hl hl1 n => by
      rw [abs_div, abs_pow, abs_neg, abs_of_nonneg hl, Nat.abs_cast]
      exact (div_le_self (pow_nonneg hl n) (by exact_mod_cast n.factorial_pos)).trans
        (pow_le_one₀ hl hl1)
  have hDhalf : ∀ lam, 0 ≤ lam → lam ≤ 1 → 1 / 2 ≤ Dl lam := fun lam hl hl1 => by
    have h1 := (hnd h g hg hgg0 lam hl hl1).2
    have h2 : |∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * b g n - 1| ≤ 4 * K * g := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, hb0, add_sub_cancel_right]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _n ∈ Finset.range 4, K * g := Finset.sum_le_sum fun n hn => by
            have hn' := Finset.mem_range.mp hn
            rw [abs_mul]
            calc _ ≤ 1 * (K * g ^ (n + 1)) := mul_le_mul (hfacle lam hl hl1 (n + 1))
                  (hb g hg hgg0 (n + 1) (by omega)) (abs_nonneg _) zero_le_one
              _ ≤ K * g := by
                  rw [one_mul]
                  exact mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hg.le hg1
                    (by omega : 1 ≤ n + 1)).trans (by simp)) hK0
        _ = _ := by simp; ring
    have h3 : (C₂ + 4 * K + 1) * g ≤ 1 / 2 := by
      have h4 : g ≤ 1 / (2 * (C₂ + 4 * K + 1)) := hgg.trans (min_le_right _ _)
      rw [le_div_iff₀ hden] at h4
      linarith
    have h5 : C₂ * g ^ 5 ≤ C₂ * g := mul_le_mul_of_nonneg_left hg5g hC₂
    have h6 := abs_le.mp h1
    have h7 := abs_le.mp h2
    change 1 / 2 ≤ ∫ ω in sm g, Real.exp (-lam * w g ω) ∂μ
    simp only [b] at h7
    nlinarith [h6.1, h7.1]
  have hRl : ∀ lam, 0 ≤ lam → lam ≤ 1 → |Rl lam| ≤ 4 * C₅ := fun lam hl hl1 => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _n ∈ Finset.range 4, C₅ := Finset.sum_le_sum fun n hn => by
          have hn' := Finset.mem_range.mp hn
          rw [abs_mul]
          have e1 : ∀ n < 4, |a g n| ≤ K := fun n hn => (ha g hg hgg0 n hn).trans
            (mul_le_of_le_one_right hK0 (pow_le_one₀ hg.le hg1))
          have e2 : ∀ n < 4, |b g n| ≤ K := fun n hn => (hb g hg hgg0 n (by omega)).trans
            (mul_le_of_le_one_right hK0 (pow_le_one₀ hg.le hg1))
          calc _ ≤ 1 * C₅ := mul_le_mul (hfacle lam hl hl1 n) (hur _ _ e1 e2 n hn') (abs_nonneg _)
                zero_le_one
            _ = C₅ := one_mul _
      _ = _ := by simp
  -- the quotient
  have hq : ∀ lam, 0 ≤ lam → lam ≤ 1 →
      |Nl lam / Dl lam - Rl lam| ≤ 2 * (C₂ + 4 * C₅ * C₂ + C₃) * g ^ 5 := fun lam hl hl1 => by
    have hD := hDhalf lam hl hl1
    have hD0 : 0 < Dl lam := by linarith
    obtain ⟨h1, h2⟩ := hnd h g hg hgg0 lam hl hl1
    have h3 := hquot g (-lam) (fun n => a g n / g ^ (n + 1)) (fun n => b g n / g ^ n) hg.le hg1
      (by rw [abs_neg, abs_of_nonneg hl]; exact hl1) (by simp [hb0]) (fun n hn => by
        rw [abs_div, abs_of_pos (pow_pos hg _), div_le_iff₀ (pow_pos hg _)]; exact ha g hg hgg0 n hn)
      (fun n hn => by
        rw [abs_div, abs_of_pos (pow_pos hg _), div_le_iff₀ (pow_pos hg _)]; exact hb g hg hgg0 n hn)
    have e1 : (fun n => g ^ (n + 1) * (a g n / g ^ (n + 1))) = a g :=
      funext fun n => mul_div_cancel₀ _ (pow_pos hg _).ne'
    have e2 : (fun n => g ^ n * (b g n / g ^ n)) = b g :=
      funext fun n => mul_div_cancel₀ _ (pow_pos hg _).ne'
    simp only [e1, e2] at h3
    have e3 : ∀ n, g ^ (n + 1) * (a g n / g ^ (n + 1)) = a g n := fun n => congrFun e1 n
    have e4 : ∀ n, g ^ n * (b g n / g ^ n) = b g n := fun n => congrFun e2 n
    simp only [e3, e4] at h3
    set N₀ := ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * a g n
    set D₀ := ∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * b g n
    have h1' : |Nl lam - N₀| ≤ C₂ * g ^ 5 := h1
    have h2' : |Dl lam - D₀| ≤ C₂ * g ^ 5 := h2
    have h3' : |N₀ - Rl lam * D₀| ≤ C₃ * g ^ 5 := h3
    have hsplit : Nl lam / Dl lam - Rl lam =
        ((Nl lam - N₀) - Rl lam * (Dl lam - D₀) + (N₀ - Rl lam * D₀)) / Dl lam := by
      field_simp; ring
    rw [hsplit, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have h4 : |Rl lam * (Dl lam - D₀)| ≤ 4 * C₅ * (C₂ * g ^ 5) := by
      rw [abs_mul]
      exact mul_le_mul (hRl lam hl hl1) h2' (abs_nonneg _) (by positivity)
    have h5 : |(Nl lam - N₀) - Rl lam * (Dl lam - D₀) + (N₀ - Rl lam * D₀)| ≤
        (C₂ + 4 * C₅ * C₂ + C₃) * g ^ 5 := by
      refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
      linarith
    refine h5.trans ?_
    have h6 : 0 ≤ (C₂ + 4 * C₅ * C₂ + C₃) * g ^ 5 := by positivity
    nlinarith
  -- integration over `λ`
  obtain ⟨hcN, hcD⟩ := h.continuousOn_num_den hg hgg0
  have hcR : Continuous Rl := by simp only [Rl]; fun_prop
  have hi1 : IntervalIntegrable (fun lam => Nl lam / Dl lam) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hcN.div hcD fun lam hl => by have := hDhalf lam hl.1 hl.2; exact ne_of_gt (by linarith)
  have hi2 : IntervalIntegrable Rl volume 0 1 := hcR.intervalIntegrable _ _
  have hint : |(∫ lam in (0 : ℝ)..1, Nl lam / Dl lam) - ∫ lam in (0 : ℝ)..1, Rl lam| ≤
      2 * (C₂ + 4 * C₅ * C₂ + C₃) * g ^ 5 := by
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun lam => Nl lam / Dl lam - Rl lam) (C := 2 * (C₂ + 4 * C₅ * C₂ + C₃) * g ^ 5)
      fun lam hl => by
        rw [Set.uIoc_of_le zero_le_one] at hl
        exact hq lam hl.1.le hl.2
    simpa using this
  have hR : ∫ lam in (0 : ℝ)..1, Rl lam = ∑ n ∈ Finset.range 4, ((-1) ^ n / (n + 1).factorial) *
      ∑ js : Fin (n + 1) → Fin 4, g ^ pickOrd js * cexp μ (pickVW vc wc js) := by
    simp only [Rl]
    rw [intervalIntegral.integral_finsetSum fun n _ => by
      exact Continuous.intervalIntegrable (by fun_prop) _ _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [intervalIntegral.integral_mul_const, integral_neg_pow_div,
      h.cardUrsell_eq_sum hg.le hg1 n]
  -- terms of order at least five
  have hpick : ∀ {n : ℕ} (js : Fin (n + 1) → Fin 4), 1 ≤ pickOrd js := fun {n} js => by
    unfold pickOrd
    exact (Nat.succ_le_succ (Nat.zero_le _)).trans
      (Finset.single_le_sum (f := fun t => ((js t : ℕ) + 1)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0))
  have htail : |(∑ n ∈ Finset.range 4, ((-1) ^ n / (n + 1).factorial) *
      ∑ js : Fin (n + 1) → Fin 4, g ^ pickOrd js * cexp μ (pickVW vc wc js)) -
      ∑ k ∈ Finset.Icc 1 4, g ^ k * expCoef μ vc wc k| ≤ E * g ^ 5 := by
    have h1 : ∑ k ∈ Finset.Icc 1 4, g ^ k * expCoef μ vc wc k =
        ∑ n ∈ Finset.range 4, ((-1) ^ n / (n + 1).factorial) *
          ∑ js : Fin (n + 1) → Fin 4, if pickOrd js ≤ 4 then
            g ^ pickOrd js * cexp μ (pickVW vc wc js) else 0 := by
      unfold expCoef
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun js _ => ?_
      by_cases hj : pickOrd js ≤ 4
      · rw [Finset.sum_eq_single (pickOrd js)]
        · rw [ite_eq_left rfl, ite_eq_left hj]; ring
        · intro k _ hk; rw [ite_eq_right fun h => hk h.symm]; ring
        · intro hk; exact absurd (Finset.mem_Icc.mpr ⟨hpick js, hj⟩) hk
      · rw [ite_eq_right hj, mul_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : pickOrd js ≠ k := fun he => hj (by rw [he]; exact (Finset.mem_Icc.mp hk).2)
        rw [ite_eq_right hne]; ring
    rw [h1, ← Finset.sum_sub_distrib]
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [abs_mul]
    have h2 : |(-1 : ℝ) ^ n / (n + 1).factorial| ≤ 1 := by
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, Nat.abs_cast]
      exact div_le_one_of_le₀ (by exact_mod_cast (n + 1).factorial_pos) (Nat.cast_nonneg _)
    refine (mul_le_of_le_one_left (abs_nonneg _) h2).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun js _ => ?_
    by_cases hj : pickOrd js ≤ 4
    · rw [ite_eq_left hj, sub_self, abs_zero]; exact mul_nonneg (hBc0 n) hg5
    · rw [ite_eq_right hj, sub_zero, abs_mul, abs_of_nonneg (pow_nonneg hg.le _), mul_comm]
      exact mul_le_mul (hBc n h js) (pow_le_pow_of_le_one hg.le hg1 (by omega)) (pow_nonneg hg.le _)
        (hBc0 n)
  rw [hR] at hint
  calc _ ≤ _ := abs_sub_le _ (∑ n ∈ Finset.range 4, ((-1) ^ n / (n + 1).factorial) *
        ∑ js : Fin (n + 1) → Fin 4, g ^ pickOrd js * cexp μ (pickVW vc wc js)) _
    _ ≤ _ := add_le_add hint htail
    _ = _ := by ring

end LaplaceData

end PCMMassGap
