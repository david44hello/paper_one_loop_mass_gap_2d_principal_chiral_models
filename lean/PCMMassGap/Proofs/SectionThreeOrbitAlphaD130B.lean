-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, expansion of an integral through order two

* `alp_expCoef_two`: the coefficient of order two in terms of moments.
* `alp_laplace`: the integral of `exp(-W)` over a large region through order `g²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

variable {Ω : Type} [MeasurableSpace Ω]

lemma alp_cexp_one (μ : Measure Ω) (f : Fin 1 → Ω → ℝ) : cexp μ f = ∫ ω, f 0 ω ∂μ := by
  have e0 : (∅ : Finset (Fin 0)).ssubsets = ∅ := by decide
  have e1 : (Finset.univ : Finset (Fin 0)) = ∅ := rfl
  unfold cexp
  rw [e1, ursell_eq, e0]
  simp

lemma alp_cexp_two (μ : Measure Ω) (f : Fin 2 → Ω → ℝ) :
    cexp μ f = ∫ ω, f 0 ω * f 1 ω ∂μ - (∫ ω, f 0 ω ∂μ) * ∫ ω, f 1 ω ∂μ := by
  unfold cexp
  have e1 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
  have e2 : ({0} : Finset (Fin 1)).ssubsets = {∅} := by decide
  have e0 : (∅ : Finset (Fin 1)).ssubsets = ∅ := by decide
  rw [ursell_eq, e1, e2, Finset.sum_singleton, ursell_eq, e0]
  simp

/-- The coefficient of order two. -/
lemma alp_expCoef_two (μ : Measure Ω) (v w : Fin 4 → Ω → ℝ) :
    expCoef μ v w 2 = ∫ ω, v 1 ω ∂μ - (1 / 2) * (∫ ω, v 0 ω * w 0 ω ∂μ - (∫ ω, v 0 ω ∂μ) * ∫ ω, w 0 ω ∂μ) := by
  have hord : ∀ {n : ℕ} (js : Fin (n + 1) → Fin 4), n + 1 ≤ pickOrd js := fun {n} js => by
    unfold pickOrd
    calc n + 1 = ∑ _t : Fin (n + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun t _ => Nat.le_add_left _ _
  have h0 : ∑ js : Fin (0 + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW v w js) else 0) = ∫ ω, v 1 ω ∂μ := by
    rw [Finset.sum_eq_single fun _ => 1]
    · rw [ite_eq_left (by unfold pickOrd; simp)]
      exact alp_cexp_one μ _
    · intro js _ hjs
      refine ite_eq_right fun h => hjs (funext fun t => ?_)
      have ht : t = 0 := Fin.ext (by have := t.2; omega)
      unfold pickOrd at h
      simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h
      rw [ht]; exact Fin.ext (by simpa using h)
    · exact fun h => absurd (Finset.mem_univ _) h
  have h1 : ∑ js : Fin (1 + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW v w js) else 0) =
      ∫ ω, v 0 ω * w 0 ω ∂μ - (∫ ω, v 0 ω ∂μ) * ∫ ω, w 0 ω ∂μ := by
    rw [Finset.sum_eq_single fun _ => 0]
    · rw [ite_eq_left (by unfold pickOrd; simp)]
      exact alp_cexp_two μ _
    · intro js _ hjs
      refine ite_eq_right fun h => hjs (funext fun t => ?_)
      unfold pickOrd at h
      rw [Fin.sum_univ_two] at h
      have h2 : (js 0 : ℕ) = 0 := by omega
      have h3 : (js 1 : ℕ) = 0 := by omega
      fin_cases t
      · exact Fin.ext h2
      · exact Fin.ext h3
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : ∀ n, 2 ≤ n → ∑ js : Fin (n + 1) → Fin 4, (if pickOrd js = 2 then cexp μ (pickVW v w js) else 0) = 0 := fun n hn =>
    Finset.sum_eq_zero fun js _ => ite_eq_right fun h => by have := hord js; omega
  unfold expCoef
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    h0, h1, h2 2 le_rfl, h2 3 (by norm_num)]
  norm_num
  ring

/-- **Expansion of an integral through order two.** -/
theorem alp_laplace {μ : Measure Ω} [IsProbabilityMeasure μ] {N q : Ω → ℝ} {k : ℕ} {C g₀ : ℝ} {sm : ℝ → Set Ω}
    {W : ℝ → Ω → ℝ} {a b : Ω → ℝ} (hN : ∀ ω, 1 ≤ N ω) (hq : ∀ ω, 0 ≤ q ω)
    (hI : ∀ k : ℕ, Integrable (fun ω => N ω ^ k * Real.exp (q ω)) μ) (hNm : AEStronglyMeasurable N μ) (hC : 0 ≤ C) (hg₀ : g₀ ≤ 1)
    (hsm : ∀ g, 0 < g → g ≤ g₀ → MeasurableSet (sm g)) (hfar : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∉ sm g, 1 ≤ C * (g * N ω))
    (hW : ∀ g, 0 < g → g ≤ g₀ → AEStronglyMeasurable (W g) μ) (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha' : ∀ ω, |a ω| ≤ C * N ω ^ k) (hb' : ∀ ω, |b ω| ≤ C * N ω ^ k)
    (hle : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∈ sm g, |W g ω| ≤ q ω + C)
    (hexp : ∀ g, 0 < g → g ≤ g₀ → ∀ ω ∈ sm g, |W g ω - g * a ω - g ^ 2 * b ω| ≤ C * (g ^ 3 * N ω ^ k)) :
    ∃ K : ℝ, ∀ g, 0 < g → g ≤ g₀ → |∫ ω in sm g, Real.exp (-W g ω) ∂μ -
      (1 - g * ∫ ω, a ω ∂μ + g ^ 2 * ((∫ ω, a ω ^ 2 ∂μ) / 2 - ∫ ω, b ω ∂μ))| ≤ K * g ^ 3 := by
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => zero_le_one.trans (hN ω)
  have hbase : ∀ (n : ℕ) (D : ℝ) (f : Ω → ℝ), AEStronglyMeasurable f μ → (∀ ω, |f ω| ≤ D * N ω ^ n) → Integrable f μ :=
    fun n D f hf hfD => ((hI n).const_mul |D|).mono' hf (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      calc _ ≤ D * N ω ^ n := hfD ω
        _ ≤ |D| * (N ω ^ n * 1) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_abs_self D) (pow_nonneg (hN0 ω) n)
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.one_le_exp (hq ω)) (pow_nonneg (hN0 ω) n)) (abs_nonneg D))
  have iA := hbase k C a ha ha'
  have iB := hbase k C b hb hb'
  have iA2 := hbase (2 * k) (C ^ 2) (fun ω => a ω ^ 2) (ha.pow 2) fun ω => by
    rw [abs_pow]
    calc _ ≤ (C * N ω ^ k) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (ha' ω) 2
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm k 2]
  set K₁ : ℝ := C + 4 * C ^ 2 + 27 * C ^ 3 * Real.exp C + C ^ 3 * (1 + C) ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * ∫ ω, N ω ^ (3 * k + 3) * Real.exp (q ω) ∂μ, fun g hg hgg => ?_⟩
  have hg1 : g ≤ 1 := hgg.trans hg₀
  let F : Ω → ℝ := fun ω => 1 - g * a ω + g ^ 2 * (a ω ^ 2 / 2 - b ω)
  have iF : Integrable F μ := ((integrable_const 1).sub (iA.const_mul g)).add (((iA2.div_const 2).sub iB).const_mul (g ^ 2))
  have hFval : ∫ ω, F ω ∂μ = 1 - g * ∫ ω, a ω ∂μ + g ^ 2 * ((∫ ω, a ω ^ 2 ∂μ) / 2 - ∫ ω, b ω ∂μ) := by
    have e1 : ∫ ω, F ω ∂μ = (∫ ω, (1 - g * a ω) ∂μ) + ∫ ω, g ^ 2 * (a ω ^ 2 / 2 - b ω) ∂μ :=
      integral_add ((integrable_const 1).sub (iA.const_mul g)) (((iA2.div_const 2).sub iB).const_mul (g ^ 2))
    rw [e1, integral_sub (integrable_const 1) (iA.const_mul g), integral_const_mul, integral_const_mul,
      integral_sub (iA2.div_const 2) iB, integral_div]
    simp
  rw [← hFval]
  have hpow : ∀ ω (i : ℕ), i ≤ 3 * k + 3 → N ω ^ i ≤ N ω ^ (3 * k + 3) * Real.exp (q ω) := fun ω i hi =>
    (pow_le_pow_right₀ (hN ω) hi).trans (le_mul_of_one_le_right (pow_nonneg (hN0 ω) _) (Real.one_le_exp (hq ω)))
  have hmain := (setIntegral_compare (μ := μ) (f := fun ω => Real.exp (-W g ω)) (F := F)
    (X := fun ω => K₁ * g ^ 3 * (N ω ^ (3 * k + 3) * Real.exp (q ω))) (hsm g hg hgg)
    (Real.continuous_exp.comp_aestronglyMeasurable (hW g hg hgg).neg) iF ((hI (3 * k + 3)).const_mul _) (fun ω hω => ?_)
    fun ω hω => ?_).2
  · refine hmain.trans (le_of_eq ?_)
    rw [integral_const_mul]; ring
  · -- inside the region
    set P := N ω ^ k with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (hN ω)
    have hP0 : 0 ≤ P := zero_le_one.trans hP1
    set w := W g ω with hw
    have h1 := hexp g hg hgg ω hω
    have h2 := hle g hg hgg ω hω
    have hg2 : g ^ 2 ≤ g := by nlinarith
    have hg3 : g ^ 3 ≤ g ^ 2 := by nlinarith [sq_nonneg g]
    have hga : |g * a ω| ≤ g * (C * P) := by rw [abs_mul, abs_of_pos hg]; exact mul_le_mul_of_nonneg_left (ha' ω) hg.le
    have hgb : |g ^ 2 * b ω| ≤ g ^ 2 * (C * P) := by
      rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (hb' ω) (by positivity)
    have hCP : 0 ≤ C * P := by positivity
    have h3 : |w - g * a ω| ≤ 2 * g ^ 2 * (C * P) := by
      have e : w - g * a ω = (w - g * a ω - g ^ 2 * b ω) + g ^ 2 * b ω := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h1 hgb).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_right hg3 hCP]
    have h4 : |w| ≤ 3 * g * (C * P) := by
      have e : w = (w - g * a ω) + g * a ω := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add h3 hga).trans ?_)
      nlinarith [mul_le_mul_of_nonneg_right hg2 hCP]
    have h5 : |w + g * a ω| ≤ 4 * g * (C * P) := (abs_add_le _ _).trans ((add_le_add h4 hga).trans (by linarith))
    -- the exponential
    have h6 : |Real.exp (-w) - (1 - w + w ^ 2 / 2)| ≤ |w| ^ 3 * Real.exp |w| := by
      have h7 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-w : ℝ) : ℂ) 3
      have e1 : Complex.exp ((-w : ℝ) : ℂ) - ∑ m ∈ Finset.range 3, ((-w : ℝ) : ℂ) ^ m / (m.factorial : ℂ) =
          ((Real.exp (-w) - (1 - w + w ^ 2 / 2) : ℝ) : ℂ) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        push_cast; ring
      rw [e1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h7
      exact h7
    have h8 : |Real.exp (-w) - F ω| ≤ |w| ^ 3 * Real.exp |w| + (C * (g ^ 3 * P) + 4 * g ^ 3 * (C * P) ^ 2) := by
      have e : Real.exp (-w) - F ω = (Real.exp (-w) - (1 - w + w ^ 2 / 2)) +
          (-(w - g * a ω - g ^ 2 * b ω) + (w - g * a ω) * (w + g * a ω) / 2) := by simp only [F]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add h6 ((abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact h1) ?_)))
      rw [abs_div, abs_mul, abs_two]
      have := mul_le_mul h3 h5 (abs_nonneg _) (by positivity)
      calc _ ≤ (2 * g ^ 2 * (C * P)) * (4 * g * (C * P)) / 2 := by linarith
        _ = _ := by ring
    have h9 : |w| ^ 3 * Real.exp |w| ≤ 27 * C ^ 3 * Real.exp C * (g ^ 3 * (P ^ 3 * Real.exp (q ω))) := by
      calc _ ≤ (3 * g * (C * P)) ^ 3 * Real.exp (q ω + C) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h4 3) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
        _ = _ := by rw [Real.exp_add]; ring
    set X := N ω ^ (3 * k + 3) * Real.exp (q ω) with hX
    have p1 : P ≤ X := hpow ω k (by omega)
    have p2 : P ^ 2 ≤ X := by rw [hP, ← pow_mul]; exact hpow ω _ (by omega)
    have p3 : P ^ 3 * Real.exp (q ω) ≤ X := by
      rw [hP, ← pow_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (hN ω) (by omega)) (Real.exp_pos _).le
    have hg30 : 0 ≤ g ^ 3 := by positivity
    refine h8.trans ?_
    have q1 : C * (g ^ 3 * P) ≤ C * g ^ 3 * X := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left p1 (by positivity)
    have q2 : 4 * g ^ 3 * (C * P) ^ 2 ≤ 4 * C ^ 2 * g ^ 3 * X := by
      calc _ = 4 * C ^ 2 * g ^ 3 * P ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left p2 (by positivity)
    have q3 : 27 * C ^ 3 * Real.exp C * (g ^ 3 * (P ^ 3 * Real.exp (q ω))) ≤ 27 * C ^ 3 * Real.exp C * g ^ 3 * X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left p3 (by positivity)
    have hX0 : 0 ≤ X := hP0.trans p1
    have q4 : 0 ≤ C ^ 3 * (1 + C) ^ 2 * g ^ 3 * X := by positivity
    calc _ ≤ 27 * C ^ 3 * Real.exp C * g ^ 3 * X + (C * g ^ 3 * X + 4 * C ^ 2 * g ^ 3 * X) := add_le_add (h9.trans q3) (add_le_add q1 q2)
      _ ≤ _ := by rw [hK₁]; linarith
  · -- outside
    set P := N ω ^ k with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (hN ω)
    have hP0 : 0 ≤ P := zero_le_one.trans hP1
    have h1 := hfar g hg hgg ω hω
    have h2 : |F ω| ≤ (1 + C) ^ 2 * P ^ 2 := by
      have e : F ω = 1 + (-(g * a ω)) + (g ^ 2 * (a ω ^ 2 / 2) + -(g ^ 2 * b ω)) := by simp only [F]; ring
      have u1 : |g * a ω| ≤ C * P := by
        rw [abs_mul, abs_of_pos hg]
        exact (mul_le_mul hg1 (ha' ω) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have hgs : g ^ 2 ≤ 1 := pow_le_one₀ hg.le hg1
      have u2 : |g ^ 2 * b ω| ≤ C * P := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul hgs (hb' ω) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
      have u3 : |g ^ 2 * (a ω ^ 2 / 2)| ≤ (C * P) ^ 2 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity), abs_div, abs_pow, abs_two]
        have := pow_le_pow_left₀ (abs_nonneg _) (ha' ω) 2
        exact (mul_le_mul hgs (div_le_div_of_nonneg_right this two_pos.le) (by positivity) zero_le_one).trans (by rw [one_mul])
      rw [e]
      have t1 := abs_add_le (1 + (-(g * a ω))) (g ^ 2 * (a ω ^ 2 / 2) + -(g ^ 2 * b ω))
      have t2 := abs_add_le (1 : ℝ) (-(g * a ω))
      have t3 := abs_add_le (g ^ 2 * (a ω ^ 2 / 2)) (-(g ^ 2 * b ω))
      rw [abs_neg, abs_one] at t2
      rw [abs_neg] at t3
      have hPP : P ≤ P ^ 2 := by nlinarith
      nlinarith [mul_nonneg hC hP0, mul_le_mul_of_nonneg_left hPP hC, sq_nonneg (C * P)]
    have h3 : 1 ≤ (C * (g * N ω)) ^ 3 := one_le_pow₀ h1
    have h4 : 0 ≤ (1 + C) ^ 2 * P ^ 2 := by positivity
    calc |F ω| ≤ (1 + C) ^ 2 * P ^ 2 * 1 := by rw [mul_one]; exact h2
      _ ≤ (1 + C) ^ 2 * P ^ 2 * (C * (g * N ω)) ^ 3 := mul_le_mul_of_nonneg_left h3 h4
      _ = C ^ 3 * (1 + C) ^ 2 * g ^ 3 * N ω ^ (2 * k + 3) := by rw [hP]; ring
      _ ≤ C ^ 3 * (1 + C) ^ 2 * g ^ 3 * (N ω ^ (3 * k + 3) * Real.exp (q ω)) :=
          mul_le_mul_of_nonneg_left (hpow ω _ (by omega)) (by positivity)
      _ ≤ K₁ * g ^ 3 * (N ω ^ (3 * k + 3) * Real.exp (q ω)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by have := hN0 ω; positivity)
          rw [hK₁]
          have : 0 ≤ C + 4 * C ^ 2 + 27 * C ^ 3 * Real.exp C := by positivity
          linarith

end PCMMassGap
