-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitExpect30B
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib

/-!
# Section 3, the canonical orbit: expansion of a logarithm at a fixed period

`laplace_expansion`: let `v g` and `w g` be vertices of order `g` on a probability space, restricted to a region
whose complement is reached only by large fluctuations. The integral over `λ ∈ [0, 1]` of the mean of
`v` with the weight `exp(-λ w)` has an expansion through order `g⁴`, and its coefficients are the
connected expectations `expCoef` of the coefficients of `v` and `w`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open MeasureTheory

/-! ### 1. The quotient of two expansions -/

/-- Connected parts through order three in terms of the moments. -/
lemma cardUrsell_zero (a b : ℕ → ℝ) : cardUrsell a b 0 = a 0 := by
  rw [cardUrsell]; simp

lemma cardUrsell_one (a b : ℕ → ℝ) : cardUrsell a b 1 = a 1 - a 0 * b 1 := by
  rw [cardUrsell]; simp [cardUrsell_zero]

lemma cardUrsell_two (a b : ℕ → ℝ) :
    cardUrsell a b 2 = a 2 - a 0 * b 2 - 2 * (a 1 - a 0 * b 1) * b 1 := by
  rw [cardUrsell, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.choose_zero_right, Nat.choose_one_right, cardUrsell_zero,
    cardUrsell_one]
  norm_num
  ring

lemma cardUrsell_three (a b : ℕ → ℝ) :
    cardUrsell a b 3 = a 3 - a 0 * b 3 - 3 * (a 1 - a 0 * b 1) * b 2 -
      3 * (a 2 - a 0 * b 2 - 2 * (a 1 - a 0 * b 1) * b 1) * b 1 := by
  rw [cardUrsell, Fin.sum_univ_three]
  have h32 : Nat.choose 3 2 = 3 := by decide
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.choose_zero_right, Nat.choose_one_right,
    cardUrsell_zero, cardUrsell_one, cardUrsell_two, h32]
  norm_num
  ring

/-- The product of the connected expansion with the denominator reproduces the numerator, up to terms of
order five. -/
lemma quotient_identity (g x : ℝ) (α β : ℕ → ℝ) (hβ : β 0 = 1) :
    let a : ℕ → ℝ := fun n => g ^ (n + 1) * α n
    let b : ℕ → ℝ := fun n => g ^ n * β n
    (∑ n ∈ Finset.range 4, x ^ n / n.factorial * a n) -
      (∑ n ∈ Finset.range 4, x ^ n / n.factorial * cardUrsell a b n) *
        (∑ n ∈ Finset.range 5, x ^ n / n.factorial * b n) =
    -(g ^ 5 * (
      α 0 * (x ^ 4 / 24 * β 4) +
      x * (α 1 - α 0 * β 1) * (x ^ 3 / 6 * β 3 + g * (x ^ 4 / 24 * β 4)) +
      x ^ 2 / 2 * (α 2 - α 0 * β 2 - 2 * (α 1 - α 0 * β 1) * β 1) *
        (x ^ 2 / 2 * β 2 + g * (x ^ 3 / 6 * β 3) + g ^ 2 * (x ^ 4 / 24 * β 4)) +
      x ^ 3 / 6 * (α 3 - α 0 * β 3 - 3 * (α 1 - α 0 * β 1) * β 2 -
          3 * (α 2 - α 0 * β 2 - 2 * (α 1 - α 0 * β 1) * β 1) * β 1) *
        (x * β 1 + g * (x ^ 2 / 2 * β 2) + g ^ 2 * (x ^ 3 / 6 * β 3) + g ^ 3 * (x ^ 4 / 24 * β 4)))) := by
  intro a b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cardUrsell_zero, cardUrsell_one,
    cardUrsell_two, cardUrsell_three, a, b, hβ, Nat.factorial]
  push_cast
  ring

/-- Bound of the error in `quotient_identity`. -/
lemma quotient_bound (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g x : ℝ) (α β : ℕ → ℝ), 0 ≤ g → g ≤ 1 → |x| ≤ 1 → β 0 = 1 →
      (∀ n < 4, |α n| ≤ K) → (∀ n < 5, |β n| ≤ K) →
      let a : ℕ → ℝ := fun n => g ^ (n + 1) * α n
      let b : ℕ → ℝ := fun n => g ^ n * β n
      |(∑ n ∈ Finset.range 4, x ^ n / n.factorial * a n) -
        (∑ n ∈ Finset.range 4, x ^ n / n.factorial * cardUrsell a b n) *
          (∑ n ∈ Finset.range 5, x ^ n / n.factorial * b n)| ≤ C * g ^ 5 := by
  let Q : ℝ × ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ) → ℝ := fun p =>
    p.2.2.1 0 * (p.2.1 ^ 4 / 24 * p.2.2.2 4) +
      p.2.1 * (p.2.2.1 1 - p.2.2.1 0 * p.2.2.2 1) *
        (p.2.1 ^ 3 / 6 * p.2.2.2 3 + p.1 * (p.2.1 ^ 4 / 24 * p.2.2.2 4)) +
      p.2.1 ^ 2 / 2 * (p.2.2.1 2 - p.2.2.1 0 * p.2.2.2 2 -
          2 * (p.2.2.1 1 - p.2.2.1 0 * p.2.2.2 1) * p.2.2.2 1) *
        (p.2.1 ^ 2 / 2 * p.2.2.2 2 + p.1 * (p.2.1 ^ 3 / 6 * p.2.2.2 3) +
          p.1 ^ 2 * (p.2.1 ^ 4 / 24 * p.2.2.2 4)) +
      p.2.1 ^ 3 / 6 * (p.2.2.1 3 - p.2.2.1 0 * p.2.2.2 3 -
          3 * (p.2.2.1 1 - p.2.2.1 0 * p.2.2.2 1) * p.2.2.2 2 -
          3 * (p.2.2.1 2 - p.2.2.1 0 * p.2.2.2 2 -
            2 * (p.2.2.1 1 - p.2.2.1 0 * p.2.2.2 1) * p.2.2.2 1) * p.2.2.2 1) *
        (p.2.1 * p.2.2.2 1 + p.1 * (p.2.1 ^ 2 / 2 * p.2.2.2 2) +
          p.1 ^ 2 * (p.2.1 ^ 3 / 6 * p.2.2.2 3) + p.1 ^ 3 * (p.2.1 ^ 4 / 24 * p.2.2.2 4))
  have hQ : Continuous Q := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ)) (max 1 |K|)).exists_bound_of_continuousOn
    hQ.continuousOn
  refine ⟨|C|, abs_nonneg _, fun g x α β hg hg1 hx hβ hα hβ' => ?_⟩
  intro a b
  have h := quotient_identity g x α β hβ
  rw [h, abs_neg, abs_mul, abs_of_nonneg (pow_nonneg hg 5), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hg 5)
  have hmem : ((g, x, (fun i : Fin 4 => α i), (fun i : Fin 5 => β i)) :
      ℝ × ℝ × (Fin 4 → ℝ) × (Fin 5 → ℝ)) ∈ Metric.closedBall 0 (max 1 |K|) := by
    rw [mem_closedBall_zero_iff]
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · rw [Real.norm_eq_abs, abs_of_nonneg hg]; exact hg1.trans (le_max_left _ _)
    · rw [Real.norm_eq_abs]; exact hx.trans (le_max_left _ _)
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      exact (hα i i.isLt).trans ((le_abs_self K).trans (le_max_right _ _))
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      exact (hβ' i i.isLt).trans ((le_abs_self K).trans (le_max_right _ _))
  exact (hC _ hmem).trans (le_abs_self C)

/-! ### 2. Pointwise expansion of the exponential -/

lemma abs_exp_sub_sum_le (x : ℝ) (n : ℕ) :
    |Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial| ≤ |x| ^ n * Real.exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) n
  have h1 : Complex.exp x - ∑ m ∈ Finset.range n, (x : ℂ) ^ m / m.factorial =
      ((Real.exp x - ∑ m ∈ Finset.range n, x ^ m / m.factorial : ℝ) : ℂ) := by push_cast; rfl
  rw [h1, Complex.norm_real, Complex.norm_real] at h
  exact h

set_option maxHeartbeats 400000 in
/-- The factor `v exp(-λ w)` and the weight `exp(-λ w)` on the region of small fluctuations. -/
lemma pointwise_expansion {C : ℝ} (hC : 0 ≤ C) (M : ℕ) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {g N lam v w P W q : ℝ}, 0 ≤ g → g ≤ 1 → 1 ≤ N → 0 ≤ lam → lam ≤ 1 → 0 ≤ q →
      |P| ≤ C * (g * N ^ M) → |W| ≤ C * (g * N ^ M) → |v - P| ≤ C * (g ^ 5 * N ^ M) →
      |w - W| ≤ C * (g ^ 5 * N ^ M) → |w| ≤ q + C →
      |v * Real.exp (-lam * w) - P * ∑ n ∈ Finset.range 4, (-lam) ^ n / n.factorial * W ^ n| ≤
          C₁ * g ^ 5 * (N ^ (9 * M) * Real.exp q) ∧
        |Real.exp (-lam * w) - ∑ n ∈ Finset.range 5, (-lam) ^ n / n.factorial * W ^ n| ≤
          C₁ * g ^ 5 * (N ^ (9 * M) * Real.exp q) ∧
        |v * Real.exp (-lam * w)| ≤ C₁ * (N ^ (9 * M) * Real.exp q) ∧
        Real.exp (-lam * w) ≤ C₁ * (N ^ (9 * M) * Real.exp q) := by
  set K : ℝ := 2 * (1 + 2 * C) with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  refine ⟨(2 * C) ^ 5 * Real.exp C + 8 * C * K ^ 4 + K * Real.exp C, by positivity,
    fun {g N lam v w P W q} hg hg1 hN hl hl1 hq hP hW hvP hwW hwq => ?_⟩
  have hNM : 1 ≤ N ^ M := one_le_pow₀ hN
  set T : ℝ := g * N ^ M with hT
  have hT0 : 0 ≤ T := by positivity
  have hTN : T ≤ N ^ M := mul_le_of_le_one_left (by linarith) hg1
  have hg5T : g ^ 5 * N ^ M ≤ T := mul_le_mul_of_nonneg_right
    ((pow_le_pow_of_le_one hg hg1 (by norm_num : 1 ≤ 5)).trans (by simp)) (by linarith)
  have hg5T5 : g ^ 5 * N ^ M ≤ T ^ 5 := by
    rw [hT, mul_pow]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hNM (by norm_num)) (by positivity)
  have hT5 : T ^ 5 = g ^ 5 * N ^ (5 * M) := by rw [hT, mul_pow, ← pow_mul, mul_comm M 5]
  -- sizes
  have hw : |w| ≤ 2 * C * T := by
    have h1 : |w| ≤ |w - W| + |W| := by simpa using abs_add_le (w - W) W
    nlinarith [mul_le_mul_of_nonneg_left hg5T hC]
  have hv : |v| ≤ 2 * C * T := by
    have h1 : |v| ≤ |v - P| + |P| := by simpa using abs_add_le (v - P) P
    nlinarith [mul_le_mul_of_nonneg_left hg5T hC]
  set Z : ℝ := K * N ^ M with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hK1 hNM
  have hCT : 2 * C * T ≤ Z := by
    rw [hZ]; exact mul_le_mul (by rw [hK]; linarith) hTN hT0 (by linarith)
  set x : ℝ := -lam * w with hx
  set y : ℝ := -lam * W with hy
  have hxw : |x| ≤ |w| := by
    rw [hx, abs_mul, abs_neg, abs_of_nonneg hl]; exact mul_le_of_le_one_left (abs_nonneg _) hl1
  have hyW : |y| ≤ |W| := by
    rw [hy, abs_mul, abs_neg, abs_of_nonneg hl]; exact mul_le_of_le_one_left (abs_nonneg _) hl1
  have hxZ : |x| ≤ Z := hxw.trans (hw.trans hCT)
  have hyZ : |y| ≤ Z := hyW.trans (hW.trans (by nlinarith))
  have hxy : |x - y| ≤ C * T ^ 5 := by
    have h1 : x - y = -lam * (w - W) := by rw [hx, hy]; ring
    rw [h1, abs_mul, abs_neg, abs_of_nonneg hl]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl1).trans
      (hwW.trans (mul_le_mul_of_nonneg_left hg5T5 hC))
  have hexp : Real.exp |x| ≤ Real.exp C * Real.exp q := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hq1 : 1 ≤ Real.exp q := Real.one_le_exp hq
  have hsumy : ∀ m, ∑ n ∈ Finset.range m, (-lam) ^ n / n.factorial * W ^ n =
      ∑ n ∈ Finset.range m, y ^ n / n.factorial := fun m =>
    Finset.sum_congr rfl fun n _ => by rw [hy, mul_pow]; ring
  have hfac : ∀ n : ℕ, (0 : ℝ) < n.factorial := fun n => by exact_mod_cast n.factorial_pos
  have hdiff : ∀ m : ℕ, |∑ n ∈ Finset.range (m + 1), x ^ n / n.factorial -
      ∑ n ∈ Finset.range (m + 1), y ^ n / n.factorial| ≤ C * T ^ 5 * ((m + 1) * Z ^ m) := fun m => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.range (m + 1), |x ^ n / n.factorial - y ^ n / n.factorial|
        ≤ ∑ _n ∈ Finset.range (m + 1), C * T ^ 5 * Z ^ m := Finset.sum_le_sum fun n hn => by
          rw [← sub_div, abs_div, abs_of_pos (hfac n), div_le_iff₀ (hfac n)]
          have h1 := abs_pow_sub_pow_le x y n
          have h2 : max |x| |y| ^ (n - 1) ≤ Z ^ m := (pow_le_pow_left₀ (le_max_of_le_left
            (abs_nonneg _)) (max_le hxZ hyZ) _).trans (pow_le_pow_right₀ hZ1 (by
              have := Finset.mem_range.mp hn; omega))
          have h3 : (n : ℝ) ≤ n.factorial := by exact_mod_cast n.self_le_factorial
          calc |x ^ n - y ^ n| ≤ |x - y| * n * max |x| |y| ^ (n - 1) := h1
            _ ≤ (C * T ^ 5) * n.factorial * Z ^ m :=
              mul_le_mul (mul_le_mul hxy h3 (Nat.cast_nonneg n) (by positivity)) h2
                (by positivity) (by positivity)
            _ = _ := by ring
      _ = _ := by simp; ring
  have hsum_le : ∀ m : ℕ, |∑ n ∈ Finset.range (m + 1), y ^ n / n.factorial| ≤ (m + 1) * Z ^ m :=
    fun m => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ n ∈ Finset.range (m + 1), |y ^ n / n.factorial| ≤ ∑ _n ∈ Finset.range (m + 1), Z ^ m :=
            Finset.sum_le_sum fun n hn => by
              rw [abs_div, abs_of_pos (hfac n), abs_pow]
              refine (div_le_self (by positivity) (by exact_mod_cast n.factorial_pos)).trans ?_
              exact (pow_le_pow_left₀ (abs_nonneg _) hyZ n).trans (pow_le_pow_right₀ hZ1 (by
                have := Finset.mem_range.mp hn; omega))
        _ = _ := by simp
  have hZ4 : Z ^ 4 = K ^ 4 * N ^ (4 * M) := by rw [hZ, mul_pow, ← pow_mul, mul_comm M 4]
  have hN9 : N ^ (5 * M) * N ^ (4 * M) = N ^ (9 * M) := by rw [← pow_add]; congr 1; ring
  have hN5 : N ^ (5 * M) ≤ N ^ (9 * M) := pow_le_pow_right₀ hN (by omega)
  have hZ3 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hg5 : 0 ≤ g ^ 5 := by positivity
  have hN90 : 0 ≤ N ^ (9 * M) := by positivity
  -- the two error terms, collected
  have e1 : (2 * C * T) ^ 5 * (Real.exp C * Real.exp q) ≤
      ((2 * C) ^ 5 * Real.exp C) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) := by
    have : (2 * C * T) ^ 5 = (2 * C) ^ 5 * (g ^ 5 * N ^ (5 * M)) := by rw [mul_pow, hT5]
    rw [this]
    calc _ = ((2 * C) ^ 5 * Real.exp C) * (g ^ 5 * (N ^ (5 * M) * Real.exp q)) := by ring
      _ ≤ _ := by gcongr
  have e2 : C * T ^ 5 * (8 * Z ^ 4) ≤
      (8 * C * K ^ 4) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) := by
    rw [hT5, hZ4, ← hN9]
    calc _ = (8 * C * K ^ 4) * (g ^ 5 * (N ^ (5 * M) * N ^ (4 * M))) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hg5) (by positivity)
        exact le_mul_of_one_le_right (by positivity) hq1
  have e3 : 0 ≤ (K * Real.exp C) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) := by positivity
  have hx5 : ∀ m, |x| ^ m ≤ (2 * C * T) ^ m := fun m =>
    pow_le_pow_left₀ (abs_nonneg _) (hxw.trans hw) m
  have hCT0 : 0 ≤ 2 * C * T := by positivity
  have htot : ((2 * C) ^ 5 * Real.exp C + 8 * C * K ^ 4 + K * Real.exp C) * g ^ 5 *
      (N ^ (9 * M) * Real.exp q) =
      ((2 * C) ^ 5 * Real.exp C) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) +
      (8 * C * K ^ 4) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) +
      (K * Real.exp C) * (g ^ 5 * (N ^ (9 * M) * Real.exp q)) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsumy 4]
    have h1 := abs_exp_sub_sum_le x 4
    have h2 := hdiff 3
    have h3 := hsum_le 3
    norm_num at h2 h3
    set S : ℝ := ∑ n ∈ Finset.range 4, x ^ n / n.factorial
    set S' : ℝ := ∑ n ∈ Finset.range 4, y ^ n / n.factorial
    have hsplit : v * Real.exp x - P * S' = v * (Real.exp x - S) + v * (S - S') + (v - P) * S' := by ring
    rw [hsplit]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have t1 : |v| * |Real.exp x - S| ≤ (2 * C * T) ^ 5 * (Real.exp C * Real.exp q) := by
      calc _ ≤ (2 * C * T) * ((2 * C * T) ^ 4 * (Real.exp C * Real.exp q)) :=
            mul_le_mul hv (h1.trans (mul_le_mul (hx5 4) hexp (Real.exp_pos _).le (by positivity)))
              (abs_nonneg _) hCT0
        _ = _ := by ring
    have t2 : |v| * |S - S'| ≤ C * T ^ 5 * (4 * Z ^ 4) := by
      calc _ ≤ Z * (C * T ^ 5 * (4 * Z ^ 3)) := mul_le_mul (hv.trans hCT) h2 (abs_nonneg _) (by linarith)
        _ = _ := by ring
    have t3 : |v - P| * |S'| ≤ C * T ^ 5 * (4 * Z ^ 4) := by
      calc _ ≤ (C * T ^ 5) * (4 * Z ^ 3) :=
            mul_le_mul (hvP.trans (mul_le_mul_of_nonneg_left hg5T5 hC)) h3 (abs_nonneg _) (by positivity)
        _ ≤ _ := by gcongr
    rw [htot]
    linarith
  · rw [hsumy 5]
    have h1 := abs_exp_sub_sum_le x 5
    have h2 := hdiff 4
    norm_num at h2
    set S : ℝ := ∑ n ∈ Finset.range 5, x ^ n / n.factorial
    set S' : ℝ := ∑ n ∈ Finset.range 5, y ^ n / n.factorial
    have hsplit : Real.exp x - S' = (Real.exp x - S) + (S - S') := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have t1 : |Real.exp x - S| ≤ (2 * C * T) ^ 5 * (Real.exp C * Real.exp q) :=
      h1.trans (mul_le_mul (hx5 5) hexp (Real.exp_pos _).le (by positivity))
    have t2 : |S - S'| ≤ C * T ^ 5 * (8 * Z ^ 4) := h2.trans (by
      have : 0 ≤ C * T ^ 5 * Z ^ 4 := by positivity
      linarith)
    rw [htot]
    linarith
  all_goals
    have hKe : ∀ u : ℝ, 0 ≤ u → u ≤ Z → u * Real.exp |x| ≤ (K * Real.exp C) * (N ^ (9 * M) * Real.exp q) :=
      fun u hu huZ => by
        calc u * Real.exp |x| ≤ (K * N ^ (9 * M)) * (Real.exp C * Real.exp q) := by
              refine mul_le_mul (huZ.trans ?_) hexp (Real.exp_pos _).le (by positivity)
              rw [hZ]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN (by omega)) (by linarith)
          _ = _ := by ring
    have hrest : (K * Real.exp C) * (N ^ (9 * M) * Real.exp q) ≤
        ((2 * C) ^ 5 * Real.exp C + 8 * C * K ^ 4 + K * Real.exp C) * (N ^ (9 * M) * Real.exp q) :=
      mul_le_mul_of_nonneg_right (by
        have : 0 ≤ (2 * C) ^ 5 * Real.exp C + 8 * C * K ^ 4 := by positivity
        linarith) (by positivity)
  · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_abs_self x)) (abs_nonneg _)).trans
      (hKe _ (abs_nonneg _) (hv.trans hCT))).trans hrest
  · have h1 := hKe 1 zero_le_one hZ1
    rw [one_mul] at h1
    exact ((Real.exp_le_exp.mpr (le_abs_self x)).trans h1).trans hrest

end PCMMassGap
