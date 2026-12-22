-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib

/-!
# Kotecky-Preiss expansion, part 2: two lemmas on the exponential of a series

The relation `n * s n = ∑_{i + j = n} i * k i * s j` says that the generating functions satisfy `S' = K' S`, hence
`S = exp K`.

* `kp_exp_bound`: with `≤` and terms `≥ 0`, the partial sums satisfy `∑ s ≤ exp (∑ k)`.
* `kp_exp_identity`: with `=`, an absolutely summable `k` and a finite sequence `s`, `∑ s = exp (∑ k)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- The derivative of a finite power sum. -/
lemma kp_hasDerivAt_sum (s : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ n ∈ Finset.range N, s n * y ^ n)
      (∑ n ∈ Finset.range N, s n * ((n : ℝ) * x ^ (n - 1))) x := by
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact (hasDerivAt_pow n x).const_mul (s n)

lemma kp_mul_pow_pred (n : ℕ) (x : ℝ) : x * ((n : ℝ) * x ^ (n - 1)) = (n : ℝ) * x ^ n := by
  rcases n with _ | n
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- **Exponential bound.** The coefficients `s` of a series with `S' ≤ K' S` have partial sums at most
`exp (∑ k)`. -/
theorem kp_exp_bound (k s : ℕ → ℝ) (hk : ∀ n, 0 ≤ k n) (hs : ∀ n, 0 ≤ s n) (hs0 : s 0 = 1)
    (hrec : ∀ n : ℕ, (n : ℝ) * s n ≤ ∑ p ∈ Finset.antidiagonal n, (p.1 : ℝ) * k p.1 * s p.2) (N : ℕ) :
    ∑ n ∈ Finset.range N, s n ≤ Real.exp (∑ n ∈ Finset.range N, k n) := by
  rcases N with _ | M
  · simp
  set N := M + 1 with hN
  set S : ℝ → ℝ := fun y => ∑ n ∈ Finset.range N, s n * y ^ n with hS
  set K : ℝ → ℝ := fun y => ∑ n ∈ Finset.range N, k n * y ^ n with hK
  set S' : ℝ → ℝ := fun x => ∑ n ∈ Finset.range N, s n * ((n : ℝ) * x ^ (n - 1)) with hS'
  set K' : ℝ → ℝ := fun x => ∑ n ∈ Finset.range N, k n * ((n : ℝ) * x ^ (n - 1)) with hK'
  have hdS : ∀ x, HasDerivAt S (S' x) x := kp_hasDerivAt_sum s N
  have hdK : ∀ x, HasDerivAt K (K' x) x := kp_hasDerivAt_sum k N
  have hle : ∀ x, 0 < x → S' x ≤ K' x * S x := by
    intro x hx
    refine le_of_mul_le_mul_left ?_ hx
    have h1 : x * S' x = ∑ n ∈ Finset.range N, ((n : ℝ) * s n) * x ^ n := by
      simp only [hS', Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, kp_mul_pow_pred]
      ring
    have h2 : x * K' x = ∑ n ∈ Finset.range N, ((n : ℝ) * k n) * x ^ n := by
      simp only [hK', Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_left_comm, kp_mul_pow_pred]
      ring
    rw [← mul_assoc, h1, h2]
    simp only [hS]
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have h3 : ∀ n ∈ Finset.range N, ((n : ℝ) * s n) * x ^ n ≤
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((p.1 : ℝ) * k p.1 * x ^ p.1) * (s p.2 * x ^ p.2) := by
      intro n _
      refine (mul_le_mul_of_nonneg_right (hrec n) (pow_nonneg hx.le n)).trans (le_of_eq ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
      ring
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_sigma']
    refine Finset.sum_le_sum_of_injOn (fun q : (Σ _ : ℕ, ℕ × ℕ) => q.2) ?_ ?_ ?_ ?_
    · rintro ⟨n, p⟩ hq ⟨m, q⟩ hq' heq
      simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe,
        Finset.HasAntidiagonal.mem_antidiagonal] at hq hq'
      simp only at heq
      subst heq
      obtain rfl : n = m := by omega
      rfl
    · intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨⟨n, q⟩, hq, rfl⟩ := hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hq
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro q _
      exact le_rfl
    · intro p _ _
      exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hk _)) (pow_nonneg hx.le _))
        (mul_nonneg (hs _) (pow_nonneg hx.le _))
  have hdg : ∀ x, HasDerivAt (fun y => S y * Real.exp (- K y))
      (S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x))) x := by
    intro x
    exact (hdS x).mul ((hdK x).neg.exp)
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => S y * Real.exp (- K y))
    (fun x => S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x))) (zero_lt_one' ℝ)
    (fun x _ => (hdg x).continuousAt.continuousWithinAt) (fun x _ => hdg x)
  have hneg : S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x)) ≤ 0 := by
    have : S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x)) =
        (S' x - K' x * S x) * Real.exp (- K x) := by ring
    rw [this]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle x hx.1)) (Real.exp_pos _).le
  rw [hslope] at hneg
  have hS0 : S 0 = 1 := by
    simp only [hS]
    rw [hN, Finset.sum_range_succ']
    simp [hs0]
  have hK0 : 0 ≤ K 0 := Finset.sum_nonneg fun n _ => mul_nonneg (hk n) (pow_nonneg le_rfl n)
  have hS1 : S 1 = ∑ n ∈ Finset.range N, s n := by simp [hS]
  have hK1 : K 1 = ∑ n ∈ Finset.range N, k n := by simp [hK]
  have hfin : S 1 * Real.exp (- K 1) ≤ 1 := by
    have h1 : S 1 * Real.exp (- K 1) ≤ S 0 * Real.exp (- K 0) := by
      have := hneg
      simp only [sub_zero, div_one] at this
      linarith
    refine h1.trans ?_
    rw [hS0, one_mul, Real.exp_le_one_iff]
    linarith
  rw [← hS1, ← hK1]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)] at hfin
  exact hfin

/-- The derivative of an absolutely summable power series inside the unit interval. -/
lemma kp_hasDerivAt_tsum (c : ℕ → ℝ) (hc : Summable fun n => |c n|) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ => ∑' n, c n * y ^ n) (∑' n, c n * ((n : ℝ) * x ^ (n - 1))) x := by
  obtain ⟨r, hxr, hr1⟩ := exists_between hx.2
  have hr0 : 0 < r := hx.1.trans hxr
  have hgeom : Summable fun n : ℕ => (n : ℝ) * r ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0.le])
    have h2 : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one hr0.le hr1
    refine (h1.add h2).congr fun n => ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  set B : ℝ := ∑' n, |c n| with hB
  have hcB : ∀ n, |c n| ≤ B := fun n => hc.le_tsum n fun m _ => abs_nonneg _
  refine hasDerivAt_tsum_of_isPreconnected (u := fun n : ℕ => B * ((n : ℝ) * r ^ (n - 1)))
    (g := fun n y => c n * y ^ n) (g' := fun n y => c n * ((n : ℝ) * y ^ (n - 1)))
    (t := Set.Ioo (-r) r) (y₀ := x) (hgeom.mul_left B) isOpen_Ioo isPreconnected_Ioo ?_ ?_ ?_ ?_ ?_
  · intro n y _
    exact (hasDerivAt_pow n y).const_mul (c n)
  · intro n y hy
    have hyr : |y| ≤ r := (abs_lt.2 hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
    exact mul_le_mul (hcB n) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hyr _)
      (Nat.cast_nonneg _)) (by positivity) ((abs_nonneg _).trans (hcB n))
  · exact ⟨by linarith [hx.1], hxr⟩
  · refine Summable.of_norm_bounded hc fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  · exact ⟨by linarith [hx.1], hxr⟩

/-- **Exponential identity.** If `S' = K' S` for the coefficients, `S` is a polynomial with `S 0 = 1`, and `k` is
absolutely summable with `k 0 = 0`, then `S 1 = exp (∑ k)`. -/
theorem kp_exp_identity (k s : ℕ → ℝ) (hk0 : k 0 = 0) (hk : Summable fun n => |k n|) (hs0 : s 0 = 1) (M : ℕ)
    (hsM : ∀ n, M ≤ n → s n = 0)
    (hrec : ∀ n : ℕ, (n : ℝ) * s n = ∑ p ∈ Finset.antidiagonal n, (p.1 : ℝ) * k p.1 * s p.2) :
    ∑ n ∈ Finset.range M, s n = Real.exp (∑' n, k n) := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · have := hsM 0 h.le
      rw [hs0] at this
      norm_num at this
    · exact h
  set S : ℝ → ℝ := fun y => ∑ n ∈ Finset.range M, s n * y ^ n with hS
  set K : ℝ → ℝ := fun y => ∑' n, k n * y ^ n with hK
  set S' : ℝ → ℝ := fun x => ∑ n ∈ Finset.range M, s n * ((n : ℝ) * x ^ (n - 1)) with hS'
  set K' : ℝ → ℝ := fun x => ∑' n, k n * ((n : ℝ) * x ^ (n - 1)) with hK'
  have hdS : ∀ x, HasDerivAt S (S' x) x := kp_hasDerivAt_sum s M
  have hdK : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt K (K' x) x := fun x hx => kp_hasDerivAt_tsum k hk hx
  have hcK : ContinuousOn K (Set.Icc 0 1) := by
    refine continuousOn_tsum (u := fun n => |k n|) (fun n => by fun_prop) hk ?_
    intro n x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hx.1 hx.2)
  have hcS : ContinuousOn S (Set.Icc 0 1) := fun x _ => (hdS x).continuousAt.continuousWithinAt
  have hode : ∀ x ∈ Set.Ioo (0 : ℝ) 1, S' x = K' x * S x := by
    intro x hx
    refine mul_left_cancel₀ hx.1.ne' ?_
    have h1 : x * S' x = ∑' n : ℕ, ((n : ℝ) * s n) * x ^ n := by
      rw [tsum_eq_sum (s := Finset.range M)]
      · simp only [hS', Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [mul_left_comm, kp_mul_pow_pred]
        ring
      · intro n hn
        rw [Finset.mem_range, not_lt] at hn
        rw [hsM n hn]
        ring
    have h2 : x * K' x = ∑' n : ℕ, ((n : ℝ) * k n) * x ^ n := by
      simp only [hK']
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [mul_left_comm, kp_mul_pow_pred]
      ring
    have h3 : S x = ∑' n, s n * x ^ n := by
      rw [tsum_eq_sum (s := Finset.range M)]
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      rw [hsM n hn, zero_mul]
    have hsumK : Summable fun n : ℕ => ‖((n : ℝ) * k n) * x ^ n‖ := by
      have hgeom : Summable fun n : ℕ => (n : ℝ) ^ 1 * x ^ n :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2)
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hgeom.mul_left (∑' n, |k n|))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos hx.1, Nat.abs_cast, pow_one]
      have hkn : |k n| ≤ ∑' n, |k n| := hk.le_tsum n fun m _ => abs_nonneg _
      have hpos : 0 ≤ (n : ℝ) * x ^ n := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1.le _)
      nlinarith [mul_le_mul_of_nonneg_right hkn hpos]
    have hsumS : Summable fun n => ‖s n * x ^ n‖ := by
      refine summable_of_ne_finset_zero (s := Finset.range M) fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [hsM n hn, zero_mul, norm_zero]
    rw [← mul_assoc, h1, h2, h3, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumK hsumS]
    refine tsum_congr fun n => ?_
    rw [hrec n, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    ring
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope (fun y => S y * Real.exp (- K y))
    (fun x => S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x))) (zero_lt_one' ℝ)
    (hcS.mul (hcK.neg.rexp)) (fun x hx => (hdS x).mul ((hdK x hx).neg.exp))
  have hzero : S' x * Real.exp (- K x) + S x * (Real.exp (- K x) * (- K' x)) = 0 := by
    rw [hode x hx]
    ring
  rw [hzero] at hslope
  have hS0 : S 0 = 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
    simp only [hS]
    rw [Finset.sum_range_succ']
    simp [hs0]
  have hK0 : K 0 = 0 := by
    simp only [hK]
    rw [tsum_eq_single 0]
    · simp [hk0]
    · intro n hn
      simp [hn]
  have hS1 : S 1 = ∑ n ∈ Finset.range M, s n := by simp [hS]
  have hK1 : K 1 = ∑' n, k n := by simp [hK]
  have hfin : S 1 * Real.exp (- K 1) = 1 := by
    simp only [sub_zero, div_one, hS0, hK0, neg_zero, Real.exp_zero, mul_one] at hslope
    linarith
  rw [← hS1, ← hK1]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_one_iff_eq (Real.exp_ne_zero _)] at hfin
  exact hfin

end PCMMassGap
