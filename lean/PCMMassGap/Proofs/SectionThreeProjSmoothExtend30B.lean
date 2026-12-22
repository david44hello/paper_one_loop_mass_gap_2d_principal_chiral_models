-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Nearest points inside a tube of unique nearest points

`projs_extend`: in a finite-dimensional inner product space let every point at distance less than `ρ` from the
compact set `K` have only one nearest point in `K`. If `p` is nearest to `a` and `2 |a - p| < ρ`, then `p` is also
nearest to `a + (a - p)`.

Proof: take the point `x` of the closed ball of radius `d = |a - p|` around `a` with the largest distance `m` to
`K`, and its nearest point `P`. Moving `x` inside the ball does not increase the distance. Nearest points move
continuously, so `⟨x - P, w⟩ ≤ 0` for every direction `w` into the ball. The direction to `a + d (x - P) / m` gives
`x - a = d (x - P) / m`. So `a` is on the segment from `P` to `x`, hence `P = p` and `x = a + (a - p)`.
-/

@[expose] public section

namespace PCMMassGap

open Metric
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every point near `K` has only one nearest point. -/
def UniqueNear (K : Set V) (ρ : ℝ) : Prop :=
  ∀ x : V, (∃ q ∈ K, ‖x - q‖ < ρ) → ∀ p ∈ K, ∀ q ∈ K, (∀ r ∈ K, ‖x - p‖ ≤ ‖x - r‖) →
    (∀ r ∈ K, ‖x - q‖ ≤ ‖x - r‖) → p = q

/-- If `P` is the only nearest point of `x` and moving `x` along `w` never increases the distance to `K`, then `w` does
not point away from `P`. -/
lemma projs_direction {K : Set V} (hK : IsCompact K) {x P w : V} (hP : P ∈ K)
    (hnear : ∀ r ∈ K, ‖x - P‖ ≤ ‖x - r‖) (huniq : ∀ q ∈ K, (∀ r ∈ K, ‖x - q‖ ≤ ‖x - r‖) → q = P)
    (hmove : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ q ∈ K, ‖x + τ • w - q‖ ≤ ‖x - P‖) : ⟪x - P, w⟫ ≤ 0 := by
  by_contra hpos
  have hKc : IsCompact (K ∩ {q | ⟪x - q, w⟫ ≤ 0}) :=
    hK.inter_right (isClosed_le (by fun_prop) continuous_const)
  obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ K, ⟪x - q, w⟫ ≤ 0 → ‖x - P‖ + ε ≤ ‖x - q‖ := by
    rcases (K ∩ {q | ⟪x - q, w⟫ ≤ 0}).eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, fun q hq hq' => (Set.eq_empty_iff_forall_notMem.mp h0 q ⟨hq, hq'⟩).elim⟩
    · obtain ⟨q₀, hq₀, hmin⟩ := hKc.exists_isMinOn hne (f := fun q => ‖x - q‖) (by fun_prop)
      have h1 : ‖x - P‖ < ‖x - q₀‖ := by
        refine lt_of_le_of_ne (hnear q₀ hq₀.1) fun h => hpos ?_
        have h2 := huniq q₀ hq₀.1 fun r hr => h ▸ hnear r hr
        have h3 : ⟪x - q₀, w⟫ ≤ 0 := hq₀.2
        rwa [h2] at h3
      exact ⟨‖x - q₀‖ - ‖x - P‖, sub_pos.mpr h1, fun q hq hq' => by
        have h4 : ‖x - q₀‖ ≤ ‖x - q‖ := hmin ⟨hq, hq'⟩
        linarith⟩
  have hw : 0 < ‖w‖ + 1 := by positivity
  obtain ⟨q, hq, hle⟩ := hmove (min 1 (ε / (2 * (‖w‖ + 1)))) (lt_min one_pos (by positivity)) (min_le_left _ _)
  set τ := min 1 (ε / (2 * (‖w‖ + 1))) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (by positivity)
  have hτw : τ * ‖w‖ < ε := by
    have h1 : τ * (‖w‖ + 1) ≤ ε / 2 := by
      calc τ * (‖w‖ + 1) ≤ ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _) hw.le
        _ = ε / 2 := by field_simp
    nlinarith
  have hsum : x + τ • w - q = (x - q) + τ • w := by abel
  have h1 : ‖x - q‖ ≤ ‖x - P‖ + τ * ‖w‖ := by
    calc ‖x - q‖ = ‖(x + τ • w - q) - τ • w‖ := by congr 1; abel
      _ ≤ ‖x + τ • w - q‖ + ‖τ • w‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_smul, Real.norm_of_nonneg hτ0.le]; linarith
  have h2 : 0 < ⟪x - q, w⟫ := by
    by_contra hc
    have := hgap q hq (not_lt.mp hc)
    linarith
  have h3 : ‖x + τ • w - q‖ ^ 2 = ‖x - q‖ ^ 2 + 2 * (τ * ⟪x - q, w⟫) + ‖τ • w‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, real_inner_smul_right]
  have h4 : ‖x + τ • w - q‖ ^ 2 ≤ ‖x - P‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  have h5 : ‖x - P‖ ^ 2 ≤ ‖x - q‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnear q hq) 2
  have h6 : 0 < τ * ⟪x - q, w⟫ := mul_pos hτ0 h2
  nlinarith [sq_nonneg ‖τ • w‖]

/-- **The nearest point stays nearest up to twice the distance.** -/
theorem projs_extend [ProperSpace V] {K : Set V} (hK : IsCompact K) {ρ : ℝ} (huniq : UniqueNear K ρ) {a p : V}
    (hp : p ∈ K) (hnear : ∀ r ∈ K, ‖a - p‖ ≤ ‖a - r‖) (h2 : 2 * ‖a - p‖ < ρ) :
    ∀ r ∈ K, 2 * ‖a - p‖ ≤ ‖a + (a - p) - r‖ := by
  intro r hr
  rcases eq_or_ne a p with rfl | hap
  · simp
  set d := ‖a - p‖ with hd
  have hd0 : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hap)
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall a d).exists_isMaxOn ⟨a, mem_closedBall_self hd0.le⟩
    (f := fun y => infDist y K) (continuous_infDist_pt K).continuousOn
  have hne : K.Nonempty := ⟨p, hp⟩
  have hex : ∀ y : V, ∃ q ∈ K, infDist y K = ‖y - q‖ := fun y => by
    obtain ⟨q, hq, h⟩ := hK.exists_infDist_eq_dist hne y
    exact ⟨q, hq, by rw [h, dist_eq_norm]⟩
  have hinf : ∀ y : V, ∀ q ∈ K, infDist y K ≤ ‖y - q‖ := fun y q hq => by
    rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hq
  obtain ⟨P, hP, hm⟩ := hex x
  have hxa : ‖x - a‖ ≤ d := by rw [← dist_eq_norm]; exact mem_closedBall.mp hx
  have hPnear : ∀ q ∈ K, ‖x - P‖ ≤ ‖x - q‖ := fun q hq => hm ▸ hinf x q hq
  have hma : d ≤ ‖x - P‖ := by
    obtain ⟨q, hq, h⟩ := hex a
    have h1 : infDist a K ≤ infDist x K := hmax (mem_closedBall_self hd0.le)
    rw [h, hm] at h1
    exact (hnear q hq).trans h1
  have hxρ : ∃ q ∈ K, ‖x - q‖ < ρ := ⟨p, hp, by
    calc ‖x - p‖ = ‖(x - a) + (a - p)‖ := by congr 1; abel
      _ ≤ ‖x - a‖ + ‖a - p‖ := norm_add_le _ _
      _ < ρ := by linarith⟩
  have hdir : ∀ w : V, x + w ∈ closedBall a d → ⟪x - P, w⟫ ≤ 0 := fun w hw =>
    projs_direction hK hP hPnear (fun q hq hq' => huniq x hxρ q hq P hP hq' hPnear) fun τ h0 h1 => by
      obtain ⟨q, hq, h⟩ := hex (x + τ • w)
      refine ⟨q, hq, ?_⟩
      have h3 : x + τ • w ∈ closedBall a d := by
        have h4 := (convex_closedBall a d) hx hw (sub_nonneg.mpr h1) h0.le (by ring)
        have h5 : (1 - τ) • x + τ • (x + w) = x + τ • w := by module
        rwa [h5] at h4
      have h4 : infDist (x + τ • w) K ≤ infDist x K := hmax h3
      rwa [h, hm] at h4
  set k := ‖x - P‖ with hk
  have hk0 : 0 < k := hd0.trans_le hma
  have h3 := hdir (a + (d / k) • (x - P) - x) (by
    have h4 : x + (a + (d / k) • (x - P) - x) = a + (d / k) • (x - P) := by abel
    rw [h4, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity), ← hk]
    exact (div_mul_cancel₀ d hk0.ne').le)
  have h4 : d * k ≤ ⟪x - P, x - a⟫ := by
    have h5 : a + (d / k) • (x - P) - x = (d / k) • (x - P) - (x - a) := by abel
    rw [h5, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, ← hk] at h3
    have h6 : d / k * k ^ 2 = d * k := by field_simp
    linarith
  have h5 : x - a = (d / k) • (x - P) := by
    have h6 : ‖(x - a) - (d / k) • (x - P)‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_of_nonneg (by positivity),
        ← hk, div_mul_cancel₀ d hk0.ne']
      have h7 : d / k * (d * k) ≤ d / k * ⟪x - P, x - a⟫ := mul_le_mul_of_nonneg_left h4 (by positivity)
      have h8 : d / k * (d * k) = d ^ 2 := by field_simp
      have h9 : ‖x - a‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxa 2
      linarith
    have h7 : ‖(x - a) - (d / k) • (x - P)‖ = 0 := by
      have := le_antisymm h6 (sq_nonneg _)
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    exact sub_eq_zero.mp (norm_eq_zero.mp h7)
  have h6 : a - P = (1 - d / k) • (x - P) := by
    rw [sub_smul, one_smul, ← h5]; abel
  have hdk : d / k ≤ 1 := (div_le_one hk0).mpr hma
  have h7 : ‖a - P‖ = k - d := by
    rw [h6, norm_smul, Real.norm_of_nonneg (by linarith), ← hk, sub_mul, one_mul, div_mul_cancel₀ d hk0.ne']
  have hk2 : k ≤ 2 * d := by
    calc k ≤ ‖x - p‖ := hPnear p hp
      _ = ‖(x - a) + (a - p)‖ := by congr 1; abel
      _ ≤ ‖x - a‖ + ‖a - p‖ := norm_add_le _ _
      _ ≤ 2 * d := by linarith
  have h8 : p = P := huniq a ⟨p, hp, by linarith⟩ p hp P hP hnear fun q hq =>
    le_trans (by linarith) (hnear q hq)
  subst h8
  have h9 : k = 2 * d := by linarith [h7, hd]
  have h10 : x = a + (a - p) := by
    have h11 : d / k = 1 / 2 := by rw [h9]; field_simp
    rw [h11] at h6
    have h12 : a - p = (1 / 2 : ℝ) • (x - p) := by rw [h6]; congr 1; norm_num
    have h13 : (2 : ℝ) • (a - p) = x - p := by rw [h12, smul_smul]; norm_num
    rw [two_smul] at h13
    have h14 : x = (a - p + (a - p)) + p := by rw [h13]; abel
    rw [h14]; abel
  rw [← h10, ← h9]
  exact hPnear r hr

end PCMMassGap
