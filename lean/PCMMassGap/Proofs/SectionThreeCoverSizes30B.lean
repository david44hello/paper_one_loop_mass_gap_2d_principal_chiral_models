-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverDiffReg30B
import Mathlib

/-!
# Section 3, the cover: sizes at a high level

The radius `⌈(log H)²⌉` and all its powers are smaller than any positive power of `H`. The cap of the seeded
polymers is smaller than `H⁻¹`. These facts give all smallness conditions of the reassembly.
-/

@[expose] public section

namespace PCMMassGap

open scoped Topology
open Filter

/-- Powers of the radius are smaller than powers of `H`. -/
lemma exists_rad_pow_le (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → C * (levelRad H : ℝ) ^ n * H ^ (-a) ≤ 1 := by
  have h1 : Tendsto (fun H : ℝ => (|C| * 2 ^ n) * (Real.log H ^ ((2 * n : ℕ) : ℝ) / H ^ a)) atTop
      (𝓝 ((|C| * 2 ^ n) * 0)) :=
    ((isLittleO_log_rpow_rpow_atTop ((2 * n : ℕ) : ℝ) ha).tendsto_div_nhds_zero).const_mul _
  rw [mul_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds (zero_lt_one' ℝ))
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp h2
  refine ⟨max H₁ (Real.exp 1), fun H hH => ?_⟩
  have h3 := hH₁ H ((le_max_left _ _).trans hH)
  have hHe : Real.exp 1 ≤ H := (le_max_right _ _).trans hH
  have hH0 : 0 < H := (Real.exp_pos 1).trans_le hHe
  have hlog : 1 ≤ Real.log H := (Real.le_log_iff_exp_le hH0).mpr hHe
  have hrad : (levelRad H : ℝ) ≤ 2 * Real.log H ^ 2 := by
    have h4 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log H))).le
    have h5 : (levelRad H : ℝ) = (⌈Real.log H ^ 2⌉₊ : ℝ) := rfl
    rw [h5]; nlinarith
  have hpow : (levelRad H : ℝ) ^ n ≤ 2 ^ n * Real.log H ^ ((2 * n : ℕ) : ℝ) := by
    calc (levelRad H : ℝ) ^ n ≤ (2 * Real.log H ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hrad n
      _ = 2 ^ n * Real.log H ^ ((2 * n : ℕ) : ℝ) := by
          rw [mul_pow, ← pow_mul, Real.rpow_natCast]
  have hneg : H ^ (-a) = (H ^ a)⁻¹ := Real.rpow_neg hH0.le a
  have hpos : 0 < H ^ (-a) := Real.rpow_pos_of_pos hH0 _
  calc C * (levelRad H : ℝ) ^ n * H ^ (-a) ≤ |C| * (2 ^ n * Real.log H ^ ((2 * n : ℕ) : ℝ)) * H ^ (-a) := by
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        exact mul_le_mul (le_abs_self C) hpow (by positivity) (abs_nonneg C)
    _ = (|C| * 2 ^ n) * (Real.log H ^ ((2 * n : ℕ) : ℝ) / H ^ a) := by rw [hneg]; ring
    _ ≤ 1 := h3.le

/-- Powers of the site constant are smaller than powers of `H`. -/
lemma exists_siteConst_pow_le {C : ℝ} (hC : 0 ≤ C) (n k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → 1 ≤ levelRad H →
      C * siteConst (levelRad H) ^ n * (levelRad H : ℝ) ^ k * H ^ (-a) ≤ 1 := by
  obtain ⟨H₀, h⟩ := exists_rad_pow_le (C * 289 ^ n) (2 * n + k) ha
  refine ⟨max H₀ 1, fun H hH hR => ?_⟩
  have hH1 : (0 : ℝ) < H := by linarith [(le_max_right H₀ 1).trans hH]
  refine le_trans ?_ (h H ((le_max_left _ _).trans hH))
  have h1 : siteConst (levelRad H) ^ n ≤ (289 * (levelRad H : ℝ) ^ 2) ^ n :=
    pow_le_pow_left₀ (by linarith [one_le_siteConst (levelRad H)]) (siteConst_le hR) n
  have h2 : (0 : ℝ) < H ^ (-a) := Real.rpow_pos_of_pos hH1 _
  calc C * siteConst (levelRad H) ^ n * (levelRad H : ℝ) ^ k * H ^ (-a)
      ≤ C * (289 * (levelRad H : ℝ) ^ 2) ^ n * (levelRad H : ℝ) ^ k * H ^ (-a) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 hC) (by positivity)) h2.le
    _ = C * 289 ^ n * (levelRad H : ℝ) ^ (2 * n + k) * H ^ (-a) := by
        rw [mul_pow, ← pow_mul, pow_add]; ring

/-- The cap of the seeded polymers is at most `H⁻¹`, and four times this cap is a cap of the raw cover. -/
lemma seedCap_le {P H : ℝ} (hP : 4 ≤ P) (hH : Real.exp 3 ≤ H) :
    seedCap P H ≤ H ^ (-(1 : ℝ)) ∧ 4 * seedCap P H ≤ rawCovCap P H := by
  have hH0 : 0 < H := (Real.exp_pos 3).trans_le hH
  have hx : 3 ≤ Real.log H := (Real.le_log_iff_exp_le hH0).mpr hH
  have hx0 : 0 ≤ Real.log H := by linarith
  have hy : Real.log H ≤ (Real.log H ^ P) ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_mul hx0]
    calc Real.log H = Real.log H ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log H ^ (P * (3 / 10)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hs0 : 0 < seedCap P H := Real.exp_pos _
  constructor
  · unfold seedCap
    rw [Real.rpow_neg_one, ← Real.exp_log (inv_pos.mpr hH0), Real.log_inv]
    exact Real.exp_le_exp.mpr (by linarith)
  · unfold seedCap rawCovCap
    have h4 : (4 : ℝ) ≤ Real.exp ((1 / 2) * (Real.log H ^ P) ^ (3 / 10 : ℝ)) := by
      have h5 : (1.5 : ℝ) ≤ (1 / 2) * (Real.log H ^ P) ^ (3 / 10 : ℝ) := by linarith
      have h6 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      have h7 : Real.exp 1.5 = Real.exp (3 / 4) * Real.exp (3 / 4) := by
        rw [← Real.exp_add]; norm_num
      have h8 : (4 : ℝ) ≤ Real.exp 1.5 := by rw [h7]; nlinarith
      exact h8.trans (Real.exp_le_exp.mpr h5)
    calc 4 * Real.exp (-(Real.log H ^ P) ^ (3 / 10 : ℝ))
        ≤ Real.exp ((1 / 2) * (Real.log H ^ P) ^ (3 / 10 : ℝ)) *
          Real.exp (-(Real.log H ^ P) ^ (3 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (-((1 / 2) * (Real.log H ^ P) ^ (3 / 10 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring

lemma terminalCutoff_pos {P H : ℝ} (hH : 1 < H) : 0 < terminalCutoff P H := by
  unfold terminalCutoff
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos hH) _)

/-- **All size conditions of the reassembly hold at high levels.** -/
lemma exists_sizes : ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → 1 < H ∧ 1 ≤ levelRad H ∧ Real.exp 3 ≤ H ∧
    20000 * siteConst (levelRad H) ^ 2 * H ^ (-(1 / 4 : ℝ)) ≤ 1 ∧
    anchorConst (levelRad H) * 2 ^ 18 * 1089 * siteConst (levelRad H) ^ 3 * H ^ (-(2 / 5 : ℝ)) ≤ 1 ∧
    16 * siteConst (levelRad H) * H ^ (-(1 : ℝ)) ≤ 1 := by
  obtain ⟨H₁, hH₁1, hH₁⟩ := exists_levelRad_ge 1
  obtain ⟨H₂, hH₂⟩ := exists_siteConst_pow_le (C := 20000) (by norm_num) 2 0
    (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨H₃, hH₃⟩ := exists_siteConst_pow_le (C := 8 ^ 8 * 17 ^ 64 * 2 ^ 18 * 1089) (by norm_num) 3 64
    (show (0 : ℝ) < 2 / 5 by norm_num)
  obtain ⟨H₄, hH₄⟩ := exists_siteConst_pow_le (C := 16) (by norm_num) 1 0 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max (max H₁ H₂) (max (max H₃ H₄) (Real.exp 3)), fun H hH => ?_⟩
  have h1 : H₁ ≤ H := ((le_max_left _ _).trans (le_max_left _ _)).trans hH
  have h2 : H₂ ≤ H := ((le_max_right _ _).trans (le_max_left _ _)).trans hH
  have h3 : H₃ ≤ H := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have h4 : H₄ ≤ H := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hH
  have h5 : Real.exp 3 ≤ H := ((le_max_right _ _).trans (le_max_right _ _)).trans hH
  have hR := hH₁ H h1
  refine ⟨hH₁1.trans_le h1, hR, h5, ?_, ?_, ?_⟩
  · have h := hH₂ H h2 hR
    rwa [pow_zero, mul_one] at h
  · have h := hH₃ H h3 hR
    refine le_trans (le_of_eq ?_) h
    unfold anchorConst; rw [mul_pow]; ring
  · have h := hH₄ H h4 hR
    rwa [pow_zero, mul_one, pow_one] at h

end PCMMassGap
