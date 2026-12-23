-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
import Mathlib

/-!
# Section 3, families with seeds: number of sites near a pattern

Each seed has at most `ell ^ 5` fine sites within `16 R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- Number of fine sites within `r R ≤ 16 R` of a pattern. -/
lemma seec_card_near {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (Pt : Finset (Seed m 𝒟.L)) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 16) :
    ((Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => 𝒟.near m Pt r {x}).card : ℝ) ≤ 𝒟.ell ^ 5 * Pt.card := by
  have hl := h.ell_big
  have hR0 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have h1 := card_nearC_le (Cp := Pt) (ρ := r * 𝒟.R) (by positivity)
  have h2 : r * 𝒟.R ≤ 16 * (2 * 𝒟.ell ^ 2) := mul_le_mul hr h.R_hi hR0 (by norm_num)
  have hL := h.L_le
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have h3 : 2 * (r * 𝒟.R) + 6 * 𝒟.L + 1 ≤ 65 * 𝒟.ell ^ 2 := by nlinarith
  have h4 : (2 * (r * 𝒟.R) + 6 * 𝒟.L + 1) ^ 2 ≤ 𝒟.ell ^ 5 := by
    calc (2 * (r * 𝒟.R) + 6 * 𝒟.L + 1) ^ 2 ≤ (65 * 𝒟.ell ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = 4225 * 𝒟.ell ^ 4 := by ring
      _ ≤ 𝒟.ell * 𝒟.ell ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  refine le_trans (le_of_eq ?_) (h1.trans ((mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans_eq (mul_comm _ _)))
  rfl

end PCMMassGap
