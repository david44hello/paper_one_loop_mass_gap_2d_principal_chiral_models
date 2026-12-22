-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpBadCount30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpLoc30B
import Mathlib

/-!
# Section 3, the vacuum part: the numbers of the comparison

`vacx_cut_nums_proof`: measurability of the vertices, their number at one anchor, and elementary inequalities for large
`H'`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix NNReal
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-- Powers of `H` for the errors of the fourth moments. -/
lemma vacb_delta : ∀ᶠ H : ℝ in atTop, 128 * (H ^ (-(9 : ℝ)) * H ^ (1 / 100 : ℝ)) + 128 * H ^ (-(9 / 5 : ℝ)) *
    (H ^ (20 : ℝ) * H ^ (-(40 : ℝ)) + H ^ (-(20 : ℝ)) * H ^ (1 / 100 : ℝ)) ≤ (H ^ (-(11 / 5 : ℝ))) ^ 4 := by
  filter_upwards [eventually_const_mul_le 384 (show (-(899 / 100 : ℝ)) < -(44 / 5 : ℝ) by norm_num),
    eventually_const_mul_le 384 (show (-(109 / 5 : ℝ)) < -(44 / 5 : ℝ) by norm_num),
    eventually_const_mul_le 384 (show (-(2179 / 100 : ℝ)) < -(44 / 5 : ℝ) by norm_num), eventually_gt_atTop 0]
    with H h1 h2 h3 hH
  have e1 : H ^ (-(9 : ℝ)) * H ^ (1 / 100 : ℝ) = H ^ (-(899 / 100 : ℝ)) := by rw [← Real.rpow_add hH]; norm_num
  have e2 : H ^ (-(9 / 5 : ℝ)) * (H ^ (20 : ℝ) * H ^ (-(40 : ℝ))) = H ^ (-(109 / 5 : ℝ)) := by
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]; norm_num
  have e3 : H ^ (-(9 / 5 : ℝ)) * (H ^ (-(20 : ℝ)) * H ^ (1 / 100 : ℝ)) = H ^ (-(2179 / 100 : ℝ)) := by
    rw [← Real.rpow_add hH, ← Real.rpow_add hH]; norm_num
  have e4 : (H ^ (-(11 / 5 : ℝ))) ^ 4 = H ^ (-(44 / 5 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]; norm_num
  rw [e4, mul_assoc 128 (H ^ (-(9 / 5 : ℝ))), mul_add (H ^ (-(9 / 5 : ℝ))), e1, e2, e3]
  linarith

/-- The vertices with their cutoffs are measurable in the field. -/
lemma vacb_cutV_meas {𝒟 : VacData M σ} {β : ℝ} (hF : 𝒟.FrameOK β) (m : ℕ) [NeZero m] (V : TorusConfig M m)
    (i : StepModel.VacIdx m 𝒟.L) : Measurable (𝒟.cutV m V i) := by
  have hlist := (listsAt_exact hF.lie hF.inv (hF.nums.one_le_R'.trans hF.nums.R'_le) 𝒟.b
    (Extract.goodMask_const (M := M) 𝒟.R)).2.1
  have h1 : Measurable fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) =>
      𝒟.cutV m p.1 i p.2 := measurable_cutVertex 𝒟.model m hF.lie hF.proj 𝒟.b hlist 𝒟.R 𝒟.t i
  have h2 : Measurable (Function.uncurry fun V Z => 𝒟.cutV m V i Z) := h1
  exact h2.of_uncurry_left

/-- The numbers from the facts on the frame and four inequalities. -/
lemma vacb_cut_nums_of {𝒟 : VacData M σ} {β C₀ : ℝ} (hF : 𝒟.FrameOK β)
    (h2 : 114 * (𝒟.L : ℝ) ^ 2 * 𝒟.H' ^ (-(19 / 40 : ℝ)) ≤ 𝒟.H' ^ (-(9 / 20 : ℝ)))
    (h3 : 8 * (|C₀| * 2 ^ 48) * (𝒟.R' : ℝ) ^ 6 * 𝒟.H' ^ (-(11 / 5 : ℝ)) ≤ 𝒟.H' ^ (-(21 / 10 : ℝ)))
    (h4 : 16 * 𝒟.H' ^ (-(179 / 100 : ℝ)) ≤ 1)
    (h5 : 128 * (𝒟.H' ^ (-(9 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ)) + 128 * 𝒟.H' ^ (-(9 / 5 : ℝ)) *
      (𝒟.H' ^ (20 : ℝ) * 𝒟.H' ^ (-(40 : ℝ)) + 𝒟.H' ^ (-(20 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ)) ≤
        (𝒟.H' ^ (-(11 / 5 : ℝ))) ^ 4) : 𝒟.CutNums C₀ := by
  have hN := hF.nums
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  refine ⟨hN.one_le_H', fun m _ V i => ?_, fun m _ O => ?_, ?_, ?_, h5⟩
  · exact vacb_cutV_meas hF m V i
  · exact (mul_le_mul_of_nonneg_right (vacb_card_vertices 𝒟 m O) (Real.rpow_nonneg hH0.le _)).trans h2
  · have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
    have h6 : (1 + (𝒟.nearBall.card : ℝ)) ^ 3 ≤ 2 ^ 48 * (𝒟.R' : ℝ) ^ 6 := by
      have h7 : 1 + (𝒟.nearBall.card : ℝ) ≤ 2 ^ 16 * (𝒟.R' : ℝ) ^ 2 := by
        have := vacb_card_nearBall hN
        nlinarith
      calc _ ≤ (2 ^ 16 * (𝒟.R' : ℝ) ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) h7 3
        _ = _ := by ring
    have h8 : C₀ * (1 + (𝒟.nearBall.card : ℝ)) ^ 3 ≤ |C₀| * (2 ^ 48 * (𝒟.R' : ℝ) ^ 6) :=
      (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)).trans (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
    have h9 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hH0.le (-(11 / 5 : ℝ)))
    unfold VacData.quarter
    linarith
  · have h6 : 𝒟.H' ^ (-(9 / 5 : ℝ)) * 𝒟.H' ^ (1 / 100 : ℝ) = 𝒟.H' ^ (-(179 / 100 : ℝ)) := by
      rw [← Real.rpow_add hH0]; norm_num
    rw [mul_assoc, h6]
    exact h4

/-- The numbers hold in the regime. -/
theorem vacx_cut_nums_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) (C₀ : ℝ) :
    CoefRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.CutNums C₀ := by
  refine ⟨9600, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  filter_upwards [vacx_frame_ok hT hfr hβ Cadm hP,
    eventually_const_mul_le (114 * (fr.L : ℝ) ^ 2) (show (-(19 / 40 : ℝ)) < -(9 / 20 : ℝ) by norm_num),
    eventually_polylog_mul_le (8 * (|C₀| * 2 ^ 48)) 6 0 (show (-(11 / 5 : ℝ)) < -(21 / 10 : ℝ) by norm_num),
    eventually_const_mul_le 16 (show (-(179 / 100 : ℝ)) < 0 by norm_num), vacb_delta]
    with H' h1 h2 h3 h4 h5 h b lists lists' al ka hD V hV
  simp only [Real.rpow_zero, one_pow, mul_one] at h3 h4
  exact vacb_cut_nums_of (h1 h b lists lists' al ka hD) h2 h3 h4 h5

end PCMMassGap
