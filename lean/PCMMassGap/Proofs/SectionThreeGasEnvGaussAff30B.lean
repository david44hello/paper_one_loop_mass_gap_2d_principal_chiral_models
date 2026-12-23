-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussJet30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsMean30B
import Mathlib

/-!
# Section 3, the gas of one step: the gradient of the rows

`v1.tex` lines 1050-1060. The normal equation of the window problem, and the size and the derivatives of the
gradient at angle zero.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-! ### 1. The normal equation -/

/-- The linear parts of the rows are the matrix `rowMat`. -/
lemma envq_linRow_eq (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (i : Row m 𝒟.L) (a : Fin M.dim) :
    𝒟.linRow m ξ i a = ∑ y, 𝒟.rowMat m i y * ξ y a := by
  rcases i with f | o
  · change StepModel.rowWeight * ∑ y, 𝒟.model.kerX m f.2 y * ξ (fineTurn m 𝒟.L f.1 y) a =
      ∑ y, (StepModel.rowWeight * ∑ y' : TorusSite (m * 𝒟.L),
        if fineTurn m 𝒟.L f.1 y' = y then 𝒟.model.kerX m f.2 y' else 0) * ξ y a
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp
  · change -(StepModel.rowWeight * ∑ x, torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x * ξ x a) =
      ∑ y, -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y) * ξ y a
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring

lemma envq_mean_eq (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (y : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    𝒟.mean m Pt V u y a = -∑ z, 𝒟.winCov m Pt y z * 𝒟.envqGrad m Pt V u z a := rfl

lemma envq_winCov_hole {Pt : Finset (Seed m 𝒟.L)} {y : TorusSite (m * 𝒟.L)} (hy : y ∈ 𝒟.hole m Pt)
    (z : TorusSite (m * 𝒟.L)) : 𝒟.winCov m Pt y z = 0 := by
  have h1 : y ∉ holeExteriorSites m 𝒟.L (𝒟.hole m Pt) := by simp [holeExteriorSites, hy]
  unfold winCov extend
  simp only [Matrix.of_apply]
  rw [dite_eq_right h1]

/-- **Normal equation.** The gradient of the rows at the prediction is `-(A C_s - 1)` times the gradient at angle
zero. -/
theorem envq_normal_eq (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) (a : Fin M.dim) :
    𝒟.gradRow m (𝒟.statRow m Pt V u) x a = -∑ z, 𝒟.envqE m Pt x z * 𝒟.envqGrad m Pt V u z a := by
  have h1 : 𝒟.gradRow m (𝒟.statRow m Pt V u) x a = 𝒟.envqGrad m Pt V u x a +
      ∑ y, 𝒟.quadMat m Pt x y * 𝒟.mean m Pt V u y a := by
    unfold envqGrad gradRow
    have h2 : ∀ y, 𝒟.quadMat m Pt x y * 𝒟.mean m Pt V u y a =
        ∑ i, (if 𝒟.selRow m Pt i then 𝒟.rowMat m i x * 𝒟.rowMat m i y else 0) * 𝒟.mean m Pt V u y a := fun y => by
      rw [← Finset.sum_mul]
      by_cases hy : y ∈ 𝒟.hole m Pt
      · rw [𝒟.envq_mean_eq m, Finset.sum_eq_zero fun z _ => by rw [𝒟.envq_winCov_hole m hy, zero_mul], neg_zero,
          mul_zero, mul_zero]
      · unfold quadMat
        rw [Matrix.of_apply, ite_eq_right (by tauto)]
    simp_rw [h2]
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold statRow
    by_cases hs : 𝒟.selRow m Pt i
    · simp only [hs, ite_true]
      rw [𝒟.envq_linRow_eq m (𝒟.mean m Pt V u), mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun y _ => by ring
    · simp only [hs, ite_false]
      simp
  have h3 : ∑ y, 𝒟.quadMat m Pt x y * 𝒟.mean m Pt V u y a =
      -∑ z, (𝒟.quadMat m Pt * 𝒟.winCov m Pt) x z * 𝒟.envqGrad m Pt V u z a := by
    simp_rw [𝒟.envq_mean_eq m, Matrix.mul_apply, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => by ring)
  have h4 : ∑ z, 𝒟.extId m Pt x z * 𝒟.envqGrad m Pt V u z a = 𝒟.envqGrad m Pt V u x a := by
    rw [Finset.sum_eq_single x (fun z _ hz => by
      unfold extId; rw [Matrix.diagonal_apply_ne _ (Ne.symm hz), zero_mul]) fun h => absurd (Finset.mem_univ x) h]
    unfold extId
    rw [Matrix.diagonal_apply_eq, ite_eq_right hx, one_mul]
  rw [h1, h3]
  unfold envqE
  simp_rw [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h4]; ring

/-! ### 2. Rows near a site -/

/-- A row that reads a site sits close to its block. -/
lemma envq_row_near (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {z : TorusSite (m * 𝒟.L)} (h : 𝒟.rowMat m i z ≠ 0) :
    torusSiteDist m (blockOfFine m 𝒟.L z) (refRow i) ≤ kernelRange 𝒟.R := by
  rcases i with f | o
  · have h1 := 𝒟.rowMat_fine m (f := f) (y := z)
    split_ifs at h1 with h2
    · exact spin_block_dist _ _ _ h2
    · exact absurd (abs_nonpos_iff.mp h1) h
  · have h1 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) z
    split_ifs at h1 with h2
    · change torusSiteDist m (blockOfFine m 𝒟.L z) (coarseTurn m o.1 o.2) ≤ _
      rw [h2, torusSiteDist_self]; exact Nat.zero_le _
    · refine absurd ?_ h
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) z) = 0
      rw [abs_nonpos_iff.mp h1]; ring

/-- A selected row reads no output bond that is a seed. -/
lemma envq_sel_bond {Pt : Finset (Seed m 𝒟.L)} {i : Row m 𝒟.L} (hs : 𝒟.selRow m Pt i)
    (hR : 100000 * (𝒟.L : ℝ) ≤ 𝒟.R) {z : TorusSite m} (d : Bool)
    (hz : torusSiteDist m z (refRow i) ≤ 2 * (kernelRange 𝒟.R / 𝒟.L) + 3) :
    (.inr (.inr (z, d)) : Seed m 𝒟.L) ∉ Pt := by
  intro hmem
  obtain ⟨x, hx⟩ := 𝒟.exists_rowCell m i
  refine hs _ hmem ⟨x, hx, blockCorner m 𝒟.L z, ?_, ?_⟩
  · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
    exact PCMMassGap.blockOf_corner (m := m) (L := 𝒟.L) z
  · have h1 := torusL1Dist_corner (m := m) (L := 𝒟.L) x
    rw [𝒟.block_rowCell m hx] at h1
    have h2 := torusL1Dist_corner_corner (m := m) (L := 𝒟.L) (refRow i) z
    have h3 := torusL1Dist_tri (m * 𝒟.L) x (blockCorner m 𝒟.L (refRow i)) (blockCorner m 𝒟.L z)
    have h4 : torusL1Dist m (refRow i) z ≤ 2 * ((kernelRange 𝒟.R : ℝ) / 𝒟.L) + 3 := by
      rw [torusL1Dist_eq_cast, torusSiteDist_symm]
      have h5 : ((kernelRange 𝒟.R / 𝒟.L : ℕ) : ℝ) ≤ (kernelRange 𝒟.R : ℝ) / 𝒟.L := Nat.cast_div_le
      have h6 : (torusSiteDist m z (refRow i) : ℝ) ≤ 2 * ((kernelRange 𝒟.R / 𝒟.L : ℕ) : ℝ) + 3 := by
        exact_mod_cast hz
      linarith
    have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast NeZero.pos 𝒟.L
    have h7 : (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R / 1000 := by
      have : 𝒟.R / 1000 * 1000 ≤ 𝒟.R := Nat.div_mul_le_self _ _
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast this
    have h8 : 𝒟.L * torusL1Dist m (refRow i) z ≤ 2 * (kernelRange 𝒟.R : ℝ) + 3 * 𝒟.L := by
      calc _ ≤ 𝒟.L * (2 * ((kernelRange 𝒟.R : ℝ) / 𝒟.L) + 3) := mul_le_mul_of_nonneg_left h4 hL0.le
        _ = _ := by field_simp
    have hR0 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
    linarith

/-- The frozen angles are at most `R t`. -/
lemma envq_holeAngle_le (hR : 0 < (𝒟.R : ℝ)) (ht : 0 < 𝒟.t) (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    |𝒟.holeAngle m Pt V u x a| ≤ 𝒟.R * 𝒟.t := by
  have hρ : 0 ≤ (𝒟.R : ℝ) * 𝒟.t := by positivity
  unfold holeAngle
  split_ifs
  swap
  · rwa [abs_zero]
  unfold frzAngle
  split_ifs
  swap
  · rwa [abs_zero]
  set ψ := 𝒟.chart.psi (u x * (V (blockOfFine m 𝒟.L x))⁻¹)
  unfold StepModel.angleCut
  by_cases hbig : 2 - (∑ a, ψ a ^ 2) / (𝒟.R * 𝒟.t / 2) ^ 2 ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos hbig, zero_mul, abs_zero]; exact hρ
  · push Not at hbig
    have h1 : ∑ a, ψ a ^ 2 ≤ (𝒟.R * 𝒟.t) ^ 2 := by
      have h2 : 0 < ((𝒟.R : ℝ) * 𝒟.t / 2) ^ 2 := by positivity
      rw [sub_pos, div_lt_iff₀ h2] at hbig
      nlinarith [sq_nonneg ((𝒟.R : ℝ) * 𝒟.t)]
    have h2 : |ψ a| ≤ 𝒟.R * 𝒟.t := by
      refine abs_le_of_sq_le_sq ((Finset.single_le_sum (f := fun a => ψ a ^ 2) (fun a _ => sq_nonneg _)
        (Finset.mem_univ a)).trans h1) hρ
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans h2

end GasData

end PCMMassGap
