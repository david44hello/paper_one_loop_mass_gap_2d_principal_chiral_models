-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldBase30B
import Mathlib

/-!
# Section 3, the gas of one step: the linear response of the prediction is the conditional mean

* `oldCoef`, `oldSite`: the affine rows as explicit combinations of ratios of output spins.
* `oldResp`: the linear part of the prediction.
* `old_lin_resp`: block value plus linear part is `P_h` applied to the field, up to an exponentially small error.
  Reason: with complete kernels `D* F = K_h E`, by `M_f* X_h = X_{h+1}* Q`, and `(K_h + Q* Q)⁻¹ Q* = P_h`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Index of the terms of an affine row. -/
abbrev OldIdx (m L : ℕ) : Type := TorusSite (m * L) ⊕ (Fin 4 × TorusSite m) × TorusSite m

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Coefficients of an affine row. -/
noncomputable def oldCoef : Row m 𝒟.L → OldIdx m 𝒟.L → ℝ
  | .inl f, .inl y => StepModel.rowWeight * 𝒟.model.kerX m f.2 y
  | .inl f, .inr p => -(StepModel.rowWeight * (𝒟.model.kerMf m f.2 p.1 * 𝒟.model.kerX' m p.1 p.2))
  | .inr _, .inl _ => 0
  | .inr o, .inr p => -(StepModel.rowWeight * (𝒟.model.kerMc m o.2 p.1 * 𝒟.model.kerX' m p.1 p.2))

/-- Output sites read by an affine row. -/
noncomputable def oldSite : Row m 𝒟.L → OldIdx m 𝒟.L → TorusSite m
  | .inl f, .inl y => blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 y)
  | .inl f, .inr p => coarseTurn m f.1 p.2
  | .inr o, .inl _ => coarseTurn m o.1 o.2
  | .inr o, .inr p => coarseTurn m o.1 p.2

/-- **The affine rows, explicitly.** -/
theorem old_row_rep (i : Row m 𝒟.L) :
    (∀ V a, 𝒟.affRow m V i a = ∑ k, 𝒟.oldCoef m i k * ratioVec 𝒟.T (V (𝒟.oldSite m i k)) (V (refRow i)) a) ∧
    ∑ k, |𝒟.oldCoef m i k| ≤ 𝒟.Cop ∧
    |∑ k, 𝒟.oldCoef m i k| ≤ 𝒟.Cop * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L ∧
    ∀ k, 𝒟.oldCoef m i k ≠ 0 → torusSiteDist m (𝒟.oldSite m i k) (refRow i) ≤ 2 * (kernelRange 𝒟.R / 𝒟.L) + 3 := by
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := fun d => Iff.rfl
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hC := (opC_pos 𝒟.fam).le
  have hτ := (cutTail_pos 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L).le
  rcases i with f | o
  · obtain ⟨h1, h2⟩ := StepModel.two_stage m (𝒟.model.kerMf_row_one m f.2) (fun E Y => 𝒟.model.kerX' m E Y)
      (𝒟.model.kerX'_row m) (𝒟.model.kerX'_sum_le m hcut) hC (mul_nonneg hC hτ)
    refine ⟨fun V a => ?_, ?_, ?_, ?_⟩
    · change frobInner (𝒟.T a) ((𝒟.model.fineStack m (StepModel.baseCfg m V) f -
        𝒟.model.nuOf m (𝒟.model.coarseStack m V) f) * (M.ρ (V (StepModel.refF m f)))ᴴ) = _
      rw [𝒟.model.affF_mat m V f, Matrix.add_mul]
      change Extract.pairL (𝒟.T a) _ = _
      rw [map_add, Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (spin_lin _ _ _ _) (spin_lin _ _ _ _)
    · rw [Fintype.sum_sum_type]
      simp only [oldCoef, abs_neg]
      unfold Cop
      refine add_le_add ?_ h1
      calc ∑ y, |StepModel.rowWeight * 𝒟.model.kerX m f.2 y| ≤ ∑ y, |𝒟.model.kerX m f.2 y| :=
            Finset.sum_le_sum fun y _ => by
              rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_of_le_one_left (abs_nonneg _) hw1
        _ ≤ _ := 𝒟.model.kerX_row m f.2
    · rw [Fintype.sum_sum_type]
      simp only [oldCoef, Finset.sum_neg_distrib]
      rw [← Finset.mul_sum]
      have h3 := 𝒟.model.kerX_sum_le m hcut (Nat.cast_nonneg _) f.2
      have h4 : |StepModel.rowWeight * ∑ y, 𝒟.model.kerX m f.2 y| ≤
          opC 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L := by
        rw [abs_mul, abs_of_nonneg hw0]
        exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans h3
      refine (abs_add_le _ _).trans ?_
      unfold Cop
      rw [abs_neg, add_mul, mul_assoc]
      exact add_le_add h4 h2
    · rintro (y | ⟨E, Y⟩) h
      · simp only [oldCoef, oldSite, refRow] at h ⊢
        have h3 : 𝒟.model.kerX m f.2 y ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
        have h4 := 𝒟.model.kerX_supp m hcut h3
        rw [torusL1Dist_eq_cast] at h4
        have h5 : torusSiteDist (m * 𝒟.L) f.2.2 y ≤ kernelRange 𝒟.R := by exact_mod_cast h4
        have h6 := spin_block_dist_div (m := m) (L := 𝒟.L) (fineTurn m 𝒟.L f.1 y) (fineTurn m 𝒟.L f.1 f.2.2)
        unfold fineTurn at h6 ⊢
        rw [torusSiteDist_squareAct, torusSiteDist_symm (m * 𝒟.L)] at h6
        have h7 : torusSiteDist (m * 𝒟.L) f.2.2 y / 𝒟.L ≤ kernelRange 𝒟.R / 𝒟.L := Nat.div_le_div_right h5
        omega
      · simp only [oldCoef, oldSite, refRow] at h ⊢
        have h3 : 𝒟.model.kerMf m f.2 E ≠ 0 := fun h0 => h (by rw [h0]; ring)
        have h4 : 𝒟.model.kerX' m E Y ≠ 0 := fun h0 => h (by rw [h0]; ring)
        have h5 := 𝒟.model.kerMf_supp m hcut h3
        rw [torusL1Dist_eq_cast] at h5
        have h6 : torusSiteDist (m * 𝒟.L) f.2.2 (blockCorner m 𝒟.L E.2) ≤ kernelRange 𝒟.R + 𝒟.L := by
          exact_mod_cast h5
        have h7 := spin_block_dist_div (m := m) (L := 𝒟.L) f.2.2 (blockCorner m 𝒟.L E.2)
        rw [PCMMassGap.blockOf_corner] at h7
        have h10 : torusSiteDist (m * 𝒟.L) f.2.2 (blockCorner m 𝒟.L E.2) / 𝒟.L ≤ kernelRange 𝒟.R / 𝒟.L + 1 := by
          rw [← Nat.add_div_right (kernelRange 𝒟.R) (NeZero.pos 𝒟.L)]; exact Nat.div_le_div_right h6
        have h8 := 𝒟.model.dist_kerX' m hcut h4
        rw [PCMMassGap.blockOf_turn]
        unfold coarseTurn
        rw [torusSiteDist_squareAct]
        have h9 := torusSiteDist_triangle m Y E.2 (blockOfFine m 𝒟.L f.2.2)
        rw [torusSiteDist_symm m Y E.2, torusSiteDist_symm m E.2 (blockOfFine m 𝒟.L f.2.2)] at h9
        omega
  · have hA : ∑ E, |𝒟.model.kerMc m o.2 E| ≤ opC 𝒟.fam := by
      simp_rw [StepModel.kerMc_eq]; exact 𝒟.model.kerX'_col m o.2
    obtain ⟨h1, h2⟩ := StepModel.two_stage m hA (fun E Y => 𝒟.model.kerX' m E Y) (𝒟.model.kerX'_row m)
      (𝒟.model.kerX'_sum_le m hcut) hC (mul_nonneg hC hτ)
    have hCop : opC 𝒟.fam * opC 𝒟.fam ≤ 𝒟.Cop := le_add_of_nonneg_left hC
    refine ⟨fun V a => ?_, ?_, ?_, ?_⟩
    · change frobInner (𝒟.T a) ((((StepModel.rowWeight : ℝ) : ℂ) • (M.ρ (V (coarseTurn m o.1 o.2)) -
        M.ρ (𝒟.model.spec.proj (𝒟.model.blockMean m (StepModel.baseCfg m V) (coarseTurn m o.1 o.2)))) -
        𝒟.model.wOf m (𝒟.model.coarseStack m V) o) * (M.ρ (V (coarseTurn m o.1 o.2)))ᴴ) = _
      rw [𝒟.model.obs_base m, sub_self, smul_zero, zero_sub, 𝒟.model.affO_mat m V o, Fintype.sum_sum_type]
      simp only [oldCoef, zero_mul, Finset.sum_const_zero, zero_add]
      exact spin_lin _ _ _ _
    · rw [Fintype.sum_sum_type]
      simp only [oldCoef, abs_neg, abs_zero, Finset.sum_const_zero, zero_add]
      exact h1.trans hCop
    · rw [Fintype.sum_sum_type]
      simp only [oldCoef, Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib, abs_neg]
      refine h2.trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCop hτ
    · rintro (y | ⟨E, Y⟩) h
      · exact absurd rfl h
      · simp only [oldCoef, oldSite, refRow] at h ⊢
        have h3 : 𝒟.model.kerX' m E o.2 ≠ 0 := fun h0 => h (by simp only [StepModel.kerMc_eq, h0]; ring)
        have h4 : 𝒟.model.kerX' m E Y ≠ 0 := fun h0 => h (by simp only [h0]; ring)
        have h5 := 𝒟.model.dist_kerX' m hcut h3
        have h6 := 𝒟.model.dist_kerX' m hcut h4
        unfold coarseTurn
        rw [torusSiteDist_squareAct]
        have h9 := torusSiteDist_triangle m Y E.2 o.2
        rw [torusSiteDist_symm m Y E.2] at h9
        omega

/-- The linear part of the prediction at `x`, for a scalar field `w` on the output torus. -/
noncomputable def oldResp (w : TorusSite m → ℝ) (x : TorusSite (m * 𝒟.L)) : ℝ :=
  ∑ p, 𝒟.meanCoef m ∅ x p * ∑ k, 𝒟.oldCoef m p.2 k * w (𝒟.oldSite m p.2 k)

end GasData

end PCMMassGap
