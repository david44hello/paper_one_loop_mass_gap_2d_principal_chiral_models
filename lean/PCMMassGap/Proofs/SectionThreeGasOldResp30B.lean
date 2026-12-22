-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldLin30B
public import PCMMassGap.Proofs.SectionThreeGasOldRespWin30B
import Mathlib

/-!
# The linear response of the prediction: the theorem

`old_lin_resp`: the linear prediction is the interpolation `P_h`, `[SharpO4, Lemma 4.1]`. The estimate is `oldl_core`, here
the constants are chosen.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Common decay rate of all errors. -/
noncomputable def oldlc {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  min (fam.m_op / L) (oldlRate fam) / 1000

lemma oldl_c_pos {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 < oldlc fam := by
  have h1 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  exact div_pos (lt_min (div_pos fam.hm_op h1) (oldl_rate_pos hL fam)) (by norm_num)

/-- Common constant of all errors. -/
noncomputable def oldlA {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  ((1 + (famKExpConst fam + Real.exp 1) * oldlG fam) * (oldlG fam * (famKExpConst fam + Real.exp 1)) * (1 + fam.C0) +
    oldlG fam * (famKExpConst fam * (1 + fam.C0)) +
    oldlG fam * (2 * opC fam ^ 2 + (opC fam + 2 * opC fam ^ 2) * opC fam)) * Real.exp (1000 * oldlc fam)

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma oldl_row_eq (w : TorusSite m → ℝ) (i : Row m 𝒟.L) :
    ∑ k, 𝒟.oldCoef m i k * w (𝒟.oldSite m i k) = 𝒟.oldlRow m w i := by
  rcases i with f | o
  · have h1 : ∑ k, 𝒟.oldCoef m (.inl f) k * w (𝒟.oldSite m (.inl f) k) =
        (∑ y, StepModel.rowWeight * 𝒟.model.kerX m f.2 y * w (blockOfFine m 𝒟.L (fineTurn m 𝒟.L f.1 y))) +
          ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
            -(StepModel.rowWeight * (𝒟.model.kerMf m f.2 p.1 * 𝒟.model.kerX' m p.1 p.2)) * w (coarseTurn m f.1 p.2) :=
      Fintype.sum_sum_type _
    rw [h1, Fintype.sum_prod_type (f := fun p : (Fin 4 × TorusSite m) × TorusSite m =>
      -(StepModel.rowWeight * (𝒟.model.kerMf m f.2 p.1 * 𝒟.model.kerX' m p.1 p.2)) * w (coarseTurn m f.1 p.2))]
    simp only [oldlRow]
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun E _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun Y _ => by ring
  · have h1 : ∑ k, 𝒟.oldCoef m (.inr o) k * w (𝒟.oldSite m (.inr o) k) =
        (∑ _y : TorusSite (m * 𝒟.L), 0 * w (coarseTurn m o.1 o.2)) + ∑ p : (Fin 4 × TorusSite m) × TorusSite m,
          -(StepModel.rowWeight * (𝒟.model.kerMc m o.2 p.1 * 𝒟.model.kerX' m p.1 p.2)) * w (coarseTurn m o.1 p.2) :=
      Fintype.sum_sum_type _
    rw [h1, Fintype.sum_prod_type (f := fun p : (Fin 4 × TorusSite m) × TorusSite m =>
      -(StepModel.rowWeight * (𝒟.model.kerMc m o.2 p.1 * 𝒟.model.kerX' m p.1 p.2)) * w (coarseTurn m o.1 p.2))]
    simp only [oldlRow, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun Y _ => by ring

lemma oldl_resp_eq (w : TorusSite m → ℝ) (x : TorusSite (m * 𝒟.L)) :
    𝒟.oldResp m w x = -∑ y, 𝒟.winCov m ∅ x y * ∑ i, 𝒟.rowMat m i y * 𝒟.oldlRow m w i := by
  unfold oldResp
  simp only [oldl_row_eq, meanCoef]
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- All errors are below one exponential. -/
lemma oldl_const (hL : 6 ≤ 𝒟.L) :
    𝒟.oldlE * (1 + 𝒟.fam.C0) + oldlG 𝒟.fam * (cutPrecErr 𝒟.fam 𝒟.R * (1 + 𝒟.fam.C0)) +
        oldlG 𝒟.fam * (𝒟.oldlGradC * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L) ≤
      oldlA 𝒟.fam * Real.exp (-(oldlc 𝒟.fam * 𝒟.R)) := by
  have hL0 : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by omega : 0 < 𝒟.L)
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  have hc := oldl_c_pos hL 𝒟.fam
  have hG := oldl_G_pos hL 𝒟.fam
  have hK := oldl_famK_nonneg 𝒟.fam
  have hC := opC_pos 𝒟.fam
  have hC0 := 𝒟.fam.hC0
  have hm := 𝒟.fam.hm_op
  set r : ℝ := (kernelRange 𝒟.R : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  have hrR : (𝒟.R : ℝ) ≤ 1000 * (r + 1) := by
    have h1 : 𝒟.R < 1000 * (kernelRange 𝒟.R + 1) := by unfold kernelRange; omega
    have h2 : (𝒟.R : ℝ) < 1000 * (((kernelRange 𝒟.R + 1 : ℕ)) : ℝ) := by exact_mod_cast h1
    push_cast at h2; linarith
  set E := Real.exp (1000 * oldlc 𝒟.fam) * Real.exp (-(oldlc 𝒟.fam * 𝒟.R)) with hE
  have hexp : ∀ a : ℝ, 1000 * oldlc 𝒟.fam ≤ a → Real.exp (-(a * r)) ≤ E := fun a ha => by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_right ha hr0
    have h2 := mul_le_mul_of_nonneg_left hrR hc.le
    linarith
  have hc1000 : 1000 * oldlc 𝒟.fam = min (𝒟.fam.m_op / 𝒟.L) (oldlRate 𝒟.fam) := by unfold oldlc; ring
  have e1 : Real.exp (-oldlRate 𝒟.fam * r) ≤ E := by
    rw [neg_mul]; exact hexp _ (hc1000.trans_le (min_le_right _ _))
  have e2 : cutTail 𝒟.fam.m_op r 𝒟.L ≤ E := by
    unfold cutTail
    rw [show 𝒟.fam.m_op * (r / 𝒟.L) = 𝒟.fam.m_op / 𝒟.L * r by ring]
    exact hexp _ (hc1000.trans_le (min_le_left _ _))
  have e3 : cutPrecErr 𝒟.fam 𝒟.R ≤ famKExpConst 𝒟.fam * E := by
    unfold cutPrecErr
    refine mul_le_mul_of_nonneg_left ?_ hK
    rw [show 𝒟.fam.m_op * (4 * (kernelRange 𝒟.R : ℝ)) = 𝒟.fam.m_op * 4 * r by rw [hr]; ring]
    refine hexp _ ((hc1000.trans_le (min_le_left _ _)).trans ((div_le_self hm.le hL1).trans ?_))
    linarith
  unfold oldlE oldlGradC oldlA
  have h1 : 0 < famKExpConst 𝒟.fam + Real.exp 1 := by positivity
  calc _ ≤ (1 + (famKExpConst 𝒟.fam + Real.exp 1) * oldlG 𝒟.fam) *
          (oldlG 𝒟.fam * (famKExpConst 𝒟.fam + Real.exp 1) * E) * (1 + 𝒟.fam.C0) +
        oldlG 𝒟.fam * (famKExpConst 𝒟.fam * E * (1 + 𝒟.fam.C0)) +
        oldlG 𝒟.fam * ((2 * opC 𝒟.fam ^ 2 + (opC 𝒟.fam + 2 * opC 𝒟.fam ^ 2) * opC 𝒟.fam) * E) := by gcongr
    _ = _ := by rw [hE]; ring

end GasData

/-- **Linear response.** The linear part of the prediction, added to the block values of `w`, is `P_h w` up to any
power of `1 / R` times `t'`. -/
theorem old_lin_resp (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) (n : ℕ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ (w : TorusSite m → ℝ) (B : ℝ), (∀ Y, |w Y| ≤ B) → ∀ x : TorusSite (m * 𝒟.L),
        |w (blockOfFine m 𝒟.L x) + 𝒟.oldResp m w x - ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y| ≤
          ((𝒟.R : ℝ) ^ n)⁻¹ * 𝒟.t' * B := by
  refine (old_facts M hM T ch K d0 σ n (fun _ fam => oldlA fam) (fun _ fam => oldlc fam)
    (fun L fam hL => oldl_c_pos hL fam) fun _ => 0).mono fun 𝒟 hF m _ _ w B hw x => ?_
  have hN := hF.nums
  have hR1 : (1 : ℝ) ≤ 𝒟.R := hN.one_le_A.trans hN.A_le_R
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw (blockOfFine m 𝒟.L x))
  have hcore := 𝒟.oldl_core m hN.six_le hN.hist hN.prec hw x
  rw [𝒟.oldl_resp_eq m w x, ← sub_eq_add_neg]
  refine hcore.trans (mul_le_mul_of_nonneg_right ((𝒟.oldl_const hN.six_le).trans ?_) hB)
  have hrate := hF.rate
  have hRn : (0 : ℝ) < (𝒟.R : ℝ) ^ n := by positivity
  rw [← div_eq_inv_mul, le_div_iff₀ hRn]
  calc oldlA 𝒟.fam * Real.exp (-(oldlc 𝒟.fam * 𝒟.R)) * (𝒟.R : ℝ) ^ n
      = oldlA 𝒟.fam * (𝒟.R : ℝ) ^ n * Real.exp (-(oldlc 𝒟.fam * 𝒟.R)) := by ring
    _ ≤ max 1 (oldlA 𝒟.fam) * (𝒟.R : ℝ) ^ n * Real.exp (-(oldlc 𝒟.fam * 𝒟.R)) := by gcongr; exact le_max_right _ _
    _ ≤ 𝒟.t' := hrate

end PCMMassGap
