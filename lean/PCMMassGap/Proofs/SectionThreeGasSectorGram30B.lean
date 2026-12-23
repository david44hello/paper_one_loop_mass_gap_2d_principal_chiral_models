-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeReserveTorus30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGramRows30B
import Mathlib

/-!
# Sector identity: the Gram matrix of the numerical rows

`v1.tex` lines 1017-1035. On the exterior the quadratic `A = D* D` of the selected rows is the cut precision up to
the tails of the kernels.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- **The Gram matrix is close to the cut precision.** -/
theorem sec_gram_close (hL : 6 ≤ 𝒟.L) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)) (Pt : Finset (Seed m 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) :
    ∑ y, |𝒟.quadMat m Pt x y - if x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt then 0 else 𝒟.prec m x y| ≤
      (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := by
  have hK : 0 ≤ famKExpConst 𝒟.fam := le_trans (sq_nonneg 𝒟.fam.C_M) (le_max_right _ _)
  have hC : 0 ≤ (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L :=
    mul_nonneg (by positivity) (cutTail_pos _ _ _).le
  by_cases hx : x ∈ 𝒟.hole m Pt
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ?_)) hC
    simp [quadMat, hx]
  -- the difference before the turns are averaged
  let Δ : TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L) → ℝ := fun a b =>
    ((∑ e, 𝒟.model.kerX m e a * 𝒟.model.kerX m e b) + torusQstarQ 𝒟.L m a b) - 𝒟.prec m a b
  have hle : ∀ y, |𝒟.quadMat m Pt x y - if x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt then 0 else 𝒟.prec m x y| ≤
      1 / 8 * ∑ g : Fin 8, |Δ (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y)| := by
    intro y
    by_cases hy : y ∈ 𝒟.hole m Pt
    · have h0 : 𝒟.quadMat m Pt x y = 0 := by simp [quadMat, hy]
      rw [ite_eq_left (Or.inr hy), h0, sub_zero, abs_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · rw [ite_eq_right (by tauto), 𝒟.secg_quadMat_all m hL hr hx hy, 𝒟.secg_quadMat_eq m hL]
      have hp : 𝒟.prec m x y = 1 / 8 * ∑ g : Fin 8, 𝒟.prec m (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y) := by
        have h1 : ∀ g : Fin 8, 𝒟.prec m (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y) = 𝒟.prec m x y := fun g => by
          have h2 := vac_cutPrec_turn hL 𝒟.fam 𝒟.h m 𝒟.R g (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y)
          rw [secg_turn_back, secg_turn_back] at h2
          exact h2.symm
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [hp, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
  refine (Finset.sum_le_sum fun y _ => hle y).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hg : ∀ g : Fin 8, ∑ y, |Δ (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y)| ≤
      (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := fun g => by
    rw [(secg_back m 𝒟.L g).sum_comp fun b => |Δ (secg_back m 𝒟.L g x) b|]
    exact 𝒟.secg_turn_row m hL _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hg g) (by norm_num)).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

end GasData

end PCMMassGap
