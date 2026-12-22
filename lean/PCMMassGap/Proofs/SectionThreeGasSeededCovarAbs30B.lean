-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorWindow30B
public import PCMMassGap.Proofs.OneResidualWindowAndProfileBound30B
import Mathlib

/-!
# Section 3, families with seeds: a window inverse as a quadratic form

Let `P` be the window inverse of a positive matrix `B` with exponential decay. For a vector `w` put `v = P w`. Then
`B v = w + E w` with a small residual `E`. So `w · P w = v · B v - v · E w` is at least a multiple of `|w|²`. The upper
bound is the sum of the entries of a row.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- From norms to the lower bound: `v` is the image, `e` the residual. -/
lemma seeg_lower_real {c K ε W V BV E2 q vBv vE : ℝ} (hc : 0 < c) (hK : 0 < K) (hW : 0 ≤ W) (_hV : 0 ≤ V)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hε2 : ε ≤ c / (4 * K)) (h1 : W ≤ 2 * BV + 2 * E2) (h2 : BV ≤ K ^ 2 * V)
    (h3 : E2 ≤ ε ^ 2 * W) (h4 : c * V ≤ vBv) (h5 : vE ≤ c / 2 * V + 1 / (2 * c) * E2) (h6 : q = vBv - vE) :
    c / (16 * K ^ 2) * W ≤ q := by
  have hK2 : 0 < K ^ 2 := by positivity
  have h7 : ε ^ 2 ≤ 1 / 4 := by nlinarith
  have h8 : ε ^ 2 ≤ (c / (4 * K)) ^ 2 := pow_le_pow_left₀ hε0 hε2 2
  have h9 : W / 4 ≤ K ^ 2 * V := by nlinarith [mul_le_mul_of_nonneg_right h7 hW]
  have h10 : W / (4 * K ^ 2) ≤ V := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have h11 : 1 / (2 * c) * E2 ≤ c / (32 * K ^ 2) * W := by
    calc 1 / (2 * c) * E2 ≤ 1 / (2 * c) * ((c / (4 * K)) ^ 2 * W) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right h8 hW)) (by positivity)
      _ = c / (32 * K ^ 2) * W := by field_simp; ring
  have h12 : c / 2 * (W / (4 * K ^ 2)) ≤ c / 2 * V := mul_le_mul_of_nonneg_left h10 (by positivity)
  have h13 : c / 2 * (W / (4 * K ^ 2)) = 4 * (c / (32 * K ^ 2) * W) := by field_simp; ring
  have h14 : c / (16 * K ^ 2) * W = 2 * (c / (32 * K ^ 2) * W) := by field_simp; ring
  have h15 : 0 ≤ c / (32 * K ^ 2) * W := by positivity
  linarith

/-- **A window inverse as a quadratic form.** -/
theorem seeg_window_bounds {A : Type*} [Fintype A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_nonneg : ∀ x y, 0 ≤ d x y)
    (B : Matrix A A ℝ) (hB : B.IsHermitian) {c K μ S r ε : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (B *ᵥ v))
    (hK : ∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K)
    (hS : ∀ x, ∑ y, Real.exp (-(secRate c K μ / 2) * d x y) ≤ S) (hr : 0 ≤ r)
    (hε : 2 / c * K * (S * Real.exp (-(secRate c K μ / 2) * r)) ≤ ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hε2 : ε ≤ c / (4 * K)) (w : A → ℝ) :
    c / (16 * K ^ 2) * ∑ x, w x ^ 2 ≤
        w ⬝ᵥ (principalWindowInvMat B (fun x => Finset.univ.filter fun y => d x y ≤ r) *ᵥ w) ∧
      w ⬝ᵥ (principalWindowInvMat B (fun x => Finset.univ.filter fun y => d x y ≤ r) *ᵥ w) ≤
        2 / c * S * ∑ x, w x ^ 2 := by
  have hρ := secw_rate_pos hc hK0 hμ
  have hwin := sec_window d d_self d_symm d_tri d_nonneg B hB hc hK0 hμ hlo hK hS hr le_rfl
  simp only [zero_smul, add_zero] at hwin
  set P := principalWindowInvMat B (fun x => Finset.univ.filter fun y => d x y ≤ r) with hP
  obtain ⟨hdec, hrow, hcol⟩ := hwin
  constructor
  · set v := P *ᵥ w with hv
    set E := B * P - 1 with hE
    have hBv : B *ᵥ v = w + E *ᵥ w := by
      rw [hE, Matrix.sub_mulVec, Matrix.one_mulVec, hv, Matrix.mulVec_mulVec]; abel
    have hKrow : ∀ y, ∑ z, |B y z| ≤ K := fun y => (Finset.sum_le_sum fun z _ =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hμ.le (d_nonneg y z)))).trans (hK y)
    have hKcol : ∀ z, ∑ y, |B y z| ≤ K := fun z => by
      refine (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)).trans (hKrow z)
      rw [show B y z = B z y by simpa using hB.apply z y]
    have n1 := schur_l2_op_le_of_row_col_l1 B hK0.le hK0.le hKrow hKcol v
    have n2 := schur_l2_op_le_of_row_col_l1 E hε0 hε0 (fun y => (hrow y).trans hε) (fun y => (hcol y).trans hε) w
    refine seeg_lower_real (V := ∑ x, v x ^ 2) (BV := ∑ x, (B *ᵥ v) x ^ 2) (E2 := ∑ x, (E *ᵥ w) x ^ 2)
      (vBv := v ⬝ᵥ (B *ᵥ v)) (vE := v ⬝ᵥ (E *ᵥ w)) hc hK0 (Finset.sum_nonneg fun x _ => sq_nonneg _)
      (Finset.sum_nonneg fun x _ => sq_nonneg _) hε0 hε1 hε2 ?_ (by rw [sq K]; exact n1) (by rw [sq ε]; exact n2)
      (hlo v) ?_ ?_
    · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : (B *ᵥ v) x = w x + (E *ᵥ w) x := congrFun hBv x
      rw [h1]
      nlinarith [sq_nonneg (w x + 2 * (E *ᵥ w) x)]
    · rw [dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : 0 ≤ (c * v x - (E *ᵥ w) x) ^ 2 / (2 * c) := by positivity
      have h2 : (c * v x - (E *ᵥ w) x) ^ 2 / (2 * c) =
          c / 2 * v x ^ 2 + 1 / (2 * c) * (E *ᵥ w) x ^ 2 - v x * (E *ᵥ w) x := by field_simp; ring
      linarith
    · rw [hBv, dotProduct_add, add_sub_cancel_right, dotProduct_comm]
  · have hδ : ∀ y, ∑ x, |P y x| ≤ 2 / c * S := fun y => by
      refine (Finset.sum_le_sum fun x _ => hdec y x).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun x _ => Real.exp_le_exp.mpr ?_).trans (hS y))
        (by positivity)
      nlinarith [mul_nonneg hρ.le (d_nonneg y x)]
    have hδ' : ∀ x, ∑ y, |P y x| ≤ 2 / c * S := fun x => by
      refine (Finset.sum_le_sum fun y _ => hdec y x).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_).trans (hS x))
        (by positivity)
      rw [d_symm y x]
      nlinarith [mul_nonneg hρ.le (d_nonneg x y)]
    exact (le_abs_self _).trans (schur_l2_quad_bound P _ hδ hδ' w)

end PCMMassGap
