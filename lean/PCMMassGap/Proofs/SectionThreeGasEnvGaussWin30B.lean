-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvGaussBase30B
public import PCMMassGap.Proofs.SectionThreeGasSectorWindow30B
public import PCMMassGap.Proofs.OneResidualWindowAndProfileBound30B
import Mathlib

/-!
# Section 3, the gas of one step: the symmetrized window inverse of a matrix with decay

`v1.tex` lines 1017-1042, `[SharpO4, (5.18)-(5.21)]`. `P` is symmetric with lower bound `c` and exponential moment
`K`. Its window inverse `Π`, symmetrized to `C`, has exponential decay and is positive, and `P C - 1` has rows of
size `exp (-ρ r / 2)` for windows of radius `r`. The factor comes from the first hop outside a window.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Rows of a product. -/
lemma envq_row_mul {A : Type*} [Fintype A] {B C : Matrix A A ℝ} {b c : ℝ} (hc : 0 ≤ c)
    (hB : ∀ x, ∑ y, |B x y| ≤ b) (hC : ∀ x, ∑ y, |C x y| ≤ c) (x : A) : ∑ y, |(B * C) x y| ≤ b * c := by
  calc ∑ y, |(B * C) x y| ≤ ∑ y, ∑ z, |B x z| * |C z y| := Finset.sum_le_sum fun y _ => by
        rw [Matrix.mul_apply]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => (abs_mul _ _).le)
    _ = ∑ z, |B x z| * ∑ y, |C z y| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ z, |B x z| * c := Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hC z) (abs_nonneg _)
    _ = (∑ z, |B x z|) * c := (Finset.sum_mul _ _ _).symm
    _ ≤ b * c := mul_le_mul_of_nonneg_right (hB x) hc

lemma envq_row_add {A : Type*} [Fintype A] {B C : Matrix A A ℝ} {b c : ℝ}
    (hB : ∀ x, ∑ y, |B x y| ≤ b) (hC : ∀ x, ∑ y, |C x y| ≤ c) (x : A) : ∑ y, |(B + C) x y| ≤ b + c := by
  refine (Finset.sum_le_sum fun y _ => abs_add_le (B x y) (C x y)).trans ?_
  rw [Finset.sum_add_distrib]; exact add_le_add (hB x) (hC x)

lemma envq_row_sub {A : Type*} [Fintype A] {B C : Matrix A A ℝ} {b c : ℝ}
    (hB : ∀ x, ∑ y, |B x y| ≤ b) (hC : ∀ x, ∑ y, |C x y| ≤ c) (x : A) : ∑ y, |(B - C) x y| ≤ b + c := by
  refine (Finset.sum_le_sum fun y _ => abs_sub (B x y) (C x y)).trans ?_
  rw [Finset.sum_add_distrib]; exact add_le_add (hB x) (hC x)

/-- The size of the residual of a window inverse. -/
noncomputable def envqDelta (c K μ S r : ℝ) : ℝ := 2 / c * K * (S * Real.exp (-(secRate c K μ / 2) * r))

/-- **The symmetrized window inverse.** -/
theorem envq_abs_cov {A : Type*} [Fintype A] [inst : DecidableEq A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_nonneg : ∀ x y, 0 ≤ d x y)
    (P : Matrix A A ℝ) (hP : P.IsHermitian) {c K μ S r : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (P *ᵥ v))
    (hK : ∀ y, ∑ z, |P y z| * Real.exp (μ * d y z) ≤ K) (hS0 : 0 ≤ S)
    (hS : ∀ x, ∑ y, Real.exp (-(secRate c K μ / 2) * d x y) ≤ S) (hr : 0 ≤ r) (C : Matrix A A ℝ)
    (hC : C = (1 / 2 : ℝ) • (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ r) +
      (principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ r))ᵀ)) :
    C.IsHermitian ∧ (∀ y x, |C y x| ≤ 2 / c * Real.exp (-secRate c K μ * d y x)) ∧
      (∀ x, ∑ y, |C x y| ≤ 2 / c * S) ∧
      (∀ x, ∑ y, |(P * C - 1) x y| ≤ envqDelta c K μ S r * (1 + K * (2 / c * S))) ∧
      (envqDelta c K μ S r ≤ c / (2 * K) → ∀ v : A → ℝ, 1 / (2 * K) * ∑ x, v x ^ 2 ≤ dotProduct v (C *ᵥ v)) := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hρ := secw_rate_pos hc hK0 hμ
  obtain ⟨h1, h2, h3⟩ := sec_window d d_self d_symm d_tri d_nonneg P hP hc hK0 hμ hlo hK hS hr le_rfl
  simp only [zero_smul, add_zero] at h1 h2 h3
  set W := principalWindowInvMat P (fun x => Finset.univ.filter fun y => d x y ≤ r) with hW
  set δ := envqDelta c K μ S r with hδ
  have hδ0 : 0 ≤ δ := by unfold δ envqDelta; positivity
  set F := P * W - 1 with hF
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hP
  have hk0 : 0 ≤ 2 / c * S := by positivity
  have hsumS : ∀ x, ∑ y, 2 / c * Real.exp (-secRate c K μ * d x y) ≤ 2 / c * S := fun x => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_).trans (hS x))
      (by positivity)
    nlinarith [mul_nonneg hρ.le (d_nonneg x y)]
  have hWrow : ∀ x, ∑ y, |W x y| ≤ 2 / c * S := fun x =>
    (Finset.sum_le_sum fun y _ => h1 x y).trans (hsumS x)
  have hWcol : ∀ x, ∑ y, |Wᵀ x y| ≤ 2 / c * S := fun x =>
    (Finset.sum_le_sum fun y _ => by rw [Matrix.transpose_apply, d_symm x y]; exact h1 y x).trans (hsumS x)
  have hFrow : ∀ x, ∑ y, |F x y| ≤ δ := h2
  have hFcol : ∀ x, ∑ y, |Fᵀ x y| ≤ δ := h3
  have hProw : ∀ x, ∑ y, |P x y| ≤ K := fun x => (Finset.sum_le_sum fun y _ =>
    le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hμ.le (d_nonneg x y)))).trans (hK x)
  have hPcol : ∀ y, ∑ x, |P x y| ≤ K := fun y => by
    refine (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)).trans (hProw y)
    rw [← congrFun (congrFun hPT x) y, Matrix.transpose_apply]
  have hCent : ∀ y x, |C y x| ≤ 2 / c * Real.exp (-secRate c K μ * d y x) := fun y x => by
    have e1 : C y x = (W y x + W x y) / 2 := by
      rw [hC]; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]; ring
    have e2 := h1 y x
    have e3 := h1 x y
    rw [d_symm x y] at e3
    rw [e1, abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_add_le (W y x) (W x y)]
  have hskew : Wᵀ - W = Fᵀ * W - Wᵀ * F := by
    have e1 : (1 + F)ᵀ * W = Wᵀ * (1 + F) := by
      rw [show 1 + F = P * W by rw [hF]; abel, Matrix.transpose_mul, hPT, Matrix.mul_assoc]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add,
      Matrix.mul_one] at e1
    rw [sub_eq_sub_iff_add_eq_add, ← e1, add_comm]
  have hres : P * C - 1 = F + (1 / 2 : ℝ) • (P * (Fᵀ * W - Wᵀ * F)) := by
    rw [← hskew, hC, hF, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  refine ⟨?_, hCent, fun x => (Finset.sum_le_sum fun y _ => hCent x y).trans (hsumS x), fun x => ?_, fun hsm => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hC, Matrix.transpose_smul,
      Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  · have e1 : ∀ x, ∑ y, |(P * (Fᵀ * W - Wᵀ * F)) x y| ≤ K * (δ * (2 / c * S) + 2 / c * S * δ) :=
      envq_row_mul (by positivity) hProw (envq_row_sub (envq_row_mul hk0 hFcol hWrow) (envq_row_mul hδ0 hWcol hFrow))
    have e2 : ∀ x, ∑ y, |((1 / 2 : ℝ) • (P * (Fᵀ * W - Wᵀ * F))) x y| ≤ K * (2 / c * S) * δ := fun x => by
      have e3 : ∑ y, |((1 / 2 : ℝ) • (P * (Fᵀ * W - Wᵀ * F))) x y| = 1 / 2 * ∑ y, |(P * (Fᵀ * W - Wᵀ * F)) x y| := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      rw [e3]
      linarith [e1 x]
    rw [hres]
    refine (envq_row_add hFrow e2 x).trans (le_of_eq ?_)
    ring
  · have hhi : ∀ v : A → ℝ, dotProduct v (P *ᵥ v) ≤ K * ∑ i, v i ^ 2 := fun v =>
      (le_abs_self _).trans (schur_l2_quad_bound P K hProw hPcol v)
    have hres2 : ∀ v : A → ℝ, ∑ i, ((P * W - 1) *ᵥ v) i ^ 2 ≤ δ ^ 2 * ∑ i, v i ^ 2 := fun v => by
      rw [sq]; exact schur_l2_op_le_of_row_col_l1 _ hδ0 hδ0 hFrow hFcol v
    have h := (one_residual_symm_window_cov_and_precision_diff P W hP hc hK0 hδ0 hsm hlo hhi hres2).2.2.1
    rw [hC]; exact h

/-- **The second window inverse**, of `C + u` with windows of radius `r`. -/
theorem envq_abs_res {A : Type*} [Fintype A] [inst : DecidableEq A] (d : A → A → ℝ) (d_self : ∀ x, d x x = 0)
    (d_symm : ∀ x y, d x y = d y x) (d_tri : ∀ x y z, d x z ≤ d x y + d y z) (d_nonneg : ∀ x y, 0 ≤ d x y)
    (C : Matrix A A ℝ) (hC : C.IsHermitian) {c K μ S r u : ℝ} (hc : 0 < c) (hK0 : 0 < K) (hμ : 0 < μ)
    (hlo : ∀ v : A → ℝ, c * ∑ x, v x ^ 2 ≤ dotProduct v (C *ᵥ v))
    (hK : ∀ y, ∑ z, |C y z| * Real.exp (μ * d y z) ≤ K) (hS0 : 0 ≤ S)
    (hS : ∀ x, ∑ y, Real.exp (-(secRate c K μ / 2) * d x y) ≤ S) (hr : 0 ≤ r) (hu : 0 ≤ u) (W : Matrix A A ℝ)
    (hW : W = principalWindowInvMat (C + u • (1 : Matrix A A ℝ)) fun x => Finset.univ.filter fun y => d x y ≤ r) :
    (∀ x, ∑ y, |W x y| ≤ 2 * (1 + 1 / c) * S * (1 + u)⁻¹) ∧
      ∀ x, ∑ y, |((C + u • (1 : Matrix A A ℝ)) * W - 1) x y| ≤
        2 * (1 + 1 / c) * K * S * Real.exp (-(secRate c K μ / 2) * r) * (1 + u)⁻¹ := by
  obtain rfl : inst = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hρ := secw_rate_pos hc hK0 hμ
  obtain ⟨h1, h2, -⟩ := sec_window d d_self d_symm d_tri d_nonneg C hC hc hK0 hμ hlo hK hS hr hu
  rw [← hW] at h1 h2
  have hcu : 0 < c + u := by linarith
  have h1u : 0 < 1 + u := by linarith
  have key : 2 / (c + u) ≤ 2 * (1 + 1 / c) * (1 + u)⁻¹ := by
    rw [div_le_iff₀ hcu, mul_assoc, mul_assoc]
    have h3 : 1 ≤ (1 + 1 / c) * ((1 + u)⁻¹ * (c + u)) := by
      rw [← mul_assoc, mul_comm (1 + 1 / c), mul_assoc, ← div_eq_inv_mul, le_div_iff₀ h1u, one_mul]
      have h4 : (1 + 1 / c) * (c + u) = c + u + 1 + u / c := by field_simp; ring
      rw [h4]
      have := div_nonneg hu hc.le
      linarith
    linarith
  refine ⟨fun x => ?_, fun x => ?_⟩
  · calc ∑ y, |W x y| ≤ ∑ y, 2 / (c + u) * Real.exp (-(secRate c K μ / 2) * d x y) := by
          refine Finset.sum_le_sum fun y _ => (h1 x y).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
          nlinarith [mul_nonneg hρ.le (d_nonneg x y)]
      _ ≤ 2 / (c + u) * S := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hS x) (by positivity)
      _ ≤ 2 * (1 + 1 / c) * (1 + u)⁻¹ * S := mul_le_mul_of_nonneg_right key hS0
      _ = _ := by ring
  · refine (h2 x).trans ?_
    calc _ ≤ 2 * (1 + 1 / c) * (1 + u)⁻¹ * K * (S * Real.exp (-(secRate c K μ / 2) * r)) := by gcongr
      _ = _ := by ring

end PCMMassGap
