-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsFamily

/-!
# Block operators, part 7: the fields of `ScalarBlockOperatorFamily`

The fields one by one, from a `RingFam` and a covariance kernel, and the family itself.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

lemma blockAvg_eq (prof : SmoothL5Profile1D) (L : ℕ) (w x : LatticeSite) : blockAvgKernel prof L w x = bk prof L (x - pos L w) := by
  change _ = blockAvgKernel prof L 0 (x - pos L w)
  simp only [blockAvgKernel, pos, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, mul_zero, zero_add, sub_zero]
  have h : ((L : ℤ) * w.1 ≤ x.1 ∧ x.1 < (L : ℤ) * w.1 + L ∧ (L : ℤ) * w.2 ≤ x.2 ∧ x.2 < (L : ℤ) * w.2 + L) ↔
      (0 ≤ x.1 - (L : ℤ) * w.1 ∧ x.1 - (L : ℤ) * w.1 < L ∧ 0 ≤ x.2 - (L : ℤ) * w.2 ∧ x.2 - (L : ℤ) * w.2 < L) := by
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  simp only [h]

lemma pow_eq_zpow (L h : ℕ) : (1 / (L : ℝ)) ^ h = (L : ℝ) ^ (-(h : ℤ)) := by
  rw [zpow_neg, zpow_natCast, one_div, inv_pow]

namespace RingFam

variable {prof : SmoothL5Profile1D} {L : ℕ} {m C c0 : ℝ} {K π : ℕ → BKer} {ell : ℕ → Matrix (Fin 2) (Fin 2) BKer}
  {n : ℕ → Matrix (Fin 4) (Fin 4) BKer} {ν : ℕ → Matrix (Fin 5) (Fin 4) BKer} (R : RingFam prof L m C c0 K π ell n ν)

include R

lemma C_nonneg : 0 ≤ C := (R.K_bd.1 0).nonneg

lemma f_KP (h : ℕ) (x y : LatticeSite) : ∑' z, K h (z - x) * π h (pos L y - z) =
    ∑' w, blockAvgKernel prof L w x * K (h + 1) (y - w) := by
  rw [tsum_mul_row, R.K_pi, ← tsum_mul_up R.hL]
  exact tsum_congr fun w => by rw [blockAvg_eq, star_apply, neg_sub]

lemma f_QP (h : ℕ) (w y : LatticeSite) : (if w = y then (1 : ℝ) else 0) - ∑' x, blockAvgKernel prof L w x * π h (pos L y - x) =
    K (h + 1) (y - w) := by
  have h1 : ∑' x, blockAvgKernel prof L w x * π h (pos L y - x) = (bk prof L * π h) (pos L y - pos L w) := by
    rw [← tsum_mul_row]; exact tsum_congr fun x => by rw [blockAvg_eq]
  rw [h1, ← R.Q_pi, sub_apply, dn_apply R.hL, pos_sub, one_apply]
  simp only [sub_eq_zero, eq_comm]

lemma f_XX (h : ℕ) (x y : LatticeSite) :
    ∑' e : Fin 4 × LatticeSite, Xk c0 (ell h) e.1 0 (x - e.2) * Xk c0 (ell h) e.1 0 (y - e.2) = K h (y - x) := by
  rw [tsum_fin_col (fun i => Xk c0 (ell h) i 0) (fun i => Xk c0 (ell h) i 0)]
  have h1 := congrArg (fun M => (M 0 0 : BKer) (y - x)) (R.XX h)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact h1

lemma f_47 (h : ℕ) (e₁ e₂ : Fin 4 × LatticeSite) :
    (∑' f : Fin 4 × LatticeSite, n h f.1 e₁.1 (pos L e₁.2 - f.2) * n h f.1 e₂.1 (pos L e₂.2 - f.2)) +
      (∑' w : LatticeSite, Xk c0 (ell (h + 1)) e₁.1 0 (w - e₁.2) * Xk c0 (ell (h + 1)) e₂.1 0 (w - e₂.2)) +
      (∑' s : Fin 5 × LatticeSite, ν h s.1 e₁.1 (e₁.2 - s.2) * ν h s.1 e₂.1 (e₂.2 - s.2)) = if e₁ = e₂ then 1 else 0 := by
  rw [tsum_fin_col (fun i => n h i e₁.1) (fun i => n h i e₂.1), tsum_fin_col (fun i => ν h i e₁.1) (fun i => ν h i e₂.1), tsum_mul_out]
  have h1 := congrArg (fun M => (M e₁.1 e₂.1 : BKer) (e₂.2 - e₁.2)) (R.e47 h)
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, add_apply, sum_apply, dn_apply R.hL,
    Fin.sum_univ_one, pos_sub] at h1
  rw [h1, Matrix.one_apply]
  obtain ⟨i, x⟩ := e₁
  obtain ⟨j, y⟩ := e₂
  by_cases hij : i = j
  · subst hij
    simp [one_apply, sub_eq_zero, eq_comm]
  · simp [hij]

lemma f_48 (h : ℕ) (e : Fin 4 × LatticeSite) (x : LatticeSite) :
    ∑' f : Fin 4 × LatticeSite, n h f.1 e.1 (pos L e.2 - f.2) * Xk c0 (ell h) f.1 0 (x - f.2) =
      ∑' w : LatticeSite, Xk c0 (ell (h + 1)) e.1 0 (w - e.2) * blockAvgKernel prof L w x := by
  rw [tsum_fin_col (fun i => n h i e.1) (fun i => Xk c0 (ell h) i 0)]
  simp only [blockAvg_eq]
  rw [tsum_up_mul R.hL]
  have h1 := congrArg (fun M => (M e.1 0 : BKer) (x - pos L e.2)) (R.e48 h)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
  rw [h1, mul_comm]

lemma f_49 (h : ℕ) (f : Fin 4 × LatticeSite) (y : LatticeSite) :
    ∑' e : Fin 4 × LatticeSite, n h f.1 e.1 (pos L e.2 - f.2) * Xk c0 (ell (h + 1)) e.1 0 (y - e.2) =
      ∑' x : LatticeSite, Xk c0 (ell h) f.1 0 (x - f.2) * π h (pos L y - x) := by
  rw [tsum_fin_up R.hL (fun i => Xk c0 (ell (h + 1)) i 0) (fun i => n h f.1 i), tsum_mul_row]
  have h1 := congrArg (fun M => (M f.1 0 : BKer) (pos L y - f.2)) (R.e49 h)
  simp only [Matrix.mul_apply, sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at h1
  rw [h1, mul_comm]

lemma f_410 (h : ℕ) (s : Fin 5 × LatticeSite) (y : LatticeSite) :
    ∑' e : Fin 4 × LatticeSite, ν h s.1 e.1 (e.2 - s.2) * Xk c0 (ell (h + 1)) e.1 0 (y - e.2) = 0 := by
  rw [tsum_fin_row (fun i => ν h s.1 i) (fun i => Xk c0 (ell (h + 1)) i 0)]
  have h1 := congrArg (fun M => (M s.1 0 : BKer) (y - s.2)) (R.e410 h)
  simp only [Matrix.mul_apply, sum_apply, Matrix.zero_apply, zero_apply] at h1
  exact h1

/-! ### Bounds -/

lemma half_le : m / 2 ≤ m := by linarith [R.hm]

lemma cM_le {B : ℝ} (hB : B ≤ C) : B ≤ 5 * (C * rowC m) := by
  have h1 := one_le_rowC R.hm
  have h2 := R.C_nonneg
  nlinarith

lemma row_le (k : ℕ) (hk : k ≤ 5) {B : ℝ} (hB : B ≤ C * rowC m) : (k : ℝ) * B ≤ 5 * (C * rowC m) := by
  have h1 := one_le_rowC R.hm
  have h2 := R.C_nonneg
  have h3 : 0 ≤ C * rowC m := by positivity
  have h4 : (k : ℝ) ≤ 5 := by exact_mod_cast hk
  calc (k : ℝ) * B ≤ k * (C * rowC m) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg k)
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 h3

lemma const_le : C ≤ C * rowC m := le_mul_of_one_le_right R.C_nonneg (one_le_rowC R.hm)

lemma P_rows (h : ℕ) :
    (∀ x : LatticeSite, ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |π h (pos L y - x)| * Real.exp (m / 2 * siteDistToCoarse L x y) ≤ C * rowC m) ∧
    (∀ x : LatticeSite, ∀ δ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |π h (pos L y - (x.1 + δ.1, x.2 + δ.2)) - π h (pos L y - x)| *
        Real.exp (m / 2 * siteDistToCoarse L x y) ≤ C * rowC m / (L : ℝ)) ∧
    (∀ x : LatticeSite, ∀ δ₁ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite),
      ∀ δ₂ ∈ ({(1, 0), (0, 1)} : Finset LatticeSite), ∀ S : Finset LatticeSite,
      ∑ y ∈ S, |(π h (pos L y - (x.1 + δ₁.1 + δ₂.1, x.2 + δ₁.2 + δ₂.2)) - π h (pos L y - (x.1 + δ₁.1, x.2 + δ₁.2))) -
                (π h (pos L y - (x.1 + δ₂.1, x.2 + δ₂.2)) - π h (pos L y - x))| *
        Real.exp (m / 2 * siteDistToCoarse L x y) ≤ C * rowC m / (L : ℝ) ^ 2) := by
  have h0 := R.pi_sm.1 h
  refine ⟨fun x S => ?_, fun x δ hδ S => ?_, fun x δ₁ hδ₁ δ₂ hδ₂ S => ?_⟩
  · exact (coarse_sum R.hL R.hm h0.pt x S).trans (le_of_eq (by simp))
  · obtain ⟨k, rfl⟩ := mem_steps hδ
    simp only [shift_one]
    exact (coarse_sum R.hL R.hm (h0.pt_one k) x S).trans (le_of_eq (by rw [zero_add, pow_one]; ring))
  · obtain ⟨k, rfl⟩ := mem_steps hδ₁
    obtain ⟨l, rfl⟩ := mem_steps hδ₂
    simp only [shift_two]
    exact (coarse_sum R.hL R.hm (h0.pt_two k l) x S).trans (le_of_eq (by rw [zero_add, one_div, inv_pow]; ring))

lemma hist_P (h h' : ℕ) (hh : h ≤ h') (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, |π h' (pos L y - x) - π h (pos L y - x)| * Real.exp (m / 2 * siteDistToCoarse L x y) ≤
      5 * (C * rowC m) * (L : ℝ) ^ (-(h : ℤ)) := by
  simp only [← sub_apply]
  refine (coarse_sum R.hL R.hm (R.pi_sm.2 h h' hh).pt x S).trans ?_
  rw [pow_zero, mul_one, ← pow_eq_zpow]
  have h1 := R.row_le 1 (by norm_num) (le_refl (C * rowC m))
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / (L : ℝ)) ^ h by positivity)
  refine le_trans (le_of_eq ?_) h2
  push_cast; ring

lemma row_n {s : ℕ} {B : ℝ} {f : Fin 4 → BKer} (hf : ∀ i, Pt (m / L) (B * (1 / (L : ℝ)) ^ s) (f i)) (hB : B ≤ C)
    (x : LatticeSite) (S : Finset (Fin 4 × LatticeSite)) :
    ∑ e ∈ S, |f e.1 (pos L e.2 - x)| * Real.exp (m / 2 * siteDistToCoarse L x e.2) ≤ 5 * (C * rowC m) / (L : ℝ) ^ s := by
  have hr := one_le_rowC R.hm
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero R.hL
  refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' => coarse_sum R.hL R.hm (hf i) x S') S).trans ?_
  have h1 := R.row_le 4 (by norm_num) (mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ rowC m))
  have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / (L : ℝ)) ^ s by positivity)
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · push_cast; ring
  · rw [one_div, inv_pow, div_eq_mul_inv]

lemma col_n {B : ℝ} {f : Fin 4 → BKer} (hf : ∀ i, Pt (m / L) (B * (1 / (L : ℝ)) ^ 1) (f i)) (hB : B ≤ C)
    (y : LatticeSite) (S : Finset (Fin 4 × LatticeSite)) :
    ∑ e ∈ S, |f e.1 (pos L y - e.2)| * Real.exp (m / 2 * siteDistToCoarse L e.2 y) ≤ 5 * (C * rowC m) * L := by
  have hr := one_le_rowC R.hm
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero R.hL
  refine (sum_fin_prod_le (fun _ => by positivity) (fun i S' => fine_sum R.hL R.hm (hf i) y S') S).trans ?_
  have h1 := R.row_le 4 (by norm_num) (mul_le_mul_of_nonneg_right hB (by linarith : 0 ≤ rowC m))
  have h2 := mul_le_mul_of_nonneg_right h1 hL0.le
  refine le_trans (le_of_eq ?_) h2
  push_cast; field_simp

lemma hist_scale {A B : ℝ} (h : ℕ) (hAB : A ≤ B) : A * (1 / (L : ℝ)) ^ h ≤ B * (1 / (L : ℝ)) ^ h :=
  mul_le_mul_of_nonneg_right hAB (by have := R.hm; positivity)

end RingFam

end BKer

end PCMMassGap
