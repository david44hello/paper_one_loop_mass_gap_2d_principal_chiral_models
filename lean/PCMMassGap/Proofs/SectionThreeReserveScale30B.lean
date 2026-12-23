-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeRows30B
import Mathlib

/-!
# Section 3, the core reserve: the relations between the scales for large `H`

With `x = log H` the cutoff is `t = exp(-x/2) x^P`, the radius `R` is about `x²`, and the intermediate chord
length is `T = exp(-0.49 x)`. The lemmas below compare powers of these numbers for large `x`.
-/

@[expose] public section

namespace PCMMassGap

open Filter Topology

/-- The cutoff `t` as a function of `x = log H`. -/
noncomputable def cutX (P x : ℝ) : ℝ := Real.exp (-(x / 2)) * x ^ P

/-- The radius `R` as a function of `x = log H`. -/
noncomputable def radX (x : ℝ) : ℕ := ⌈x ^ 2⌉₊

/-- The intermediate length `T`. -/
noncomputable def midX (x : ℝ) : ℝ := Real.exp (-(0.49 * x))

lemma terminalCutoff_eq {P H : ℝ} (hH : 0 < H) : terminalCutoff P H = cutX P (Real.log H) := by
  unfold terminalCutoff cutX
  rw [Real.rpow_def_of_pos hH]
  congr 2; ring

lemma levelRad_eq (H : ℝ) : levelRad H = radX (Real.log H) := rfl

lemma cutX_pos {P x : ℝ} (hx : 0 < x) : 0 < cutX P x := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx P)

lemma le_radX (x : ℝ) : x ^ 2 ≤ radX x := Nat.le_ceil _

lemma radX_le {x : ℝ} (hx : 1 ≤ x) : (radX x : ℝ) ≤ 2 * x ^ 2 := by
  have h1 := Nat.ceil_lt_add_one (sq_nonneg x)
  have h2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  unfold radX; linarith

lemma eventually_power_exp (s : ℝ) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (x ^ s * Real.exp (-b * x)) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s b hb).const_mul C
  rw [mul_zero] at h
  exact (h.eventually_lt_const zero_lt_one).mono fun _ hx => hx.le

/-- Any power of `R` times `t` is small. -/
lemma eventually_rad_cut (P C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * ((radX x : ℝ) ^ 4 * cutX P x) ≤ 1 := by
  filter_upwards [eventually_power_exp (8 + P) (b := 1 / 2) (by norm_num) (16 * C), eventually_ge_atTop 1]
    with x hx h1
  have hx0 : 0 < x := by linarith
  refine le_trans ?_ hx
  have h2 : (radX x : ℝ) ^ 4 ≤ 16 * x ^ 8 := by
    calc (radX x : ℝ) ^ 4 ≤ (2 * x ^ 2) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 4
      _ = 16 * x ^ 8 := by ring
  have h3 : x ^ (8 + P) = x ^ 8 * x ^ P := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast x 8
  calc C * ((radX x : ℝ) ^ 4 * cutX P x) ≤ C * (16 * x ^ 8 * cutX P x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (cutX_pos hx0).le) hC
    _ = 16 * C * (x ^ (8 + P) * Real.exp (-(1 / 2) * x)) := by
        rw [h3]; unfold cutX
        rw [show -(x / 2) = -(1 / 2) * x by ring]; ring

/-- `R² T²` is small against `t`. -/
lemma eventually_rad_mid (P C : ℝ) (hP : 0 ≤ P) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, C * ((radX x : ℝ) ^ 2 * midX x ^ 2) ≤ cutX P x := by
  filter_upwards [eventually_power_exp 4 (b := 0.48) (by norm_num) (4 * C), eventually_ge_atTop 1] with x hx h1
  have hx0 : 0 < x := by linarith
  have h2 : (radX x : ℝ) ^ 2 ≤ 4 * x ^ 4 := by
    calc (radX x : ℝ) ^ 2 ≤ (2 * x ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 2
      _ = 4 * x ^ 4 := by ring
  have h3 : x ^ (4 : ℝ) = x ^ 4 := by exact_mod_cast Real.rpow_natCast x 4
  have h4 : midX x ^ 2 = Real.exp (-0.48 * x) * Real.exp (-(x / 2)) := by
    unfold midX; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have h5 : 1 ≤ x ^ P := Real.one_le_rpow h1 hP
  rw [h3] at hx
  calc C * ((radX x : ℝ) ^ 2 * midX x ^ 2) ≤ C * (4 * x ^ 4 * midX x ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hC
    _ = 4 * C * (x ^ 4 * Real.exp (-0.48 * x)) * Real.exp (-(x / 2)) := by rw [h4]; ring
    _ ≤ 1 * Real.exp (-(x / 2)) := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ ≤ cutX P x := by
        unfold cutX
        rw [one_mul]; exact le_mul_of_one_le_right (Real.exp_pos _).le h5

/-- `R² exp(-c x²)` is small against `t²`. -/
lemma eventually_rad_tail (P C : ℝ) {c : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * ((radX x : ℝ) ^ 2 * Real.exp (-(c * x ^ 2))) ≤ cutX P x ^ 2 := by
  filter_upwards [eventually_power_exp 4 (b := 1) one_pos (4 * C), eventually_ge_atTop 1,
    eventually_ge_atTop (2 / c)] with x hx h1 hxc
  have hx0 : 0 < x := by linarith
  have h2 : (radX x : ℝ) ^ 2 ≤ 4 * x ^ 4 := by
    calc (radX x : ℝ) ^ 2 ≤ (2 * x ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (radX_le h1) 2
      _ = 4 * x ^ 4 := by ring
  have h3 : x ^ (4 : ℝ) = x ^ 4 := by exact_mod_cast Real.rpow_natCast x 4
  have h4 : Real.exp (-(c * x ^ 2)) ≤ Real.exp (-1 * x) * Real.exp (-(x / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h5 : 2 ≤ c * x := by rwa [div_le_iff₀ hc, mul_comm] at hxc
    push_cast
    nlinarith
  have h5 : 1 ≤ (x ^ P) ^ 2 := one_le_pow₀ (Real.one_le_rpow h1 hP)
  rw [h3] at hx
  calc C * ((radX x : ℝ) ^ 2 * Real.exp (-(c * x ^ 2)))
      ≤ C * (4 * x ^ 4 * (Real.exp (-1 * x) * Real.exp (-(x / 2)) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 (Real.exp_pos _).le (by positivity)) hC
    _ = 4 * C * (x ^ 4 * Real.exp (-1 * x)) * Real.exp (-(x / 2)) ^ 2 := by ring
    _ ≤ 1 * Real.exp (-(x / 2)) ^ 2 := mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ ≤ cutX P x ^ 2 := by
        unfold cutX
        rw [one_mul, mul_pow]; exact le_mul_of_one_le_right (sq_nonneg _) h5

/-- `t` is small against `T`. -/
lemma eventually_cut_mid (P C : ℝ) : ∀ᶠ x : ℝ in atTop, C * cutX P x ≤ midX x := by
  filter_upwards [eventually_power_exp P (b := 0.01) (by norm_num) C] with x hx
  have h1 : Real.exp (-(x / 2)) = Real.exp (-0.01 * x) * midX x := by
    unfold midX; rw [← Real.exp_add]; congr 1; ring
  calc C * cutX P x = C * (x ^ P * Real.exp (-0.01 * x)) * midX x := by unfold cutX; rw [h1]; ring
    _ ≤ 1 * midX x := mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = midX x := one_mul _

lemma eventually_rad_ge (A : ℝ) : ∀ᶠ x : ℝ in atTop, A ≤ radX x := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop A] with x h1 hA
  have h2 := le_radX x
  nlinarith

/-- Consecutive cutoffs differ by a factor at most two. -/
lemma eventually_cutoff_ratio {P γ : ℝ} (hP : 0 ≤ P) (hγ : 0 ≤ γ) :
    ∀ᶠ H : ℝ in atTop, terminalCutoff P (H + γ) ≤ 2 * terminalCutoff P H ∧
      terminalCutoff P H ≤ 2 * terminalCutoff P (H + γ) := by
  have hratio : Tendsto (fun H : ℝ => (Real.log (H + γ) / Real.log H) ^ P) atTop (𝓝 1) := by
    have h1 : Tendsto (fun H : ℝ => Real.log (H + γ) / Real.log H) atTop (𝓝 1) := by
      have h2 : Tendsto (fun H : ℝ => (Real.log (H + γ) - Real.log H) / Real.log H) atTop (𝓝 0) := by
        have h3 : Tendsto (fun H : ℝ => γ / Real.log H) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
        refine squeeze_zero' ?_ ?_ h3
        · filter_upwards [eventually_gt_atTop 1] with H hH
          have h4 : 0 < Real.log H := Real.log_pos hH
          exact div_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) (by linarith))) h4.le
        · filter_upwards [eventually_gt_atTop 1] with H hH
          have h4 : 0 < Real.log H := Real.log_pos hH
          refine div_le_div_of_nonneg_right ?_ h4.le
          have hH0 : 0 < H := by linarith
          rw [← Real.log_div (by linarith) hH0.ne']
          have h5 := Real.log_le_sub_one_of_pos (show 0 < (H + γ) / H by positivity)
          have h6 : (H + γ) / H - 1 = γ / H := by field_simp; ring
          rw [h6] at h5
          exact h5.trans (div_le_self hγ hH.le)
      have h7 : Tendsto (fun H : ℝ => (Real.log (H + γ) - Real.log H) / Real.log H + 1) atTop (𝓝 (0 + 1)) :=
        h2.add_const 1
      rw [zero_add] at h7
      refine h7.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with H hH
      have h4 : Real.log H ≠ 0 := (Real.log_pos hH).ne'
      field_simp; ring
    have h8 := h1.rpow_const (p := P) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h8
  filter_upwards [hratio.eventually_le_const (by norm_num : (1 : ℝ) < 2), eventually_gt_atTop 1,
    eventually_ge_atTop γ] with H h1 hH hHγ
  have hH0 : 0 < H := by linarith
  have hlog : 0 < Real.log H := Real.log_pos hH
  have hlog' : Real.log H ≤ Real.log (H + γ) := Real.log_le_log hH0 (by linarith)
  have hlog0 : 0 < Real.log (H + γ) := hlog.trans_le hlog'
  unfold terminalCutoff
  have hp1 : 0 < H ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have hp2 : 0 < (H + γ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
  have hq1 : 0 < Real.log H ^ P := Real.rpow_pos_of_pos hlog P
  have hq2 : 0 < Real.log (H + γ) ^ P := Real.rpow_pos_of_pos hlog0 P
  constructor
  · have a1 : (H + γ) ^ (-(1 / 2 : ℝ)) ≤ H ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hH0 (by linarith) (by norm_num)
    have a2 : Real.log (H + γ) ^ P ≤ 2 * Real.log H ^ P := by
      rw [Real.div_rpow hlog0.le hlog.le, div_le_iff₀ hq1] at h1; exact h1
    calc _ ≤ H ^ (-(1 / 2 : ℝ)) * (2 * Real.log H ^ P) := mul_le_mul a1 a2 hq2.le hp1.le
      _ = _ := by ring
  · have a1 : H ^ (-(1 / 2 : ℝ)) ≤ 2 * (H + γ) ^ (-(1 / 2 : ℝ)) := by
      have h2 : (4 * H) ^ (-(1 / 2 : ℝ)) ≤ (H + γ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
      have h3 : (4 * H) ^ (-(1 / 2 : ℝ)) = 1 / 2 * H ^ (-(1 / 2 : ℝ)) := by
        rw [Real.mul_rpow (by norm_num) hH0.le]
        congr 1
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
      rw [h3] at h2; linarith
    have a2 : Real.log H ^ P ≤ Real.log (H + γ) ^ P := Real.rpow_le_rpow hlog.le hlog' hP
    calc _ ≤ 2 * (H + γ) ^ (-(1 / 2 : ℝ)) * Real.log (H + γ) ^ P := mul_le_mul a1 a2 hq1.le (by positivity)
      _ = _ := by ring

end PCMMassGap
