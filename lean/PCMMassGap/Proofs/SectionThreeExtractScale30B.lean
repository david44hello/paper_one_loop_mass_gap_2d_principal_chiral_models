-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib

/-!
# Section 3, extraction: the conditions on the level

All inequalities that hold for large `H` with every constant fixed (`[SharpO4, (5.43)]`).
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open Filter

/-- A power of the logarithm is smaller than any positive power. -/
lemma tendsto_log_rpow_mul (s : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun H : ℝ => H ^ (-r) * Real.log H ^ s) atTop (nhds 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop s hr).tendsto_div_nhds_zero
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with H hH
  rw [Real.rpow_neg hH.le, div_eq_mul_inv, mul_comm]

lemma eventually_log_ge (y : ℝ) : ∀ᶠ H : ℝ in atTop, y ≤ Real.log H :=
  Real.tendsto_log_atTop.eventually_ge_atTop y

lemma cutoff_pos {P H : ℝ} (hH : 0 < H) (hy : 0 < Real.log H) : 0 < terminalCutoff P H :=
  mul_pos (Real.rpow_pos_of_pos hH _) (Real.rpow_pos_of_pos hy _)

lemma cutoff_sq {P H : ℝ} (hH : 0 < H) (hy : 0 < Real.log H) :
    terminalCutoff P H ^ 2 = H ^ (-(1 : ℝ)) * Real.log H ^ (2 * P) := by
  unfold terminalCutoff
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_natCast (Real.log H ^ P),
    ← Real.rpow_mul hy.le]
  congr 2
  · norm_num
  · push_cast; ring

lemma levelRad_le {H : ℝ} (hy : 1 ≤ Real.log H) : (levelRad H : ℝ) ≤ 2 * Real.log H ^ 2 := by
  have h1 : (levelRad H : ℝ) < Real.log H ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg _)
  nlinarith

lemma le_levelRad (H : ℝ) : Real.log H ^ 2 ≤ (levelRad H : ℝ) := Nat.le_ceil _

/-- The conditions on the level `H`. -/
structure Scale (P Rs D C₁ C₂ C₃ : ℝ) (R₁ : ℕ) (H : ℝ) : Prop where
  H_ge : 8 ≤ H
  log_ge : 1 ≤ Real.log H
  t_le : terminalCutoff P H ≤ 1
  rad_ge : R₁ ≤ levelRad H
  rad_one : 1 ≤ levelRad H
  chord : D ≤ terminalCutoff P H * Real.exp ((8 * levelRad H - 3 : ℝ) / Rs)
  eta : C₁ * (H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2) ≤ errCap H / 8
  eta' : H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2 ≤ errCap H
  small_t : C₂ * terminalCutoff P H ≤ 1 / 8
  small_H : C₂ ≤ H / 8
  corr : C₃ * H ^ (-(1.05 : ℝ)) ≤ H ^ (-(1 / 2 : ℝ))
  corr_rad : H ^ (-(1 / 2 : ℝ)) * (levelRad H : ℝ) ^ 8 ≤ 1
  cov : 4 * rawCovCap P H ≤ covCap P H
  cov_rad : rawCovCap P H * (levelRad H : ℝ) ^ 8 ≤ 1

theorem eventually_scale {P Rs : ℝ} (hP : 10 ≤ P) (hRs : 0 < Rs) (D C₁ C₂ C₃ : ℝ) (R₁ : ℕ) :
    ∀ᶠ H : ℝ in atTop, Scale P Rs D C₁ C₂ C₃ R₁ H := by
  have t0 : Tendsto (terminalCutoff P) atTop (nhds 0) := by
    have h := tendsto_log_rpow_mul P (by norm_num : (0 : ℝ) < 1 / 2)
    exact h
  have e1 : ∀ c : ℝ, 0 < c → ∀ᶠ H : ℝ in atTop, terminalCutoff P H ≤ c := fun c hc =>
    (t0.eventually_lt_const hc).mono fun H h => h.le
  have eEta : ∀ c : ℝ, 0 < c → ∀ᶠ H : ℝ in atTop, H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2 ≤ c * errCap H := by
    intro c hc
    have h := tendsto_log_rpow_mul (2 * P) (by norm_num : (0 : ℝ) < 0.95)
    filter_upwards [h.eventually_lt_const hc, eventually_gt_atTop 0, eventually_log_ge 1] with H h1 h2 h3
    rw [cutoff_sq h2 (by linarith), ← mul_assoc, ← Real.rpow_add h2]
    unfold errCap
    have h4 : H ^ (-(2 : ℝ) + -(1 : ℝ)) = H ^ (-(2.05 : ℝ)) * H ^ (-(0.95 : ℝ)) := by
      rw [← Real.rpow_add h2]; norm_num
    rw [h4, mul_assoc, mul_comm c]
    exact mul_le_mul_of_nonneg_left h1.le (Real.rpow_nonneg h2.le _)
  have hc1 : 0 < 1 / (8 * (|C₁| + 1)) := by positivity
  have hc2 : 0 < 1 / (8 * (|C₂| + 1)) := by positivity
  have h16 := tendsto_log_rpow_mul 16 (by norm_num : (0 : ℝ) < 1 / 2)
  have h55 : Tendsto (fun H : ℝ => H ^ (0.55 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 8, eventually_log_ge 32, e1 1 one_pos,
    eventually_log_ge (R₁ + 1), eventually_log_ge (Rs * (1 / 2 + 3 / Rs + |Real.log (|D| + 1)|) / 8),
    eEta _ hc1, eEta 1 one_pos, e1 _ hc2, eventually_ge_atTop (8 * C₂),
    h55.eventually_ge_atTop C₃, h16.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 256)]
    with H g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11
  have hH : 0 < H := by linarith
  set y := Real.log H with hy
  have hy1 : 1 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hR := le_levelRad H
  have hR' := levelRad_le (H := H) hy1
  rw [← hy] at hR hR'
  have hRy : y ≤ (levelRad H : ℝ) := by nlinarith
  have hR8 : (levelRad H : ℝ) ^ 8 ≤ 256 * y ^ 16 := by
    calc (levelRad H : ℝ) ^ 8 ≤ (2 * y ^ 2) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR' 8
      _ = 256 * y ^ 16 := by ring
  have hexpH : ∀ a : ℝ, H ^ a = Real.exp (y * a) := fun a => by rw [Real.rpow_def_of_pos hH]
  -- the powers of `p`
  set z : ℝ := (y ^ P) ^ (1 / 20 : ℝ) with hz
  have hyP : 0 ≤ y ^ P := Real.rpow_nonneg hy0.le _
  have hz6 : (y ^ P) ^ (3 / 10 : ℝ) = z ^ 6 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hyP]; norm_num
  have hz5 : (y ^ P) ^ (1 / 4 : ℝ) = z ^ 5 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hyP]; norm_num
  have hz4 : 4 ≤ z := by
    have h1 : y ^ (1 / 2 : ℝ) ≤ z := by
      rw [hz, ← Real.rpow_mul hy0.le]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by linarith)
    have h2 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2]
    exact (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)).trans h1
  have hy3 : y ^ 3 ≤ z ^ 6 := by
    rw [← hz6, ← Real.rpow_mul hy0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by push_cast; linarith)
  refine ⟨g1, hy1, g3, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩
  · have : (R₁ : ℝ) ≤ levelRad H := by linarith
    exact_mod_cast this
  · have : (1 : ℝ) ≤ levelRad H := by linarith
    exact_mod_cast this
  · -- the mask
    have h1 : Real.exp (-(y / 2)) ≤ terminalCutoff P H := by
      unfold terminalCutoff
      rw [hexpH, ← hy]
      refine (le_of_eq ?_).trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hy1 (by linarith)))
      congr 1; ring
    have h2 : D ≤ Real.exp (|Real.log (|D| + 1)|) := by
      have h3 : 0 < |D| + 1 := by positivity
      calc D ≤ |D| + 1 := by linarith [le_abs_self D]
        _ = Real.exp (Real.log (|D| + 1)) := (Real.exp_log h3).symm
        _ ≤ _ := Real.exp_le_exp.mpr (le_abs_self _)
    refine h2.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    set ℓ := |Real.log (|D| + 1)|
    have hℓ : 0 ≤ ℓ := abs_nonneg _
    have h3 : Rs * (1 / 2 + 3 / Rs + ℓ) ≤ 8 * y := by linarith
    have h4 : (1 / 2 + 3 / Rs + ℓ) * y ≤ 8 * y ^ 2 / Rs := by
      rw [le_div_iff₀ hRs]; nlinarith
    have h5 : (8 * y ^ 2 - 3) / Rs ≤ (8 * levelRad H - 3 : ℝ) / Rs := by gcongr
    have h6 : (8 * y ^ 2 - 3) / Rs = 8 * y ^ 2 / Rs - 3 / Rs := by ring
    have h7 : 0 ≤ 3 / Rs := by positivity
    nlinarith
  · have hcap : 0 ≤ errCap H := Real.rpow_nonneg hH.le _
    have h1 : 0 ≤ H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2 := mul_nonneg (Real.rpow_nonneg hH.le _) (sq_nonneg _)
    calc C₁ * (H ^ (-(2 : ℝ)) * terminalCutoff P H ^ 2)
        ≤ (|C₁| + 1) * (1 / (8 * (|C₁| + 1)) * errCap H) :=
          mul_le_mul (by linarith [le_abs_self C₁]) g6 h1 (by positivity)
      _ = errCap H / 8 := by field_simp
  · simpa using g7
  · have h1 : 0 ≤ terminalCutoff P H := (cutoff_pos hH hy0).le
    calc C₂ * terminalCutoff P H ≤ (|C₂| + 1) * (1 / (8 * (|C₂| + 1))) :=
          mul_le_mul (by linarith [le_abs_self C₂]) g8 h1 (by positivity)
      _ = 1 / 8 := by field_simp
  · have h1 : H ^ (-(1 / 2 : ℝ)) = H ^ (0.55 : ℝ) * H ^ (-(1.05 : ℝ)) := by
      rw [← Real.rpow_add hH]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right g10 (Real.rpow_nonneg hH.le _)
  · have h1 : 0 ≤ H ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hH.le _
    have h2 : y ^ (16 : ℝ) = y ^ 16 := by rw [← Real.rpow_natCast]; norm_num
    rw [h2] at g11
    calc H ^ (-(1 / 2 : ℝ)) * (levelRad H : ℝ) ^ 8 ≤ H ^ (-(1 / 2 : ℝ)) * (256 * y ^ 16) := by gcongr
      _ = 256 * (H ^ (-(1 / 2 : ℝ)) * y ^ 16) := by ring
      _ ≤ 1 := by linarith
  · unfold rawCovCap covCap
    rw [← hy, hz6, hz5]
    have h1 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    calc 4 * Real.exp (-(1 / 2 * z ^ 6)) ≤ Real.exp 4 * Real.exp (-(1 / 2 * z ^ 6)) := by gcongr
      _ = Real.exp (4 + -(1 / 2 * z ^ 6)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-z ^ 5) := by
          apply Real.exp_le_exp.mpr
          have h2 : (4 : ℝ) ≤ z ^ 5 := hz4.trans (le_self_pow₀ (by linarith) (by norm_num))
          have h3 : z ^ 6 = z ^ 5 * z := by ring
          nlinarith
  · unfold rawCovCap
    rw [← hy, hz6]
    have h1 : (levelRad H : ℝ) ^ 8 ≤ Real.exp (16 * y ^ 2) := by
      have h2 : (levelRad H : ℝ) ≤ Real.exp (2 * y ^ 2) := by linarith [Real.add_one_le_exp (2 * y ^ 2)]
      calc (levelRad H : ℝ) ^ 8 ≤ Real.exp (2 * y ^ 2) ^ 8 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 8
        _ = Real.exp (16 * y ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc Real.exp (-(1 / 2 * z ^ 6)) * (levelRad H : ℝ) ^ 8
        ≤ Real.exp (-(1 / 2 * z ^ 6)) * Real.exp (16 * y ^ 2) := by gcongr
      _ = Real.exp (-(1 / 2 * z ^ 6) + 16 * y ^ 2) := (Real.exp_add _ _).symm
      _ ≤ 1 := by
          apply Real.exp_le_one_iff.mpr
          have h3 : 32 * y ^ 2 ≤ y ^ 3 := by
            have : y ^ 3 = y * y ^ 2 := by ring
            rw [this]; gcongr
          linarith

end Extract

end PCMMassGap
