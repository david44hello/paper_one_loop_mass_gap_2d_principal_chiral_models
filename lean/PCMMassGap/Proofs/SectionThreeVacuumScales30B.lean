-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumData30B
import Mathlib

/-!
# Section 3, the vacuum part: the scales

* `eventually_polylog_le`: fixed powers of `R'` and `(log H')^P` are smaller than every power of `H'`.
* `VacRegime.of_scales`: a property that depends on the scales only holds for all data of the regime.
* `VacData.Scales`: the numerical facts used in the assembly.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter Classical

/-! ### 1. Logarithms against powers -/

lemma levelRad_le {H : ℝ} (h : 1 ≤ Real.log H) : (levelRad H : ℝ) ≤ 2 * Real.log H ^ 2 := by
  unfold levelRad
  have h1 := (Nat.ceil_lt_add_one (sq_nonneg (Real.log H))).le
  have h2 : 1 ≤ Real.log H ^ 2 := one_le_pow₀ h
  linarith

lemma one_le_levelRad {H : ℝ} (h : 1 ≤ Real.log H) : 1 ≤ levelRad H := by
  unfold levelRad
  exact Nat.one_le_ceil_iff.mpr (by positivity)

lemma levelRad_mono {H H₁ : ℝ} (h : 1 ≤ H) (h1 : H ≤ H₁) : levelRad H ≤ levelRad H₁ := by
  unfold levelRad
  exact Nat.ceil_mono (pow_le_pow_left₀ (Real.log_nonneg h) (Real.log_le_log (by linarith) h1) 2)

/-- Fixed powers of the radius and of `(log H)^P` are smaller than every power of `H`. -/
lemma eventually_polylog_le (C : ℝ) (k : ℕ) (P : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, C * ((levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k) ≤ H ^ δ := by
  have h1 : ∀ᶠ H : ℝ in atTop, 1 ≤ Real.log H := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h2 := (isLittleO_log_rpow_rpow_atTop (2 * k + P * k) hδ).bound
    (show (0 : ℝ) < (|C| * 2 ^ k + 1)⁻¹ by positivity)
  filter_upwards [h1, h2, eventually_gt_atTop 0] with H hl hb hH
  have hl0 : 0 < Real.log H := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hH.le _)] at hb
  have h3 : (levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k ≤ 2 ^ k * Real.log H ^ (2 * k + P * k : ℝ) := by
    have h4 : (levelRad H : ℝ) ^ k ≤ (2 * Real.log H ^ 2) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (levelRad_le hl) k
    calc (levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k ≤ (2 * Real.log H ^ 2) ^ k * (Real.log H ^ P) ^ k :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 2 ^ k * Real.log H ^ (2 * k + P * k : ℝ) := by
          rw [mul_pow, ← pow_mul, mul_assoc, Real.rpow_add hl0, Real.rpow_mul hl0.le P k, Real.rpow_natCast]
          congr 2
          rw [show (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  calc C * ((levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k)
      ≤ |C| * ((levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k) :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (2 ^ k * Real.log H ^ (2 * k + P * k : ℝ)) := mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
    _ ≤ (|C| * 2 ^ k + 1) * Real.log H ^ (2 * k + P * k : ℝ) := by
        nlinarith [Real.rpow_nonneg hl0.le (2 * k + P * k : ℝ)]
    _ ≤ (|C| * 2 ^ k + 1) * ((|C| * 2 ^ k + 1)⁻¹ * H ^ δ) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = H ^ δ := by field_simp

/-- The same with a negative power on the left. -/
lemma eventually_polylog_mul_le (C : ℝ) (k : ℕ) (P : ℝ) {p q : ℝ} (hpq : p < q) :
    ∀ᶠ H : ℝ in atTop, C * ((levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k) * H ^ p ≤ H ^ q := by
  filter_upwards [eventually_polylog_le C k P (sub_pos.mpr hpq), eventually_gt_atTop 0] with H h hH
  calc C * ((levelRad H : ℝ) ^ k * (Real.log H ^ P) ^ k) * H ^ p ≤ H ^ (q - p) * H ^ p :=
        mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hH.le _)
    _ = H ^ q := by rw [← Real.rpow_add hH]; congr 1; ring

/-- Without logarithms. -/
lemma eventually_const_mul_le (C : ℝ) {p q : ℝ} (hpq : p < q) : ∀ᶠ H : ℝ in atTop, C * H ^ p ≤ H ^ q := by
  filter_upwards [eventually_polylog_mul_le C 0 1 hpq] with H h
  simpa using h

/-! ### 2. Properties of the scales -/

variable {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
  {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ}

/-- A property that depends on the scales only holds in the regime. -/
lemma VacRegime.of_scales {Q : VacData M σ → ℝ → Prop} (Cadm₀ : ℝ)
    (h : ∀ (L : ℕ), 16 ≤ L → ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → ∀ ε : ℝ, 0 < ε → ∀ᶠ H' : ℝ in atTop,
      ∀ 𝒟 : VacData M σ, 𝒟.L = L → 𝒟.Cadm = Cadm → 𝒟.P = P → 𝒟.H' = H' →
        𝒟.H / 2 ≤ 𝒟.b → 𝒟.b ≤ 2 * 𝒟.H → Q 𝒟 ε) : VacRegime M hM T K d0 σ Q := by
  refine ⟨16, le_rfl, fun L hL neL hL₀ hk fam hK hr δ hδ hδ_le orb => ⟨Cadm₀, 0, fun Cadm P hC hP ε hε => ?_⟩⟩
  obtain ⟨H₀, h1⟩ := eventually_atTop.mp (h L hL₀ Cadm P hC ε hε)
  exact ⟨H₀, fun H' hH h b hb hb' => h1 H' hH _ rfl rfl rfl rfl hb hb'⟩

lemma vac_blockGamma_nonneg (M : PCMGroupRep) {L : ℕ} (hL : 1 ≤ L) (hG : 0 ≤ M.cG) : 0 ≤ blockGamma M L := by
  unfold blockGamma
  have h1 : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL)
  have := Real.pi_pos
  positivity

namespace VacData

/-- Exponent of the connected sums of the smooth polymers. -/
noncomputable def clusExp (𝒟 : VacData M σ) : ℝ := 44 / 100 * Real.log 𝒟.H' - 71

/-- The numerical facts used in the assembly. -/
structure Scales (𝒟 : VacData M σ) (ε : ℝ) : Prop where
  one_le_H' : 1 ≤ 𝒟.H'
  one_le_R' : 1 ≤ 𝒟.R'
  t'_pos : 0 < 𝒟.t'
  exp_le : gasExponent + 1 ≤ 𝒟.clusExp
  exp_le_big : gasExponent + 1 ≤ 𝒟.bigExp
  small_one : siteConst 𝒟.R' * 𝒟.H' ^ (-(1 / 100 : ℝ)) ≤ 1
  high : Real.exp (-((𝒟.clusExp - gasExponent) * (5 : ℕ))) *
    (8 ^ 8 * (17 * (𝒟.R' : ℝ)) ^ 64 * 𝒟.H' ^ (-(1 / 100 : ℝ))) ≤ ε * errCap 𝒟.H'
  poly : Real.exp (-(𝒟.bigExp - (gasExponent + 1))) ≤ 𝒟.H' ^ (-(2 / 5 : ℝ))
  poly_one : siteConst 𝒟.R' * Real.exp (-(𝒟.bigExp - (gasExponent + 1))) ≤ 1
  poly_corr : Real.exp (-(𝒟.bigExp - (gasExponent + 1))) ≤ 1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))
  match_le : Real.exp (gasExponent * ballLoad) * (𝒟.loss * (3 * 𝒟.H' ^ (-(21 / 10 : ℝ)))) ≤ ε * errCap 𝒟.H'
  const_le : Real.exp (gasExponent * ballLoad) * 𝒟.H' ^ (-(2 / 5 : ℝ)) ≤ 1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))

lemma exp_log_mul {H : ℝ} (hH : 0 < H) (c : ℝ) : Real.exp (c * Real.log H) = H ^ c := by
  rw [Real.rpow_def_of_pos hH, mul_comm]

/-- The numerical facts hold in the regime. -/
theorem scales : VacRegime M hM T K d0 σ fun 𝒟 ε => 𝒟.Scales ε := by
  refine VacRegime.of_scales 0 fun L hL Cadm P hC ε hε => ?_
  have hlog : ∀ a : ℝ, ∀ᶠ H : ℝ in atTop, a ≤ Real.log H := fun a =>
    Real.tendsto_log_atTop.eventually_ge_atTop a
  set G := gasExponent with hG
  have e1 := eventually_polylog_mul_le (17 ^ 2) 2 0 (show (-(1 / 100 : ℝ)) < 0 by norm_num)
  have e2 := eventually_polylog_mul_le
    (ε⁻¹ * (Real.exp ((71 + G) * 5) * (8 ^ 8 * 17 ^ 64))) 64 0
    (show (-(221 / 100 : ℝ)) < -(2.05 : ℝ) by norm_num)
  have e3 := eventually_const_mul_le (Real.exp (G + 1)) (show (-(9 / 20 : ℝ)) < -(2 / 5 : ℝ) by norm_num)
  have e4 := eventually_polylog_mul_le (17 ^ 2 * Real.exp (G + 1)) 2 0 (show (-(9 / 20 : ℝ)) < 0 by norm_num)
  have e5 := eventually_const_mul_le (8 * Real.exp (G + 1)) (show (-(9 / 20 : ℝ)) < -(1 / 4 : ℝ) by norm_num)
  have e6 := eventually_polylog_mul_le (3 * ε⁻¹ * Real.exp (G * (ballLoad : ℕ))) 100 (P / 10)
    (show (-(21 / 10 : ℝ)) < -(2.05 : ℝ) by norm_num)
  have e7 := eventually_const_mul_le (8 * Real.exp (G * (ballLoad : ℕ)))
    (show (-(2 / 5 : ℝ)) < -(1 / 4 : ℝ) by norm_num)
  filter_upwards [hlog 1, hlog (100 / 44 * (G + 1 + 71)), hlog (20 / 9 * (G + 1)), eventually_ge_atTop 1,
    e1, e2, e3, e4, e5, e6, e7] with H' h1 h2 h3 h4 e1 e2 e3 e4 e5 e6 e7
  rintro 𝒟 hDL hDC hDP hDH - -
  have hH0 : 0 < H' := by linarith
  have hR1 : (1 : ℝ) ≤ (levelRad H' : ℝ) := by exact_mod_cast one_le_levelRad h1
  have hRdef : 𝒟.R' = levelRad H' := by unfold VacData.R'; rw [hDH]
  have hsite : siteConst 𝒟.R' ≤ 17 ^ 2 * (levelRad H' : ℝ) ^ 2 := by
    rw [hRdef]; unfold siteConst; push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hbig : Real.exp (-(𝒟.bigExp - (G + 1))) = Real.exp (G + 1) * H' ^ (-(9 / 20 : ℝ)) := by
    unfold VacData.bigExp
    rw [hDH, ← exp_log_mul hH0, ← Real.exp_add]
    congr 1; ring
  simp only [Real.rpow_zero, one_pow, mul_one] at e1 e2 e4
  refine ⟨by rw [hDH]; exact h4, by rw [hRdef]; exact one_le_levelRad h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold VacData.t' terminalCutoff
    rw [hDH, hDP]
    exact mul_pos (Real.rpow_pos_of_pos hH0 _) (Real.rpow_pos_of_pos (by linarith) _)
  · unfold VacData.clusExp; rw [hDH]; linarith
  · unfold VacData.bigExp; rw [hDH]; linarith
  · rw [hDH]
    exact (mul_le_mul_of_nonneg_right hsite (Real.rpow_nonneg hH0.le _)).trans e1
  · rw [hDH, hRdef]
    have h5 : Real.exp (-((𝒟.clusExp - G) * (5 : ℕ))) * H' ^ (-(1 / 100 : ℝ)) =
        Real.exp ((71 + G) * 5) * H' ^ (-(221 / 100 : ℝ)) := by
      unfold VacData.clusExp
      rw [hDH, ← exp_log_mul hH0, ← exp_log_mul hH0, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    unfold errCap
    calc Real.exp (-((𝒟.clusExp - G) * (5 : ℕ))) * (8 ^ 8 * (17 * (levelRad H' : ℝ)) ^ 64 *
          H' ^ (-(1 / 100 : ℝ)))
        = 8 ^ 8 * (17 * (levelRad H' : ℝ)) ^ 64 * (Real.exp (-((𝒟.clusExp - G) * (5 : ℕ))) *
          H' ^ (-(1 / 100 : ℝ))) := by ring
      _ = ε * (ε⁻¹ * (Real.exp ((71 + G) * 5) * (8 ^ 8 * 17 ^ 64)) * (levelRad H' : ℝ) ^ 64 *
          H' ^ (-(221 / 100 : ℝ))) := by rw [h5, mul_pow]; field_simp
      _ ≤ ε * H' ^ (-(2.05 : ℝ)) := mul_le_mul_of_nonneg_left e2 hε.le
  · rw [hbig, hDH]; exact e3
  · rw [hbig]
    calc siteConst 𝒟.R' * (Real.exp (G + 1) * H' ^ (-(9 / 20 : ℝ)))
        ≤ 17 ^ 2 * (levelRad H' : ℝ) ^ 2 * (Real.exp (G + 1) * H' ^ (-(9 / 20 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsite (by positivity)
      _ = 17 ^ 2 * Real.exp (G + 1) * (levelRad H' : ℝ) ^ 2 * H' ^ (-(9 / 20 : ℝ)) := by ring
      _ ≤ 1 := e4
  · rw [hbig, hDH]; linarith
  · unfold VacData.loss VacData.pn errCap
    rw [hDH, hRdef, hDP]
    have h6 : (Real.log H' ^ (P / 10)) ^ 100 = (Real.log H' ^ P) ^ 10 := by
      have h7 : 0 ≤ Real.log H' := by linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul h7, ← Real.rpow_natCast (Real.log H' ^ P), ← Real.rpow_mul h7]
      congr 1; push_cast; ring
    rw [h6] at e6
    calc Real.exp (G * (ballLoad : ℕ)) * (((levelRad H' : ℝ) ^ 10 * Real.log H' ^ P) ^ 10 *
          (3 * H' ^ (-(21 / 10 : ℝ))))
        = ε * (3 * ε⁻¹ * Real.exp (G * (ballLoad : ℕ)) * ((levelRad H' : ℝ) ^ 100 *
          (Real.log H' ^ P) ^ 10) * H' ^ (-(21 / 10 : ℝ))) := by field_simp
      _ ≤ ε * H' ^ (-(2.05 : ℝ)) := mul_le_mul_of_nonneg_left e6 hε.le
  · rw [hDH]; linarith

end VacData

end PCMMassGap
