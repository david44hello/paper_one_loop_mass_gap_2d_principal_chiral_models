-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLowCumWide30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExp30B
public import PCMMassGap.Proofs.SectionThreeVacuumScales30B
import Mathlib

/-!
# Section 3, the vacuum part: the scales of the comparison of clusters with connected expectations

`vacl_low_nums`: the normalized angles of the comparison, multiplied by `g`, are small, their bond differences are below
the wide cutoff, and the rest of order five is below `quarter`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

lemma vacl_ball_card (n : ℕ) : (latticeBall n).card ≤ (2 * n + 1) ^ 2 := by
  have hsub : latticeBall n ⊆ Finset.Icc (-(n : ℤ)) n ×ˢ Finset.Icc (-(n : ℤ)) n := fun x hx => by
    rw [Extract.mem_ball] at hx
    unfold Extract.len at hx
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  rw [Finset.card_product, Int.card_Icc, sq]
  congr 1 <;> omega

/-- Constant in the change from moved spins to normalized angles. -/
noncomputable def vaclLoss (M : PCMGroupRep) (C : ℝ) : ℝ := 40320 * C ^ 8 * (129 ^ 2 * (M.dim : ℝ) + 1) ^ 8

/-- The numbers of the comparison. -/
structure VaclScale {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) (r C Cl K : ℝ) : Prop where
  R'_pos : 1 ≤ 𝒟.R'
  H'_pos : 0 < 𝒟.H'
  one_le_H' : 1 ≤ 𝒟.H'
  g_pos : 0 < 𝒟.g
  g_le : 𝒟.g ≤ 1
  g_wide : 𝒟.g ≤ 𝒟.tWide
  rad : 𝒟.g * 𝒟.jetRad < r
  rad_one : 𝒟.g * 𝒟.jetRad ≤ 1
  bond : Cl * (𝒟.g * (Real.sqrt 𝒟.R' * 𝒟.pn)) ≤ 𝒟.tWide
  coord : 40320 * C ^ 8 * (((Fintype.card {x // x ∈ 𝒟.ball} * M.dim : ℕ) : ℝ) + 1) ^ 8 ≤
    vaclLoss M C * (𝒟.R' : ℝ) ^ 16
  rest : (81 * Real.exp 3 * (Fintype.card (LocIdx 𝒟.L) + 1)) ^ 4 * (𝒟.R' : ℝ) ^ 16 *
    (362880 * K * (𝒟.H' ^ (-(19 / 40 : ℝ))) ^ 5) ≤ 𝒟.quarter

/-- The count of coordinates, in powers of the radius. -/
lemma vacl_coord_count (R d : ℕ) (hR : 1 ≤ R) : (((latticeBall (64 * R)).card * d : ℕ) : ℝ) + 1 ≤
    (129 ^ 2 * (d : ℝ) + 1) * (R : ℝ) ^ 2 := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 : (((latticeBall (64 * R)).card : ℕ) : ℝ) ≤ 129 ^ 2 * (R : ℝ) ^ 2 := by
    have h2 : (((latticeBall (64 * R)).card : ℕ) : ℝ) ≤ (((2 * (64 * R) + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast vacl_ball_card (64 * R)
    refine h2.trans ?_
    push_cast
    calc (2 * (64 * (R : ℝ)) + 1) ^ 2 ≤ (129 * (R : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = _ := by ring
  have h3 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := one_le_pow₀ hR1
  have h4 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  push_cast
  linarith

/-- The inequalities of the angles, for real numbers. -/
lemma vacl_angle_nums {x l p R g Cl : ℝ} (hx : 0 < x) (hl : 2 ≤ l) (hlC : 4 * |Cl| ≤ l) (hp : 1 ≤ p) (hR : R ≤ 2 * l ^ 2)
    (hg0 : 0 < g) (hg : g ≤ 2 * x) : g ≤ x * (p * l ^ 2) ∧ Cl * (g * (Real.sqrt R * p)) ≤ x * (p * l ^ 2) := by
  have hp0 : 0 < p := by linarith
  have hl0 : 0 < l := by linarith
  constructor
  · refine hg.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    nlinarith
  · have h1 : Real.sqrt R ≤ 2 * l := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, hR.trans ?_⟩
      nlinarith [sq_nonneg l]
    calc Cl * (g * (Real.sqrt R * p)) ≤ |Cl| * (2 * x * (2 * l * p)) := by
          refine mul_le_mul (le_abs_self Cl) ?_ (by positivity) (abs_nonneg _)
          exact mul_le_mul hg (mul_le_mul_of_nonneg_right h1 hp0.le) (by positivity) (by positivity)
      _ = 4 * |Cl| * (x * (p * l)) := by ring
      _ ≤ l * (x * (p * l)) := mul_le_mul_of_nonneg_right hlC (by positivity)
      _ = _ := by ring

/-- The coupling is of the size of the inverse square root of the level. -/
lemma vacl_g_le {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (hN : 𝒟.Nums) :
    0 < 𝒟.g ∧ 𝒟.g ≤ 1 ∧ 𝒟.g ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hx0 : 0 < 𝒟.H' ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  have hx2 : (𝒟.H' ^ (-(1 / 2 : ℝ))) ^ 2 = 𝒟.H'⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, ← Real.rpow_neg_one]; norm_num
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hg0 : 0 < 𝒟.g := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hg0, Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ hN.b_one), ?_⟩
  have h1 : 𝒟.g ^ 2 ≤ (2 * 𝒟.H' ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [mul_pow, hx2, show 𝒟.g ^ 2 = 𝒟.b⁻¹ from Real.sq_sqrt (by positivity)]
    calc 𝒟.b⁻¹ ≤ (𝒟.H' / 2)⁻¹ := inv_anti₀ (by linarith) hN.b_ge
      _ = 2 * 𝒟.H'⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ _ := by have := inv_pos.mpr hH0; linarith
  exact (pow_le_pow_iff_left₀ hg0.le (by positivity) two_ne_zero).mp h1

/-- The assembly from inequalities that hold for large `H'`. -/
lemma vacl_scale_of {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (hN : 𝒟.Nums) {r C Cl K : ℝ} (hr : 0 < r)
    (hl2 : 2 ≤ Real.log 𝒟.H') (hlC : 4 * |Cl| ≤ Real.log 𝒟.H')
    (e1 : 4 / min r 1 * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) * 𝒟.H' ^ (-(1 / 2 : ℝ)) ≤ 1)
    (e3 : 8 * ((81 * Real.exp 3 * (Fintype.card (LocIdx 𝒟.L) + 1)) ^ 4 * (362880 * K)) * (𝒟.R' : ℝ) ^ 16 *
      𝒟.H' ^ (-(19 / 8 : ℝ)) ≤ 𝒟.H' ^ (-(21 / 10 : ℝ))) : VaclScale 𝒟 r C Cl K := by
  have hρ0 : 0 < min r 1 := lt_min hr one_pos
  have hl0 : 0 < Real.log 𝒟.H' := by linarith
  have hH0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hR := hN.one_le_R'
  have hRl : (𝒟.R' : ℝ) ≤ 2 * Real.log 𝒟.H' ^ 2 := levelRad_le (by linarith : 1 ≤ Real.log 𝒟.H')
  have hpn := hN.one_le_pn
  have hx0 : 0 < 𝒟.H' ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hH0 _
  obtain ⟨hg0, hg1, hgx⟩ := vacl_g_le hN
  have htW : 𝒟.tWide = 𝒟.H' ^ (-(1 / 2 : ℝ)) * (𝒟.pn * Real.log 𝒟.H' ^ 2) := by
    unfold VacData.tWide terminalCutoff VacData.pn
    rw [Real.rpow_add hl0]
    congr 2
    exact_mod_cast Real.rpow_natCast (Real.log 𝒟.H') 2
  obtain ⟨h1, h2⟩ := vacl_angle_nums hx0 hl2 hlC hpn hRl hg0 hgx
  have hrad : 𝒟.g * 𝒟.jetRad ≤ min r 1 / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_one hρ0] at e1
    have h3 : 𝒟.pn ≤ 𝒟.pn ^ 2 := by nlinarith
    calc 𝒟.g * 𝒟.jetRad ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn ^ 2) := by
          unfold VacData.jetRad
          exact mul_le_mul hgx (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity) (by positivity)
      _ ≤ _ := by linarith
  refine ⟨hR, hH0, hN.one_le_H', hg0, hg1, htW ▸ h1, ?_, ?_, htW ▸ h2, ?_, ?_⟩
  · have := min_le_left r 1; linarith
  · have := min_le_right r 1; linarith
  · unfold vaclLoss
    rw [mul_assoc (40320 * C ^ 8)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fintype.card_coe]
    calc _ ≤ ((129 ^ 2 * (M.dim : ℝ) + 1) * (𝒟.R' : ℝ) ^ 2) ^ 8 :=
          pow_le_pow_left₀ (by positivity) (vacl_coord_count 𝒟.R' M.dim hR) 8
      _ = _ := by rw [mul_pow, ← pow_mul]
  · have h3 : (𝒟.H' ^ (-(19 / 40 : ℝ))) ^ 5 = 𝒟.H' ^ (-(19 / 8 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
    unfold VacData.quarter
    rw [h3]
    linarith

theorem vacl_low_nums {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K₀ : O4Consts} {d0 σ : ℝ} {r C Cl K : ℝ}
    (hr : 0 < r) :
    VacRegime M hM T K₀ d0 σ fun 𝒟 _ => VaclScale 𝒟 r C Cl K ∧ 𝒟.T = T := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  have e1 := eventually_polylog_mul_le (4 / min r 1) 2 P (show (-(1 / 2 : ℝ)) < 0 by norm_num)
  have e3 := eventually_polylog_mul_le (8 * ((81 * Real.exp 3 * (Fintype.card (LocIdx fr.L) + 1)) ^ 4 * (362880 * K)))
    16 0 (show (-(19 / 8 : ℝ)) < -(21 / 10 : ℝ) by norm_num)
  simp only [Real.rpow_zero, one_pow, mul_one] at e1 e3
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP, e1, e3,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 2 (4 * |Cl|))] with H' hnum e1 e3 hlog h b lists lists' al ka hD
  exact ⟨vacl_scale_of (hnum h b lists lists' al ka hD) hr ((le_max_left _ _).trans hlog)
    ((le_max_right _ _).trans hlog) e1 e3, hfr.T_eq⟩

end PCMMassGap
