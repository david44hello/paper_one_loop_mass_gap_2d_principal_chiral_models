-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJetVOne30B
import Mathlib

/-!
# Section 3, the vacuum part: size of a vertex with its cutoffs

* `VacData.VacuSc`: relations between `g`, `t`, `b` and `H`.
* `vacu_winOK`: windows of size `R^k t` with `3 ≤ k ≤ 8` are admitted.
* `vacx_cutV_jet_proof`: a vertex with its cutoffs has eight derivatives of size `H'^(-19/40)` in the normalized angles.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical Filter

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 1. The scales -/

/-- Relations between the coupling, the cutoff and the level. -/
structure VacData.VacuSc (𝒟 : VacData M σ) : Prop where
  H_one : 1 ≤ 𝒟.H
  t_pos : 0 < 𝒟.t
  t_eq : 𝒟.t = 𝒟.H ^ (-(1 / 2 : ℝ)) * Real.log 𝒟.H ^ 𝒟.P
  q_one : 1 ≤ Real.log 𝒟.H ^ 𝒟.P
  Ht : 1 ≤ 𝒟.H * 𝒟.t
  Ht_sq : 1 ≤ 𝒟.H * 𝒟.t ^ 2
  b_low : 𝒟.H / 2 ≤ 𝒟.b
  b_up : 𝒟.b ≤ 2 * 𝒟.H
  g_pos : 0 < 𝒟.g
  sq : Real.sqrt 𝒟.b * 𝒟.g = 1
  g_le : 𝒟.g ≤ 2 * 𝒟.t
  gpn : 𝒟.g * 𝒟.pn ≤ 2 * 𝒟.t

/-- The square of `H^(-1/2)`. -/
lemma vacu_half_sq {H : ℝ} (hH : 0 < H) : H * (H ^ (-(1 / 2 : ℝ))) ^ 2 = 1 := by
  have h1 : (H ^ (-(1 / 2 : ℝ))) ^ 2 = H⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  rw [h1, mul_inv_cancel₀ hH.ne']

lemma vacu_sc {𝒟 : VacData M σ} (hN : 𝒟.Nums) (h1 : 𝒟.H / 2 ≤ 𝒟.b) (h2 : 𝒟.b ≤ 2 * 𝒟.H) (hP : 0 ≤ 𝒟.P) : 𝒟.VacuSc := by
  have hH1 : 1 ≤ 𝒟.H := hN.one_le_H'.trans hN.H'_le
  have hH0 : 0 < 𝒟.H := by linarith
  have hH'0 : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hb0 : 0 < 𝒟.b := by linarith [hN.b_one]
  have hlog : Real.log 𝒟.H' ≤ Real.log 𝒟.H := Real.log_le_log hH'0 hN.H'_le
  have hq : 1 ≤ Real.log 𝒟.H ^ 𝒟.P := Real.one_le_rpow (hN.one_le_log.trans hlog) hP
  have hpq : 𝒟.pn ≤ Real.log 𝒟.H ^ 𝒟.P := Real.rpow_le_rpow (by linarith [hN.one_le_log]) hlog hP
  set u : ℝ := 𝒟.H ^ (-(1 / 2 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hH0 _
  have hu2 : 𝒟.H * u ^ 2 = 1 := vacu_half_sq hH0
  have hu1 : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hH1 (by norm_num)
  have ht : 𝒟.t = u * Real.log 𝒟.H ^ 𝒟.P := rfl
  have hut : u ≤ 𝒟.t := by rw [ht]; exact le_mul_of_one_le_right hu0.le hq
  have hg0 : 0 < 𝒟.g := Real.sqrt_pos.mpr (inv_pos.mpr hb0)
  have hgu : 𝒟.g ≤ 2 * u := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [inv_le_iff_one_le_mul₀ hb0]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg u)]
  have hHu : 1 ≤ 𝒟.H * u := by
    have h3 : u ^ 2 ≤ u := by nlinarith
    calc 1 = 𝒟.H * u ^ 2 := hu2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 hH0.le
  refine ⟨hH1, hN.t_pos, ht, hq, hHu.trans (mul_le_mul_of_nonneg_left hut hH0.le), ?_, h1, h2, hg0, ?_, by linarith, ?_⟩
  · calc 1 = 𝒟.H * u ^ 2 := hu2.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hut 2) hH0.le
  · unfold VacData.g
    rw [← Real.sqrt_mul hb0.le, mul_inv_cancel₀ hb0.ne', Real.sqrt_one]
  · calc 𝒟.g * 𝒟.pn ≤ 2 * u * Real.log 𝒟.H ^ 𝒟.P := mul_le_mul hgu hpq hN.pn_pos.le (by positivity)
      _ = 2 * 𝒟.t := by rw [ht]; ring

/-- The range of the kernels is a fixed fraction of the radius. -/
lemma vacu_range {R : ℕ} (hR : 2000 ≤ R) : (R : ℝ) / 2000 ≤ kernelRange R := by
  have h1 : R ≤ 2000 * kernelRange R := by unfold kernelRange; omega
  have h2 : (R : ℝ) ≤ 2000 * (kernelRange R : ℝ) := by exact_mod_cast h1
  linarith

/-! ### 2. The windows -/

/-- **Windows of size `R^k t`.** -/
lemma vacu_winOK {𝒟 : VacData M σ} (hS : 𝒟.VacuSc) {β r₁ c C : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (hL6 : 6 ≤ 𝒟.L)
    (hist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2)
    (hw : ∀ p, 𝒟.spec.b_wt p = smoothL5BumpWeight 𝒟.L p) (hcap : 𝒟.lists.CapLe β)
    (hR : 2000 * (1000 * 𝒟.L) ≤ 𝒟.R) (htail : Real.exp (-(c / 2000 * (𝒟.R : ℝ))) ≤ 𝒟.H ^ (-(1 : ℝ)))
    (hsmall : C * (𝒟.R : ℝ) ^ 12 * 𝒟.t ≤ r₁) {k : ℕ} (hk3 : 3 ≤ k) (hk8 : k ≤ 8) :
    𝒟.WinOK β r₁ c C ((𝒟.R : ℝ) ^ k * 𝒟.t) := by
  have hL1 : 1 ≤ 𝒟.L := by omega
  have hR2 : 2000 ≤ 𝒟.R := by omega
  have hR' : (2000 : ℝ) ≤ 𝒟.R := by exact_mod_cast hR2
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have ht := hS.t_pos
  have hH0 : 0 < 𝒟.H := by linarith [hS.H_one]
  have hb0 : 0 < 𝒟.b := by linarith [hS.b_low]
  have hRk : (1 : ℝ) ≤ (𝒟.R : ℝ) ^ k := one_le_pow₀ hR1
  have hR3 : (𝒟.R : ℝ) ^ 3 ≤ (𝒟.R : ℝ) ^ k := pow_le_pow_right₀ hR1 hk3
  have hR23 : 2 * (𝒟.R : ℝ) ^ 2 ≤ (𝒟.R : ℝ) ^ k := by nlinarith [sq_nonneg (𝒟.R : ℝ)]
  have hts : 𝒟.t ≤ (𝒟.R : ℝ) ^ k * 𝒟.t := le_mul_of_one_le_left ht.le hRk
  have hbt : 1 / 2 ≤ 𝒟.b * 𝒟.t := by
    have := mul_le_mul_of_nonneg_right hS.b_low ht.le
    linarith [hS.Ht]
  have hbt2 : 1 / 2 ≤ 𝒟.b * 𝒟.t ^ 2 := by
    have := mul_le_mul_of_nonneg_right hS.b_low (sq_nonneg 𝒟.t)
    linarith [hS.Ht_sq]
  refine ⟨hL6, hist, hprec, hw, hcap, ?_, hb0, by positivity, ?_, ?_, ?_, ?_⟩
  · unfold kernelRange; omega
  · have h1 : (2 : ℝ) ≤ ((𝒟.R : ℝ) ^ k) ^ 2 := by nlinarith
    calc (1 : ℝ) = 2 * (1 / 2) := by norm_num
      _ ≤ ((𝒟.R : ℝ) ^ k) ^ 2 * (𝒟.b * 𝒟.t ^ 2) := mul_le_mul h1 hbt2 (by norm_num) (by positivity)
      _ = _ := by ring
  · calc (𝒟.R : ℝ) ^ 2 = 2 * (𝒟.R : ℝ) ^ 2 * (1 / 2) := by ring
      _ ≤ (𝒟.R : ℝ) ^ k * (𝒟.b * 𝒟.t) := mul_le_mul hR23 hbt (by norm_num) (by positivity)
      _ = _ := by ring
  · have h1 : Real.exp (-(c * (kernelRange 𝒟.R : ℝ))) ≤ Real.exp (-(c / 2000 * (𝒟.R : ℝ))) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      have := mul_le_mul_of_nonneg_left (vacu_range hR2) hc.le
      calc c / 2000 * (𝒟.R : ℝ) = c * ((𝒟.R : ℝ) / 2000) := by ring
        _ ≤ _ := this
    have h2 : 𝒟.H ^ (-(1 : ℝ)) ≤ 𝒟.t ^ 2 := by
      rw [Real.rpow_neg_one, inv_le_iff_one_le_mul₀ hH0]; linarith [hS.Ht_sq]
    exact (h1.trans (htail.trans h2)).trans (pow_le_pow_left₀ ht.le hts 2)
  · refine le_trans ?_ hsmall
    have h1 : (𝒟.R : ℝ) ^ k ≤ (𝒟.R : ℝ) ^ 8 := pow_le_pow_right₀ hR1 hk8
    calc C * (𝒟.R : ℝ) ^ 4 * ((𝒟.R : ℝ) ^ k * 𝒟.t) ≤ C * (𝒟.R : ℝ) ^ 4 * ((𝒟.R : ℝ) ^ 8 * 𝒟.t) := by gcongr
      _ = _ := by ring

/-- The numbers at one period. -/
lemma vacu_jetNums {𝒟 : VacData M σ} (hN : 𝒟.Nums) (hS : 𝒟.VacuSc) {C Kc : ℝ} (hC : 1 ≤ C) (hKc : 1 ≤ Kc)
    (hR : 2000 * (1000 * 𝒟.L) ≤ 𝒟.R) (hRC : C + 4 ≤ 𝒟.R)
    (hfin : 512 * (26 ^ 8 * Kc ^ 8 * C ^ 65) * ((𝒟.R : ℝ) ^ 756 * (Real.log 𝒟.H ^ 𝒟.P) ^ 756) * 𝒟.H ^ (-(1 / 2 : ℝ)) ≤
      𝒟.H ^ (-(19 / 40 : ℝ))) :
    𝒟.JetNums C Kc ((𝒟.R : ℝ) ^ 3 * 𝒟.t) ((𝒟.R : ℝ) ^ 8 * 𝒟.t)
      (2 * (𝒟.R * 𝒟.t) + C * (𝒟.R : ℝ) ^ 4 * ((𝒟.R : ℝ) ^ 3 * 𝒟.t)) (26 * Kc * C ^ 8 * (𝒟.R : ℝ) ^ 90)
      (𝒟.H' ^ (-(19 / 40 : ℝ))) := by
  have hL1 : 1 ≤ 𝒟.L := NeZero.pos 𝒟.L
  have hR2 : 2000 ≤ 𝒟.R := by omega
  have hR' : (2000 : ℝ) ≤ 𝒟.R := by exact_mod_cast hR2
  have hR1 : (1 : ℝ) ≤ 𝒟.R := by linarith
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  have ht := hS.t_pos
  have hH0 : 0 < 𝒟.H := by linarith [hS.H_one]
  have hC0 : 0 < C := by linarith
  have hKc0 : 0 < Kc := by linarith
  have hRle : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hrad : 𝒟.g * 𝒟.jetRad ≤ 2 * (𝒟.R : ℝ) ^ 2 * 𝒟.t := by
    unfold VacData.jetRad
    calc 𝒟.g * ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn) = (𝒟.R' : ℝ) ^ 2 * (𝒟.g * 𝒟.pn) := by ring
      _ ≤ (𝒟.R : ℝ) ^ 2 * (2 * 𝒟.t) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hRle 2) hS.gpn
          (mul_nonneg hS.g_pos.le hN.pn_pos.le) (by positivity)
      _ = _ := by ring
  have hratio : C * (𝒟.R : ℝ) ^ 4 * ((𝒟.R : ℝ) ^ 8 * 𝒟.t) / (𝒟.R * 𝒟.t) = C * (𝒟.R : ℝ) ^ 11 := by
    rw [div_eq_iff (by positivity)]; ring
  refine ⟨hS.g_pos, hS.sq, by positivity, hC0.le, hKc, by positivity, ?_, le_rfl, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · refine hrad.trans ?_
    have : 2 * (𝒟.R : ℝ) ^ 2 ≤ (𝒟.R : ℝ) ^ 3 := by nlinarith [sq_nonneg (𝒟.R : ℝ)]
    exact mul_le_mul_of_nonneg_right this ht.le
  · have h7 : (𝒟.R : ℝ) ^ 2 ≤ (𝒟.R : ℝ) ^ 7 := pow_le_pow_right₀ hR1 (by norm_num)
    have h8 : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 7 := le_self_pow₀ hR1 (by norm_num)
    have h9 : (C + 4) * (𝒟.R : ℝ) ^ 7 ≤ 𝒟.R * (𝒟.R : ℝ) ^ 7 := mul_le_mul_of_nonneg_right hRC (by positivity)
    calc _ ≤ 2 * (𝒟.R : ℝ) ^ 2 * 𝒟.t + (2 * (𝒟.R * 𝒟.t) + C * (𝒟.R : ℝ) ^ 4 * ((𝒟.R : ℝ) ^ 3 * 𝒟.t)) :=
          add_le_add_left hrad _
      _ = (2 * (𝒟.R : ℝ) ^ 2 + 2 * 𝒟.R + C * (𝒟.R : ℝ) ^ 7) * 𝒟.t := by ring
      _ ≤ (𝒟.R * (𝒟.R : ℝ) ^ 7) * 𝒟.t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ = _ := by ring
  · rw [hratio]; exact one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hR1)
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hKc) (one_le_pow₀ hC)) (one_le_pow₀ hR1)
  · rw [hratio]
    have h1 : ((𝒟.R : ℝ) ^ 8 * 𝒟.t)⁻¹ * 𝒟.g ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      have h2 : (2 : ℝ) ≤ (𝒟.R : ℝ) ^ 8 := by
        have : (𝒟.R : ℝ) ≤ (𝒟.R : ℝ) ^ 8 := le_self_pow₀ hR1 (by norm_num)
        linarith
      exact hS.g_le.trans (mul_le_mul_of_nonneg_right h2 ht.le)
    have h2 : 25 * (𝒟.R : ℝ) ^ 2 + 1 ≤ 26 * (𝒟.R : ℝ) ^ 2 := by nlinarith
    have hg0 := hS.g_pos.le
    calc _ = (25 * (𝒟.R : ℝ) ^ 2 + 1) * (Kc * (C * (𝒟.R : ℝ) ^ 11) ^ 8) * (((𝒟.R : ℝ) ^ 8 * 𝒟.t)⁻¹ * 𝒟.g) := by ring
      _ ≤ (26 * (𝒟.R : ℝ) ^ 2) * (Kc * (C * (𝒟.R : ℝ) ^ 11) ^ 8) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) h1 (by positivity) (by positivity)
      _ = _ := by ring
  · set q := Real.log 𝒟.H ^ 𝒟.P with hq
    set u : ℝ := 𝒟.H ^ (-(1 / 2 : ℝ)) with hu
    have hu0 : 0 < u := Real.rpow_pos_of_pos hH0 _
    have hu2 : 𝒟.H * u ^ 2 = 1 := vacu_half_sq hH0
    have hq1 : 1 ≤ q := hS.q_one
    have hbt : 𝒟.b * 𝒟.t ^ 3 ≤ 2 * (q ^ 756 * u) := by
      rw [hS.t_eq]
      calc 𝒟.b * (u * q) ^ 3 ≤ 2 * 𝒟.H * (u * q) ^ 3 := mul_le_mul_of_nonneg_right hS.b_up (by positivity)
        _ = 2 * (𝒟.H * u ^ 2) * (q ^ 3 * u) := by ring
        _ = 2 * (q ^ 3 * u) := by rw [hu2, mul_one]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hu0.le) (by norm_num)
            exact pow_le_pow_right₀ hq1 (by norm_num)
    have hH' : 𝒟.H ^ (-(19 / 40 : ℝ)) ≤ 𝒟.H' ^ (-(19 / 40 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [hN.one_le_H']) hN.H'_le (by norm_num)
    refine le_trans ?_ (hfin.trans hH')
    have hX : 0 ≤ 256 * (26 ^ 8 * Kc ^ 8 * C ^ 65) * (𝒟.R : ℝ) ^ 756 := by positivity
    calc _ = 256 * (26 ^ 8 * Kc ^ 8 * C ^ 65) * (𝒟.R : ℝ) ^ 756 * (𝒟.b * 𝒟.t ^ 3) := by ring
      _ ≤ 256 * (26 ^ 8 * Kc ^ 8 * C ^ 65) * (𝒟.R : ℝ) ^ 756 * (2 * (q ^ 756 * u)) := mul_le_mul_of_nonneg_left hbt hX
      _ = _ := by ring

/-! ### 3. The regime -/

/-- The error of the cut precision is small for large radii. -/
lemma vacu_prec {𝒟 : VacData M σ} (hL : 6 ≤ 𝒟.L) (hR2 : 2000 ≤ 𝒟.R) (hH : 0 < 𝒟.H)
    (h1 : Real.exp (-(𝒟.fam.m_op / 2000 * (𝒟.R : ℝ))) ≤ 𝒟.H ^ (-(1 : ℝ)))
    (h2 : famKExpConst 𝒟.fam / (holePrecLowerConst 𝒟.L / 2) ≤ 𝒟.H) :
    cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2 := by
  have hop := 𝒟.fam.hm_op
  have hhp := holePrecLowerConst_pos hL
  have h3 : Real.exp (-(𝒟.fam.m_op * (4 * (kernelRange 𝒟.R : ℝ)))) ≤ Real.exp (-(𝒟.fam.m_op / 2000 * (𝒟.R : ℝ))) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h4 := vacu_range hR2
    have h5 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
    calc 𝒟.fam.m_op / 2000 * (𝒟.R : ℝ) = 𝒟.fam.m_op * ((𝒟.R : ℝ) / 2000) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hop.le
  have h4 : 0 ≤ famKExpConst 𝒟.fam := envq_famK_nonneg 𝒟.fam
  unfold cutPrecErr
  refine (mul_le_mul_of_nonneg_left (h3.trans h1) h4).trans ?_
  rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hH]
  rwa [div_le_iff₀ (by positivity), mul_comm] at h2

/-- **Size of a vertex with its cutoff**, with eight derivatives in the normalized angles, for every field. -/
theorem vacx_cutV_jet_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ (i : StepModel.VacIdx m 𝒟.L) Z,
      JetLe 𝒟.jetDom (𝒟.H' ^ (-(19 / 40 : ℝ))) fun y => 𝒟.cutV m (𝒟.torV m y) i Z := by
  obtain ⟨r₁, c, C, hpos, hwin⟩ := vacu_window hT
  obtain ⟨Kc, hKc, hcut⟩ := envx_cut_jet M.dim
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  obtain ⟨hr₁, hc, hC⟩ := hpos fr.L fr.fam fr.spec β
  set r₀ := r₁ fr.L fr.fam fr.spec β with hr₀
  set c₀ := c fr.L fr.fam fr.spec β with hc₀
  set C₀ := C fr.L fr.fam fr.spec β with hC₀
  have hop := fr.fam.hm_op
  have hshift : Tendsto (fun H' : ℝ => H' + blockGamma M fr.L) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have e1 := hshift.eventually (eventually_le_levelRad (max (2000 * (1000 * fr.L)) (C₀ + 4)))
  have e2 := hshift.eventually (vacq_exp_small (show 0 < c₀ / 2000 by positivity) 1)
  have e3 := hshift.eventually (eventually_polylog_mul_le (C₀ / r₀) 12 P (show (-(1 / 2 : ℝ)) < 0 by norm_num))
  have e4 := hshift.eventually (eventually_polylog_mul_le (512 * (26 ^ 8 * Kc ^ 8 * C₀ ^ 65)) 756 P
    (show (-(1 / 2 : ℝ)) < -(19 / 40 : ℝ) by norm_num))
  have e5 := hshift.eventually (vacq_exp_small (show 0 < fr.fam.m_op / 2000 by positivity) 1)
  have e6 := hshift.eventually_ge_atTop (famKExpConst fr.fam / (holePrecLowerConst fr.L / 2))
  filter_upwards [nums_of_frame (σ := σ) hfr hβ Cadm hP, e1, e2, e3, e4, e5, e6]
    with H' hnum e1 e2 e3 e4 e5 e6 h b lists lists' al ka hD V hV
  have hN := hnum h b lists lists' al ka hD
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hS : 𝒟.VacuSc := vacu_sc hN hD.b_low hD.b_up hP
  have hR1 : ((2000 * (1000 * 𝒟.L) : ℕ) : ℝ) ≤ 𝒟.R := by push_cast; exact (le_max_left _ _).trans e1
  have hR : 2000 * (1000 * 𝒟.L) ≤ 𝒟.R := by exact_mod_cast hR1
  have hRC : C₀ + 4 ≤ 𝒟.R := (le_max_right _ _).trans e1
  have hR2 : 2000 ≤ 𝒟.R := by have := NeZero.pos 𝒟.L; omega
  have hH0 : 0 < 𝒟.H := by linarith [hS.H_one]
  have hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2 := vacu_prec H.six hR2 hH0 e5 e6
  have hsmall : C₀ * (𝒟.R : ℝ) ^ 12 * 𝒟.t ≤ r₀ := by
    have h1 : C₀ / r₀ * ((𝒟.R : ℝ) ^ 12 * (Real.log 𝒟.H ^ 𝒟.P) ^ 12) * 𝒟.H ^ (-(1 / 2 : ℝ)) ≤ 1 := by
      have h2 := e3
      rw [Real.rpow_zero] at h2
      exact h2
    have h2 : Real.log 𝒟.H ^ 𝒟.P ≤ (Real.log 𝒟.H ^ 𝒟.P) ^ 12 := le_self_pow₀ hS.q_one (by norm_num)
    have h3 : C₀ * (𝒟.R : ℝ) ^ 12 * 𝒟.t ≤
        r₀ * (C₀ / r₀ * ((𝒟.R : ℝ) ^ 12 * (Real.log 𝒟.H ^ 𝒟.P) ^ 12) * 𝒟.H ^ (-(1 / 2 : ℝ))) := by
      rw [hS.t_eq]
      have h4 : 0 ≤ C₀ * (𝒟.R : ℝ) ^ 12 * 𝒟.H ^ (-(1 / 2 : ℝ)) := by positivity
      calc _ = C₀ * (𝒟.R : ℝ) ^ 12 * 𝒟.H ^ (-(1 / 2 : ℝ)) * Real.log 𝒟.H ^ 𝒟.P := by ring
        _ ≤ C₀ * (𝒟.R : ℝ) ^ 12 * 𝒟.H ^ (-(1 / 2 : ℝ)) * (Real.log 𝒟.H ^ 𝒟.P) ^ 12 := mul_le_mul_of_nonneg_left h2 h4
        _ = _ := by field_simp
    exact h3.trans (mul_le_of_le_one_right hr₁.le h1)
  have hok : ∀ k : ℕ, 3 ≤ k → k ≤ 8 → 𝒟.WinOK β r₀ c₀ C₀ ((𝒟.R : ℝ) ^ k * 𝒟.t) := fun k h3 h8 =>
    vacu_winOK hS hc hC H.six H.hhist hprec H.wt hD.cap hR e2 hsmall h3 h8
  have hTe : 𝒟.T = T := hfr.T_eq
  have hβ0 : 0 ≤ β := by linarith
  refine ⟨0, fun m _ _ i Z => vacu_cutV_of (vacu_jetNums hN hS hC hKc hR hRC e4) hcut i (fun w hw x hx => ?_)
    (fun z hz w hw => hwin hσ.le 𝒟 hTe hβ0 (hok 8 (by norm_num) le_rfl) m z i hz w hw) Z⟩
  exact (hwin hσ.le 𝒟 hTe hβ0 (hok 3 le_rfl (by norm_num)) m 0 i (fun x _ a => by
    change |(0 : ℝ)| ≤ 1
    rw [abs_zero]; exact zero_le_one) w hw).1 x hx

end PCMMassGap
