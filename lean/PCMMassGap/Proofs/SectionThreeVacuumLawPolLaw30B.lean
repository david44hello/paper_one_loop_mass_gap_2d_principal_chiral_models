-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
import Mathlib

/-!
# Section 3, the vacuum part: change of the law

`vacx_law_proof`: for the polynomials of the vertices the window covariance may be replaced by the complete covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

lemma vacq_pickOrd_pos {n : ℕ} (js : Fin (n + 1) → Fin 4) : 1 ≤ pickOrd js := by
  unfold pickOrd
  refine le_trans ?_ (Finset.single_le_sum (f := fun t => (js t : ℕ) + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0))
  omega

/-- Bound of a sum over orders and near anchors. -/
lemma vacq_sum_le {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (hN : 𝒟.Nums) (m : ℕ) [NeZero m]
    (X : ∀ n : ℕ, (Fin (n + 1) → Fin 4) → (Fin n → TorusSite m) → ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hX : ∀ n js O, |X n js O| ≤ b n) :
    |∑ n ∈ Finset.range 4, pickWt n * ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m,
        ∑ js : Fin (n + 1) → Fin 4, X n js O| ≤
      (∑ n ∈ Finset.range 4, 4 ^ (n + 1) * b n) * (2 ^ 45 * (𝒟.R' : ℝ) ^ 6) := by
  have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have hc := vacq_card_near hN m
  have hc1 : (1 : ℝ) ≤ 2 ^ 15 * (𝒟.R' : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hR)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn3 : n ≤ 3 := by have := Finset.mem_range.mp hn; omega
  rw [abs_mul]
  have h1 : |∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, ∑ js : Fin (n + 1) → Fin 4, X n js O| ≤
      ((𝒟.nearTor m).card : ℝ) ^ n * (4 ^ (n + 1) * b n) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ O ∈ Fintype.piFinset fun _ : Fin n => 𝒟.nearTor m, (4 : ℝ) ^ (n + 1) * b n :=
          Finset.sum_le_sum fun O _ => (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun js _ => hX n js O).trans (le_of_eq (by simp)))
      _ = _ := by rw [Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]; push_cast; ring
  have h2 : ((𝒟.nearTor m).card : ℝ) ^ n ≤ 2 ^ 45 * (𝒟.R' : ℝ) ^ 6 := by
    calc _ ≤ (2 ^ 15 * (𝒟.R' : ℝ) ^ 2) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) hc n
      _ ≤ (2 ^ 15 * (𝒟.R' : ℝ) ^ 2) ^ 3 := pow_le_pow_right₀ hc1 hn3
      _ = _ := by ring
  have h3 : 0 ≤ (4 : ℝ) ^ (n + 1) * b n := mul_nonneg (by positivity) (hb n)
  calc _ ≤ 1 * (((𝒟.nearTor m).card : ℝ) ^ n * (4 ^ (n + 1) * b n)) :=
        mul_le_mul (abs_pickWt_le n) h1 (abs_nonneg _) zero_le_one
    _ ≤ (2 ^ 45 * (𝒟.R' : ℝ) ^ 6) * (4 ^ (n + 1) * b n) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_right h2 h3
    _ = _ := mul_comm _ _

/-- The coefficient families may be replaced by the families without vanishing coefficients. -/
lemma vacq_pol_core {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (V : Fin 4 → Fam (Leg M.dim)) :
    𝒟.polAt m V = 𝒟.polAt m fun j => (V j).core := by
  funext y O Z
  unfold VacData.polAt
  simp only [Fam.core_ev]

/-- **Change of the law.** For the polynomials the window covariance may be replaced by the complete covariance. -/
theorem vacx_law_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 V => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m →
      JetLe 𝒟.jetDom 𝒟.quarter fun y =>
        𝒟.cumAt m (𝒟.model.law m) (𝒟.polAt m V y) - 𝒟.cumAt m (𝒟.full.law m) (𝒟.polAt m V y) := by
  obtain ⟨Cj, hCj, hjet⟩ := vacx_poly_jet 24
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  obtain ⟨Kc, c, r₀, hKc, hc, hcov⟩ := vacq_window_cov H.six fr.fam H.hhist
  choose Kl hKl hlip using fun n : ℕ => vacq_exp_lip n hKc
  set CN : ℝ := ∑ n ∈ Finset.range 4, 4 ^ (n + 1) * (Kl n * Kc * B ^ (n + 1)) with hCN
  have hCN0 : 0 ≤ CN := Finset.sum_nonneg fun n _ => by have := hKl n; positivity
  filter_upwards [nums_of_frame hfr hβ Cadm hP, eventually_le_levelRad r₀, vacq_exp_small hc (5 / 2),
    vacq_size (M := M) (σ := σ) (Cj * CN * 2 ^ 45) P, eventually_gt_atTop 0]
    with H' h1 h2 h3 h4 hH0 h b lists lists' al ka hD V hV
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hN : 𝒟.Nums := h1 h b lists lists' al ka hD
  obtain ⟨s, hsh, hsl, hVs⟩ := hV
  obtain ⟨hVc, hcount⟩ := hVs.core H.τ_pos.le
  refine ⟨0, fun m _ _ => ?_⟩
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hr₀ : r₀ ≤ (𝒟.R : ℝ) := h2.trans hRR
  obtain ⟨⟨Q, c', hQ⟩, hw, ht, hd⟩ := hcov h m 𝒟.R hr₀
  have hQw : IsPrec (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)) _ c' := vacq_isPrec_color hQ M.dim
  have hQt : IsPrec (vacq_col M.dim (torusC 𝒟.fam 𝒟.h m)) _ (holePrecLowerConst 𝒟.L) :=
    isPrec_colorCov H.six fr.fam H.hhist h m M.dim
  set η : ℝ := Kc * Real.exp (-(c * 𝒟.R)) with hη
  have hη0 : 0 ≤ η := by positivity
  rw [vacq_law_short, vacq_law_full]
  simp only [vacq_pol_core 𝒟 m V]
  obtain ⟨p, hp1, hp2⟩ := vacq_cumAt_poly 𝒟 H.τ_pos.le hVc (vacq_integrable_mprod hQw)
  obtain ⟨q, hq1, hq2⟩ := vacq_cumAt_poly 𝒟 H.τ_pos.le hVc (vacq_integrable_mprod hQt)
  refine vacq_jet 𝒟 (N := 24) (C := Cj) hjet (p := p - q)
    ((MvPolynomial.totalDegree_sub _ _).trans (max_le hp1 hq1))
    (η := CN * (2 ^ 45 * (𝒟.R' : ℝ) ^ 6) * Real.exp (-(c * 𝒟.R))) (by positivity) (vacq_jetRad hN) (fun y hy => ?_) ?_
    fun y => by rw [map_sub, hp2, hq2]
  · rw [map_sub, hp2, hq2, vacq_cumAt_eq 𝒟 H.τ_pos.le hVc hcount hB hQw hy,
      vacq_cumAt_eq 𝒟 H.τ_pos.le hVc hcount hB hQt hy, ← Finset.sum_sub_distrib]
    have hg0 := vacq_g_nonneg (𝒟 := 𝒟)
    have hg1 := vacq_g_le_one hN
    have h5 := vacq_sum_le hN m (fun n js O => 𝒟.g ^ pickOrd js *
        vacq_exp (windowCov 𝒟.fam 𝒟.h m 𝒟.R) (fun j => (V j).core) (𝒟.torY m y) js (fun t => cen (O t)) -
      𝒟.g ^ pickOrd js * vacq_exp (torusC 𝒟.fam 𝒟.h m) (fun j => (V j).core) (𝒟.torY m y) js fun t => cen (O t))
      (fun n => Kl n * η * B ^ (n + 1)) (fun n => by have := hKl n; positivity) fun n js O => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hg0 _)]
        have h6 := hlip n H.τ_pos.le hVc hcount hB hQw hQt hη0 hw ht hd (vacq_torY_le 𝒟 zero_le_one hy) js
          fun t => cen (O t)
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hg0 hg1)).trans h6
    refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
    · congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun O _ => (Finset.sum_sub_distrib _ _).symm
    · rw [hCN, hη, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun n _ => by ring
  · have h5 := h4 𝒟 rfl rfl hN
    have h6 : Real.exp (-(c * 𝒟.R)) ≤ H' ^ (-(5 / 2) : ℝ) := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h3
      exact neg_le_neg (mul_le_mul_of_nonneg_left hRR hc.le)
    have h7 : 0 ≤ Cj * CN * 2 ^ 45 * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) := by
      have := vacq_jetRad hN; positivity
    calc _ = Cj * CN * 2 ^ 45 * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) * Real.exp (-(c * 𝒟.R)) := by ring
      _ ≤ Cj * CN * 2 ^ 45 * (𝒟.jetRad ^ 24 * (𝒟.R' : ℝ) ^ 6) * H' ^ (-(5 / 2) : ℝ) := mul_le_mul_of_nonneg_left h6 h7
      _ ≤ _ := h5

end PCMMassGap
