-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPjMom30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpPjSub30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolLaw30B
import Mathlib

/-!
# Section 3, the vacuum part: size of the polynomials of the vertices

`vacx_pol_jet_proof`: the polynomials have order one, with a factor whose eighth moment under the short law is bounded.
Sites outside of `regTor` contribute `exp(-c R')`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### The result -/

/-- The powers of the scales that occur. -/
lemma vacr_jetRad_pow {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (hN : 𝒟.Nums) :
    𝒟.jetRad ^ 6 ≤ (levelRad 𝒟.H' : ℝ) ^ 12 * (Real.log 𝒟.H' ^ 𝒟.P) ^ 12 := by
  have hp := hN.one_le_pn
  change ((𝒟.R' : ℝ) ^ 2 * 𝒟.pn) ^ 6 ≤ (𝒟.R' : ℝ) ^ 12 * 𝒟.pn ^ 12
  calc _ = (𝒟.R' : ℝ) ^ 12 * 𝒟.pn ^ 6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (by norm_num)) (by positivity)

lemma vacr_g_le {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ} (hN : 𝒟.Nums) : 𝒟.g ≤ 2 * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by
  have hH : 0 < 𝒟.H' := by linarith [hN.one_le_H']
  have hb : 0 < 𝒟.b := by linarith [hN.b_one]
  have h1 : 𝒟.b⁻¹ ≤ 4 * 𝒟.H'⁻¹ := by
    rw [inv_le_comm₀ hb (by positivity)]
    calc (4 * 𝒟.H'⁻¹)⁻¹ = 𝒟.H' / 4 := by field_simp
      _ ≤ _ := by linarith [hN.b_ge]
  have h2 : (𝒟.H' ^ (-(1 / 2 : ℝ))) ^ 2 = 𝒟.H'⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le, ← Real.rpow_neg_one]
    congr 1; norm_num
  refine Real.sqrt_le_iff.mpr ⟨by positivity, h1.trans (le_of_eq ?_)⟩
  rw [mul_pow, h2]; norm_num

/-- **The polynomials.** They have order one, with a factor whose eighth moment under the short law is bounded. Sites
outside of `regTor` contribute `exp(-c R)`. -/
theorem vacx_pol_jet_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 V => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ O : TorusSite m,
      ∃ φ : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) → ℝ, (∀ Z, 1 ≤ φ Z) ∧
        Integrable (fun Z => φ Z ^ 8) (𝒟.model.law m) ∧ ∫ Z, φ Z ^ 8 ∂(𝒟.model.law m) ≤ 𝒟.H' ^ (1 / 100 : ℝ) ∧
        Measurable φ ∧ (∀ y ∈ 𝒟.jetDom, Measurable fun Z => 𝒟.polAt m V y O Z) ∧
        ∀ Z, JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 20 : ℝ)) * φ Z) (fun y => 𝒟.polAt m V y O Z) ∧
          JetLe 𝒟.jetDom (𝒟.H' ^ (-(9 / 4 : ℝ)) * φ Z) fun y =>
            𝒟.polAt m V y O Z - 𝒟.polAt m V y O (𝒟.cutZ m O Z) := by
  obtain ⟨Cj, hCj, hjet⟩ := vacx_poly_jet 6
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨0, fun Cadm P hP => ?_⟩⟩
  obtain ⟨Kc, c, r₀, hKc, hc, hcov⟩ := vacq_window_cov H.six fr.fam H.hhist
  have hτ2 : 0 < τ / 2 := half_pos H.τ_pos
  obtain ⟨D, hD0, hφ⟩ := vacr_phi_int (M := M) (L := fr.L) hτ2 (K := Kc) (by linarith)
  filter_upwards [nums_of_frame hfr hβ Cadm hP, eventually_le_levelRad r₀, vacq_exp_small hτ2 3,
    eventually_polylog_mul_le (Cj * (8 * B)) 12 P (show (-(1 / 2 : ℝ)) < -(9 / 20 : ℝ) by norm_num),
    eventually_polylog_mul_le (Cj * (8 * B * Real.exp τ)) 12 P (show (-(3 : ℝ)) < -(9 / 4 : ℝ) by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 100 by norm_num)).eventually_ge_atTop D, eventually_gt_atTop 0]
    with H' h1 h2 h3 h4 h5 h6 hH0 h b lists lists' al ka hD V hV
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hN : 𝒟.Nums := h1 h b lists lists' al ka hD
  obtain ⟨s, hsh, hsl, hVs⟩ := hV
  obtain ⟨hVc, hcount⟩ := hVs.core H.τ_pos.le
  refine ⟨0, fun m _ _ O => ?_⟩
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  obtain ⟨⟨Q, c', hQ⟩, hw, -, -⟩ := hcov h m 𝒟.R (h2.trans hRR)
  have hQw : IsPrec (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)) _ c' := vacq_isPrec_color hQ M.dim
  have hdiag : ∀ i, vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R) i i ≤ Kc := fun i => by
    unfold vacq_col
    rw [Matrix.of_apply, ite_eq_left rfl]
    exact (le_abs_self _).trans (hw _ _)
  obtain ⟨i1, i2⟩ := hφ m O hQw.posSemidef hdiag
  have hg0 := vacq_g_nonneg (𝒟 := 𝒟)
  have hg1 := vacq_g_le_one hN
  have hρ := vacq_jetRad hN
  have hρ0 : 0 ≤ 𝒟.jetRad ^ 6 := by positivity
  have hpow := vacr_jetRad_pow hN
  have hφ0 : ∀ Z, 0 ≤ vacr_phi (M := M) (L := 𝒟.L) (τ / 2) O Z ^ 6 := fun Z =>
    pow_nonneg (by linarith [vacr_two_le_phi (L := 𝒟.L) (τ / 2) O Z]) 6
  have n1 : Cj * 𝒟.jetRad ^ 6 * (4 * 𝒟.g * B) ≤ H' ^ (-(9 / 20 : ℝ)) := by
    refine le_trans ?_ h4
    have hg := vacr_g_le hN
    calc Cj * 𝒟.jetRad ^ 6 * (4 * 𝒟.g * B) ≤
          Cj * ((levelRad 𝒟.H' : ℝ) ^ 12 * (Real.log 𝒟.H' ^ 𝒟.P) ^ 12) * (4 * (2 * 𝒟.H' ^ (-(1 / 2 : ℝ))) * B) := by
          gcongr
      _ = Cj * (8 * B) * ((levelRad 𝒟.H' : ℝ) ^ 12 * (Real.log 𝒟.H' ^ 𝒟.P) ^ 12) * 𝒟.H' ^ (-(1 / 2 : ℝ)) := by ring
  have n2 : Cj * 𝒟.jetRad ^ 6 * (8 * B * (Real.exp τ * Real.exp (-(τ / 2 * 𝒟.R')))) ≤ H' ^ (-(9 / 4 : ℝ)) := by
    refine le_trans ?_ h5
    have h7 : Real.exp (-(τ / 2 * 𝒟.R')) ≤ 𝒟.H' ^ (-(3 : ℝ)) := h3
    calc Cj * 𝒟.jetRad ^ 6 * (8 * B * (Real.exp τ * Real.exp (-(τ / 2 * 𝒟.R')))) ≤
          Cj * ((levelRad 𝒟.H' : ℝ) ^ 12 * (Real.log 𝒟.H' ^ 𝒟.P) ^ 12) * (8 * B * (Real.exp τ * 𝒟.H' ^ (-(3 : ℝ)))) := by
          gcongr
      _ = Cj * (8 * B * Real.exp τ) * ((levelRad 𝒟.H' : ℝ) ^ 12 * (Real.log 𝒟.H' ^ 𝒟.P) ^ 12) * 𝒟.H' ^ (-(3 : ℝ)) := by
          ring
  rw [vacq_law_short]
  simp only [vacq_pol_core 𝒟 m V]
  refine ⟨fun Z => vacr_phi (L := 𝒟.L) (τ / 2) O Z ^ 6, fun Z => one_le_pow₀ (by
    linarith [vacr_two_le_phi (L := 𝒟.L) (τ / 2) O Z]), i1, i2.trans h6, (vacr_phi_meas (τ / 2) O).pow_const 6,
    fun y _ => ?_, fun Z => ⟨?_, ?_⟩⟩
  · have hy : ∀ x a, |y x a| ≤ ‖y‖ := fun x a => by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (y x) a).trans (norm_le_pi_norm y x)
    unfold VacData.polAt
    exact Finset.measurable_fun_sum _ fun j _ => (measurable_ev H.τ_pos.le hVc.bd hcount (norm_nonneg y)
      (vacq_torY_le 𝒟 (norm_nonneg y) hy) j (cen O)).const_mul _
  · obtain ⟨p, hp1, hp2⟩ := vacr_pol_poly 𝒟 H.τ_pos.le hVc O Z
    refine vacq_jet 𝒟 hjet hp1 (η := 4 * 𝒟.g * B * vacr_phi (L := 𝒟.L) (τ / 2) O Z ^ 6)
      (mul_nonneg (by positivity) (hφ0 Z)) hρ (fun y hy => ?_) ?_ hp2
    · rw [← hp2]; exact (vacr_pol_unit 𝒟 H.τ_pos.le hVc hB hg1 O Z hy).1
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n1 (hφ0 Z)
  · obtain ⟨p, hp1, hp2⟩ := vacr_pol_poly 𝒟 H.τ_pos.le hVc O Z
    obtain ⟨q, hq1, hq2⟩ := vacr_pol_poly 𝒟 H.τ_pos.le hVc O (𝒟.cutZ m O Z)
    have he : ∀ y : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ, 𝒟.polAt m (fun j => (V j).core) y O Z -
        𝒟.polAt m (fun j => (V j).core) y O (𝒟.cutZ m O Z) = (p - q).eval fun i => y i.1 i.2 := fun y => by
      rw [map_sub, hp2, hq2]
    refine vacq_jet 𝒟 hjet ((MvPolynomial.totalDegree_sub _ _).trans (max_le hp1 hq1))
      (η := 8 * B * (Real.exp τ * Real.exp (-(τ / 2 * 𝒟.R'))) * vacr_phi (L := 𝒟.L) (τ / 2) O Z ^ 6)
      (mul_nonneg (by positivity) (hφ0 Z)) hρ (fun y hy => ?_) ?_ he
    · rw [← he]; exact (vacr_pol_unit 𝒟 H.τ_pos.le hVc hB hg1 O Z hy).2
    · rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right n2 (hφ0 Z)

end PCMMassGap
