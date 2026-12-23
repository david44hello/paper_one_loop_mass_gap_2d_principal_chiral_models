-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCutPol30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpAngle30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJetV30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowCum30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolLaw30B
public import PCMMassGap.Proofs.SectionThreeVacuumPolFull30B
public import PCMMassGap.Proofs.SectionThreeVacuumShortExpJet30B
import Mathlib

/-!
# Section 3, the vacuum part: the short part of the logarithm against the complete kernels

`low_vs_full`: `lowAnchor` is minus the expansion of `anchorLog` for the complete kernels. It follows from the four
comparisons of `SectionThreeVacuumShortExp30B`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical Filter

/-- The elementary relations between the scales hold in the regime. -/
theorem vacx_nums {M : PCMGroupRep} {hM : IsSimpleNonAbelianModel M}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {d0 σ : ℝ} :
    VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.Nums ∧ 𝒟.T = T := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [nums_of_frame hfr hB Cadm hP] with H' h1 h b lists lists' al ka hD
  exact ⟨h1 h b lists lists' al ka hD, hfr.T_eq⟩

section Zero

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : VacData M σ}

lemma vacx_zero_mem (h : 𝒟.Nums) : (0 : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) ∈ 𝒟.jetDom := by
  have hR : (0 : ℝ) < 𝒟.R' := by exact_mod_cast h.one_le_R'
  have hp := h.pn_pos
  refine ⟨?_, fun e h1 h2 => ?_⟩
  · rw [norm_zero]; unfold VacData.jetRad; positivity
  · simp only [Pi.zero_apply, sub_self, norm_zero]
    exact mul_pos (Real.sqrt_pos.mpr hR) hp

lemma vacx_extBall_zero : 𝒟.extBall (0 : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) = 0 := by
  funext x a
  unfold VacData.extBall
  split_ifs <;> rfl

lemma vacx_expCfg_zero (hT : IsLieFrame M 𝒟.T) :
    𝒟.expCfg 𝒟.g (𝒟.extBall (0 : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ)) = fun _ => 1 := by
  rw [vacx_extBall_zero]
  funext x
  apply M.ρ_faithful
  unfold VacData.expCfg
  rw [hT.rho_expG, map_one]
  simp

end Zero

/-- **The short part of the logarithm against the complete kernels.** At one anchor the connected sums with at
most four letters are minus the expansion of `anchorLog` for the complete kernels, on every large torus. -/
theorem low_vs_full (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ c, 𝒟.FullExp m c →
      JetLe 𝒟.jetDom (𝒟.H' ^ (-(21 / 10 : ℝ))) fun y =>
        𝒟.lowAnchor (𝒟.expCfg 𝒟.g (𝒟.extBall y)) - 𝒟.lowAnchor (fun _ => 1) + 𝒟.expValue m c y := by
  have h0 := vacx_cut_pol_of_parts M hM T hT K d0 hσ (vacx_angle_proof M hM T hT K d0 hσ)
    (vacx_cutV_jet_proof M hM T hT K d0 hσ)
  have h2 := (h0.and ((vacx_law_proof M hM T hT K d0 hσ).and
    (vacx_pol_full_proof M hM T hT K d0 hσ))).exists hT hσ
  refine ((vacx_low_cum_proof G_kp M hM T hT K d0 hσ).and (h2.and vacx_nums)).mono ?_
  rintro 𝒟 ε - ⟨⟨m₁, h1⟩, ⟨V, ⟨m₂, h2⟩, ⟨m₃, h3⟩, m₄, h4⟩, hN, hTe⟩
  refine ⟨m₁ + m₂ + m₃ + m₄, fun m _ hm c hc => ?_⟩
  have k1 := h1 m (by omega)
  have k2 := h2 m (by omega)
  have k3 := h3 m (by omega)
  have k4 := h4 m (by omega) c hc
  have hD : JetLe 𝒟.jetDom (4 * 𝒟.quarter) fun y => 𝒟.lowAnchor (𝒟.expCfg 𝒟.g (𝒟.extBall y)) +
      ∑ k : Fin 5, (c k).eval (𝒟.extTor m y) * 𝒟.g ^ (k : ℕ) :=
    ((vacx_jet_sub (vacx_jet_sub (vacx_jet_sub k1 k2) k3) k4).mono (le_of_eq (by ring))).congr fun y => by ring
  have h0 := vacx_jet_abs hD (vacx_zero_mem hN)
  have hE : 𝒟.extTor m (0 : {x // x ∈ 𝒟.ball} → Fin M.dim → ℝ) = 0 := by
    funext p; unfold VacData.extTor; rw [vacx_extBall_zero]; rfl
  simp only [hE] at h0
  rw [vacx_expCfg_zero (hTe ▸ hT)] at h0
  refine ((hD.add (vacx_jet_const (D := 𝒟.jetDom) ((abs_neg _).le.trans h0))).mono ?_).congr fun y => ?_
  · unfold VacData.quarter; linarith
  · unfold VacData.expValue
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring

end PCMMassGap
