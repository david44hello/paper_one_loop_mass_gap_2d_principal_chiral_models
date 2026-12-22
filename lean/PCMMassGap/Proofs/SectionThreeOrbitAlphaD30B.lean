-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaA30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaB30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaC30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDShift30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDRight30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the second order of the whole torus

One integral is expanded in two charts. The second orders agree, so the second orders of all anchors add up to `alpMean`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The second order of the whole torus.** -/
theorem alp_total (H : TorCtx M T L fam spec τ) (hσ : 0 < σ) {β B r : ℝ} (hB : 0 ≤ B) (hr : 0 < r) {s : DI M L σ β}
    {V : Fin 4 → Fam (Leg M.dim)} (hV : VertexOrders M T fam spec s τ B r V) (n : ℕ) [NeZero n]
    (Y : TorusSite n → Fin M.dim → ℝ) :
    ∑ O : TorusSite n, expCoef ((fullModel T fam spec s.h s.l).law n) (vCo (L := L) V fun x => Y (O + x))
      (wCo (L := L) V fun x => Y (O + x)) 2 = alpMean T fam spec s.h s.l n Y := by
  obtain ⟨ρ₁, hρ₁, hleft⟩ := ald_left H hσ.le hB hr hV n Y
  obtain ⟨ρ₂, hρ₂, hright⟩ := ald_right H hσ s.h s.l n Y
  obtain ⟨ρ₃, hρ₃, hchart⟩ := alp_chart H s.h s.l n Y
  set r₁ : ℝ := min ρ₁ (min ρ₂ ρ₃) with hr₁
  have hr₁0 : 0 < r₁ := lt_min hρ₁ (lt_min hρ₂ hρ₃)
  obtain ⟨C₁, g₁, hg₁, h1⟩ := hleft r₁ hr₁0 (min_le_left _ _)
  obtain ⟨C₂, g₂, hg₂, h2⟩ := hright r₁ hr₁0 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨g₃, hg₃, h3⟩ := hchart r₁ hr₁0 ((min_le_right _ _).trans (min_le_right _ _))
  set μ := (fullModel T fam spec s.h s.l).law n with hμ
  -- the integral in the second chart
  have key : ∀ g, 0 < g → g ≤ min g₁ (min g₂ g₃) →
      |∫ Z in {Z | ∀ p, |g * Z p| ≤ r₁},
          Real.exp (-(fullModel T fam spec s.h s.l).totalVertex n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z) ∂μ -
        (1 - g * 0 + g ^ 2 * (-alpMean T fam spec s.h s.l n Y))| ≤ C₂ * g ^ 3 := fun g hg hgg => by
    obtain ⟨D, hD, hin, hout, hF⟩ := h3 g hg (hgg.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h4 := h2 g hg (hgg.trans ((min_le_right _ _).trans (min_le_left _ _))) D hD hin hout
    have hq : ∀ x, Measurable fun q : TorusConfig M (n * L) => q x := fun x => measurable_pi_apply x
    have h5 := hF (fun q => Real.exp (-((g ^ 2)⁻¹ * alpAction fam spec s.h n (cfgOf T fun x a => g * Y x a) q +
      ∑ x, listsAt T s.l (g ^ 2)⁻¹ (fun _ => True) (anchoredCfg q x))))
      (Real.measurable_exp.comp (((ald_action_meas H.proj s.h n _ hq).const_mul _).add
        (ald_lists_meas H.frame hσ.le s.l _ (n * L) hq)).neg)
    have e1 : ∀ Z, Real.exp (-(fullModel T fam spec s.h s.l).totalVertex n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z) =
        Real.exp (-((g ^ 2)⁻¹ * alpAction fam spec s.h n (cfgOf T fun x a => g * Y x a)
            ((fullModel T fam spec s.h s.l).spin n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z) +
          ∑ x, listsAt T s.l (g ^ 2)⁻¹ (fun _ => True)
            (anchoredCfg ((fullModel T fam spec s.h s.l).spin n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z) x))) *
        Real.exp (-∑ x, logHaar M T
          ((fullModel T fam spec s.h s.l).angle n (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z x)) *
        Real.exp (alpGauss fam s.h n fun x a => Z (x, a)) := fun Z => by
      have h6 := alp_action H s.h s.l n (b := (g ^ 2)⁻¹) (by positivity) (cfgOf T fun x a => g * Y x a) Z
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      linarith
    have e2 : ∀ Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim),
        Real.exp (-aldS T fam spec s.h s.l n Y g fun x a => alpPred fam s.h n Y x a + Z (x, a)) =
        Real.exp (-((g ^ 2)⁻¹ * alpAction fam spec s.h n (cfgOf T fun x a => g * Y x a)
            (cfgOf T fun x a => g * (alpPred fam s.h n Y x a + Z (x, a))) +
          ∑ x, listsAt T s.l (g ^ 2)⁻¹ (fun _ => True)
            (anchoredCfg (cfgOf T fun x a => g * (alpPred fam s.h n Y x a + Z (x, a))) x))) *
        Real.exp (-∑ x, logHaar M T fun a => g * (alpPred fam s.h n Y x a + Z (x, a))) *
        Real.exp (alpGauss fam s.h n fun x a => Z (x, a)) := fun Z => by
      rw [← Real.exp_add, ← Real.exp_add]
      unfold aldS
      simp only [add_sub_cancel_left]
      congr 1
      ring
    simp only [e1]
    rw [h5]
    simp only [e2] at h4
    have e3 : 1 - g * 0 + g ^ 2 * (-alpMean T fam spec s.h s.l n Y) = 1 - g ^ 2 * alpMean T fam spec s.h s.l n Y := by ring
    rw [e3]
    exact h4
  -- the coefficients agree
  obtain ⟨ha, hb⟩ := ald_unique (lt_min hg₁ (lt_min hg₂ hg₃)) (fun g hg hgg => h1 g hg (hgg.trans (min_le_left _ _))) key
  rw [ald_anchor_sum H hB hV n Y, ha]
  linarith

end PCMMassGap
