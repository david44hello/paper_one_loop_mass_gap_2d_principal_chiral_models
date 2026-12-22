-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorFam30B
public import PCMMassGap.Proofs.SectionThreeGasSectorPoint30B
public import PCMMassGap.Proofs.SectionThreeGasSectorChange30B
public import PCMMassGap.Proofs.SectionThreeGasSectorInt30B
import Mathlib

/-!
# Sector identity for fixed data

`v1.tex` lines 1013-1066. The identity from the expansions into families, the pointwise identity, the change of
variables and the integrability.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- One sector: the integral of the original density is, up to a constant that does not depend on the sector,
the integral of the prepared one. -/
theorem sec_sector (h : 𝒟.SecOK) (w : 𝒟.SecWin m) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L))
    (C : Finset (Atom m 𝒟.L)) (hC : 𝒟.SecCovFam m C) (V : TorusConfig M m)
    (hout : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    ∫ q, 𝒟.secDens m Pt C V tag q ∂(M.productHaar (TorusSite (m * 𝒟.L))) =
      𝒟.secNorm ^ Fintype.card (TorusSite (m * 𝒟.L)) *
        Real.exp ((M.dim : ℝ) / 2 * Real.log (𝒟.exCov m ∅).det) *
        ∫ ω, 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 *
            (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
            ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α)
          ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) := by
  have hs : ∀ q, 𝒟.secDens m Pt C V tag q ≠ 0 → ∀ x ∉ 𝒟.hole m Pt,
      q x * (V (blockOfFine m 𝒟.L x))⁻¹ ∈ 𝒟.chart.W₀ ∧
        ∑ a, 𝒟.chart.psi (q x * (V (blockOfFine m 𝒟.L x))⁻¹) a ^ 2 ≤ (𝒟.chart.r₀ / 2) ^ 2 := by
    intro q hq x hx
    have hp : 𝒟.secProf m Pt V tag q ≠ 0 := fun h0 => hq (by unfold secDens; rw [h0]; ring)
    have hg := SecGood.of_prof h hout hp
    have hx1 : ¬𝒟.near m Pt (1 / 2) {x} := by
      intro hn
      refine hx (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      obtain ⟨s, hs, y, hy, z, hz, hd⟩ := hn
      refine ⟨s, hs, y, hy, z, hz, hd.trans ?_⟩
      have : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
      linarith
    obtain ⟨h1, h2⟩ := h.angle _ (hg.close h hx1)
    refine ⟨h1, h2.trans ?_⟩
    have h3 : 0 < 𝒟.chart.r₀ := 𝒟.chart.r₀_pos
    have h4 : 0 ≤ (𝒟.R : ℝ) * 𝒟.t := mul_nonneg (Nat.cast_nonneg _) h.t_pos.le
    have h5 : 0 ≤ min ((𝒟.R : ℝ) * 𝒟.t) 𝒟.chart.r₀ := le_min h4 h3.le
    exact pow_le_pow_left₀ (by positivity) (by linarith [min_le_right ((𝒟.R : ℝ) * 𝒟.t) 𝒟.chart.r₀]) 2
  rw [sec_change_var h w Pt V _ (sec_dens_measurable h hm Pt C V tag) (sec_dens_bounded h hm Pt C V tag) hs]
  simp_rw [sec_point h w Pt C hC V hout]
  rw [integral_const_mul]
  have he : Real.exp ((M.dim : ℝ) / 2 * Real.log (𝒟.exCov m Pt).det) =
      Real.exp ((M.dim : ℝ) / 2 * Real.log (𝒟.exCov m ∅).det) *
        Real.exp ((M.dim : ℝ) / 2 * (Real.log (𝒟.exCov m Pt).det - Real.log (𝒟.exCov m ∅).det)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  ring

/-- The identity for fixed data. -/
theorem sec_identity (h : 𝒟.SecOK) (w : 𝒟.SecWin m) (hm : 𝒟.Period m) :
    ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
      oneStepPushforwardWeight M 𝒟.spec m 𝒟.b
          (classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L)) V =
        c * Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) *
          ∑ Γ : Finset (Atom m 𝒟.L), if outInv Γ = badBonds M m 𝒟.t' V then 𝒟.phi m 𝒟.t' Γ V else 0 := by
  set c₁ : ℝ := 𝒟.secNorm ^ Fintype.card (TorusSite (m * 𝒟.L)) *
    Real.exp ((M.dim : ℝ) / 2 * Real.log (𝒟.exCov m ∅).det) with hc₁
  have hN : 0 < 𝒟.secNorm := mul_pos 𝒟.chart.c₀_pos (Real.rpow_pos_of_pos (by have := h.b_pos; positivity) _)
  have hZ : 0 < (obsZ M 𝒟.b ^ (m ^ 2))⁻¹ := inv_pos.2 (pow_pos (obsZ_pos M _) _)
  refine ⟨(obsZ M 𝒟.b ^ (m ^ 2))⁻¹ * c₁, mul_pos hZ (mul_pos (pow_pos hN _) (Real.exp_pos _)), fun V => ?_⟩
  set E := Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) with hE
  have hI : ∀ (Pt : Finset (Seed m 𝒟.L)) C tag, Integrable (𝒟.secDens m Pt C V tag)
      (M.productHaar (TorusSite (m * 𝒟.L))) := by
    intro Pt C tag
    obtain ⟨B, hB⟩ := sec_dens_bounded h hm Pt C V tag
    exact Integrable.of_bound (sec_dens_measurable h hm Pt C V tag).aestronglyMeasurable B
      (Filter.Eventually.of_forall hB)
  have hstep : ∀ q, classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L) q *
      torusOneStepObsDensity M 𝒟.spec m 𝒟.b q V =
      (obsZ M 𝒟.b ^ (m ^ 2))⁻¹ * E * ∑ tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L, (∏ Y, 𝒟.spec.b_wt (tag Y)) *
        ∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
          ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
            𝒟.secDens m Pt C V tag q else 0
          else 0 := by
    intro q
    rw [torusOneStepObsDensity_eq_tag_sum, mul_left_comm, mul_assoc]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun tag _ => ?_
    rw [mul_left_comm, sec_split h hm V tag q]
    ring
  have hterm : ∀ tag, Integrable (fun q => ∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
      ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
        𝒟.secDens m Pt C V tag q else 0 else 0) (M.productHaar (TorusSite (m * 𝒟.L))) := by
    intro tag
    refine integrable_finsetSum _ fun Pt _ => ?_
    split_ifs
    · refine integrable_finsetSum _ fun C _ => ?_
      split_ifs
      · exact hI Pt C tag
      · exact integrable_zero _ _ _
    · exact integrable_zero _ _ _
  have hint : ∀ tag, ∫ q, (∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
      ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
        𝒟.secDens m Pt C V tag q else 0 else 0) ∂(M.productHaar (TorusSite (m * 𝒟.L))) =
      ∑ Pt : Finset (Seed m 𝒟.L), if 𝒟.secOut m Pt = badBonds M m 𝒟.t' V then
        ∑ C : Finset (Atom m 𝒟.L), if 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e then
          c₁ * ∫ ω, 𝒟.coreVal m 𝒟.t' Pt (covBonds C) V ω.1 tag ω.2 *
              (∏ α ∈ C, 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α) *
              ∏ α ∈ 𝒟.secLetters m Pt, (1 + 𝒟.atomVal m 𝒟.t' Pt V ω.1 tag ω.2 α)
            ∂((M.productHaar (TorusSite (m * 𝒟.L))).prod (𝒟.law m Pt)) else 0 else 0 := by
    intro tag
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun Pt _ => ?_
      by_cases hP : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V
      · simp only [hP, ite_true]
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun C _ => ?_
          by_cases hC : 𝒟.SecCovFam m C ∧ ∀ e ∈ covBonds C, 𝒟.inSeed m Pt e
          · simp_rw [ite_eq_left hC]
            exact sec_sector h w hm Pt C hC.1 V hP tag
          · simp_rw [ite_eq_right hC, integral_zero]
        · intro C _
          split_ifs
          · exact hI Pt C tag
          · exact integrable_zero _ _ _
      · simp only [hP, ite_false, integral_zero]
    · intro Pt _
      split_ifs
      · refine integrable_finsetSum _ fun C _ => ?_
        split_ifs
        · exact hI Pt C tag
        · exact integrable_zero _ _ _
      · exact integrable_zero _ _ _
  rw [sec_families V (badBonds M m 𝒟.t' V) fun Pt C A hC hA tag => sec_integrable h w hm Pt C A hC hA V tag]
  unfold oneStepPushforwardWeight
  simp_rw [hstep]
  rw [integral_const_mul, integral_finsetSum _ fun tag _ => (hterm tag).const_mul _]
  simp_rw [integral_const_mul, hint]
  have hR : ∀ a b : ℝ, (obsZ M 𝒟.b ^ (m ^ 2))⁻¹ * c₁ * E * a = (obsZ M 𝒟.b ^ (m ^ 2))⁻¹ * E * (c₁ * a) :=
    fun a _ => by ring
  rw [hR _ 0]
  congr 1
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun Pt _ => ?_
  by_cases hP : 𝒟.secOut m Pt = badBonds M m 𝒟.t' V
  · simp only [hP, ite_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun C _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun tag _ => by ring
    · simp
  · simp [hP]

end GasData

end PCMMassGap
