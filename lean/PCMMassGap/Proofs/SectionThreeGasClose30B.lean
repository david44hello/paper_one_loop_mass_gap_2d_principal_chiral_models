-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSector30B
public import PCMMassGap.Proofs.SectionThreeGasFactor30B
public import PCMMassGap.Proofs.SectionThreeGasExact30B
public import PCMMassGap.Proofs.SectionThreeGasSmooth30B
public import PCMMassGap.Proofs.SectionThreeGasSeeded30B
public import PCMMassGap.Proofs.SectionThreeGasOld30B
public import PCMMassGap.Proofs.SectionThreeGasHits30B
public import PCMMassGap.Proofs.SectionThreeGasVac30B
public import PCMMassGap.Proofs.SectionThreeGasLift30B
public import PCMMassGap.Proofs.SectionThreeGasLiftCov30B
public import PCMMassGap.Proofs.SectionThreeGasSplit30B
import Mathlib

/-!
# Section 3, the gas of one step: the gas of one step from its parts

The conclusions of the separate lemmas for fixed data give the polymer form of the integrated step.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ}

lemma errCap_nonneg_of_scales {𝒟 : GasData M σ} {ε : ℝ} (hε : 0 < ε) (hs : 𝒟.Scales ε) :
    0 ≤ errCap 𝒟.H' := by
  have h1 : 0 ≤ 𝒟.loss * 𝒟.H ^ (-(21 / 10 : ℝ)) :=
    mul_nonneg (by unfold loss; positivity) (Real.rpow_nonneg (by linarith [hs.one_le_H]) _)
  exact nonneg_of_mul_nonneg_right (h1.trans hs.rest) hε

/-- **The gas for fixed data.** The hypotheses are the conclusions of `sector_identity`, `phi_exact`,
`weights_exact`, `smooth_family_bound`, `seeded_family_bound`, `old_response`, `atom_hits` and `gas_scales`. -/
theorem gas_of_data (𝒟 : GasData M σ) (hL : 2 ≤ 𝒟.L) (hN : 𝒟.NormsNonneg) {ε : ℝ} (hε : 0 < ε)
    (hsector : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
      oneStepPushforwardWeight M 𝒟.spec m 𝒟.b
          (classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L)) V =
        c * Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) *
          ∑ Γ : Finset (Atom m 𝒟.L), if outInv Γ = badBonds M m 𝒟.t' V then 𝒟.phi m 𝒟.t' Γ V else 0)
    (hphi : ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ V, 𝒟.phi m 𝒟.t' ∅ V = 1) ∧
      (∀ Γ₁ Γ₂ V, Disjoint (𝒟.hull m Γ₁) (𝒟.hull m Γ₂) →
        𝒟.phi m 𝒟.t' (Γ₁ ∪ Γ₂) V = 𝒟.phi m 𝒟.t' Γ₁ V * 𝒟.phi m 𝒟.t' Γ₂ V) ∧
      (∀ Γ V, 𝒟.phi m 𝒟.t' Γ V ≠ 0 → ∀ α ∈ Γ, (𝒟.supp m α).Nonempty) ∧
      ∀ Γ V, outInv Γ = ∅ → GoodOnTorus M m 𝒟.t' (𝒟.hull m Γ) V →
        𝒟.phi m (4 * 𝒟.t') Γ V = 𝒟.phi m 𝒟.t' Γ V)
    (hexact : 𝒟.oldW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' ∧ 𝒟.restW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' ∧
      𝒟.seedW.Exact 𝒟.L 𝒟.Cadm 𝒟.H')
    (hsmooth : ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ = ∅ →
      ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ))
    (hseeded : ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∀ Γ : Finset (Atom m 𝒟.L), 𝒟.Adm m Γ → IsSuppConnected (𝒟.supp m) Γ → patOf Γ ≠ ∅ →
      (outInv Γ = ∅ → ∀ O ∈ 𝒟.hull m Γ, C8Bound M 𝒟.T (fun x => (torusSiteDist m O x : ℝ)) 𝒟.t'
        {V | SmallOnTorus M m (4 * 𝒟.t') (𝒟.hull m Γ) V} (𝒟.phi m (4 * 𝒟.t') Γ) (𝒟.famBound m Γ)) ∧
      ∀ V : TorusConfig M m,
        (badBonds M m 𝒟.t' V).filter (fun e => bondEnd1 e ∈ 𝒟.hull m Γ ∧ bondEnd2 e ∈ 𝒟.hull m Γ) =
          outInv Γ → |𝒟.phi m 𝒟.t' Γ V| ≤ 𝒟.famBound m Γ)
    (hold : 𝒟.oldW.Bound 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε / 4 * errCap 𝒟.H'))
    (hhits : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.Hits m)
    (hs : 𝒟.Scales (ε / 4)) :
    ∃ (Fr : ErrFamily M) (Gs : CovFamily M),
      Fr.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') ∧
      Gs.Reg 𝒟.L 𝒟.Cadm 𝒟.H' gasExponent (seedCap 𝒟.P 𝒟.H') ∧
      ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
        oneStepPushforwardWeight M 𝒟.spec m 𝒟.b
            (classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L)) V =
          c * Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) *
            gasSum
              (maskedReg M m 𝒟.t' V fun X =>
                𝒟.model.vacActivity m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V X + Fr.setWeight 𝒟.R' m V X)
              (Gs.torusWeight 𝒟.R' m V) (badBonds M m 𝒟.t' V) := by
  obtain ⟨he1, he2, he3⟩ := hexact
  have hcap := errCap_nonneg_of_scales (by positivity) hs
  have hreg : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.RegBound m := by
    intro m _ hm Γ hadm hconn hout O hO
    by_cases hP : patOf Γ = ∅
    · exact hsmooth m hm Γ hadm hconn hP O hO
    · exact (hseeded m hm Γ hadm hconn hP).1 hout O hO
  have hsup : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → 𝒟.SupBound m := fun m _ hm Γ hadm hconn hP =>
    (hseeded m hm Γ hadm hconn hP).2
  -- lift the two parts of the remainder and the seeded polymers
  have hWe : (𝒟.oldW.add 𝒟.restW).Exact 𝒟.L 𝒟.Cadm 𝒟.H' := he1.add he2
  have hWb : (𝒟.oldW.add 𝒟.restW).Bound 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') :=
    (hold.add (restW_bound hs hN hhits hreg)).mono (by nlinarith)
  obtain ⟨Fr, hFr, hFr'⟩ := lift_err M 𝒟.T hL (mul_nonneg hε.le hcap) hs.one_le_R' hs.t'_pos _ hWe hWb
  obtain ⟨Gs, hGs, hGs'⟩ := lift_cov M hL (Real.exp_pos _).le hs.one_le_R' (by norm_num [gasExponent]) _ he3
    (seedW_bound hs hN hhits hsup)
  refine ⟨Fr, Gs, hFr, hGs, fun m _ hm => ?_⟩
  obtain ⟨c, hc, hid⟩ := hsector m hm
  refine ⟨c, hc, fun V => ?_⟩
  obtain ⟨hp0, hpmul, hpne, hpext⟩ := hphi m hm
  rw [hid V]
  congr 1
  refine (gas_regroup (𝒟.supp m) Atom.inv bondEnd1 bondEnd2 (fun Γ => 𝒟.phi m 𝒟.t' Γ V) (hp0 V)
    (fun Γ₁ Γ₂ h => hpmul Γ₁ Γ₂ V h) (fun Γ h => hpne Γ V h) (inv_ends m)
    (badBonds M m 𝒟.t' V)).trans (gas_congr (fun X hX => ?_) fun X D _ hD => ?_)
  · -- regular polymers
    have hmask : (∀ e : TorusBond m, bondEnd1 e ∈ X → bondEnd2 e ∈ X → e ∉ badBonds M m 𝒟.t' V) ↔
        GoodOnTorus M m 𝒟.t' X V := by
      refine forall_congr' fun e => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      rw [badBonds, Finset.mem_filter, not_and]
      exact ⟨fun h => not_lt.1 (h (Finset.mem_univ e)), fun h _ => not_lt.2 h⟩
    unfold maskedReg
    by_cases hg : GoodOnTorus M m 𝒟.t' X V
    · rw [ite_eq_left (hmask.2 hg), ite_eq_left hg]
      rw [regular_split m V hX fun Γ hout hh => hpext Γ V hout (hh ▸ hg), vacCut_eq_vacActivity]
      have h1 := hFr' m hm V X
      rw [AnchoredW.total_add he1 he2 m hm] at h1
      change _ = _ + Fr.setWeight (levelRad 𝒟.H') m V X
      rw [h1]
    · rw [ite_eq_right fun h => hg (hmask.1 h), ite_eq_right hg]
  · -- polymers with bad output bonds
    exact ((hGs' m hm V X D).trans (seedW_total m V X hD)).symm

end GasData

end PCMMassGap
