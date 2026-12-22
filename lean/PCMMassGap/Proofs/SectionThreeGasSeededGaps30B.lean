-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeomRead30B
public import PCMMassGap.Proofs.SectionThreeGasSeededOff30B
import Mathlib

/-!
# Section 3, families with seeds: output bonds near a pattern, and small angles

* `see_outOk`: output bonds near a pattern have both ends in the complete support.
* `see_small_chart`: angles below the cutoff lie in the chart.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- An output bond within `14 R` of the pattern has both ends in the complete support. -/
lemma seew_bond_hull {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (hm : 𝒟.Period m) {Γ : Finset (Atom m 𝒟.L)} {e : TorusBond m}
    (hn : 𝒟.near m (patOf Γ) 14 (seedSites m 𝒟.L (.inr (.inr e)))) :
    bondEnd1 e ∈ 𝒟.hull m Γ ∧ bondEnd2 e ∈ 𝒟.hull m Γ := by
  obtain ⟨s, hs, x, hx, z, hz, hd⟩ := hn
  have hR : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have hnear : 𝒟.near m (patOf Γ) 24 {x} :=
    ⟨s, hs, x, Finset.mem_singleton_self x, z, hz, hd.trans (by nlinarith)⟩
  have key := GasData.see_near_interior 𝒟 m h hm hnear
  have hR' := (GasData.seeh_num h).R'_ge
  have h1 := torusSiteDist_bondEnds_le_one m e
  rcases Finset.mem_union.1 hx with hx | hx
  · rw [(Finset.mem_filter.1 hx).2] at key
    exact ⟨key _ (by rw [torusSiteDist_self]; exact Nat.zero_le _), key _ (by omega)⟩
  · rw [(Finset.mem_filter.1 hx).2] at key
    exact ⟨key _ (by rw [torusSiteDist_symm]; omega), key _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)⟩

/-- Output bonds near a pattern have both ends in the complete support. -/
lemma see_outOk {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟) (m : ℕ) [NeZero m]
    (hm : 𝒟.Period m) {τ : ℝ} {Γ : Finset (Atom m 𝒟.L)} {V : TorusConfig M m}
    (h1 : ∀ e ∈ outInv Γ, τ < torusBondChord M m V e)
    (h2 : ∀ e, bondEnd1 e ∈ 𝒟.hull m Γ → bondEnd2 e ∈ 𝒟.hull m Γ → e ∉ outInv Γ → torusBondChord M m V e ≤ τ) :
    𝒟.SeeOutOk m τ (patOf Γ) V ∧ ∀ α ∈ Γ, ∀ e : TorusBond m, bondEnd1 e ∈ 𝒟.supp m α → bondEnd2 e ∈ 𝒟.supp m α →
      (.inr (.inr e) : Seed m 𝒟.L) ∉ patOf Γ → torusBondChord M m V e ≤ τ := by
  have hmem : ∀ e, (.inr (.inr e) : Seed m 𝒟.L) ∈ patOf Γ ↔ e ∈ outInv Γ := by
    intro e
    unfold patOf outInv
    rw [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨-, he⟩
      exact ⟨_, he, Finset.mem_singleton_self e⟩
    · rintro ⟨α, hα, he⟩
      refine ⟨Finset.mem_univ _, ?_⟩
      cases α with
      | seed s =>
        rcases s with s | s | s
        · exact absurd he (Finset.notMem_empty _)
        · exact absurd he (Finset.notMem_empty _)
        · rwa [Finset.mem_singleton.mp he]
      | _ => exact absurd he (Finset.notMem_empty _)
  refine ⟨⟨fun e he => h1 e ((hmem e).mp he), fun e he hn => ?_⟩, fun α hα e he1 he2 hs =>
    h2 e (Finset.mem_biUnion.mpr ⟨α, hα, he1⟩) (Finset.mem_biUnion.mpr ⟨α, hα, he2⟩) fun h3 => hs ((hmem e).mpr h3)⟩
  obtain ⟨h3, h4⟩ := seew_bond_hull h m hm hn
  exact h2 e h3 h4 fun h5 => he ((hmem e).mpr h5)

/-- Angles below the cutoff lie in the chart. -/
lemma see_small_chart {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} (h : SeeReg K 𝒟)
    (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) (ξ : Fin M.dim → ℝ)
    (hξ : ∑ a, ξ a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2) : ‖ξ‖ < 𝒟.chart.r₀ :=
  mem_ball_zero_iff.1 (seeh_mem_ball 𝒟.chart.r₀_pos (seeh_chart_small h hr) hξ)

end PCMMassGap
