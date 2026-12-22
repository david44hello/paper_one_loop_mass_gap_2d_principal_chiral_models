-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededGeomHull30B
import Mathlib

/-!
# Section 3, families with seeds: the sites read by hard factors

The sites near the pattern and those with an alignment profile lie well inside the complete support, and there are few
of them. Small output spins stay small under small moves.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

namespace GasData

section Helpers

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- A fine site within `24 R` of a site read by a letter lies well inside the support of the letter. -/
lemma seeh_mem_supp (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {x z : TorusSite (m * 𝒟.L)}
    (hz : blockOfFine m 𝒟.L z ∈ 𝒟.raw m α) (hd : torusSiteDist (m * 𝒟.L) z x ≤ 24 * 𝒟.R) {Y : TorusSite m}
    (hY : torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2) : Y ∈ 𝒟.supp m α := by
  refine (hit_mem_supp m).2 ⟨_, hz, ?_⟩
  have h1 := hit_block_dist (m := m) (L := 𝒟.L) z x
  have h2 : torusSiteDist (m * 𝒟.L) z x / 𝒟.L ≤ torusSiteDist (m * 𝒟.L) z x / 1000 :=
    Nat.div_le_div_left hf.L_ge (by norm_num)
  have h3 := torusSiteDist_triangle m (blockOfFine m 𝒟.L z) (blockOfFine m 𝒟.L x) Y
  have h4 := hf.R'_ge
  have h5 := hf.R_le
  omega

lemma seeh_boxPath_end (a b : TorusSite m) : b ∈ boxPath m a b := by
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ⟨?_, Or.inr rfl⟩⟩
  unfold btw
  rw [zmodDist_self, add_zero]

/-- A site with a profile of a letter is close to a site that the letter reads. -/
lemma seeh_att_near (hf : 𝒟.SeehNum) {α : Atom m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.seeAtt m α) :
    ∃ z, blockOfFine m 𝒟.L z ∈ 𝒟.raw m α ∧ torusSiteDist (m * 𝒟.L) z x ≤ 24 * 𝒟.R := by
  have hR : 1 ≤ 𝒟.R := by have := hf.R'_ge; have := hf.R'_le; omega
  have hself : torusSiteDist (m * 𝒟.L) x x ≤ 24 * 𝒟.R := by
    rw [torusSiteDist_self]; exact Nat.zero_le _
  cases α with
  | inTail f J far =>
    rcases Finset.mem_union.1 hx with hx | hx
    · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨x, hx, seeh_boxPath_end _ _⟩), hself⟩
    · have h1 := (Finset.mem_filter.1 hx).2
      exact ⟨fineTurn m 𝒟.L f.1 f.2.2, Finset.mem_insert_self _ _, by omega⟩
  | theta x₀ =>
    have h1 := (Finset.mem_filter.1 hx).2
    exact ⟨x₀, Finset.mem_singleton_self _, by omega⟩
  | oldB x₀ X s =>
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, Finset.mem_image.2 ⟨z, hz, rfl⟩, hself⟩
  | oldW x₀ X => exact ⟨x, Finset.mem_image_of_mem _ hx, hself⟩
  | covB x₀ X D s g =>
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, Finset.mem_image.2 ⟨z, Finset.mem_union_left _ hz, rfl⟩, hself⟩
  | covW X D => exact ⟨x, Finset.mem_image_of_mem _ (Finset.mem_union_left _ hx), hself⟩
  | _ => exact absurd hx (Finset.notMem_empty _)

end Helpers

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Sites near the pattern lie well inside the complete support. -/
lemma see_near_interior (h : SeeReg K 𝒟) (hm : 𝒟.Period m) {Γ : Finset (Atom m 𝒟.L)}
    {x : TorusSite (m * 𝒟.L)} (hx : 𝒟.near m (patOf Γ) 24 {x}) :
    ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ 𝒟.hull m Γ := by
  intro Y hY
  obtain ⟨s, hs, x', hx', z, hz, hd⟩ := hx
  rw [Finset.mem_singleton.1 hx', torusL1Dist_eq_cast] at hd
  have hd' : torusSiteDist (m * 𝒟.L) x z ≤ 24 * 𝒟.R := by exact_mod_cast hd
  rw [torusSiteDist_symm] at hd'
  exact Finset.mem_biUnion.2 ⟨.seed s, (Finset.mem_filter.1 hs).2,
    seeh_mem_supp (seeh_num h) (Finset.mem_image_of_mem _ hz) hd' hY⟩

/-- The sites whose spins are held fixed lie well inside the complete support. -/
lemma see_rd_interior (h : SeeReg K 𝒟) (hm : 𝒟.Period m) {Γ : Finset (Atom m 𝒟.L)}
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.seeRd m Γ) :
    ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ 𝒟.hull m Γ := by
  obtain ⟨-, -, hnear | ⟨α, hα, hxα⟩⟩ := Finset.mem_filter.1 hx
  · exact see_near_interior 𝒟 m h hm hnear
  · intro Y hY
    obtain ⟨z, hz, hd⟩ := seeh_att_near (seeh_num h) hxα
    exact Finset.mem_biUnion.2 ⟨α, hα, seeh_mem_supp (seeh_num h) hz hd hY⟩

/-- Number of the sites whose spins are held fixed. -/
lemma see_rd_card (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (Γ : Finset (Atom m 𝒟.L)) :
    ((𝒟.seeRd m Γ).card : ℝ) ≤ (𝒟.R : ℝ) ^ 6 * (1 + 𝒟.loadOf m Γ) := by
  have hf := seeh_num h
  have hsub : 𝒟.seeRd m Γ ⊆ (𝒟.hull m Γ).biUnion fun Y =>
      Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x = Y := by
    intro x hx
    refine Finset.mem_biUnion.2 ⟨blockOfFine m 𝒟.L x, ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
    exact see_rd_interior 𝒟 m h hm hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have h1 : (𝒟.seeRd m Γ).card ≤ (𝒟.hull m Γ).card * 𝒟.L ^ 2 :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => hit_block_card Y)
  have h2 : (𝒟.seeRd m Γ).card ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.loadOf m Γ * 𝒟.L ^ 2 :=
    h1.trans (Nat.mul_le_mul_right _ (see_hull_card 𝒟 m Γ))
  have hL : 𝒟.L ^ 2 ≤ 𝒟.R := by
    have h3 : (𝒟.L : ℝ) ^ 2 ≤ 𝒟.R := (pow_le_pow_left₀ (Nat.cast_nonneg _) h.L_le 2).trans h.R_lo
    exact_mod_cast h3
  have hR : 10 ^ 6 ≤ 𝒟.R := hf.R'_ge.trans hf.R'_le
  have h4 : (16 * 𝒟.R' + 1) ^ 2 ≤ 𝒟.R ^ 5 := by
    have h5 : 16 * 𝒟.R' + 1 ≤ 𝒟.R ^ 2 := by have := hf.R'_le; nlinarith
    calc (16 * 𝒟.R' + 1) ^ 2 ≤ (𝒟.R ^ 2) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 𝒟.R ^ 4 := by ring
      _ ≤ 𝒟.R ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h6 : (𝒟.seeRd m Γ).card ≤ 𝒟.R ^ 6 * (1 + 𝒟.loadOf m Γ) := by
    calc _ ≤ (16 * 𝒟.R' + 1) ^ 2 * 𝒟.loadOf m Γ * 𝒟.L ^ 2 := h2
      _ ≤ 𝒟.R ^ 5 * (1 + 𝒟.loadOf m Γ) * 𝒟.R :=
          Nat.mul_le_mul (Nat.mul_le_mul h4 (Nat.le_add_left _ _)) hL
      _ = _ := by ring
  exact_mod_cast h6

end GasData

/-- The chord distance is continuous. -/
lemma seeh_chord_cont {X : Type*} [TopologicalSpace X] (M : PCMGroupRep) {f g : X → M.G} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => M.chordDist (f x) (g x) := by
  have h : Continuous fun x => M.ρ (f x) - M.ρ (g x) := (M.ρ_continuous.comp hf).sub (M.ρ_continuous.comp hg)
  have hentry : ∀ i j, Continuous fun x => (M.ρ (f x) - M.ρ (g x)) i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp h)
  unfold PCMGroupRep.chordDist frobNormSq frobInner
  refine Real.continuous_sqrt.comp ?_
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_star.comp (hentry j i)).mul (hentry j i)

/-- Small output spins stay small under small moves. -/
lemma see_small_open {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    {n : ℕ} [NeZero n] {s : ℝ} {X : Finset (TorusSite n)} {V : TorusConfig M n} (hV : SmallOnTorus M n s X V)
    {r : ℕ} (v : Fin r → TorusSite n → Fin M.dim → ℝ) :
    ∀ᶠ θ in 𝓝 (0 : Fin r → ℝ), SmallOnTorus M n s X (moveCfg M T v θ V) := by
  obtain ⟨ch⟩ := exists_lieChart hT
  have hmove : ∀ x, Continuous fun θ : Fin r → ℝ => moveCfg M T v θ V x := fun x => by
    unfold moveCfg
    exact (ch.exp_cont.comp (by fun_prop)).mul continuous_const
  have hchord : ∀ e : TorusBond n, Continuous fun θ : Fin r → ℝ => torusBondChord M n (moveCfg M T v θ V) e :=
    fun e => seeh_chord_cont M (hmove _) (hmove _)
  refine eventually_all.2 fun e => ?_
  by_cases h : bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X
  · have h0 : torusBondChord M n (moveCfg M T v 0 V) e < s := by
      rw [moveCfg_zero]; exact hV e h.1 h.2
    filter_upwards [(hchord e).continuousAt.eventually_lt continuousAt_const h0] with θ hθ _ _ using hθ
  · exact Eventually.of_forall fun θ h1 h2 => absurd ⟨h1, h2⟩ h

end PCMMassGap
