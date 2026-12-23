-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexBase30B
import Mathlib

/-!
# Section 3, the gas of one step: geometry of the window around a block
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

/-- One coordinate of a site and of its block. -/
lemma envv_coord_block {m L : ℕ} [NeZero m] [NeZero L] (a b : ZMod (m * L)) :
    L * zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) ≤ zmodDist (m * L) a b + L := by
  have hL : 0 < L := NeZero.pos L
  have key : ∀ a b : ZMod (m * L),
      L * zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) ≤ (a - b).val + L := by
    intro a b
    set k := (a - b).val with hk
    have h1 : a = ((b.val + k : ℕ) : ZMod (m * L)) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, hk, ZMod.natCast_zmod_val]; ring
    have h2 : ((a.val / L : ℕ) : ZMod m) = (((b.val + k) / L : ℕ) : ZMod m) := by
      conv_lhs => rw [h1, ZMod.val_natCast]
      rw [Nat.mod_mul_left_div_self, ZMod.natCast_mod]
    have hle : b.val / L ≤ (b.val + k) / L := Nat.div_le_div_right (Nat.le_add_right _ _)
    have h3 : zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) ≤ (b.val + k) / L - b.val / L := by
      unfold zmodDist
      refine (min_le_left _ _).trans ?_
      rw [h2, ← Nat.cast_sub hle]
      exact natCast_val_le _ _
    have h4 : L * ((b.val + k) / L) ≤ b.val + k := Nat.mul_div_le _ _
    have h5 : b.val < L * (b.val / L) + L := by
      have := Nat.div_add_mod b.val L
      have := Nat.mod_lt b.val hL
      omega
    calc _ ≤ L * ((b.val + k) / L - b.val / L) := Nat.mul_le_mul_left _ h3
      _ = L * ((b.val + k) / L) - L * (b.val / L) := Nat.mul_sub _ _ _
      _ ≤ _ := by omega
  have h1 := key a b
  have h2 := key b a
  have h3 : zmodDist m ((b.val / L : ℕ) : ZMod m) ((a.val / L : ℕ) : ZMod m) =
      zmodDist m ((a.val / L : ℕ) : ZMod m) ((b.val / L : ℕ) : ZMod m) := by unfold zmodDist; rw [min_comm]
  rw [h3] at h2
  have h4 : zmodDist (m * L) a b = min (a - b).val (b - a).val := rfl
  omega

/-- Distances of blocks, with the full factor `L`. -/
theorem envv_block_dist {m L : ℕ} [NeZero m] [NeZero L] (a b : TorusSite (m * L)) :
    L * torusSiteDist m (blockOfFine m L a) (blockOfFine m L b) ≤ torusSiteDist (m * L) a b + 2 * L := by
  have h1 := envv_coord_block a.1 b.1
  have h2 := envv_coord_block a.2 b.2
  unfold torusSiteDist
  change L * (zmodDist m ((a.1.val / L : ℕ) : ZMod m) ((b.1.val / L : ℕ) : ZMod m) +
    zmodDist m ((a.2.val / L : ℕ) : ZMod m) ((b.2.val / L : ℕ) : ZMod m)) ≤ _
  rw [Nat.mul_add]; omega

/-- Two blocks have sites whose distance is `L` times the distance of the blocks. -/
theorem envv_corner_dist {m L : ℕ} [NeZero m] [NeZero L] (Y Y' : TorusSite m) :
    torusSiteDist (m * L) (blockCorner m L Y) (blockCorner m L Y') ≤ L * torusSiteDist m Y Y' := by
  have h := torusL1Dist_corner_corner (L := L) Y Y'
  rw [torusL1Dist_eq_cast, torusL1Dist_eq_cast] at h
  exact_mod_cast h

/-- Two sites of one block. -/
theorem envv_same_block {m L : ℕ} [NeZero m] [NeZero L] {a b : TorusSite (m * L)}
    (h : blockOfFine m L a = blockOfFine m L b) : torusSiteDist (m * L) a b ≤ 2 * L := by
  obtain ⟨p, hp⟩ := exists_blockPt a
  obtain ⟨p', hp'⟩ := exists_blockPt b
  have h1 := torusL1Dist_blockPt (blockOfFine m L a) p p'
  rw [← hp, h, ← hp', torusL1Dist_eq_cast] at h1
  exact_mod_cast h1

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)} {Y₀ : TorusSite m}

/-- The empty pattern has no seeds. -/
theorem envv_far_empty : 𝒟.EnvFar m ∅ Y₀ := fun s hs => absurd hs (Finset.notMem_empty s)

/-- Without seeds every atom is free. -/
theorem envv_free_empty (α : Atom m 𝒟.L) : 𝒟.Free m ∅ α := by
  have h1 : ∀ r B, ¬𝒟.near m ∅ r B := fun r B ⟨s, hs, _⟩ => absurd hs (Finset.notMem_empty s)
  have h2 : ∀ x, x ∉ 𝒟.hole m ∅ := fun x hx => h1 _ _ (Finset.mem_filter.mp hx).2
  rcases α with _ | ((_ | _) | _ | (_ | _) | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first
    | exact trivial
    | exact h1 _ _
    | exact h2 _

/-- The numerical range is far larger than a block. -/
lemma envv_L_le_R (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) : 1000000 * 𝒟.L ≤ 𝒟.R := by
  unfold kernelRange at hrng; omega

/-- A cell in the block of `Y₀` that is farther than `5 R` from all seeds. -/
lemma envv_far_of_cell (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) {ρ : ℝ} (hρ : 5 ≤ ρ) {B : Finset (TorusSite (m * 𝒟.L))}
    {x₀ : TorusSite (m * 𝒟.L)} (hx₀ : x₀ ∈ B) (hb : blockOfFine m 𝒟.L x₀ = Y₀) (h : ¬𝒟.near m Pt ρ B) :
    𝒟.EnvFar m Pt Y₀ := by
  intro s hs x hx z hz
  have h1 : ρ * (𝒟.R : ℝ) < torusL1Dist (m * 𝒟.L) x₀ z := by
    by_contra hcon
    exact h ⟨s, hs, x₀, hx₀, z, hz, not_lt.mp hcon⟩
  have h2 : (torusSiteDist (m * 𝒟.L) x₀ x : ℝ) ≤ 2 * 𝒟.L := by
    exact_mod_cast envv_same_block (hb.trans hx.symm)
  have h3 := torusL1Dist_tri (m * 𝒟.L) x₀ x z
  rw [torusL1Dist_eq_cast (m * 𝒟.L) x₀ x] at h3
  have h4 : 1000000 * (𝒟.L : ℝ) ≤ 𝒟.R := by exact_mod_cast 𝒟.envv_L_le_R hrng
  have h5 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have h6 := mul_le_mul_of_nonneg_right hρ h5
  linarith

/-- A free vertex that is not the Haar density of a site is far from all seeds. -/
theorem envv_far_vac (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) {i : StepModel.VacIdx m 𝒟.L}
    (hi : ∀ x, i ≠ .inr (.inr (.inr (.inr x)))) (hfree : 𝒟.Free m Pt (.vac i)) :
    𝒟.EnvFar m Pt (StepModel.vacAnchor m i) := by
  have hc : ∀ Y : TorusSite m, blockCorner m 𝒟.L Y ∈ blockSites m 𝒟.L Y := fun Y =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, PCMMassGap.blockOf_corner Y⟩
  rcases i with (f | o) | F | (f | o) | x | x
  · exact 𝒟.envv_far_of_cell m hrng le_rfl (Finset.mem_singleton_self _) rfl hfree
  · exact 𝒟.envv_far_of_cell m hrng le_rfl (hc _) rfl hfree
  · exact 𝒟.envv_far_of_cell m hrng le_rfl (hc _) rfl hfree
  · exact 𝒟.envv_far_of_cell m hrng (by norm_num) (Finset.mem_singleton_self _) rfl hfree
  · exact 𝒟.envv_far_of_cell m hrng (by norm_num) (hc _) rfl hfree
  · exact 𝒟.envv_far_of_cell m hrng (by norm_num) (Finset.mem_singleton_self _) rfl hfree
  · exact absurd rfl (hi x)

/-- A free defect is far from all seeds. -/
theorem envv_far_defect (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) {F : CoarseRow m} (hfree : 𝒟.Free m Pt (.defect F)) :
    𝒟.EnvFar m Pt (coarseTurn m F.1 F.2.2) :=
  𝒟.envv_far_of_cell m hrng le_rfl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, PCMMassGap.blockOf_corner (coarseTurn m F.1 F.2.2)⟩)
    (PCMMassGap.blockOf_corner _) hfree

/-- Fine sites in the window are not frozen. -/
theorem envv_not_hole_rad (h : 𝒟.EnvFar m Pt Y₀) {x z : TorusSite (m * 𝒟.L)} (hz : blockOfFine m 𝒟.L z = Y₀)
    (hx : torusSiteDist (m * 𝒟.L) z x ≤ 𝒟.R + 4 * 𝒟.L) : x ∉ 𝒟.hole m Pt := by
  intro hmem
  obtain ⟨s, hs, x', hx', w, hw, hd⟩ := (Finset.mem_filter.mp hmem).2
  rw [Finset.mem_singleton.mp hx'] at hd
  have h1 := h s hs z hz w hw
  have h2 := torusL1Dist_tri (m * 𝒟.L) z x w
  have h3 : torusL1Dist (m * 𝒟.L) z x ≤ 𝒟.R + 4 * 𝒟.L := by rw [torusL1Dist_eq_cast]; exact_mod_cast hx
  have h4 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  linarith

/-- Fine sites within `R` of the block are not frozen. -/
theorem envv_not_hole (h : 𝒟.EnvFar m Pt Y₀) {x z : TorusSite (m * 𝒟.L)} (hz : blockOfFine m 𝒟.L z = Y₀)
    (hx : torusSiteDist (m * 𝒟.L) z x ≤ 𝒟.R) : x ∉ 𝒟.hole m Pt :=
  𝒟.envv_not_hole_rad m h hz (hx.trans (Nat.le_add_right _ _))

/-- Rows near the block are selected. -/
theorem envv_selRow (h : 𝒟.EnvFar m Pt Y₀) {i : GasData.Row m 𝒟.L}
    (hi : ∀ x ∈ GasData.rowCell i, ∃ z, blockOfFine m 𝒟.L z = Y₀ ∧ torusSiteDist (m * 𝒟.L) z x ≤ 𝒟.R) :
    𝒟.selRow m Pt i := by
  rintro s hs ⟨x, hx, w, hw, hd⟩
  obtain ⟨z, hz, hzx⟩ := hi x hx
  have h1 := h s hs z hz w hw
  have h2 := torusL1Dist_tri (m * 𝒟.L) z x w
  have h3 : torusL1Dist (m * 𝒟.L) z x ≤ 𝒟.R := by rw [torusL1Dist_eq_cast]; exact_mod_cast hzx
  have h4 : (0 : ℝ) ≤ 𝒟.R := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  linarith

/-- Output bonds in the window are not seeds. -/
theorem envv_bond_notMem (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) (h : 𝒟.EnvFar m Pt Y₀) {Y : TorusSite m}
    (hY : 𝒟.L * torusSiteDist m Y Y₀ ≤ 𝒟.R + 100 * 𝒟.L) (d : Bool) : (.inr (.inr (Y, d)) : Seed m 𝒟.L) ∉ Pt := by
  intro hmem
  have h1 := h _ hmem (blockCorner m 𝒟.L Y₀) (PCMMassGap.blockOf_corner Y₀) (blockCorner m 𝒟.L Y)
    (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, PCMMassGap.blockOf_corner Y⟩))
  have h2 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L Y₀) (blockCorner m 𝒟.L Y) ≤ 𝒟.R + 100 * 𝒟.L := by
    refine (envv_corner_dist Y₀ Y).trans ?_
    rwa [torusSiteDist_symm]
  have h3 := 𝒟.envv_L_le_R hrng
  rw [torusL1Dist_eq_cast] at h1
  have h4 : (torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L Y₀) (blockCorner m 𝒟.L Y) : ℝ) ≤ 4 * 𝒟.R := by
    exact_mod_cast h2.trans (by omega)
  have h5 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  linarith

/-- Number of the sites whose angles are cut off. -/
theorem envv_ball_card (hrng : 1000 * 𝒟.L ≤ kernelRange 𝒟.R) : (𝒟.blockBall m Y₀ (2 * 𝒟.R)).card + 1 ≤ 𝒟.R ^ 4 := by
  have h1 := 𝒟.envv_L_le_R hrng
  have hL : 0 < 𝒟.L := NeZero.pos _
  have h2 : 𝒟.blockBall m Y₀ (2 * 𝒟.R) ⊆
      Finset.univ.filter fun x => torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L Y₀) x ≤ 2 * 𝒟.R + 2 * 𝒟.L := by
    intro x hx
    obtain ⟨z, hz, hd⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h3 := torusSiteDist_triangle (m * 𝒟.L) (blockCorner m 𝒟.L Y₀) z x
    have h4 : torusSiteDist (m * 𝒟.L) (blockCorner m 𝒟.L Y₀) z ≤ 2 * 𝒟.L :=
      envv_same_block ((PCMMassGap.blockOf_corner Y₀).trans hz.symm)
    omega
  have h3 := (Finset.card_le_card h2).trans (torusSiteDist_ball_card_le (m * 𝒟.L) _ _)
  have h4 : 2 * (2 * 𝒟.R + 2 * 𝒟.L) + 1 ≤ 5 * 𝒟.R := by omega
  have h5 : (𝒟.blockBall m Y₀ (2 * 𝒟.R)).card ≤ (5 * 𝒟.R) ^ 2 := h3.trans (Nat.pow_le_pow_left h4 2)
  have h6 : 100 ≤ 𝒟.R := by omega
  calc (𝒟.blockBall m Y₀ (2 * 𝒟.R)).card + 1 ≤ (5 * 𝒟.R) ^ 2 + 𝒟.R ^ 2 := by
        have : 1 ≤ 𝒟.R ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
    _ = 26 * 𝒟.R ^ 2 := by ring
    _ ≤ 𝒟.R ^ 2 * 𝒟.R ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

/-- Complete support of a letter that reads one coarse site. -/
theorem envv_mem_supp {α : Atom m 𝒟.L} (hα : 𝒟.raw m α = {Y₀}) {Y : TorusSite m} :
    Y ∈ 𝒟.supp m α ↔ torusSiteDist m Y₀ Y ≤ 𝒟.R' := by
  unfold supp
  simp [hα]

end GasData

end PCMMassGap
