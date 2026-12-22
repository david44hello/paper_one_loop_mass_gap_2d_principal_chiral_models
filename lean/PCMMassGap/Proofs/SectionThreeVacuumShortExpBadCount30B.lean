-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpCut30B
import Mathlib

/-!
# Section 3, the vacuum part: sites and vertices near an anchor

* `vacb_card_reg`: the number of the sites of `regTor`.
* `vacb_card_anchor`, `vacb_card_vertices`: at most `114 L²` vertices have a given anchor.
* `vacb_card_nearBall`: the number of the anchors in the ball of radius `8 R'`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix NNReal
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. Blocks and vertices -/

section Count

variable {m L : ℕ} [NeZero m] [NeZero L]

/-- A block has at most `L²` sites. -/
lemma vacb_card_block (Y : TorusSite m) :
    (Finset.univ.filter fun x : TorusSite (m * L) => blockOfFine m L x = Y).card ≤ L ^ 2 := by
  have h1 : (Finset.univ.filter fun x : TorusSite (m * L) => blockOfFine m L x = Y) ⊆
      (Finset.univ : Finset (Fin L × Fin L)).image (vac_pt m L Y) := by
    intro x hx
    obtain ⟨p, hp⟩ := vac_exists_pt x
    rw [(Finset.mem_filter.mp hx).2] at hp
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp.symm⟩
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  simp [sq]

/-- The rows and turns that a vertex at a given site can have. -/
abbrev vacb_Tag : Type :=
  ((Fin 8 × Fin 4) ⊕ Fin 8) ⊕ (Fin 8 × Fin 4) ⊕ ((Fin 8 × Fin 4) ⊕ Fin 8) ⊕ (Unit ⊕ Unit)

/-- The type of a vertex. -/
def vacb_tag : StepModel.VacIdx m L → vacb_Tag
  | .inl (.inl f) => .inl (.inl (f.1, f.2.1))
  | .inl (.inr o) => .inl (.inr o.1)
  | .inr (.inl E) => .inr (.inl (E.1, E.2.1))
  | .inr (.inr (.inl (.inl f))) => .inr (.inr (.inl (.inl (f.1, f.2.1))))
  | .inr (.inr (.inl (.inr o))) => .inr (.inr (.inl (.inr o.1)))
  | .inr (.inr (.inr (.inl _))) => .inr (.inr (.inr (.inl ())))
  | .inr (.inr (.inr (.inr _))) => .inr (.inr (.inr (.inr ())))

lemma vacb_corner_inj (g : Fin 8) {Y Y' : TorusSite m}
    (h : blockCorner m L (coarseTurn m g Y) = blockCorner m L (coarseTurn m g Y')) : Y = Y' := by
  have h1 := congrArg (blockOfFine m L) h
  rw [vac_blockOf_corner, vac_blockOf_corner] at h1
  exact (coarseTurn_bijective m g).1 h1

/-- A vertex is given by its site and its type. -/
lemma vacb_site_tag_inj : Function.Injective fun i : StepModel.VacIdx m L => (StepModel.vacSite m i, vacb_tag i) := by
  intro i i' h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rcases i with ((⟨g, e, x⟩ | ⟨g, Y⟩) | ⟨g, e, Y⟩ | (⟨g, e, x⟩ | ⟨g, Y⟩) | x | x) <;>
    rcases i' with ((⟨g', e', x'⟩ | ⟨g', Y'⟩) | ⟨g', e', Y'⟩ | (⟨g', e', x'⟩ | ⟨g', Y'⟩) | x' | x') <;>
    simp only [vacb_tag, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h2
  · obtain ⟨rfl, rfl⟩ := h2
    have h3 : x = x' := (fineTurn_bijective m L g).1 h1
    rw [h3]
  · obtain rfl := h2
    have h3 : Y = Y' := vacb_corner_inj g h1
    rw [h3]
  · obtain ⟨rfl, rfl⟩ := h2
    have h3 : Y = Y' := vacb_corner_inj g h1
    rw [h3]
  · obtain ⟨rfl, rfl⟩ := h2
    have h3 : x = x' := (fineTurn_bijective m L g).1 h1
    rw [h3]
  · obtain rfl := h2
    have h3 : Y = Y' := vacb_corner_inj g h1
    rw [h3]
  · have h3 : x = x' := h1
    rw [h3]
  · have h3 : x = x' := h1
    rw [h3]

/-- **The vertices with a given anchor.** -/
lemma vacb_card_anchor (O : TorusSite m) :
    (Finset.univ.filter fun i : StepModel.VacIdx m L => StepModel.vacAnchor m i = O).card ≤ 114 * L ^ 2 := by
  have h1 : ((Finset.univ.filter fun i : StepModel.VacIdx m L => StepModel.vacAnchor m i = O).image
      fun i => (StepModel.vacSite m i, vacb_tag i)) ⊆
        (Finset.univ.filter fun x : TorusSite (m * L) => blockOfFine m L x = O) ×ˢ (Finset.univ : Finset vacb_Tag) := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
      Finset.mem_univ _⟩
  have h2 := Finset.card_le_card h1
  rw [Finset.card_image_of_injective _ vacb_site_tag_inj, Finset.card_product] at h2
  have h3 : (Finset.univ : Finset vacb_Tag).card = 114 := by
    simp [Finset.card_univ, Fintype.card_sum, Fintype.card_prod]
  rw [h3] at h2
  refine h2.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (vacb_card_block O)

end Count

variable {M : PCMGroupRep} {σ : ℝ}

/-- **The sites of `regTor`.** -/
lemma vacb_card_reg (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (O : TorusSite m) :
    (𝒟.regTor m O).card ≤ (2 * 𝒟.R' + 1) ^ 2 * 𝒟.L ^ 2 := by
  have h1 : 𝒟.regTor m O ⊆ (Finset.univ.filter fun Y : TorusSite m => torusSiteDist m O Y ≤ 𝒟.R').biUnion fun Y =>
      Finset.univ.filter fun x : TorusSite (m * 𝒟.L) => blockOfFine m 𝒟.L x = Y := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨blockOfFine m 𝒟.L x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hx).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  refine (Finset.card_le_card h1).trans ((Finset.card_biUnion_le_card_mul _ _ _ fun Y _ => vacb_card_block Y).trans ?_)
  exact Nat.mul_le_mul_right _ (torusSiteDist_ball_card_le m O 𝒟.R')

lemma vacb_card_nearBall {𝒟 : VacData M σ} (h : 𝒟.Nums) : (𝒟.nearBall.card : ℝ) ≤ 2 ^ 15 * (𝒟.R' : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast h.one_le_R'
  have h2 : 𝒟.nearBall.card ≤ (2 * (8 * 𝒟.R') + 1) ^ 2 := by
    unfold VacData.nearBall latticeBall
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Int.card_Icc]
    have : ((((8 * 𝒟.R' : ℕ) : ℤ) + 1 - -((8 * 𝒟.R' : ℕ) : ℤ))).toNat = 2 * (8 * 𝒟.R') + 1 := by omega
    rw [this, sq]
  have h3 : (𝒟.nearBall.card : ℝ) ≤ (2 * (8 * (𝒟.R' : ℝ)) + 1) ^ 2 := by exact_mod_cast h2
  refine h3.trans ?_
  nlinarith

/-- The vertices with a given anchor, for the data of one step. -/
lemma vacb_card_vertices (𝒟 : VacData M σ) (m : ℕ) [NeZero m] (O : TorusSite m) :
    ((Finset.univ.filter fun i : StepModel.VacIdx m 𝒟.L => StepModel.vacAnchor m i = O).card : ℝ) ≤
      114 * (𝒟.L : ℝ) ^ 2 := by
  refine (Nat.cast_le.mpr (vacb_card_anchor (L := 𝒟.L) O)).trans (le_of_eq ?_)
  push_cast
  rfl

end PCMMassGap
