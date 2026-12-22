-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverClusterSum30B
public import PCMMassGap.Proofs.SectionThreeCoverAbsorb30B
import Mathlib

/-!
# Section 3, the cover: splitting a gas into its seeded and its regular polymers

`gasSum_eq`: the gas is a cover sum of the seeded polymers, each family with the gas of the regular polymers
that avoid it.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

variable {Site : Type} {Bond : Type*} [Fintype Site] [DecidableEq Site] [Fintype Bond] [DecidableEq Bond]

/-- The regular polymers of a family, as labels with empty inventory. -/
def regPart (Δ : Finset (Finset Site)) : Finset (Finset Site × Finset Bond) := Δ.image fun X => (X, ∅)

omit [Fintype Site] [Fintype Bond] in
lemma mem_regPart {Δ : Finset (Finset Site)} {γ : Finset Site × Finset Bond} :
    γ ∈ regPart Δ ↔ γ.1 ∈ Δ ∧ γ.2 = ∅ := by
  unfold regPart
  rw [Finset.mem_image]
  constructor
  · rintro ⟨X, hX, rfl⟩; exact ⟨hX, rfl⟩
  · rintro ⟨h1, h2⟩; exact ⟨γ.1, h1, Prod.ext rfl h2.symm⟩

/-- **The gas as a cover sum.** -/
theorem gasSum_eq (reg : Finset Site → ℝ) (seed : Finset Site → Finset Bond → ℝ) (Bad : Finset Bond) :
    gasSum reg seed Bad =
      ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily Bad),
        (∏ γ ∈ Γ, seed γ.1 γ.2) *
          gasZ fun X => if Disjoint X (Γ.biUnion Prod.fst) then reg X else 0 := by
  unfold gasSum gasZ
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  symm
  have hsplit : ∀ {Γ : Finset (Finset Site × Finset Bond)} {Δ : Finset (Finset Site)},
      (∀ γ ∈ Γ, γ.2.Nonempty) → (Γ ∪ regPart Δ).filter (fun γ => γ.2.Nonempty) = Γ ∧
        (Γ ∪ regPart Δ).filter (fun γ => ¬γ.2.Nonempty) = regPart Δ ∧ Disjoint Γ (regPart Δ) := by
    intro Γ Δ hΓ
    have h1 : ∀ γ ∈ (regPart Δ : Finset (Finset Site × Finset Bond)), ¬γ.2.Nonempty := fun γ hγ =>
      Finset.not_nonempty_iff_eq_empty.mpr (mem_regPart.mp hγ).2
    refine ⟨?_, ?_, Finset.disjoint_left.mpr fun γ h h' => h1 γ h' (hΓ γ h)⟩
    · rw [Finset.filter_union, Finset.filter_true_of_mem hΓ, Finset.filter_false_of_mem h1,
        Finset.union_empty]
    · rw [Finset.filter_union, Finset.filter_true_of_mem h1,
        Finset.filter_false_of_mem fun γ h => not_not.mpr (hΓ γ h), Finset.empty_union]
  have hreg_inj : Function.Injective (regPart : Finset (Finset Site) → Finset (Finset Site × Finset Bond)) :=
    Finset.image_injective fun X Y h => (Prod.mk.inj h).1
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1 ∪ regPart p.2) ?_ ?_ ?_ ?_
  · rintro ⟨Γ, Δ⟩ hp h0
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    obtain ⟨-, hc⟩ := Finset.mem_filter.mp h1
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp h2
    dsimp only at h0 hc h3 h4 ⊢
    have hd : ∀ X ∈ Δ, Disjoint X (Γ.biUnion Prod.fst) := by
      intro X hX
      by_contra h
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) X hX (ite_eq_right h)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
    · intro γ hγ
      rcases Finset.mem_union.mp hγ with h | h
      · exact (hc.1 γ h).1
      · exact h3 _ (mem_regPart.mp h).1
    · intro γ hγ γ' hγ' hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hγ) with h | h <;>
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hγ') with h' | h'
      · exact hc.2.1 (Finset.mem_coe.mpr h) (Finset.mem_coe.mpr h') hne
      · exact (Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Prod.fst h)
          (hd _ (mem_regPart.mp h').1)).symm
      · exact Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem Prod.fst h')
          (hd _ (mem_regPart.mp h).1)
      · refine h4 (Finset.mem_coe.mpr (mem_regPart.mp h).1) (Finset.mem_coe.mpr (mem_regPart.mp h').1)
          fun h5 => hne (Prod.ext h5 ((mem_regPart.mp h).2.trans (mem_regPart.mp h').2.symm))
    · intro γ hγ γ' hγ' hne
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hγ) with h | h
      · rcases Finset.mem_union.mp (Finset.mem_coe.mp hγ') with h' | h'
        · exact hc.2.2.1 (Finset.mem_coe.mpr h) (Finset.mem_coe.mpr h') hne
        · simp only [Function.onFun, (mem_regPart.mp h').2]; exact Finset.disjoint_empty_right _
      · simp only [Function.onFun, (mem_regPart.mp h).2]; exact Finset.disjoint_empty_left _
    · rw [Finset.union_biUnion, hc.2.2.2]
      have h5 : (regPart Δ : Finset (Finset Site × Finset Bond)).biUnion Prod.snd = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
        rw [(mem_regPart.mp hγ).2] at he; exact Finset.notMem_empty e he
      rw [h5, Finset.union_empty]
  · rintro ⟨Γ, Δ⟩ hp _ ⟨Γ', Δ'⟩ hp' _ h
    have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    have h1' := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp').1).2
    have h2 := hsplit (Δ := Δ) fun γ hγ => (h1.1 γ hγ).2
    have h2' := hsplit (Δ := Δ') fun γ hγ => (h1'.1 γ hγ).2
    dsimp only at h h2 h2'
    have h3 : Γ = Γ' := by rw [← h2.1, ← h2'.1, h]
    have h4 : Δ = Δ' := hreg_inj (by rw [← h2.2.1, ← h2'.2.1, h])
    subst h3; subst h4; rfl
  · intro Γ hΓ h0
    obtain ⟨-, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hΓ
    let Γ₁ := Γ.filter fun γ => γ.2.Nonempty
    let Δ : Finset (Finset Site) := (Γ.filter fun γ => ¬γ.2.Nonempty).image Prod.fst
    have hΔ : regPart Δ = Γ.filter fun γ => ¬γ.2.Nonempty := by
      ext γ
      rw [mem_regPart, Finset.mem_filter]
      constructor
      · rintro ⟨h5, h6⟩
        obtain ⟨γ', hγ', h7⟩ := Finset.mem_image.mp h5
        obtain ⟨h8, h9⟩ := Finset.mem_filter.mp hγ'
        have h10 : γ = γ' := Prod.ext h7.symm (h6.trans (Finset.not_nonempty_iff_eq_empty.mp h9).symm)
        exact ⟨h10 ▸ h8, h10 ▸ h9⟩
      · rintro ⟨h5, h6⟩
        exact ⟨Finset.mem_image.mpr ⟨γ, Finset.mem_filter.mpr ⟨h5, h6⟩, rfl⟩,
          Finset.not_nonempty_iff_eq_empty.mp h6⟩
    have hunion : Γ₁ ∪ regPart Δ = Γ := by rw [hΔ]; exact Finset.filter_union_filter_not_eq _ _
    have hmemΔ : ∀ X ∈ Δ, (X, ∅) ∈ Γ := fun X hX => by
      have h5 : ((X, ∅) : Finset Site × Finset Bond) ∈ regPart Δ := mem_regPart.mpr ⟨hX, rfl⟩
      rw [hΔ] at h5; exact (Finset.mem_filter.mp h5).1
    have hd : ∀ X ∈ Δ, Disjoint X (Γ₁.biUnion Prod.fst) := by
      intro X hX
      rw [Finset.disjoint_biUnion_right]
      intro γ hγ
      obtain ⟨h5, h6⟩ := Finset.mem_filter.mp hγ
      refine h2 (Finset.mem_coe.mpr (hmemΔ X hX)) (Finset.mem_coe.mpr h5) fun h7 => ?_
      rw [← h7] at h6; exact Finset.not_nonempty_empty h6
    have hprod : (∏ γ ∈ Γ₁, seed γ.1 γ.2) *
        ∏ X ∈ Δ, (if Disjoint X (Γ₁.biUnion Prod.fst) then reg X else 0) =
        ∏ γ ∈ Γ, if γ.2 = ∅ then reg γ.1 else seed γ.1 γ.2 := by
      rw [← hunion, Finset.prod_union (hsplit (Δ := Δ) fun γ hγ => (Finset.mem_filter.mp hγ).2).2.2]
      congr 1
      · exact Finset.prod_congr rfl fun γ hγ => (ite_eq_right (Finset.mem_filter.mp hγ).2.ne_empty).symm
      · unfold regPart
        rw [Finset.prod_image fun X _ Y _ h => (Prod.mk.inj h).1]
        exact Finset.prod_congr rfl fun X hX => by rw [ite_eq_left (hd X hX), ite_eq_left rfl]
    refine ⟨⟨Γ₁, Δ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩, ?_, hunion⟩
    · exact fun γ hγ => ⟨h1 γ (Finset.mem_filter.mp hγ).1, (Finset.mem_filter.mp hγ).2⟩
    · exact h2.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    · exact h3.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    · rw [← h4]
      ext e
      constructor
      · intro he
        obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨γ, (Finset.mem_filter.mp hγ).1, he⟩
      · intro he
        obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
        exact Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, ⟨e, he⟩⟩, he⟩
    · exact fun X hX => h1 _ (hmemΔ X hX)
    · intro X hX Y hY hXY
      exact h2 (Finset.mem_coe.mpr (hmemΔ X (Finset.mem_coe.mp hX)))
        (Finset.mem_coe.mpr (hmemΔ Y (Finset.mem_coe.mp hY))) fun h => hXY (Prod.mk.inj h).1
    · dsimp only; rw [hprod]; exact h0
  · rintro ⟨Γ, Δ⟩ hp h0
    have h1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).1).2
    dsimp only at h0 h1 ⊢
    rw [Finset.prod_union (hsplit (Δ := Δ) fun γ hγ => (h1.1 γ hγ).2).2.2]
    congr 1
    · exact Finset.prod_congr rfl fun γ hγ => (ite_eq_right (h1.1 γ hγ).2.ne_empty).symm
    · unfold regPart
      rw [Finset.prod_image fun X _ Y _ h => (Prod.mk.inj h).1]
      refine Finset.prod_congr rfl fun X hX => ?_
      rw [ite_eq_left rfl]
      by_contra h
      exact Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h0) X hX
        (ite_eq_right fun hd => h (ite_eq_left hd))

/-- Without seeds only the regular polymers remain. -/
lemma gasSum_empty (reg : Finset Site → ℝ) (seed : Finset Site → Finset Bond → ℝ) :
    gasSum reg seed ∅ = gasZ reg := by
  rw [gasSum_eq]
  have h1 : (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily ∅) = {∅} := by
    ext Γ
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, h, -, -, h4⟩
      by_contra hne
      obtain ⟨γ, hγ⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨e, he⟩ := (h γ hγ).2
      have h5 : e ∈ Γ.biUnion Prod.snd := Finset.mem_biUnion.mpr ⟨γ, hγ, he⟩
      rw [h4] at h5; exact Finset.notMem_empty e h5
    · rintro rfl
      exact ⟨Finset.empty_mem_powerset _, fun γ h => absurd h (Finset.notMem_empty γ), by simp, by simp,
        Finset.biUnion_empty⟩
  rw [h1, Finset.sum_singleton, Finset.prod_empty, one_mul, Finset.biUnion_empty]
  simp

end PCMMassGap
