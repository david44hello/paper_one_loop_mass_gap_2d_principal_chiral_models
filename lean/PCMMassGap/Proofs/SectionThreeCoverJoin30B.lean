-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.OldErrorC8AndFilteredReassembly30B
import Mathlib

/-!
# Section 3, the cover: joining letters to the labels of a cover

General finite combinatorics for `v1.tex` lines 1156-1165. A label is a triple `(S, D, s)`: a support, an
inventory and a load. A label with `D = ∅` is a letter, every other label is a cover label.

* `sum_family_expand`: a sum over families of pieces whose weights are themselves sums.
* `Joined`, `joinW`: connected sets of labels in which every letter meets a cover label, and their
  total weight for a given union of supports, union of inventories and sum of loads.
* `join_identity`: a cover sum times the product of `1 + letter` over the letters that meet the cover is
  the cover sum of the joined weights.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

/-! ### 1. Families of pieces with composite weights -/

/-- Expanding a product of sums over the pieces of a family. The sets `Γ` of pieces are the images of the
sets `Δ` of finer labels on which `π` is injective. -/
lemma sum_family_expand {ι κ : Type*} [DecidableEq κ] (U : Finset ι) (π : ι → κ) (V : Finset κ)
    (hπ : ∀ i ∈ U, π i ∈ V) (Q : Finset κ → Prop) (g : Finset κ → ℝ) (w : ι → ℝ) :
    ∑ Γ ∈ V.powerset.filter Q, (∏ γ ∈ Γ, ∑ i ∈ U.filter (fun i => π i = γ), w i) * g Γ =
      ∑ Δ ∈ U.powerset.filter (fun Δ : Finset ι => Set.InjOn π Δ ∧ Q (Finset.image π Δ)),
        (∏ i ∈ Δ, w i) * g (Finset.image π Δ) := by
  have h1 : ∀ Γ ∈ V.powerset.filter Q, (∏ γ ∈ Γ, ∑ i ∈ U.filter (fun i => π i = γ), w i) * g Γ =
      ∑ Δ ∈ (U.powerset.filter
        (fun Δ : Finset ι => Set.InjOn π Δ ∧ Q (Finset.image π Δ))).filter
        (fun Δ => Finset.image π Δ = Γ), (∏ i ∈ Δ, w i) * g (Finset.image π Δ) := by
    intro Γ hΓ
    have h0 : ∀ Δ ∈ (U.powerset.filter
        (fun Δ : Finset ι => Set.InjOn π Δ ∧ Q (Finset.image π Δ))).filter
        (fun Δ => Finset.image π Δ = Γ), (∏ i ∈ Δ, w i) * g (Finset.image π Δ) =
          (∏ i ∈ Δ, w i) * g Γ := fun Δ hΔ => by rw [(Finset.mem_filter.mp hΔ).2]
    rw [Finset.sum_congr rfl h0, ← Finset.sum_mul]
    congr 1
    rw [Finset.prod_sum]
    refine Finset.sum_bij' (fun p _ => Γ.attach.image fun γ => p γ.1 γ.2)
      (fun Δ hΔ => fun γ hγ => if h : ∃ i ∈ Δ, π i = γ then h.choose else
        (False.elim (h (by
          have h2 := (Finset.mem_filter.mp hΔ).2
          rw [← h2] at hγ
          simpa only [Finset.mem_image] using hγ)))) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_pi] at hp
      have hpU : ∀ γ : Γ, p γ.1 γ.2 ∈ U ∧ π (p γ.1 γ.2) = γ.1 := fun γ =>
        Finset.mem_filter.mp (hp γ.1 γ.2)
      have himg : (Γ.attach.image fun γ => p γ.1 γ.2).image π = Γ := by
        ext γ
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨γ', hγ', rfl⟩, h⟩
          rw [← h, (hpU ⟨γ', hγ'⟩).2]; exact hγ'
        · intro hγ
          exact ⟨_, ⟨γ, hγ, rfl⟩, (hpU ⟨γ, hγ⟩).2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩, himg⟩
      · intro i hi
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp hi
        exact (hpU γ).1
      · intro i hi j hj hij
        obtain ⟨γ, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi)
        obtain ⟨γ', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
        rw [(hpU γ).2, (hpU γ').2] at hij
        have : γ = γ' := Subtype.ext hij
        subst this; rfl
      · rw [himg]; exact (Finset.mem_filter.mp hΓ).2
    · intro Δ hΔ
      obtain ⟨hΔ1, hΔ2⟩ := Finset.mem_filter.mp hΔ
      obtain ⟨hΔ1, hinj, hQ⟩ := Finset.mem_filter.mp hΔ1
      rw [Finset.mem_pi]
      intro γ hγ
      have h : ∃ i ∈ Δ, π i = γ := by
        rw [← hΔ2] at hγ; simpa only [Finset.mem_image] using hγ
      rw [dite_eq_left h]
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp hΔ1 h.choose_spec.1, h.choose_spec.2⟩
    · intro p hp
      rw [Finset.mem_pi] at hp
      funext γ hγ
      have hpγ := (Finset.mem_filter.mp (hp γ hγ)).2
      have h : ∃ i ∈ Γ.attach.image (fun γ => p γ.1 γ.2), π i = γ :=
        ⟨p γ hγ, Finset.mem_image.mpr ⟨⟨γ, hγ⟩, Finset.mem_attach _ _, rfl⟩, hpγ⟩
      rw [dite_eq_left h]
      obtain ⟨h2, h3⟩ := h.choose_spec
      obtain ⟨γ', _, h4⟩ := Finset.mem_image.mp h2
      have h5 : γ'.1 = γ := by
        rw [← h3, ← h4]; exact ((Finset.mem_filter.mp (hp γ'.1 γ'.2)).2).symm
      rw [← h4]
      obtain ⟨γ', hγ'⟩ := γ'
      subst h5; rfl
    · intro Δ hΔ
      obtain ⟨hΔ1, hΔ2⟩ := Finset.mem_filter.mp hΔ
      obtain ⟨hΔ1, hinj, hQ⟩ := Finset.mem_filter.mp hΔ1
      ext i
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨γ, hγ, rfl⟩
        have h : ∃ i ∈ Δ, π i = γ := by
          rw [← hΔ2] at hγ; simpa only [Finset.mem_image] using hγ
        rw [dite_eq_left h]; exact h.choose_spec.1
      · intro hi
        have hγ : π i ∈ Γ := by rw [← hΔ2]; exact Finset.mem_image_of_mem _ hi
        have h : ∃ j ∈ Δ, π j = π i := ⟨i, hi, rfl⟩
        refine ⟨π i, hγ, ?_⟩
        rw [dite_eq_left h]
        exact hinj h.choose_spec.1 hi h.choose_spec.2
    · intro p hp
      rw [Finset.mem_pi] at hp
      rw [Finset.prod_image]
      intro γ _ γ' _ hij
      have h1 := (Finset.mem_filter.mp (hp γ.1 γ.2)).2
      have h2 := (Finset.mem_filter.mp (hp γ'.1 γ'.2)).2
      beta_reduce at hij
      exact Subtype.ext (by rw [← h1, ← h2, hij])
  rw [Finset.sum_congr rfl h1]
  refine Finset.sum_fiberwise_of_maps_to (fun Δ hΔ => ?_) _
  obtain ⟨hΔ1, hinj, hQ⟩ := Finset.mem_filter.mp hΔ
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, hQ⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hγ
  exact hπ i (Finset.mem_powerset.mp hΔ1 hi)

/-! ### 2. Joined sets of labels -/

/-- A label: support, inventory, load. -/
abbrev CLabel (Site Bond : Type*) := (Finset Site × Finset Bond) × ℕ

section Join

variable {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]

/-- Support of a label. -/
def lsupp (l : CLabel Site Bond) : Finset Site := l.1.1

/-- Union of the supports. -/
def unionSupp (C : Finset (CLabel Site Bond)) : Finset Site := C.biUnion fun l => l.1.1

/-- Union of the inventories. -/
def unionInv (C : Finset (CLabel Site Bond)) : Finset Bond := C.biUnion fun l => l.1.2

/-- Sum of the loads. -/
def sumLoad (C : Finset (CLabel Site Bond)) : ℕ := ∑ l ∈ C, l.2

/-- Cover labels have disjoint supports and every letter meets a cover label. -/
structure Admissible (C : Finset (CLabel Site Bond)) : Prop where
  disj : ∀ l ∈ C, ∀ l' ∈ C, l ≠ l' → l.1.2.Nonempty → l'.1.2.Nonempty → Disjoint l.1.1 l'.1.1
  meet : ∀ l ∈ C, l.1.2 = ∅ → ∃ l' ∈ C, l'.1.2.Nonempty ∧ ¬Disjoint l.1.1 l'.1.1

/-- A connected admissible set of labels. -/
structure Joined (C : Finset (CLabel Site Bond)) : Prop where
  ne : C.Nonempty
  conn : IsSuppConnected (fun l : CLabel Site Bond => l.1.1) C
  adm : Admissible C

/-- All labels inside a support and an inventory, of load at most `s`. -/
def labelsIn (S : Finset Site) (D : Finset Bond) (s : ℕ) : Finset (CLabel Site Bond) :=
  (S.powerset ×ˢ D.powerset) ×ˢ Finset.range (s + 1)

/-- The joined weight: the sum over the joined sets of labels with union of supports `S`, union of
inventories `D` and sum of loads `s`. -/
noncomputable def joinW (W : CLabel Site Bond → ℝ) (S : Finset Site) (D : Finset Bond) (s : ℕ) : ℝ :=
  ∑ C ∈ (labelsIn S D s).powerset.filter
    (fun C => Joined C ∧ (unionSupp C, unionInv C) = (S, D) ∧ sumLoad C = s), ∏ l ∈ C, W l

lemma subset_labelsIn (C : Finset (CLabel Site Bond)) :
    C ⊆ labelsIn (unionSupp C) (unionInv C) (sumLoad C) := by
  intro l hl
  refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr ?_, Finset.mem_powerset.mpr ?_⟩, Finset.mem_range.mpr ?_⟩
  · exact Finset.subset_biUnion_of_mem (fun l : CLabel Site Bond => l.1.1) hl
  · exact Finset.subset_biUnion_of_mem (fun l : CLabel Site Bond => l.1.2) hl
  · exact Nat.lt_succ_of_le (Finset.single_le_sum (f := fun l : CLabel Site Bond => l.2)
      (fun _ _ => Nat.zero_le _) hl)

/-- The joined weight can be computed in every set of labels that contains the nonzero ones. -/
lemma joinW_eq (W : CLabel Site Bond → ℝ) (U : Finset (CLabel Site Bond)) (hU : ∀ l, W l ≠ 0 → l ∈ U)
    (S : Finset Site) (D : Finset Bond) (s : ℕ) :
    joinW W S D s = ∑ C ∈ U.powerset.filter
      (fun C => Joined C ∧ (unionSupp C, unionInv C) = (S, D) ∧ sumLoad C = s), ∏ l ∈ C, W l := by
  refine Finset.sum_bij_ne_zero (fun C _ _ => C) ?_ (fun _ _ _ _ _ _ h => h) ?_ (fun _ _ _ => rfl)
  · intro C hC h0
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun l hl => hU l ?_,
      (Finset.mem_filter.mp hC).2⟩
    exact Finset.prod_ne_zero_iff.mp h0 l hl
  · intro C hC h0
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (Finset.mem_filter.mp hC).2⟩, h0, rfl⟩
    obtain ⟨-, hC2, hC3⟩ := (Finset.mem_filter.mp hC).2
    have h := subset_labelsIn C
    rw [Prod.mk.injEq] at hC2
    rwa [hC2.1, hC2.2, hC3] at h

/-! ### 3. The identity -/

/-- The families of a mandatory cover. -/
def IsCoverFamily (Bad : Finset Bond) (Γ : Finset (Finset Site × Finset Bond)) : Prop :=
  (∀ γ ∈ Γ, γ.1.Nonempty ∧ γ.2.Nonempty) ∧
    (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
    (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ.biUnion Prod.snd = Bad

variable (W : CLabel Site Bond → ℝ) (hne : ∀ l, W l ≠ 0 → l.1.1.Nonempty)
  (hinv : ∀ l l', W l ≠ 0 → W l' ≠ 0 → Disjoint l.1.1 l'.1.1 → Disjoint l.1.2 l'.1.2)

include hne hinv in
/-- Families of joined sets with disjoint supports are the same as admissible sets, split into their
connected components. -/
lemma joined_family_iff (Bad : Finset Bond) (ℱ : Finset (Finset (CLabel Site Bond)))
    (hW : ∀ C ∈ ℱ, ∀ l ∈ C, W l ≠ 0) :
    (((∀ C ∈ ℱ, C.Nonempty ∧ IsSuppConnected (fun l : CLabel Site Bond => l.1.1) C) ∧
      (∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂ ∧
        ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint u.1.1 v.1.1)) ∧
      Admissible (ℱ.biUnion id) ∧ unionInv (ℱ.biUnion id) = Bad) ↔
    ((∀ C ∈ ℱ, Joined C) ∧
      Set.InjOn (fun C : Finset (CLabel Site Bond) => (unionSupp C, unionInv C)) ↑ℱ ∧
      IsCoverFamily Bad (ℱ.image fun C => (unionSupp C, unionInv C))) := by
  have hdisj_iff : ∀ C₁ C₂ : Finset (CLabel Site Bond), Disjoint (unionSupp C₁) (unionSupp C₂) ↔
      ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint u.1.1 v.1.1 := by
    intro C₁ C₂
    unfold unionSupp
    simp only [Finset.disjoint_biUnion_left, Finset.disjoint_biUnion_right]
    exact ⟨fun h u hu v hv => h v hv u hu, fun h v hv u hu => h u hu v hv⟩
  have hunion : ∀ ℱ : Finset (Finset (CLabel Site Bond)),
      (ℱ.image fun C => (unionSupp C, unionInv C)).biUnion Prod.snd = unionInv (ℱ.biUnion id) := by
    intro ℱ
    ext e
    constructor
    · intro he
      obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_biUnion.mpr ⟨C, hC, hl⟩, he⟩
    · intro he
      obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
      obtain ⟨C, hC, hl⟩ := Finset.mem_biUnion.mp hl
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hC,
        Finset.mem_biUnion.mpr ⟨l, hl, he⟩⟩
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hmem : ∀ C ∈ ℱ, ∀ l ∈ C, l ∈ ℱ.biUnion id := fun C hC l hl =>
      Finset.mem_biUnion.mpr ⟨C, hC, hl⟩
    have hJ : ∀ C ∈ ℱ, Joined C := by
      intro C hC
      refine ⟨(h1 C hC).1, (h1 C hC).2, ⟨fun l hl l' hl' =>
        h3.disj l (hmem C hC l hl) l' (hmem C hC l' hl'), fun l hl h0 => ?_⟩⟩
      obtain ⟨l', hl', hD, hm⟩ := h3.meet l (hmem C hC l hl) h0
      obtain ⟨C', hC', hl'C⟩ := Finset.mem_biUnion.mp hl'
      by_cases hCC : C = C'
      · exact ⟨l', hCC ▸ hl'C, hD, hm⟩
      · exact absurd ((h2 C hC C' hC' hCC).2 l hl l' hl'C) hm
    have hSne : ∀ C ∈ ℱ, (unionSupp C).Nonempty := by
      intro C hC
      obtain ⟨l, hl⟩ := (h1 C hC).1
      obtain ⟨x, hx⟩ := hne l (hW C hC l hl)
      exact ⟨x, Finset.mem_biUnion.mpr ⟨l, hl, hx⟩⟩
    have hinj : Set.InjOn (fun C : Finset (CLabel Site Bond) => (unionSupp C, unionInv C)) ↑ℱ := by
      intro C₁ hC₁ C₂ hC₂ h
      by_contra hne'
      have hd := (hdisj_iff C₁ C₂).mpr (h2 C₁ hC₁ C₂ hC₂ hne').2
      have h5 : unionSupp C₁ = unionSupp C₂ := (Prod.mk.injEq _ _ _ _ ▸ h).1
      rw [h5, Finset.disjoint_self_iff_empty] at hd
      exact (hSne C₂ hC₂).ne_empty hd
    refine ⟨hJ, hinj, ?_, ?_, ?_, (hunion ℱ).trans h4⟩
    · intro γ hγ
      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hγ
      refine ⟨hSne C hC, ?_⟩
      obtain ⟨l, hl⟩ := (h1 C hC).1
      have hex : ∃ l' ∈ C, l'.1.2.Nonempty := by
        by_cases h0 : l.1.2 = ∅
        · obtain ⟨l', hl', hD, -⟩ := (hJ C hC).adm.meet l hl h0
          exact ⟨l', hl', hD⟩
        · exact ⟨l, hl, Finset.nonempty_iff_ne_empty.mpr h0⟩
      obtain ⟨l', hl', e, he⟩ := hex
      exact ⟨e, Finset.mem_biUnion.mpr ⟨l', hl', he⟩⟩
    · intro γ₁ hγ₁ γ₂ hγ₂ hne'
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ₁)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ₂)
      have hCC : C₁ ≠ C₂ := fun h => hne' (by rw [h])
      exact (hdisj_iff C₁ C₂).mpr (h2 C₁ hC₁ C₂ hC₂ hCC).2
    · intro γ₁ hγ₁ γ₂ hγ₂ hne'
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ₁)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ₂)
      have hCC : C₁ ≠ C₂ := fun h => hne' (by rw [h])
      simp only [Function.onFun, unionInv, Finset.disjoint_biUnion_left,
        Finset.disjoint_biUnion_right]
      intro l' hl' l hl
      exact hinv l l' (hW C₁ hC₁ l hl) (hW C₂ hC₂ l' hl') ((h2 C₁ hC₁ C₂ hC₂ hCC).2 l hl l' hl')
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hd : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint u.1.1 v.1.1 := by
      intro C₁ hC₁ C₂ hC₂ hCC
      refine (hdisj_iff C₁ C₂).mp ?_
      exact h4 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hC₁))
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hC₂)) fun h => hCC (h2 hC₁ hC₂ h)
    refine ⟨⟨fun C hC => ⟨(h1 C hC).ne, (h1 C hC).conn⟩, fun C₁ hC₁ C₂ hC₂ hCC =>
      ⟨?_, hd C₁ hC₁ C₂ hC₂ hCC⟩⟩, ⟨?_, ?_⟩, (hunion ℱ).symm.trans h6⟩
    · rw [Finset.disjoint_left]
      intro l hl1 hl2
      have h7 := hd C₁ hC₁ C₂ hC₂ hCC l hl1 l hl2
      rw [Finset.disjoint_self_iff_empty] at h7
      exact (hne l (hW C₁ hC₁ l hl1)).ne_empty h7
    · intro l hl l' hl' hll hD hD'
      obtain ⟨C, hC, hlC⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨C', hC', hlC'⟩ := Finset.mem_biUnion.mp hl'
      by_cases hCC : C = C'
      · subst hCC; exact (h1 C hC).adm.disj l hlC l' hlC' hll hD hD'
      · exact hd C hC C' hC' hCC l hlC l' hlC'
    · intro l hl h0
      obtain ⟨C, hC, hlC⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨l', hl', hD, hm⟩ := (h1 C hC).adm.meet l hlC h0
      exact ⟨l', Finset.mem_biUnion.mpr ⟨C, hC, hl'⟩, hD, hm⟩

include hne hinv in
/-- The right side of the identity: the cover sum of the joined weights is the sum over all admissible
sets of labels whose inventories have union `Bad`. -/
lemma sum_joined_eq [Fintype Site] [Fintype Bond] (U : Finset (CLabel Site Bond))
    (hU : ∀ l, W l ≠ 0 → l ∈ U) (N : ℕ) (hN : sumLoad U < N) (Bad : Finset Bond) :
    mandatorySum (fun S D => ∑ s ∈ Finset.range N, joinW W S D s) Bad =
      ∑ C ∈ U.powerset, if Admissible C ∧ unionInv C = Bad then ∏ l ∈ C, W l else 0 := by
  -- the weight of one piece as a sum over joined sets
  have hpiece : ∀ γ : Finset Site × Finset Bond, ∑ s ∈ Finset.range N, joinW W γ.1 γ.2 s =
      ∑ C ∈ (U.powerset.filter fun C => Joined C).filter
        (fun C => (unionSupp C, unionInv C) = γ), ∏ l ∈ C, W l := by
    intro γ
    rw [← Finset.sum_fiberwise_of_maps_to (s := (U.powerset.filter fun C => Joined C).filter
        (fun C => (unionSupp C, unionInv C) = γ)) (t := Finset.range N) (g := sumLoad)]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [joinW_eq W U hU]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext C
      simp only [Finset.mem_filter, Prod.mk.eta]
      tauto
    · intro C hC
      have hCU : C ⊆ U := Finset.mem_powerset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).1
      refine Finset.mem_range.mpr (lt_of_le_of_lt ?_ hN)
      exact Finset.sum_le_sum_of_subset hCU
  have h1 : mandatorySum (fun S D => ∑ s ∈ Finset.range N, joinW W S D s) Bad =
      ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily Bad),
        (∏ γ ∈ Γ, ∑ C ∈ (U.powerset.filter fun C => Joined C).filter
          (fun C => (unionSupp C, unionInv C) = γ), ∏ l ∈ C, W l) * 1 := by
    unfold mandatorySum
    rw [Finset.powerset_univ]
    refine Finset.sum_congr ?_ fun Γ _ => ?_
    · ext Γ; simp only [Finset.mem_filter, IsCoverFamily]
    · rw [mul_one]
      exact Finset.prod_congr rfl fun γ _ => hpiece γ
  rw [h1, sum_family_expand (U.powerset.filter fun C => Joined C)
    (fun C => (unionSupp C, unionInv C)) Finset.univ (fun _ _ => Finset.mem_univ _)
    (IsCoverFamily Bad) (fun _ => 1) (fun C => ∏ l ∈ C, W l),
    filtered_subset_component_bijection (fun l : CLabel Site Bond => l.1.1) U]
  -- both sides are sums over sets of sets of labels
  refine Finset.sum_bij_ne_zero (fun ℱ _ _ => ℱ) ?_ (fun _ _ _ _ _ _ h => h) ?_ ?_
  · intro ℱ hℱ h0
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hℱ
    rw [mul_one] at h0
    have hsub : ∀ C ∈ ℱ, C ⊆ U ∧ Joined C := fun C hC => by
      have h4 := Finset.mem_filter.mp (Finset.mem_powerset.mp h2 hC)
      exact ⟨Finset.mem_powerset.mp h4.1, h4.2⟩
    have hW : ∀ C ∈ ℱ, ∀ l ∈ C, W l ≠ 0 := fun C hC l hl =>
      Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h0 C hC) l hl
    have h5 := (joined_family_iff W hne hinv Bad ℱ hW).mpr ⟨fun C hC => (hsub C hC).2, h3⟩
    unfold connComponentFamilies
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun C hC =>
      Finset.mem_powerset.mpr (hsub C hC).1, h5.1⟩
  · intro ℱ hℱ h0
    unfold connComponentFamilies at hℱ
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hℱ
    have hcond : Admissible (ℱ.biUnion id) ∧ unionInv (ℱ.biUnion id) = Bad := by
      by_contra h; rw [ite_eq_right h] at h0; exact h0 rfl
    rw [ite_eq_left hcond] at h0
    have hW : ∀ C ∈ ℱ, ∀ l ∈ C, W l ≠ 0 := fun C hC l hl =>
      Finset.prod_ne_zero_iff.mp h0 l (Finset.mem_biUnion.mpr ⟨C, hC, hl⟩)
    have h5 := (joined_family_iff W hne hinv Bad ℱ hW).mp ⟨h3, hcond⟩
    refine ⟨ℱ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun C hC =>
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mp h2 hC, h5.1 C hC⟩, h5.2⟩, ?_, rfl⟩
    rw [mul_one]
    exact Finset.prod_ne_zero_iff.mpr fun C hC => Finset.prod_ne_zero_iff.mpr (hW C hC)
  · intro ℱ hℱ h0
    obtain ⟨h2, h3⟩ := Finset.mem_filter.mp hℱ
    rw [mul_one] at h0 ⊢
    have hJ : ∀ C ∈ ℱ, Joined C := fun C hC =>
      (Finset.mem_filter.mp (Finset.mem_powerset.mp h2 hC)).2
    have hW : ∀ C ∈ ℱ, ∀ l ∈ C, W l ≠ 0 := fun C hC l hl =>
      Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp h0 C hC) l hl
    have h5 := (joined_family_iff W hne hinv Bad ℱ hW).mpr ⟨hJ, h3⟩
    rw [ite_eq_left h5.2, Finset.prod_biUnion (t := id) fun C₁ h₁ C₂ h₂ h =>
      (h5.1.2 C₁ h₁ C₂ h₂ h).1]
    rfl

include hne hinv in
/-- The left side of the identity: a cover sum times the letters that meet the cover. -/
lemma cover_times_letters_eq [Fintype Site] [Fintype Bond] (U : Finset (CLabel Site Bond))
    (Bad : Finset Bond) :
    ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily Bad),
      (∏ γ ∈ Γ, ∑ l ∈ U.filter (fun l => l.1 = γ), W l) *
        ∏ l ∈ U.filter (fun l => l.1.2 = ∅ ∧ ¬Disjoint l.1.1 (Γ.biUnion Prod.fst)), (1 + W l) =
      ∑ C ∈ U.powerset, if Admissible C ∧ unionInv C = Bad then ∏ l ∈ C, W l else 0 := by
  let U₁ : Finset (CLabel Site Bond) := U.filter fun l => l.1.2.Nonempty
  let U₂ : Finset (Finset Site × Finset Bond) → Finset (CLabel Site Bond) := fun Γ =>
    U.filter fun l => l.1.2 = ∅ ∧ ¬Disjoint l.1.1 (Γ.biUnion Prod.fst)
  have h1 : ∀ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter
      (IsCoverFamily Bad), (∏ γ ∈ Γ, ∑ l ∈ U.filter (fun l => l.1 = γ), W l) *
        ∏ l ∈ U₂ Γ, (1 + W l) =
      (∏ γ ∈ Γ, ∑ l ∈ U₁.filter (fun l => l.1 = γ), W l) * ∏ l ∈ U₂ Γ, (1 + W l) := by
    intro Γ hΓ
    congr 1
    refine Finset.prod_congr rfl fun γ hγ => Finset.sum_congr ?_ fun _ _ => rfl
    have hD := (((Finset.mem_filter.mp hΓ).2).1 γ hγ).2
    ext l
    simp only [U₁, Finset.mem_filter]
    constructor
    · rintro ⟨h2, h3⟩; exact ⟨⟨h2, h3 ▸ hD⟩, h3⟩
    · rintro ⟨⟨h2, -⟩, h3⟩; exact ⟨h2, h3⟩
  rw [Finset.sum_congr rfl h1, sum_family_expand U₁ Prod.fst Finset.univ
    (fun _ _ => Finset.mem_univ _) (IsCoverFamily Bad) (fun Γ => ∏ l ∈ U₂ Γ, (1 + W l)) W]
  have h2 : ∀ Δ ∈ U₁.powerset.filter (fun Δ : Finset (CLabel Site Bond) =>
        Set.InjOn Prod.fst (Δ : Set (CLabel Site Bond)) ∧ IsCoverFamily Bad (Δ.image Prod.fst)),
      (∏ l ∈ Δ, W l) * ∏ l ∈ U₂ (Δ.image Prod.fst), (1 + W l) =
        ∑ B ∈ (U₂ (Δ.image Prod.fst)).powerset, (∏ l ∈ Δ, W l) * ∏ l ∈ B, W l := by
    intro Δ _
    rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_congr rfl h2, Finset.sum_sigma']
  have hmeet : ∀ (Δ : Finset (CLabel Site Bond)) (l : CLabel Site Bond),
      ¬Disjoint l.1.1 ((Δ.image Prod.fst).biUnion Prod.fst) ↔ ∃ l' ∈ Δ, ¬Disjoint l.1.1 l'.1.1 := by
    intro Δ l
    simp only [Finset.disjoint_biUnion_right, Finset.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, not_forall, exists_prop]
  have hU₁₂ : ∀ {Δ B : Finset (CLabel Site Bond)} {Γ : Finset (Finset Site × Finset Bond)}, Δ ⊆ U₁ →
      B ⊆ U₂ Γ → (Δ ∪ B).filter (fun l => l.1.2.Nonempty) = Δ ∧
        (Δ ∪ B).filter (fun l => ¬l.1.2.Nonempty) = B ∧ Disjoint Δ B := by
    intro Δ B Γ hΔ hB
    have h3 : ∀ l ∈ Δ, l.1.2.Nonempty := fun l hl => (Finset.mem_filter.mp (hΔ hl)).2
    have h4 : ∀ l ∈ B, ¬l.1.2.Nonempty := fun l hl =>
      Finset.not_nonempty_iff_eq_empty.mpr (Finset.mem_filter.mp (hB hl)).2.1
    refine ⟨?_, ?_, Finset.disjoint_left.mpr fun l hl hl' => h4 l hl' (h3 l hl)⟩
    · rw [Finset.filter_union, Finset.filter_true_of_mem h3, Finset.filter_false_of_mem h4,
        Finset.union_empty]
    · rw [Finset.filter_union, Finset.filter_true_of_mem h4,
        Finset.filter_false_of_mem fun l hl => not_not.mpr (h3 l hl), Finset.empty_union]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp _
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp h3).1).trans (Finset.filter_subset _ _))
      ((Finset.mem_powerset.mp h4).trans (Finset.filter_subset _ _)))
  · rintro ⟨Δ, B⟩ hp _ ⟨Δ', B'⟩ hp' _ h
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.mp hp
    obtain ⟨h3', h4'⟩ := Finset.mem_sigma.mp hp'
    have h5 := hU₁₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp h3).1) (Finset.mem_powerset.mp h4)
    have h6 := hU₁₂ (Finset.mem_powerset.mp (Finset.mem_filter.mp h3').1) (Finset.mem_powerset.mp h4')
    dsimp only at h h5 h6
    have h7 : Δ = Δ' := by rw [← h5.1, ← h6.1, h]
    have h8 : B = B' := by rw [← h5.2.1, ← h6.2.1, h]
    subst h7; subst h8; rfl
  · intro C hC h0
    have hcond : Admissible C ∧ unionInv C = Bad := by
      by_contra h; rw [ite_eq_right h] at h0; exact h0 rfl
    rw [ite_eq_left hcond] at h0
    have hW : ∀ l ∈ C, W l ≠ 0 := Finset.prod_ne_zero_iff.mp h0
    have hCU := Finset.mem_powerset.mp hC
    have hunion : C.filter (fun l => l.1.2.Nonempty) ∪ C.filter (fun l => ¬l.1.2.Nonempty) = C :=
      Finset.filter_union_filter_not_eq _ _
    refine ⟨⟨C.filter fun l => l.1.2.Nonempty, C.filter fun l => ¬l.1.2.Nonempty⟩, ?_, ?_, hunion⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.filter_subset_filter _ hCU), ?_, ?_, ?_, ?_, ?_⟩, Finset.mem_powerset.mpr fun l hl => ?_⟩
      · intro l hl l' hl' h
        by_contra hll
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl)
        obtain ⟨h3', h4'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hl')
        have h5 := hcond.1.disj l h3 l' h3' hll h4 h4'
        rw [show l.1 = l'.1 from h, Finset.disjoint_self_iff_empty] at h5
        exact (hne l' (hW l' h3')).ne_empty h5
      · intro γ hγ
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hγ
        exact ⟨hne l (hW l (Finset.mem_filter.mp hl).1), (Finset.mem_filter.mp hl).2⟩
      · intro γ hγ γ' hγ' hγγ
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ)
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ')
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
        obtain ⟨h3', h4'⟩ := Finset.mem_filter.mp hl'
        exact hcond.1.disj l h3 l' h3' (fun h => hγγ (by rw [h])) h4 h4'
      · intro γ hγ γ' hγ' hγγ
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ)
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hγ')
        obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
        obtain ⟨h3', h4'⟩ := Finset.mem_filter.mp hl'
        exact hinv l l' (hW l h3) (hW l' h3')
          (hcond.1.disj l h3 l' h3' (fun h => hγγ (by rw [h])) h4 h4')
      · rw [← hcond.2]
        ext e
        constructor
        · intro he
          obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hγ
          exact Finset.mem_biUnion.mpr ⟨l, (Finset.mem_filter.mp hl).1, he⟩
        · intro he
          obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
          exact Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_image_of_mem _
            (Finset.mem_filter.mpr ⟨hl, ⟨e, he⟩⟩), he⟩
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.mp hl
        have h5 := Finset.not_nonempty_iff_eq_empty.mp h4
        refine Finset.mem_filter.mpr ⟨hCU h3, h5, (hmeet _ l).mpr ?_⟩
        obtain ⟨l', hl', hD, hm⟩ := hcond.1.meet l h3 h5
        exact ⟨l', Finset.mem_filter.mpr ⟨hl', hD⟩, hm⟩
    · rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _), hunion]
      exact h0
  · rintro ⟨Δ, B⟩ hp h0
    obtain ⟨h3, h4⟩ := Finset.mem_sigma.mp hp
    dsimp only at h3 h4 h0 ⊢
    obtain ⟨h3, hinj, hcov⟩ := Finset.mem_filter.mp h3
    have hΔ := Finset.mem_powerset.mp h3
    have hB := Finset.mem_powerset.mp h4
    have h5 := hU₁₂ hΔ hB
    have hcond : Admissible (Δ ∪ B) ∧ unionInv (Δ ∪ B) = Bad := by
      have hBD : ∀ l ∈ B, l.1.2 = ∅ := fun l hl => (Finset.mem_filter.mp (hB hl)).2.1
      refine ⟨⟨fun l hl l' hl' hll hD hD' => ?_, fun l hl h6 => ?_⟩, ?_⟩
      · have h6 : ∀ l ∈ Δ ∪ B, l.1.2.Nonempty → l ∈ Δ := fun l hl hD => by
          rcases Finset.mem_union.mp hl with h | h
          · exact h
          · exact absurd (hBD l h) hD.ne_empty
        exact hcov.2.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (h6 l hl hD)))
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (h6 l' hl' hD')))
          fun h => hll (hinj (h6 l hl hD) (h6 l' hl' hD') h)
      · rcases Finset.mem_union.mp hl with h | h
        · exact absurd h6 (Finset.mem_filter.mp (hΔ h)).2.ne_empty
        · obtain ⟨l', hl', hm⟩ := (hmeet Δ l).mp (Finset.mem_filter.mp (hB h)).2.2
          exact ⟨l', Finset.mem_union_left _ hl', (Finset.mem_filter.mp (hΔ hl')).2, hm⟩
      · rw [← hcov.2.2.2]
        ext e
        constructor
        · intro he
          obtain ⟨l, hl, he⟩ := Finset.mem_biUnion.mp he
          rcases Finset.mem_union.mp hl with h | h
          · exact Finset.mem_biUnion.mpr ⟨l.1, Finset.mem_image_of_mem _ h, he⟩
          · rw [hBD l h] at he; exact absurd he (Finset.notMem_empty e)
        · intro he
          obtain ⟨γ, hγ, he⟩ := Finset.mem_biUnion.mp he
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hγ
          exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_union_left _ hl, he⟩
    rw [ite_eq_left hcond, Finset.prod_union h5.2.2]

include hne hinv in
/-- **Join identity.** A cover sum times the product of `1 + W` over the letters that meet the cover is
the cover sum of the joined weights. -/
theorem join_identity [Fintype Site] [Fintype Bond] (U : Finset (CLabel Site Bond))
    (hU : ∀ l, W l ≠ 0 → l ∈ U) (N : ℕ) (hN : sumLoad U < N) (Bad : Finset Bond) :
    ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter (IsCoverFamily Bad),
      (∏ γ ∈ Γ, ∑ l ∈ U.filter (fun l => l.1 = γ), W l) *
        ∏ l ∈ U.filter (fun l => l.1.2 = ∅ ∧ ¬Disjoint l.1.1 (Γ.biUnion Prod.fst)), (1 + W l) =
      mandatorySum (fun S D => ∑ s ∈ Finset.range N, joinW W S D s) Bad :=
  (cover_times_letters_eq W hne hinv U Bad).trans (sum_joined_eq W hne hinv U hU N hN Bad).symm

end Join

end PCMMassGap
