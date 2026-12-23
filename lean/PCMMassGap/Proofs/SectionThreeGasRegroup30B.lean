-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.PreparedFactorReassembly30B
import Mathlib

/-!
# Section 3, the gas of one step: from families of atoms to a polymer gas

`v1.tex` lines 1151-1156, `[SharpO4, Section 5.4]`. Pure finite combinatorics.

* `gas_sum_components`: a sum over all finite families is a sum over their connected components.
* `gas_regroup`: a weight that factors over disjoint supports gives a gas of connected families.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

/-! ### 1. Families of pieces with composite weights -/

/-- Expanding a product of sums over the pieces of a family. The sets `Γ` of pieces are the images of the
sets `Δ` of finer labels on which `π` is injective. -/
lemma gas_family_expand {ι κ : Type*} [DecidableEq κ] (U : Finset ι) (π : ι → κ) (V : Finset κ)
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

/-! ### 2. Connected components -/

section Components

variable {ι Site : Type*} [DecidableEq ι] [DecidableEq Site] (supp : ι → Finset Site)

lemma gas_reach_symm (S : Finset ι) {u v : ι} (h : InSetReach supp S u v) : InSetReach supp S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, fun hd => hstep.2.2 hd.symm⟩ ih

lemma gas_reach_mono {S T : Finset ι} (hST : S ⊆ T) {u v : ι} (h : InSetReach supp S u v) :
    InSetReach supp T u v :=
  Relation.ReflTransGen.mono (fun _ _ hab => ⟨hST hab.1, hST hab.2.1, hab.2.2⟩) _ _ h

lemma gas_mem_comp {S : Finset ι} {u v : ι} : v ∈ suppCompOf supp S u ↔ v ∈ S ∧ InSetReach supp S u v := by
  simp only [suppCompOf, Finset.mem_filter]

lemma gas_comp_eq (S : Finset ι) {u v : ι} (huv : InSetReach supp S u v) :
    suppCompOf supp S u = suppCompOf supp S v := by
  ext w
  rw [gas_mem_comp, gas_mem_comp]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, (gas_reach_symm supp S huv).trans huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, huv.trans hvw⟩⟩

lemma gas_comp_connected (S : Finset ι) (u : ι) : IsSuppConnected supp (suppCompOf supp S u) := by
  intro a ha b hb
  have ha' := (gas_mem_comp supp).1 ha
  have hb' := (gas_mem_comp supp).1 hb
  have hab : InSetReach supp S a b := (gas_reach_symm supp S ha'.2).trans hb'.2
  have hpath : ∀ {y : ι}, InSetReach supp S a y → InSetReach supp (suppCompOf supp S u) a y := by
    intro y hay
    induction hay with
    | refl => exact Relation.ReflTransGen.refl
    | @tail y z hay hyz ih =>
      have huy : InSetReach supp S u y := ha'.2.trans hay
      exact ih.tail ⟨(gas_mem_comp supp).2 ⟨hyz.1, huy⟩, (gas_mem_comp supp).2 ⟨hyz.2.1, huy.tail hyz⟩,
        hyz.2.2⟩
  exact hpath hab

lemma gas_components_union (S : Finset ι) : (suppComponentsOf supp S).biUnion id = S := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, suppComponentsOf, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨u, _, rfl⟩, hxC⟩; exact ((gas_mem_comp supp).1 hxC).1
  · intro hxS
    exact ⟨suppCompOf supp S x, ⟨x, hxS, rfl⟩, (gas_mem_comp supp).2 ⟨hxS, Relation.ReflTransGen.refl⟩⟩

variable [Fintype ι]

lemma gas_mem_families {ℱ : Finset (Finset ι)} : ℱ ∈ connComponentFamilies supp Finset.univ ↔
    (∀ C ∈ ℱ, C.Nonempty ∧ IsSuppConnected supp C) ∧
      ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ →
        Disjoint C₁ C₂ ∧ ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint (supp u) (supp v) := by
  simp only [connComponentFamilies, Finset.mem_filter]
  refine and_iff_right ?_
  exact Finset.mem_powerset.2 fun C _ => Finset.mem_powerset.2 (Finset.subset_univ C)

lemma gas_components_mem (S : Finset ι) :
    suppComponentsOf supp S ∈ connComponentFamilies supp Finset.univ := by
  rw [gas_mem_families]
  refine ⟨fun C hC => ?_, fun C₁ hC₁ C₂ hC₂ hne => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hC
    exact ⟨⟨u, (gas_mem_comp supp).2 ⟨hu, Relation.ReflTransGen.refl⟩⟩, gas_comp_connected supp S u⟩
  · obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.1 hC₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.1 hC₂
    have hnr : ¬InSetReach supp S u₁ u₂ := fun hr => hne (gas_comp_eq supp S hr)
    constructor
    · rw [Finset.disjoint_left]
      intro w h1 h2
      exact hnr (((gas_mem_comp supp).1 h1).2.trans (gas_reach_symm supp S ((gas_mem_comp supp).1 h2).2))
    · intro a ha b hb
      by_contra hnd
      have ha' := (gas_mem_comp supp).1 ha
      have hb' := (gas_mem_comp supp).1 hb
      exact hnr ((ha'.2.tail ⟨ha'.1, hb'.1, hnd⟩).trans (gas_reach_symm supp S hb'.2))

lemma gas_components_of_union {ℱ : Finset (Finset ι)} (hℱ : ℱ ∈ connComponentFamilies supp Finset.univ) :
    suppComponentsOf supp (ℱ.biUnion id) = ℱ := by
  obtain ⟨hconn, hdisj⟩ := (gas_mem_families supp).1 hℱ
  have hcomp : ∀ C ∈ ℱ, ∀ u ∈ C, suppCompOf supp (ℱ.biUnion id) u = C := by
    intro C hC u huC
    ext v
    rw [gas_mem_comp]
    constructor
    · rintro ⟨-, huv⟩
      induction huv with
      | refl => exact huC
      | @tail y z _ hyz ih =>
        obtain ⟨C', hC', hzC'⟩ := Finset.mem_biUnion.1 hyz.2.1
        by_cases hE : C = C'
        · rw [hE]; exact hzC'
        · exact absurd ((hdisj C hC C' hC' hE).2 y ih z hzC') hyz.2.2
    · intro hvC
      have hsub : C ⊆ ℱ.biUnion id := fun w hw => Finset.mem_biUnion.2 ⟨C, hC, hw⟩
      exact ⟨hsub hvC, gas_reach_mono supp hsub ((hconn C hC).2 u huC v hvC)⟩
  ext C
  simp only [suppComponentsOf, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨C', hC', huC'⟩ := Finset.mem_biUnion.1 hu
    rw [hcomp C' hC' u huC']; exact hC'
  · intro hC
    obtain ⟨u, huC⟩ := (hconn C hC).1
    exact ⟨u, Finset.mem_biUnion.2 ⟨C, hC, huC⟩, hcomp C hC u huC⟩

/-- A sum over all finite families is a sum over their sets of connected components. -/
lemma gas_sum_components (G : Finset ι → ℝ) :
    ∑ S : Finset ι, G S = ∑ ℱ ∈ connComponentFamilies supp Finset.univ, G (ℱ.biUnion id) := by
  refine Finset.sum_bij' (fun S _ => suppComponentsOf supp S) (fun ℱ _ => ℱ.biUnion id)
    (fun S _ => gas_components_mem supp S) (fun _ _ => Finset.mem_univ _)
    (fun S _ => gas_components_union supp S) (fun ℱ hℱ => gas_components_of_union supp hℱ)
    (fun S _ => by rw [gas_components_union])

end Components

/-! ### 3. The gas -/

section Regroup

variable {ι Site Bond : Type*} [Fintype ι] [DecidableEq ι] [Fintype Site] [DecidableEq Site]
  [Fintype Bond] [DecidableEq Bond]

omit [Fintype ι] [Fintype Site] in
/-- A weight that factors over disjoint supports is the product of the weights of the pieces. -/
lemma gas_prod_pieces (supp : ι → Finset Site) (Φ : Finset ι → ℝ) (h0 : Φ ∅ = 1)
    (hmul : ∀ Γ₁ Γ₂, Disjoint (Γ₁.biUnion supp) (Γ₂.biUnion supp) → Φ (Γ₁ ∪ Γ₂) = Φ Γ₁ * Φ Γ₂)
    (ℱ : Finset (Finset ι)) (h : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ →
      Disjoint (C₁.biUnion supp) (C₂.biUnion supp)) :
    Φ (ℱ.biUnion id) = ∏ C ∈ ℱ, Φ C := by
  induction ℱ using Finset.induction_on with
  | empty => simpa using h0
  | insert C ℱ hC ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hC, id_eq, hmul, ih]
    · exact fun C₁ h1 C₂ h2 => h C₁ (Finset.mem_insert_of_mem h1) C₂ (Finset.mem_insert_of_mem h2)
    · rw [Finset.disjoint_biUnion_right]
      intro x hx
      obtain ⟨C', hC', hxC'⟩ := Finset.mem_biUnion.1 hx
      have hne : C ≠ C' := fun he => hC (he ▸ hC')
      refine (h C (Finset.mem_insert_self _ _) C' (Finset.mem_insert_of_mem hC') hne).mono_right ?_
      exact Finset.subset_biUnion_of_mem supp hxC'

/-- **Regrouping into a polymer gas.** Let `Φ` be a weight of finite families of atoms that factors over
disjoint supports. Suppose that an atom that supplies a bad bond has both ends of the bond in its support.
Then the sum of `Φ` over the families with inventory `Bad` is the gas of the connected families. A polymer
without inventory counts only if no bad bond lies in its support, and a polymer with inventory `D` only if
`D` is the set of bad bonds in its support. -/
theorem gas_regroup (supp : ι → Finset Site) (inv : ι → Finset Bond) (e₁ e₂ : Bond → Site)
    (Φ : Finset ι → ℝ) (h0 : Φ ∅ = 1)
    (hmul : ∀ Γ₁ Γ₂, Disjoint (Γ₁.biUnion supp) (Γ₂.biUnion supp) → Φ (Γ₁ ∪ Γ₂) = Φ Γ₁ * Φ Γ₂)
    (hne : ∀ Γ, Φ Γ ≠ 0 → ∀ α ∈ Γ, (supp α).Nonempty)
    (hend : ∀ α, ∀ e ∈ inv α, e₁ e ∈ supp α ∧ e₂ e ∈ supp α) (Bad : Finset Bond) :
    ∑ Γ : Finset ι, (if Γ.biUnion inv = Bad then Φ Γ else 0) =
      gasSum
        (fun X => if ∀ e, e₁ e ∈ X → e₂ e ∈ X → e ∉ Bad then
          ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset ι => (Γ.Nonempty ∧ IsSuppConnected supp Γ) ∧
            Γ.biUnion supp = X ∧ Γ.biUnion inv = ∅), Φ Γ else 0)
        (fun X D => if Bad.filter (fun e => e₁ e ∈ X ∧ e₂ e ∈ X) = D then
          ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset ι => (Γ.Nonempty ∧ IsSuppConnected supp Γ) ∧
            Γ.biUnion supp = X ∧ Γ.biUnion inv = D), Φ Γ else 0) Bad := by
  let U : Finset (Finset ι) := Finset.univ.filter fun Γ => Γ.Nonempty ∧ IsSuppConnected supp Γ
  let π : Finset ι → Finset Site × Finset Bond := fun Γ => (Γ.biUnion supp, Γ.biUnion inv)
  let Q : Finset (Finset Site × Finset Bond) → Prop := fun Γ =>
    (∀ γ ∈ Γ, γ.1.Nonempty) ∧ (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.fst ∧
      (↑Γ : Set (Finset Site × Finset Bond)).PairwiseDisjoint Prod.snd ∧ Γ.biUnion Prod.snd = Bad
  have hendU : ∀ Γ : Finset ι, ∀ e ∈ Γ.biUnion inv, e₁ e ∈ Γ.biUnion supp ∧ e₂ e ∈ Γ.biUnion supp := by
    intro Γ e he
    obtain ⟨α, hα, heα⟩ := Finset.mem_biUnion.1 he
    exact ⟨Finset.mem_biUnion.2 ⟨α, hα, (hend α e heα).1⟩, Finset.mem_biUnion.2 ⟨α, hα, (hend α e heα).2⟩⟩
  have hfib : ∀ X D, Finset.univ.filter (fun Γ : Finset ι => (Γ.Nonempty ∧ IsSuppConnected supp Γ) ∧
      Γ.biUnion supp = X ∧ Γ.biUnion inv = D) = U.filter fun Γ => π Γ = (X, D) := by
    intro X D
    ext Γ
    simp only [U, π, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
  -- the gas with the masks removed
  have hgas : gasSum
        (fun X => if ∀ e, e₁ e ∈ X → e₂ e ∈ X → e ∉ Bad then
          ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset ι => (Γ.Nonempty ∧ IsSuppConnected supp Γ) ∧
            Γ.biUnion supp = X ∧ Γ.biUnion inv = ∅), Φ Γ else 0)
        (fun X D => if Bad.filter (fun e => e₁ e ∈ X ∧ e₂ e ∈ X) = D then
          ∑ Γ ∈ Finset.univ.filter (fun Γ : Finset ι => (Γ.Nonempty ∧ IsSuppConnected supp Γ) ∧
            Γ.biUnion supp = X ∧ Γ.biUnion inv = D), Φ Γ else 0) Bad =
      ∑ Γ ∈ (Finset.univ : Finset (Finset Site × Finset Bond)).powerset.filter Q,
        (∏ γ ∈ Γ, ∑ C ∈ U.filter (fun C => π C = γ), Φ C) * 1 := by
    unfold gasSum
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun Γ hΓ => ?_
    obtain ⟨-, hd1, -, hbad⟩ := (Finset.mem_filter.1 hΓ).2
    rw [mul_one]
    by_cases hall : ∀ γ ∈ Γ, (U.filter fun C => π C = γ).Nonempty
    · refine Finset.prod_congr rfl fun γ hγ => ?_
      -- every bad bond inside `γ` belongs to its inventory
      have hin : ∀ γ' ∈ Γ, ∀ e ∈ γ'.2, e₁ e ∈ γ'.1 ∧ e₂ e ∈ γ'.1 := by
        intro γ' hγ' e he
        obtain ⟨C, hC⟩ := hall γ' hγ'
        have hπ := (Finset.mem_filter.1 hC).2
        rw [← hπ] at he ⊢
        exact hendU C e he
      have hkey : Bad.filter (fun e => e₁ e ∈ γ.1 ∧ e₂ e ∈ γ.1) = γ.2 := by
        ext e
        rw [Finset.mem_filter]
        constructor
        · rintro ⟨heB, he1, -⟩
          rw [← hbad] at heB
          obtain ⟨γ', hγ', heγ'⟩ := Finset.mem_biUnion.1 heB
          by_cases hE : γ = γ'
          · rw [hE]; exact heγ'
          · exact absurd (hin γ' hγ' e heγ').1 (Finset.disjoint_left.1 (hd1 hγ hγ' hE) he1)
        · intro he
          exact ⟨by rw [← hbad]; exact Finset.mem_biUnion.2 ⟨γ, hγ, he⟩, hin γ hγ e he⟩
      by_cases hD : γ.2 = ∅
      · rw [ite_eq_left hD]
        beta_reduce
        rw [ite_eq_left, hfib, ← hD]
        intro e h1 h2 heB
        have : e ∈ γ.2 := by rw [← hkey]; exact Finset.mem_filter.2 ⟨heB, h1, h2⟩
        rw [hD] at this
        exact absurd this (Finset.notMem_empty e)
      · rw [ite_eq_right hD]
        beta_reduce
        rw [ite_eq_left hkey, hfib]
    · push Not at hall
      obtain ⟨γ, hγ, hemp⟩ := hall
      have hz : ∑ C ∈ U.filter (fun C => π C = γ), Φ C = 0 := by rw [hemp, Finset.sum_empty]
      have hr : (∏ γ ∈ Γ, ∑ C ∈ U.filter (fun C => π C = γ), Φ C) = 0 := Finset.prod_eq_zero hγ hz
      rw [hr]
      refine Finset.prod_eq_zero hγ ?_
      by_cases hD : γ.2 = ∅
      · rw [ite_eq_left hD]
        beta_reduce
        rw [hfib, ← hD, hz, ite_self]
      · rw [ite_eq_right hD]
        beta_reduce
        rw [hfib, hz, ite_self]
  rw [hgas]
  refine Eq.trans ?_ ((gas_family_expand U π Finset.univ (fun _ _ => Finset.mem_univ _) Q (fun _ => 1)
    Φ).symm.trans (by congr!))
  rw [gas_sum_components supp]
  have hU : ∀ ℱ : Finset (Finset ι), (∀ C ∈ ℱ, C.Nonempty ∧ IsSuppConnected supp C) → ℱ ⊆ U :=
    fun ℱ h C hC => Finset.mem_filter.2 ⟨Finset.mem_univ _, h C hC⟩
  have hdisj : ∀ {ℱ : Finset (Finset ι)}, ℱ ∈ connComponentFamilies supp Finset.univ →
      ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint (C₁.biUnion supp) (C₂.biUnion supp) := by
    intro ℱ hℱ C₁ h1 C₂ h2 hne'
    rw [Finset.disjoint_biUnion_left]
    intro u hu
    rw [Finset.disjoint_biUnion_right]
    exact fun v hv => (((gas_mem_families supp).1 hℱ).2 C₁ h1 C₂ h2 hne').2 u hu v hv
  -- both sides are sums over sets of connected families, compare the conditions
  have hL : ∑ ℱ ∈ connComponentFamilies supp Finset.univ,
      (if (ℱ.biUnion id).biUnion inv = Bad then Φ (ℱ.biUnion id) else 0) =
      ∑ ℱ ∈ U.powerset, if ℱ ∈ connComponentFamilies supp Finset.univ ∧
        (ℱ.biUnion id).biUnion inv = Bad then ∏ C ∈ ℱ, Φ C else 0 := by
    symm
    rw [← Finset.sum_filter_add_sum_filter_not U.powerset
      (fun ℱ => ℱ ∈ connComponentFamilies supp Finset.univ)]
    have hz : ∑ ℱ ∈ U.powerset.filter (fun ℱ => ℱ ∉ connComponentFamilies supp Finset.univ),
        (if ℱ ∈ connComponentFamilies supp Finset.univ ∧ (ℱ.biUnion id).biUnion inv = Bad then
          ∏ C ∈ ℱ, Φ C else 0) = 0 :=
      Finset.sum_eq_zero fun ℱ hℱ => ite_eq_right fun h => (Finset.mem_filter.1 hℱ).2 h.1
    rw [hz, add_zero]
    refine Finset.sum_congr ?_ fun ℱ hℱ => ?_
    · ext ℱ
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨hU ℱ ((gas_mem_families supp).1 h).1, h⟩⟩
    · rw [gas_prod_pieces supp Φ h0 hmul ℱ (hdisj hℱ)]
      simp only [hℱ, true_and]
  rw [hL, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℱ hℱU => ?_
  rw [mul_one]
  by_cases hz : ∏ C ∈ ℱ, Φ C = 0
  · rw [hz, ite_self, ite_self]
  have hsupp : ∀ C ∈ ℱ, ∀ α ∈ C, (supp α).Nonempty := fun C hC =>
    hne C (Finset.prod_ne_zero_iff.1 hz C hC)
  have hconn : ∀ C ∈ ℱ, C.Nonempty ∧ IsSuppConnected supp C := fun C hC =>
    (Finset.mem_filter.1 (Finset.mem_powerset.1 hℱU hC)).2
  have hhull : ∀ C ∈ ℱ, (C.biUnion supp).Nonempty := fun C hC => by
    obtain ⟨α, hα⟩ := (hconn C hC).1
    obtain ⟨x, hx⟩ := hsupp C hC α hα
    exact ⟨x, Finset.mem_biUnion.2 ⟨α, hα, hx⟩⟩
  have hbi : (ℱ.image π).biUnion Prod.snd = (ℱ.biUnion id).biUnion inv := by
    rw [Finset.image_biUnion, Finset.biUnion_biUnion]; rfl
  have hiff : (ℱ ∈ connComponentFamilies supp Finset.univ ∧ (ℱ.biUnion id).biUnion inv = Bad) ↔
      (Set.InjOn π ℱ ∧ Q (Finset.image π ℱ)) := ?_
  · split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨hfam, hB⟩
    have hd := hdisj hfam
    have hinj : Set.InjOn π ℱ := by
      intro C₁ h1 C₂ h2 he
      by_contra hne'
      have h3 := hd C₁ h1 C₂ h2 hne'
      have h4 : C₁.biUnion supp = C₂.biUnion supp := congrArg Prod.fst he
      rw [h4, disjoint_self] at h3
      exact (hhull C₂ h2).ne_empty h3
    refine ⟨hinj, fun γ hγ => ?_, ?_, ?_, by rw [hbi]; exact hB⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hγ
      exact hhull C hC
    · intro γ₁ h1 γ₂ h2 hne'
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h2)
      exact hd C₁ hC₁ C₂ hC₂ fun he => hne' (by rw [he])
    · intro γ₁ h1 γ₂ h2 hne'
      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h1)
      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h2)
      have h3 := hd C₁ hC₁ C₂ hC₂ fun he => hne' (by rw [he])
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      exact Finset.disjoint_left.1 h3 (hendU C₁ e he1).1 (hendU C₂ e he2).1
  · rintro ⟨hinj, -, hd, -, hB⟩
    refine ⟨(gas_mem_families supp).2 ⟨hconn, fun C₁ h1 C₂ h2 hne' => ?_⟩, by rw [← hbi]; exact hB⟩
    have h3 : Disjoint (C₁.biUnion supp) (C₂.biUnion supp) :=
      hd (Finset.mem_coe.2 (Finset.mem_image_of_mem π h1)) (Finset.mem_coe.2 (Finset.mem_image_of_mem π h2))
        fun he => hne' (hinj h1 h2 he)
    have h4 : ∀ u ∈ C₁, ∀ v ∈ C₂, Disjoint (supp u) (supp v) := fun u hu v hv =>
      h3.mono (Finset.subset_biUnion_of_mem supp hu) (Finset.subset_biUnion_of_mem supp hv)
    refine ⟨Finset.disjoint_left.2 fun a ha1 ha2 => ?_, h4⟩
    have h5 := h4 a ha1 a ha2
    rw [disjoint_self] at h5
    exact (hsupp C₁ h1 a ha1).ne_empty h5

end Regroup

end PCMMassGap
