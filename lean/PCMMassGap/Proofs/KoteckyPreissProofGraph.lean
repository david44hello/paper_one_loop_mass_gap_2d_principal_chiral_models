-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.PolymerGasDefs
import Mathlib

/-!
# Kotecky-Preiss expansion, part 1: sums over connected graphs

For a symmetric relation `H` on a linearly ordered set of labels and a finite set `J` of labels:

* `kpU H J`: the sum of `(-1) ^ |E|` over the connected graphs `E` on `J` with edges in `H`;
* `kpR H J`: the hard-core factor, `1` if no two different labels of `J` are related, `0` otherwise.

`kpR_eq_sum` splits off the connected component of a label. It determines `kpU` from `kpR`, so `kpU` does not
depend on the names of the labels (`kpU_map`), and it gives the recursion `kp_root_recursion` for clusters with a
root, on which the absolute bounds rest.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-- Two case distinctions on equivalent conditions agree, whatever the decision procedures are. -/
lemma kp_ite_congr {b c : Prop} {i₁ : Decidable b} {i₂ : Decidable c} {x y : ℝ} (h : b ↔ c) :
    @ite ℝ b i₁ x y = @ite ℝ c i₂ x y := by
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left (h.1 hb)]
  · rw [ite_eq_right hb, ite_eq_right fun hc => hb (h.2 hc)]

section Graph

variable {ι : Type*} [LinearOrder ι]

/-- The possible edges inside `J`, each written once with increasing end points. -/
def kpEdges (H : ι → ι → Prop) [DecidableRel H] (J : Finset ι) : Finset (ι × ι) :=
  (J ×ˢ J).filter (fun e => e.1 < e.2 ∧ H e.1 e.2)

/-- Neighbors in the graph `E`. -/
def kpAdj (E : Finset (ι × ι)) (u v : ι) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

/-- The graph `E` connects all labels of `J`. -/
def kpConn (E : Finset (ι × ι)) (J : Finset ι) : Prop :=
  ∀ u ∈ J, ∀ v ∈ J, Relation.ReflTransGen (kpAdj E) u v

open Classical in
/-- The sum of `(-1) ^ |E|` over the connected graphs on `J`. -/
noncomputable def kpU (H : ι → ι → Prop) [DecidableRel H] (J : Finset ι) : ℝ :=
  ∑ E ∈ (kpEdges H J).powerset.filter (fun E => kpConn E J), (-1 : ℝ) ^ E.card

open Classical in
/-- The hard-core factor of the labels in `J`. -/
noncomputable def kpR {ι : Type*} (H : ι → ι → Prop) (J : Finset ι) : ℝ :=
  if ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v then 1 else 0

lemma mem_kpEdges {H : ι → ι → Prop} [DecidableRel H] {J : Finset ι} {e : ι × ι} :
    e ∈ kpEdges H J ↔ e.1 ∈ J ∧ e.2 ∈ J ∧ e.1 < e.2 ∧ H e.1 e.2 := by
  simp [kpEdges, and_assoc]

omit [LinearOrder ι] in
lemma kpR_eq_one {H : ι → ι → Prop} {J : Finset ι} (h : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v) : kpR H J = 1 := by
  classical
  exact ite_eq_left h

omit [LinearOrder ι] in
lemma kpR_eq_zero {H : ι → ι → Prop} {J : Finset ι} (h : ¬ ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v) : kpR H J = 0 := by
  classical
  exact ite_eq_right h

omit [LinearOrder ι] in
lemma kpR_congr {κ : Type*} {H : ι → ι → Prop} {J : Finset ι} {H' : κ → κ → Prop} {J' : Finset κ}
    (h : (∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v) ↔ ∀ u ∈ J', ∀ v ∈ J', u ≠ v → ¬ H' u v) :
    kpR H J = kpR H' J' := by
  by_cases h' : ∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v
  · rw [kpR_eq_one h', kpR_eq_one (h.1 h')]
  · rw [kpR_eq_zero h', kpR_eq_zero fun h'' => h' (h.2 h'')]

omit [LinearOrder ι] in
lemma kpR_empty (H : ι → ι → Prop) : kpR H ∅ = 1 := by simp [kpR]

lemma kpU_empty (H : ι → ι → Prop) [DecidableRel H] : kpU H ∅ = 1 := by
  classical
  have hedge : kpEdges H (∅ : Finset ι) = ∅ := by simp [kpEdges]
  have hfil : ((∅ : Finset (ι × ι)).powerset.filter (fun E => kpConn E (∅ : Finset ι))) = {∅} := by
    ext E
    simp [kpConn]
  rw [kpU, hedge, hfil]
  simp

/-- The hard-core factor is the sum over all graphs. -/
lemma kpR_eq_sum_graphs (H : ι → ι → Prop) [DecidableRel H] (hH : ∀ u v, H u v → H v u) (J : Finset ι) :
    kpR H J = ∑ E ∈ (kpEdges H J).powerset, (-1 : ℝ) ^ E.card := by
  classical
  have hsum : (∑ E ∈ (kpEdges H J).powerset, (-1 : ℝ) ^ E.card) = if kpEdges H J = ∅ then 1 else 0 := by
    have := Finset.sum_powerset_neg_one_pow_card (x := kpEdges H J)
    exact_mod_cast this
  have key : (∀ u ∈ J, ∀ v ∈ J, u ≠ v → ¬ H u v) ↔ kpEdges H J = ∅ := by
    constructor
    · intro hcomp
      ext e
      simp only [mem_kpEdges, Finset.notMem_empty, iff_false, not_and]
      intro h1 h2 hlt
      exact hcomp _ h1 _ h2 hlt.ne
    · intro hempty u hu v hv huv hHuv
      rcases lt_or_gt_of_ne huv with hlt | hlt
      · have : (u, v) ∈ kpEdges H J := mem_kpEdges.2 ⟨hu, hv, hlt, hHuv⟩
        simp [hempty] at this
      · have : (v, u) ∈ kpEdges H J := mem_kpEdges.2 ⟨hv, hu, hlt, hH _ _ hHuv⟩
        simp [hempty] at this
  rw [hsum]
  by_cases h : kpEdges H J = ∅
  · rw [ite_eq_left h]
    exact ite_eq_left (key.2 h)
  · rw [ite_eq_right h]
    exact ite_eq_right (fun h' => h (key.1 h'))

open Classical in
/-- The labels of `I` that the graph `E` connects with `i`. -/
noncomputable def kpComp (E : Finset (ι × ι)) (I : Finset ι) (i : ι) : Finset ι :=
  I.filter (fun v => Relation.ReflTransGen (kpAdj E) i v)

omit [LinearOrder ι] in
lemma kpAdj_symm {E : Finset (ι × ι)} {u v : ι} (h : kpAdj E u v) : kpAdj E v u := h.symm

omit [LinearOrder ι] in
lemma kpAdj_reach_symm {E : Finset (ι × ι)} {u v : ι} (h : Relation.ReflTransGen (kpAdj E) u v) :
    Relation.ReflTransGen (kpAdj E) v u := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (kpAdj_symm hbc) ih

omit [LinearOrder ι] in
lemma kpAdj_mono {E F : Finset (ι × ι)} (hEF : E ⊆ F) {u v : ι} (h : kpAdj E u v) : kpAdj F u v :=
  h.imp (fun h => hEF h) (fun h => hEF h)

omit [LinearOrder ι] in
lemma kpAdj_reach_mono {E F : Finset (ι × ι)} (hEF : E ⊆ F) {u v : ι}
    (h : Relation.ReflTransGen (kpAdj E) u v) : Relation.ReflTransGen (kpAdj F) u v := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (kpAdj_mono hEF hbc)

omit [LinearOrder ι] in
lemma kpConn_of_root {E : Finset (ι × ι)} {J : Finset ι} {i : ι}
    (h : ∀ v ∈ J, Relation.ReflTransGen (kpAdj E) i v) : kpConn E J := by
  intro u hu v hv
  refine Relation.ReflTransGen.trans ?_ (h v hv)
  exact kpAdj_reach_symm (h u hu)

/-- If `J` is the component of `i`, an edge has both or no end points in `J`. -/
lemma kpComp_edge {H : ι → ι → Prop} [DecidableRel H] {E : Finset (ι × ι)} {I J : Finset ι} {i : ι}
    (hE : E ⊆ kpEdges H I) (hJ : kpComp E I i = J) {e : ι × ι} (he : e ∈ E) : e.1 ∈ J ↔ e.2 ∈ J := by
  classical
  have hmem := mem_kpEdges.1 (hE he)
  subst hJ
  simp only [kpComp, Finset.mem_filter, hmem.1, hmem.2.1, true_and]
  constructor
  · intro h
    exact h.tail (Or.inl he)
  · intro h
    exact h.tail (Or.inr he)

/-- The part of `E` inside the component `J` of `i` connects `J`. -/
lemma kpComp_conn {H : ι → ι → Prop} [DecidableRel H] {E : Finset (ι × ι)} {I J : Finset ι} {i : ι}
    (hi : i ∈ I) (hE : E ⊆ kpEdges H I) (hJ : kpComp E I i = J) : kpConn (E ∩ kpEdges H J) J := by
  classical
  have hiJ : i ∈ J := by
    rw [← hJ, kpComp, Finset.mem_filter]
    exact ⟨hi, .refl⟩
  have key : ∀ v, Relation.ReflTransGen (kpAdj E) i v →
      v ∈ J ∧ Relation.ReflTransGen (kpAdj (E ∩ kpEdges H J)) i v := by
    intro v hv
    induction hv with
    | refl => exact ⟨hiJ, .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hbJ, hib⟩ := ih
      rcases hbc with h | h
      · have hcJ : c ∈ J := (kpComp_edge hE hJ h).1 hbJ
        refine ⟨hcJ, hib.tail (Or.inl ?_)⟩
        have hmem := mem_kpEdges.1 (hE h)
        exact Finset.mem_inter.2 ⟨h, mem_kpEdges.2 ⟨hbJ, hcJ, hmem.2.2⟩⟩
      · have hcJ : c ∈ J := (kpComp_edge hE hJ h).2 hbJ
        refine ⟨hcJ, hib.tail (Or.inr ?_)⟩
        have hmem := mem_kpEdges.1 (hE h)
        exact Finset.mem_inter.2 ⟨h, mem_kpEdges.2 ⟨hcJ, hbJ, hmem.2.2⟩⟩
  refine kpConn_of_root (i := i) ?_
  intro v hv
  rw [← hJ, kpComp, Finset.mem_filter] at hv
  exact (key v hv.2).2

/-- Joining a connected graph on `J` with a graph outside of `J` gives a graph in which `J` is the component of
`i`. -/
lemma kpComp_union {H : ι → ι → Prop} [DecidableRel H] {E F : Finset (ι × ι)} {I J : Finset ι} {i : ι}
    (hi : i ∈ J) (hJI : J ⊆ I) (hE : E ⊆ kpEdges H J) (hconn : kpConn E J) (hF : F ⊆ kpEdges H (I \ J)) :
    kpComp (E ∪ F) I i = J := by
  classical
  have key : ∀ v, Relation.ReflTransGen (kpAdj (E ∪ F)) i v → v ∈ J := by
    intro v hv
    induction hv with
    | refl => exact hi
    | @tail b c _ hbc ih =>
      rcases hbc with h | h <;> rcases Finset.mem_union.1 h with h | h
      · exact (mem_kpEdges.1 (hE h)).2.1
      · exact absurd ih (Finset.mem_sdiff.1 (mem_kpEdges.1 (hF h)).1).2
      · exact (mem_kpEdges.1 (hE h)).1
      · exact absurd ih (Finset.mem_sdiff.1 (mem_kpEdges.1 (hF h)).2.1).2
  ext v
  rw [kpComp, Finset.mem_filter]
  constructor
  · exact fun h => key v h.2
  · intro hv
    refine ⟨hJI hv, ?_⟩
    exact kpAdj_reach_mono Finset.subset_union_left (hconn i hi v hv)

lemma kpEdges_mono {H : ι → ι → Prop} [DecidableRel H] {J I : Finset ι} (hJI : J ⊆ I) :
    kpEdges H J ⊆ kpEdges H I := by
  intro e he
  have h := mem_kpEdges.1 he
  exact mem_kpEdges.2 ⟨hJI h.1, hJI h.2.1, h.2.2⟩

lemma kpEdges_disjoint (H : ι → ι → Prop) [DecidableRel H] (I J : Finset ι) :
    Disjoint (kpEdges H J) (kpEdges H (I \ J)) := by
  rw [Finset.disjoint_left]
  intro e he he'
  exact (Finset.mem_sdiff.1 (mem_kpEdges.1 he').1).2 (mem_kpEdges.1 he).1

/-- The graphs on `I` with a given component `J` of `i`. -/
lemma kp_sum_component (H : ι → ι → Prop) [DecidableRel H] (hH : ∀ u v, H u v → H v u) {I J : Finset ι} {i : ι}
    (hi : i ∈ J) (hJI : J ⊆ I) :
    (∑ E ∈ (kpEdges H I).powerset with kpComp E I i = J, (-1 : ℝ) ^ E.card) = kpU H J * kpR H (I \ J) := by
  classical
  rw [kpR_eq_sum_graphs H hH, kpU, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun E => (E ∩ kpEdges H J, E ∩ kpEdges H (I \ J))) (fun p => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨⟨Finset.inter_subset_right, kpComp_conn (hJI hi) hE.1 hE.2⟩, Finset.inter_subset_right⟩
  · rintro ⟨E, F⟩ hEF
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hEF
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (hEF.1.1.trans (kpEdges_mono hJI))
      (hEF.2.trans (kpEdges_mono Finset.sdiff_subset)), ?_⟩
    exact kpComp_union hi hJI hEF.1.1 hEF.1.2 hEF.2
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    rw [← Finset.inter_union_distrib_left]
    refine Finset.inter_eq_left.2 ?_
    intro e he
    have hmem := mem_kpEdges.1 (hE.1 he)
    have hiff := kpComp_edge hE.1 hE.2 he
    rw [Finset.mem_union, mem_kpEdges, mem_kpEdges]
    by_cases h1 : e.1 ∈ J
    · exact Or.inl ⟨h1, hiff.1 h1, hmem.2.2⟩
    · refine Or.inr ⟨Finset.mem_sdiff.2 ⟨hmem.1, h1⟩, Finset.mem_sdiff.2 ⟨hmem.2.1, ?_⟩, hmem.2.2⟩
      exact fun h2 => h1 (hiff.2 h2)
  · rintro ⟨E, F⟩ hEF
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hEF
    have hdisj := kpEdges_disjoint H I J
    have h1 : F ∩ kpEdges H J = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hEF.2 hdisj.symm)
    have h2 : E ∩ kpEdges H (I \ J) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.1 (Finset.disjoint_of_subset_left hEF.1.1 hdisj)
    simp only [Finset.union_inter_distrib_right, h1, h2, Finset.inter_eq_left.2 hEF.1.1,
      Finset.inter_eq_left.2 hEF.2, Finset.union_empty, Finset.empty_union]
  · intro E hE
    rw [Finset.mem_filter, Finset.mem_powerset] at hE
    have hsplit : E = (E ∩ kpEdges H J) ∪ (E ∩ kpEdges H (I \ J)) := by
      rw [← Finset.inter_union_distrib_left]
      refine (Finset.inter_eq_left.2 ?_).symm
      intro e he
      have hmem := mem_kpEdges.1 (hE.1 he)
      have hiff := kpComp_edge hE.1 hE.2 he
      rw [Finset.mem_union, mem_kpEdges, mem_kpEdges]
      by_cases h1 : e.1 ∈ J
      · exact Or.inl ⟨h1, hiff.1 h1, hmem.2.2⟩
      · refine Or.inr ⟨Finset.mem_sdiff.2 ⟨hmem.1, h1⟩, Finset.mem_sdiff.2 ⟨hmem.2.1, ?_⟩, hmem.2.2⟩
        exact fun h2 => h1 (hiff.2 h2)
    have hcard : E.card = (E ∩ kpEdges H J).card + (E ∩ kpEdges H (I \ J)).card := by
      conv_lhs => rw [hsplit]
      refine Finset.card_union_of_disjoint ?_
      exact Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right (kpEdges_disjoint H I J))
    simp only [hcard, pow_add]

/-- **Splitting off the component of a label.** -/
theorem kpR_eq_sum (H : ι → ι → Prop) [DecidableRel H] (hH : ∀ u v, H u v → H v u) {I : Finset ι} {i : ι}
    (hi : i ∈ I) :
    kpR H I = ∑ J ∈ I.powerset with i ∈ J, kpU H J * kpR H (I \ J) := by
  classical
  rw [kpR_eq_sum_graphs H hH]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (kpEdges H I).powerset)
    (t := I.powerset.filter (fun J => i ∈ J)) (g := fun E => kpComp E I i)]
  · refine Finset.sum_congr rfl ?_
    intro J hJ
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    exact kp_sum_component H hH hJ.2 hJ.1
  · intro E _
    rw [Finset.mem_filter, Finset.mem_powerset, kpComp, Finset.mem_filter]
    exact ⟨Finset.filter_subset _ _, hi, .refl⟩

end Graph

section Algebra

/-- A set function that satisfies the component recursion is determined by its hard-core factors. -/
theorem kp_transport {κ ι : Type*} [DecidableEq κ] [DecidableEq ι] (e : κ ↪ ι)
    (U₁ R₁ : Finset κ → ℝ) (U₂ R₂ : Finset ι → ℝ)
    (h₁ : ∀ I, ∀ i ∈ I, R₁ I = ∑ J ∈ I.powerset with i ∈ J, U₁ J * R₁ (I \ J))
    (h₂ : ∀ I, ∀ i ∈ I, R₂ I = ∑ J ∈ I.powerset with i ∈ J, U₂ J * R₂ (I \ J))
    (hR : ∀ I : Finset κ, R₂ (I.map e) = R₁ I) (hR0 : R₁ ∅ = 1) (hU0 : U₂ ∅ = U₁ ∅) (I : Finset κ) :
    U₂ (I.map e) = U₁ I := by
  induction I using Finset.strongInduction with
  | H I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simpa using hU0
    · have hsum : R₂ (I.map e) = ∑ J ∈ I.powerset with i ∈ J, U₂ (J.map e) * R₁ (I \ J) := by
        rw [h₂ (I.map e) (e i) (Finset.mem_map_of_mem e hi)]
        symm
        refine Finset.sum_nbij (fun J => J.map e) ?_ ?_ ?_ ?_
        · intro J hJ
          rw [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
          exact ⟨Finset.map_subset_map.2 hJ.1, Finset.mem_map_of_mem e hJ.2⟩
        · intro J _ K _ hJK
          exact Finset.map_injective e hJK
        · intro K hK
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hK
          obtain ⟨J, hJI, rfl⟩ := Finset.subset_map_iff.1 hK.1
          refine ⟨J, ?_, rfl⟩
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨hJI, (Finset.mem_map' e).1 hK.2⟩
        · intro J _
          rw [← hR, Finset.map_sdiff]
      have hmem : I ∈ I.powerset.filter (fun J => i ∈ J) := by simp [hi]
      have e₁ := h₁ I i hi
      rw [hR] at hsum
      rw [← Finset.add_sum_erase _ _ hmem, Finset.sdiff_self, hR0, mul_one] at hsum e₁
      have hrest : ∑ J ∈ (I.powerset.filter (fun J => i ∈ J)).erase I, U₂ (J.map e) * R₁ (I \ J) =
          ∑ J ∈ (I.powerset.filter (fun J => i ∈ J)).erase I, U₁ J * R₁ (I \ J) := by
        refine Finset.sum_congr rfl ?_
        intro J hJ
        rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hJ
        rw [ih J (Finset.ssubset_iff_subset_ne.2 ⟨hJ.2.1, hJ.1⟩)]
      rw [hrest] at hsum
      linarith

open Classical in
/-- **Clusters with a root.** `V I` is the connected sum over the labels of `I` together with a root, `T` are the
labels related to the root. Taking the root away leaves clusters that all touch the root. -/
theorem kp_root_recursion {ι : Type*} [DecidableEq ι] (T : ι → Prop) (U R V : Finset ι → ℝ)
    (hU : ∀ I, ∀ i ∈ I, R I = ∑ J ∈ I.powerset with i ∈ J, U J * R (I \ J))
    (hV : ∀ I, (if ∀ l ∈ I, ¬ T l then R I else 0) = ∑ L ∈ I.powerset, V L * R (I \ L))
    (hR0 : R ∅ = 1) (I : Finset ι) (j : ι) (hj : j ∈ I) :
    V I = - ∑ J ∈ I.powerset with j ∈ J, (if ∃ l ∈ J, T l then U J else 0) * V (I \ J) := by
  induction I using Finset.strongInduction with
  | H I ih =>
    set c : Finset ι → ℝ := fun J => if ∃ l ∈ J, T l then U J else 0 with hc
    set D : Finset ι → ℝ := fun L => V L + ∑ J ∈ L.powerset with j ∈ J, c J * V (L \ J) with hD
    have hD0 : ∀ L ∈ I.powerset.filter (fun L => j ∈ L), L ≠ I → D L * R (I \ L) = 0 := by
      intro L hL hne
      rw [Finset.mem_filter, Finset.mem_powerset] at hL
      have := ih L (Finset.ssubset_iff_subset_ne.2 ⟨hL.1, hne⟩) hL.2
      have hzero : D L = 0 := by
        rw [hD]
        simp only
        rw [this]
        ring
      rw [hzero, zero_mul]
    have hmem : I ∈ I.powerset.filter (fun L => j ∈ L) := by simp [hj]
    have hDI : D I = ∑ L ∈ I.powerset with j ∈ L, D L * R (I \ L) := by
      rw [Finset.sum_eq_single_of_mem I hmem hD0, Finset.sdiff_self, hR0, mul_one]
    -- the sum over the sets that contain `j`
    have hfirst : ∑ L ∈ I.powerset with j ∈ L, V L * R (I \ L) =
        (if ∀ l ∈ I, ¬ T l then R I else 0) -
          ∑ J ∈ I.powerset with j ∈ J, U J * (if ∀ l ∈ I \ J, ¬ T l then R (I \ J) else 0) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not I.powerset (fun L => j ∈ L)
        (fun L => V L * R (I \ L))
      rw [← hV I] at hsplit
      have hnot : ∑ L ∈ I.powerset with ¬ j ∈ L, V L * R (I \ L) =
          ∑ J ∈ I.powerset with j ∈ J, U J * (if ∀ l ∈ I \ J, ¬ T l then R (I \ J) else 0) := by
        have h1 : ∀ L ∈ I.powerset.filter (fun L => ¬ j ∈ L), V L * R (I \ L) =
            ∑ J ∈ (I \ L).powerset with j ∈ J, U J * (V L * R ((I \ J) \ L)) := by
          intro L hL
          rw [Finset.mem_filter, Finset.mem_powerset] at hL
          rw [hU (I \ L) j (Finset.mem_sdiff.2 ⟨hj, hL.2⟩), Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [sdiff_right_comm]
          ring
        rw [Finset.sum_congr rfl h1]
        rw [Finset.sum_comm' (t' := I.powerset.filter (fun J => j ∈ J)) (s' := fun J => (I \ J).powerset)]
        · refine Finset.sum_congr rfl fun J _ => ?_
          rw [hV (I \ J), Finset.mul_sum]
        · intro L J
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨⟨hL, hjL⟩, hJ, hjJ⟩
            refine ⟨?_, hJ.trans Finset.sdiff_subset, hjJ⟩
            exact Finset.subset_sdiff.2 ⟨hL, (Finset.subset_sdiff.1 hJ).2.symm⟩
          · rintro ⟨hL, hJ, hjJ⟩
            obtain ⟨hL1, hL2⟩ := Finset.subset_sdiff.1 hL
            refine ⟨⟨hL1, fun h => Finset.disjoint_left.1 hL2 h hjJ⟩, ?_, hjJ⟩
            exact Finset.subset_sdiff.2 ⟨hJ, hL2.symm⟩
      rw [hnot] at hsplit
      linarith
    have hsecond : ∑ L ∈ I.powerset with j ∈ L, (∑ J ∈ L.powerset with j ∈ J, c J * V (L \ J)) * R (I \ L) =
        ∑ J ∈ I.powerset with j ∈ J, c J * (if ∀ l ∈ I \ J, ¬ T l then R (I \ J) else 0) := by
      have h1 : ∀ J ∈ I.powerset.filter (fun J => j ∈ J),
          c J * (if ∀ l ∈ I \ J, ¬ T l then R (I \ J) else 0) =
            ∑ M ∈ (I \ J).powerset, c J * (V M * R ((I \ J) \ M)) := by
        intro J _
        rw [hV (I \ J), Finset.mul_sum]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨L, J⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h ⊢
        exact ⟨⟨h.2.1.trans h.1.1, h.2.2⟩, Finset.sdiff_subset_sdiff h.1.1 subset_rfl⟩
      · rintro ⟨J, M⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h ⊢
        exact ⟨⟨Finset.union_subset h.1.1 (h.2.trans Finset.sdiff_subset),
          Finset.mem_union_left _ h.1.2⟩, Finset.subset_union_left, h.1.2⟩
      · rintro ⟨L, J⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h
        simp only [Finset.union_sdiff_of_subset h.2.1]
      · rintro ⟨J, M⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h
        have hdisj : Disjoint J M := (Finset.subset_sdiff.1 h.2).2.symm
        simp only [Finset.union_sdiff_cancel_left hdisj]
      · rintro ⟨L, J⟩ h
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset] at h
        have hset : (I \ J) \ (L \ J) = I \ L := by
          ext x
          simp only [Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            exact ⟨h1, fun h4 => h3 ⟨h4, h2⟩⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨h1, fun h3 => h2 (h.2.1 h3)⟩, fun h3 => h2 h3.1⟩
        simp only [hset]
        ring
    have hDzero : D I = 0 := by
      rw [hDI]
      simp only [hD, add_mul, Finset.sum_add_distrib]
      rw [hfirst, hsecond]
      have hcomb : ∀ J ∈ I.powerset.filter (fun J => j ∈ J),
          (U J - c J) * (if ∀ l ∈ I \ J, ¬ T l then R (I \ J) else 0) =
            if ∀ l ∈ I, ¬ T l then U J * R (I \ J) else 0 := by
        intro J hJ
        rw [Finset.mem_filter, Finset.mem_powerset] at hJ
        by_cases hT : ∀ l ∈ I, ¬ T l
        · have h1 : ¬ ∃ l ∈ J, T l := fun ⟨l, hl, hTl⟩ => hT l (hJ.1 hl) hTl
          have h2 : ∀ l ∈ I \ J, ¬ T l := fun l hl => hT l (Finset.mem_sdiff.1 hl).1
          simp only [hc, ite_eq_right h1, ite_eq_left h2, ite_eq_left hT, sub_zero]
        · rw [ite_eq_right hT]
          by_cases h1 : ∃ l ∈ J, T l
          · simp only [hc, ite_eq_left h1, sub_self, zero_mul]
          · have h2 : ¬ ∀ l ∈ I \ J, ¬ T l := by
              intro h2
              refine hT fun l hl hTl => ?_
              by_cases hlJ : l ∈ J
              · exact h1 ⟨l, hlJ, hTl⟩
              · exact h2 l (Finset.mem_sdiff.2 ⟨hl, hlJ⟩) hTl
            rw [ite_eq_right h2, mul_zero]
      have htot := Finset.sum_congr rfl hcomb
      simp only [sub_mul, Finset.sum_sub_distrib] at htot
      have hlast : (∑ J ∈ I.powerset with j ∈ J, if ∀ l ∈ I, ¬ T l then U J * R (I \ J) else 0) =
          if ∀ l ∈ I, ¬ T l then R I else 0 := by
        by_cases hT : ∀ l ∈ I, ¬ T l
        · simp only [ite_eq_left hT]
          exact (hU I j hj).symm
        · simp only [ite_eq_right hT, Finset.sum_const_zero]
      rw [hlast] at htot
      linarith
    have : V I + ∑ J ∈ I.powerset with j ∈ J, c J * V (I \ J) = 0 := hDzero
    linarith

end Algebra

section Labels

variable {κ ι : Type*} [LinearOrder κ] [LinearOrder ι]

omit [LinearOrder κ] [LinearOrder ι] in
lemma kpR_map (H : ι → ι → Prop) (e : κ ↪ ι) (J : Finset κ) :
    kpR H (J.map e) = kpR (fun a b => H (e a) (e b)) J := by
  refine kpR_congr ?_
  simp [Finset.mem_map]

/-- The connected sum does not depend on the names of the labels. -/
theorem kpU_map (H : ι → ι → Prop) [DecidableRel H] (hH : ∀ u v, H u v → H v u) (e : κ ↪ ι) (J : Finset κ) :
    kpU H (J.map e) = kpU (fun a b => H (e a) (e b)) J := by
  refine kp_transport e (kpU (fun a b => H (e a) (e b))) (kpR (fun a b => H (e a) (e b))) (kpU H) (kpR H)
    ?_ ?_ (kpR_map H e) (kpR_empty _) ?_ J
  · exact fun I i hi => kpR_eq_sum _ (fun u v h => hH _ _ h) hi
  · exact fun I i hi => kpR_eq_sum _ hH hi
  · rw [kpU_empty, kpU_empty]

end Labels

end PCMMassGap
