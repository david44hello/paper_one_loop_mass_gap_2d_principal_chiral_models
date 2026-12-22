-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumSets30B
import Mathlib

/-!
# Section 3, the vacuum part: families over the plane and on the torus

* `plSupp`, `plFams`: supports and connected families over `ℤ²`.
* `fams_transport`: families with a small support on the torus are the placements of families over `ℤ²`.
* `plFams_shape`: shape of their supports.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Connected families and injective maps -/

/-- Connectedness is carried along by a map that is injective on the family and keeps the relation. -/
lemma isSuppConnected_image {ι κ S S' : Type*} [DecidableEq κ] [DecidableEq S] [DecidableEq S']
    (supp : ι → Finset S) (supp' : κ → Finset S') (e : ι → κ) (A : Finset ι) (hinj : Set.InjOn e ↑A)
    (h : ∀ i ∈ A, ∀ j ∈ A, suppAdj supp i j ↔ suppAdj supp' (e i) (e j)) :
    IsSuppConnected supp A ↔ IsSuppConnected supp' (A.image e) := by
  constructor
  · intro hA u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    refine Relation.ReflTransGen.lift e (fun a b hab => ?_) _ _ (hA i hi j hj)
    exact ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, (h a hab.1 b hab.2.1).mp hab.2.2⟩
  · intro hA i hi j hj
    by_cases hne : Nonempty ι
    swap
    · exact absurd ⟨i⟩ hne
    let g : κ → ι := Function.invFunOn e ↑A
    have hg : ∀ a ∈ A, g (e a) = a := fun a ha => hinj.leftInvOn_invFunOn ha
    have h1 := Relation.ReflTransGen.lift (p := fun x y => x ∈ A ∧ y ∈ A ∧ suppAdj supp x y) g
      (fun a b hab => ?_) _ _ (hA (e i) (Finset.mem_image_of_mem _ hi) (e j) (Finset.mem_image_of_mem _ hj))
    · change Relation.ReflTransGen _ (g (e i)) (g (e j)) at h1
      rw [hg i hi, hg j hj] at h1
      exact h1
    · obtain ⟨ha, hb, hab⟩ := hab
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      change g (e a') ∈ A ∧ g (e b') ∈ A ∧ suppAdj supp (g (e a')) (g (e b'))
      rw [hg a' ha', hg b' hb']
      exact ⟨ha', hb', (h a' ha' b' hb').mpr hab⟩

/-! ### 2. Families over the plane -/

variable {L : ℕ}

/-- Support of a placed index over `ℤ²`. -/
def plSupp (L R : ℕ) (j : LatticeSite × LocIdx L) : Finset LatticeSite := (latticeBall R).image (latTr j.1)

lemma mem_plSupp {R : ℕ} {j : LatticeSite × LocIdx L} {x : LatticeSite} :
    x ∈ plSupp L R j ↔ latDistNat j.1 x ≤ R := by
  unfold plSupp
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [Extract.mem_ball] at hy
    refine le_trans (le_of_eq ?_) hy
    unfold latDistNat latTr Extract.len
    dsimp only
    congr 1 <;> omega
  · intro h
    refine ⟨latTr (latNeg j.1) x, ?_, latTr_neg _ _⟩
    rw [Extract.mem_ball]
    refine le_trans (le_of_eq ?_) h
    unfold latDistNat latTr latNeg Extract.len
    dsimp only
    congr 1 <;> omega

lemma self_mem_plSupp (R : ℕ) (j : LatticeSite × LocIdx L) : j.1 ∈ plSupp L R j := by
  rw [mem_plSupp]; simp [latDistNat]

/-- Connected families over `ℤ²` with `s` members and support `X`. -/
noncomputable def plFams (L R s : ℕ) (X : Finset LatticeSite) : Finset (Finset (LatticeSite × LocIdx L)) :=
  (X ×ˢ (Finset.univ : Finset (LocIdx L))).powerset.filter fun A =>
    A.card = s ∧ A.Nonempty ∧ IsSuppConnected (plSupp L R) A ∧ A.biUnion (plSupp L R) = X

lemma mem_plFams {R s : ℕ} {X : Finset LatticeSite} {A : Finset (LatticeSite × LocIdx L)} :
    A ∈ plFams L R s X ↔ A.card = s ∧ A.Nonempty ∧ IsSuppConnected (plSupp L R) A ∧
      A.biUnion (plSupp L R) = X := by
  unfold plFams
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun h => h.2, fun h => ⟨fun j hj => ?_, h⟩⟩
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩
  rw [← h.2.2.2]
  exact Finset.mem_biUnion.mpr ⟨j, hj, self_mem_plSupp R j⟩

lemma plSupp_sub {R s : ℕ} {X : Finset LatticeSite} {A : Finset (LatticeSite × LocIdx L)}
    (hA : A ∈ plFams L R s X) {j : LatticeSite × LocIdx L} (hj : j ∈ A) : plSupp L R j ⊆ X := by
  rw [← (mem_plFams.mp hA).2.2.2]
  exact Finset.subset_biUnion_of_mem (plSupp L R) hj

lemma latConn_of_latConnected {X : Finset LatticeSite} (hX : LatConnected X) (a : LatticeSite) :
    LatConn (X.image (latTr a)) := by
  have hsymm : ∀ u v : LatticeSite, (u ∈ X ∧ v ∈ X ∧ |u.1 - v.1| + |u.2 - v.2| = 1) →
      (v ∈ X ∧ u ∈ X ∧ |v.1 - u.1| + |v.2 - u.2| = 1) := fun u v h =>
    ⟨h.2.1, h.1, by rw [abs_sub_comm v.1, abs_sub_comm v.2]; exact h.2.2⟩
  have hs : Std.Symm fun u v : LatticeSite => u ∈ X ∧ v ∈ X ∧ |u.1 - v.1| + |u.2 - v.2| = 1 := ⟨hsymm⟩
  intro u' hu' v' hv'
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
  have h1 := ((Relation.ReflTransGen.stdSymm (r := fun u v : LatticeSite => u ∈ X ∧ v ∈ X ∧
    |u.1 - v.1| + |u.2 - v.2| = 1)).symm _ _ (hX u hu)).trans (hX v hv)
  refine Relation.ReflTransGen.lift (latTr a) (fun c d hcd => ?_) _ _ h1
  refine ⟨Finset.mem_image_of_mem _ hcd.1, Finset.mem_image_of_mem _ hcd.2.1, ?_⟩
  rw [← hcd.2.2]
  unfold latTr
  dsimp only
  congr 2 <;> ring

/-- Shape of the support of a connected family over `ℤ²`. -/
lemma plFams_shape {R s : ℕ} {X : Finset LatticeSite} {A : Finset (LatticeSite × LocIdx L)}
    (hA : A ∈ plFams L R s X) : 1 ≤ s ∧ X.Nonempty ∧ LatConn X ∧ LatRecord R X s := by
  obtain ⟨h1, h2, h3, h4⟩ := mem_plFams.mp hA
  have hball : ∀ j : LatticeSite × LocIdx L, LatConn (plSupp L R j) ∧ LatRecord R (plSupp L R j) 1 := fun j =>
    ⟨latConn_of_latConnected (Extract.ball_connected R) j.1, latRecord_of_ball j.1 fun x hx => by
      rw [mem_plSupp] at hx
      rw [latDistNat_le_iff, latDistNat_symm]; omega⟩
  obtain ⟨j₀, hj₀⟩ := h2
  have h5 := connected_induction h3 (fun C => LatConn (C.biUnion (plSupp L R)) ∧
    LatRecord R (C.biUnion (plSupp L R)) C.card) hj₀ (by
      rw [Finset.singleton_biUnion, Finset.card_singleton]; exact hball j₀) (by
      rintro C - ⟨h1, h2⟩ l _ hl ⟨l', hl', hd⟩
      obtain ⟨p, hp, hp'⟩ := Finset.not_disjoint_iff.mp hd
      have hpC : p ∈ C.biUnion (plSupp L R) := Finset.mem_biUnion.mpr ⟨l', hl', hp⟩
      rw [Finset.biUnion_insert, Finset.card_insert_of_notMem hl, add_comm]
      exact ⟨(hball l).1.union h1 hp' hpC, (hball l).2.union h2 hp' hpC⟩)
  rw [h4, h1] at h5
  refine ⟨h1 ▸ Finset.card_pos.mpr ⟨j₀, hj₀⟩, ?_, h5.1, h5.2⟩
  rw [← h4]
  exact ⟨_, Finset.mem_biUnion.mpr ⟨j₀, hj₀, self_mem_plSupp R j₀⟩⟩

/-! ### 3. Transport -/

section Transport

variable {m : ℕ} [NeZero m] [NeZero L] {R : ℕ}

/-- Placement of an index over `ℤ²` on the torus. -/
def plPlace (m L : ℕ) (o : TorusSite m) (j : LatticeSite × LocIdx L) : StepModel.VacIdx m L :=
  placeIdx m L (torMap o j.1) j.2

lemma letterSupp_plPlace (o : TorusSite m) (j : LatticeSite × LocIdx L) :
    StepModel.letterSupp (L := L) m R (plPlace m L o j) = (plSupp L R j).image (torMap o) := by
  unfold plPlace plSupp
  rw [letterSupp_eq_image, vacAnchor_placeIdx, Finset.image_image]
  exact Finset.image_congr fun x _ => torMap_tr o j.1 x

lemma plPlace_injOn {X : Finset LatticeSite} (hX : LatSmall m X) (o : TorusSite m)
    {A : Finset (LatticeSite × LocIdx L)} (hA : ∀ j ∈ A, j.1 ∈ X) : Set.InjOn (plPlace m L o) ↑A := by
  intro i hi j hj h
  have h1 : torMap o i.1 = torMap o j.1 := by
    have h2 := congrArg (StepModel.vacAnchor m) h
    unfold plPlace at h2
    rwa [vacAnchor_placeIdx, vacAnchor_placeIdx] at h2
  have h3 : i.1 = j.1 := hX.injOn o (hA i hi) (hA j hj) h1
  refine Prod.ext h3 ?_
  unfold plPlace at h
  rw [h3] at h
  exact placeIdx_injective _ h

/-- **Transport of families.** -/
theorem fams_transport {X : Finset LatticeSite} (hX : LatSmall m X) (hR : 2 * R < m) (o : TorusSite m) (s : ℕ)
    (f : Finset (StepModel.VacIdx m L) → ℝ) :
    ∑ A ∈ famsOf (StepModel.letterSupp (L := L) m R) s (X.image (torMap o)), f A =
      ∑ A ∈ plFams L R s X, f (A.image (plPlace m L o)) := by
  symm
  have hanch : ∀ {A : Finset (LatticeSite × LocIdx L)}, A ∈ plFams L R s X → ∀ j ∈ A, j.1 ∈ X := fun hA j hj =>
    plSupp_sub hA hj (self_mem_plSupp R j)
  have hadj : ∀ {A : Finset (LatticeSite × LocIdx L)}, (∀ j ∈ A, plSupp L R j ⊆ X) → ∀ i ∈ A, ∀ j ∈ A,
      (suppAdj (plSupp L R) i j ↔ suppAdj (StepModel.letterSupp (L := L) m R) (plPlace m L o i) (plPlace m L o j)) := by
    intro A hA i hi j hj
    unfold suppAdj
    rw [letterSupp_plPlace, letterSupp_plPlace, not_iff_not]
    constructor
    · intro hd
      refine Finset.disjoint_left.mpr fun y hy hy' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hy'
      have : b = a := hX.injOn o (hA j hj hb) (hA i hi ha) hab
      exact Finset.disjoint_left.mp hd ha (this ▸ hb)
    · intro hd
      exact Finset.disjoint_left.mpr fun a ha hb => Finset.disjoint_left.mp hd (Finset.mem_image_of_mem _ ha)
        (Finset.mem_image_of_mem _ hb)
  have hunion : ∀ A : Finset (LatticeSite × LocIdx L),
      (A.image (plPlace m L o)).biUnion (StepModel.letterSupp (L := L) m R) =
        (A.biUnion (plSupp L R)).image (torMap o) := fun A => by
    rw [Finset.image_biUnion, Finset.biUnion_image]
    exact Finset.biUnion_congr rfl fun j _ => letterSupp_plPlace o j
  refine Finset.sum_bij (fun A _ => A.image (plPlace m L o)) (fun A hA => ?_) (fun A hA A' hA' h => ?_) (fun A hA => ?_)
    fun A _ => rfl
  · obtain ⟨h1, h2, h3, h4⟩ := mem_plFams.mp hA
    have hinj := plPlace_injOn hX o (hanch hA)
    refine mem_famsOf.mpr ⟨(Finset.card_image_of_injOn hinj).trans h1, h2.image _, ?_, ?_⟩
    · exact (isSuppConnected_image _ _ _ A hinj (hadj fun j hj => plSupp_sub hA hj)).mp h3
    · rw [hunion, h4]
  · -- injectivity
    have hinj : Set.InjOn (plPlace m L o) ↑(A ∪ A') := plPlace_injOn hX o fun j hj =>
      (Finset.mem_union.mp hj).elim (hanch hA j) (hanch hA' j)
    ext j
    constructor
    · intro hj
      have h1 : plPlace m L o j ∈ A'.image (plPlace m L o) := h ▸ Finset.mem_image_of_mem _ hj
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h1
      rwa [← hinj (Finset.mem_union_right _ hj') (Finset.mem_union_left _ hj) he]
    · intro hj
      have h1 : plPlace m L o j ∈ A.image (plPlace m L o) := h.symm ▸ Finset.mem_image_of_mem _ hj
      obtain ⟨j', hj', he⟩ := Finset.mem_image.mp h1
      rwa [← hinj (Finset.mem_union_left _ hj') (Finset.mem_union_right _ hj) he]
  · -- surjectivity
    obtain ⟨h1, h2, h3, h4⟩ := mem_famsOf.mp hA
    have hpre : ∀ i ∈ A, ∃ j : LatticeSite × LocIdx L, plPlace m L o j = i ∧ plSupp L R j ⊆ X := by
      intro i hi
      have h5 : StepModel.letterSupp (L := L) m R i ⊆ X.image (torMap o) := by
        rw [← h4]; exact Finset.subset_biUnion_of_mem (StepModel.letterSupp (L := L) m R) hi
      obtain ⟨z, hz, hzi⟩ := Finset.mem_image.mp (h5 (anchor_mem_supp i))
      obtain ⟨l, hl⟩ := exists_placeIdx i
      have hp : plPlace m L o (z, l) = i := by unfold plPlace; rw [hzi]; exact hl.symm
      refine ⟨(z, l), hp, fun p hpz => ?_⟩
      have h6 : torMap o p ∈ X.image (torMap o) := by
        refine h5 ?_
        rw [← hp, letterSupp_plPlace]; exact Finset.mem_image_of_mem _ hpz
      obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp h6
      have h7 : latDistNat z p ≤ R := mem_plSupp.mp hpz
      have h8 := hX z hz x hx
      have h9 := latDistNat_triangle x z p
      rw [latDistNat_symm x z] at h9
      have h10 : x = p := torMap_inj o hxp (by omega)
      exact h10 ▸ hx
    choose! g hg hgX using hpre
    have hgg : (A.image g).image (plPlace m L o) = A := by
      rw [Finset.image_image]
      refine (Finset.image_congr fun i hi => ?_).trans Finset.image_id
      exact hg i hi
    have hginj : Set.InjOn g ↑A := fun i hi i' hi' h => by rw [← hg i hi, ← hg i' hi', h]
    have hsubX : ∀ j ∈ A.image g, plSupp L R j ⊆ X := fun j hj => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj; exact hgX i hi
    have hinj := plPlace_injOn hX o fun j hj => hsubX j hj (self_mem_plSupp R j)
    refine ⟨A.image g, mem_plFams.mpr ⟨(Finset.card_image_of_injOn hginj).trans h1, h2.image _, ?_, ?_⟩, hgg⟩
    · refine (isSuppConnected_image _ _ _ (A.image g) hinj (hadj hsubX)).mpr ?_
      rw [hgg]; exact h3
    · have h5 : ((A.image g).biUnion (plSupp L R)).image (torMap o) = X.image (torMap o) := by
        rw [← hunion, hgg, h4]
      have h6 : (A.image g).biUnion (plSupp L R) ⊆ X := Finset.biUnion_subset.mpr hsubX
      refine Finset.Subset.antisymm h6 fun x hx => ?_
      have h7 : torMap o x ∈ ((A.image g).biUnion (plSupp L R)).image (torMap o) := by
        rw [h5]; exact Finset.mem_image_of_mem _ hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h7
      rwa [← hX.injOn o (h6 hy) hx hyx]

end Transport

end PCMMassGap
