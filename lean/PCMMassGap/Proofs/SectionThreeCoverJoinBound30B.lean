-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverJoin30B
public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
import Mathlib

/-!
# Section 3, the cover: transport and norm of joined weights

* `joinW_image`: joined weights are transported by injective maps of sites and bonds. This one lemma gives
  the square symmetry and the passage from `ℤ²` to the torus.
* `joinW_hit_le`: the rooted-tree estimate `[SharpO4, (5.29)]` for joined weights. The bound is linear in
  the norm of the cover labels, although the letters can be much larger.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

section Transport

variable {Site Bond Site' Bond' : Type*} [DecidableEq Site] [DecidableEq Bond] [DecidableEq Site']
  [DecidableEq Bond']

/-- Image of a label. -/
def mapLabel (φ : Site → Site') (ψ : Bond → Bond') (l : CLabel Site Bond) : CLabel Site' Bond' :=
  ((l.1.1.image φ, l.1.2.image ψ), l.2)

omit [DecidableEq Site] [DecidableEq Bond] [DecidableEq Bond'] in
lemma disjoint_image_of_injOn {φ : Site → Site'} {S : Finset Site} (hφ : Set.InjOn φ ↑S)
    {A B : Finset Site} (hA : A ⊆ S) (hB : B ⊆ S) :
    Disjoint (A.image φ) (B.image φ) ↔ Disjoint A B := by
  constructor
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    exact fun x hxA hxB => h (Finset.mem_image_of_mem φ hxA) (Finset.mem_image_of_mem φ hxB)
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro y hyA hyB
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hyA
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hyB
    have : b = a := hφ (hB hb) (hA ha) hab
    exact h ha (this ▸ hb)

omit [DecidableEq Site] [DecidableEq Bond] [DecidableEq Bond'] in
lemma image_inj_of_subset {φ : Site → Site'} {S : Finset Site} (hφ : Set.InjOn φ ↑S)
    {A B : Finset Site} (hA : A ⊆ S) (hB : B ⊆ S) (h : A.image φ = B.image φ) : A = B := by
  have key : ∀ {A B : Finset Site}, A ⊆ S → B ⊆ S → A.image φ = B.image φ → A ⊆ B := by
    intro A B hA hB h x hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem φ hx)
    exact hφ (hB hy) (hA hx) hxy ▸ hy
  exact Finset.Subset.antisymm (key hA hB h) (key hB hA h.symm)

omit [DecidableEq Bond] in
lemma joined_image_iff {φ : Site → Site'} {ψ : Bond → Bond'} {S : Finset Site} {D : Finset Bond}
    (hφ : Set.InjOn φ ↑S) (hψ : Set.InjOn ψ ↑D) {C : Finset (CLabel Site Bond)}
    (hC : ∀ l ∈ C, l.1.1 ⊆ S ∧ l.1.2 ⊆ D) :
    Joined (C.image (mapLabel φ ψ)) ↔ Joined C := by
  have hinj : ∀ l ∈ C, ∀ l' ∈ C, mapLabel φ ψ l = mapLabel φ ψ l' → l = l' := by
    intro l hl l' hl' h
    simp only [mapLabel, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (image_inj_of_subset hφ (hC l hl).1 (hC l' hl').1 h.1.1)
      (image_inj_of_subset hψ (hC l hl).2 (hC l' hl').2 h.1.2)) h.2
  have hdis : ∀ l ∈ C, ∀ l' ∈ C, (Disjoint (mapLabel φ ψ l).1.1 (mapLabel φ ψ l').1.1 ↔
      Disjoint l.1.1 l'.1.1) := fun l hl l' hl' =>
    disjoint_image_of_injOn hφ (hC l hl).1 (hC l' hl').1
  have hnon : ∀ l : CLabel Site Bond, (mapLabel φ ψ l).1.2.Nonempty ↔ l.1.2.Nonempty :=
    fun l => Finset.image_nonempty
  have hemp : ∀ l : CLabel Site Bond, (mapLabel φ ψ l).1.2 = ∅ ↔ l.1.2 = ∅ :=
    fun l => Finset.image_eq_empty
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Finset.image_nonempty.mp h1, ?_, ⟨?_, ?_⟩⟩
    · intro u hu v hv
      have h5 := h2 _ (Finset.mem_image_of_mem _ hu) _ (Finset.mem_image_of_mem _ hv)
      have h6 : ∀ w, InSetReach (fun l : CLabel Site' Bond' => l.1.1) (C.image (mapLabel φ ψ))
          (mapLabel φ ψ u) w → ∃ v ∈ C, mapLabel φ ψ v = w ∧
            InSetReach (fun l : CLabel Site Bond => l.1.1) C u v := by
        intro w hw
        induction hw with
        | refl => exact ⟨u, hu, rfl, Relation.ReflTransGen.refl⟩
        | tail _ hstep ih =>
          obtain ⟨v, hv, hvw, hr⟩ := ih
          obtain ⟨v', hv', hvw'⟩ := Finset.mem_image.mp hstep.2.1
          refine ⟨v', hv', hvw', hr.tail ⟨hv, hv', fun hd => hstep.2.2 ?_⟩⟩
          rw [← hvw, ← hvw']
          exact (hdis v hv v' hv').mpr hd
      obtain ⟨v', hv', hvv, hr⟩ := h6 _ h5
      rwa [hinj v' hv' v hv hvv] at hr
    · intro l hl l' hl' hll hD hD'
      exact (hdis l hl l' hl').mp (h3 _ (Finset.mem_image_of_mem _ hl) _
        (Finset.mem_image_of_mem _ hl') (fun h => hll (hinj l hl l' hl' h)) ((hnon l).mpr hD)
        ((hnon l').mpr hD'))
    · intro l hl h0
      obtain ⟨w, hw, hD, hm⟩ := h4 _ (Finset.mem_image_of_mem _ hl) ((hemp l).mpr h0)
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hw
      exact ⟨l', hl', (hnon l').mp hD, fun hd => hm ((hdis l hl l' hl').mpr hd)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨Finset.image_nonempty.mpr h1, ?_, ⟨?_, ?_⟩⟩
    · intro u' hu' v' hv'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hu'
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hv'
      exact (h2 u hu v hv).lift (mapLabel φ ψ) fun a b hab =>
        ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1,
          fun hd => hab.2.2 ((hdis a hab.1 b hab.2.1).mp hd)⟩
    · intro k hk k' hk' hll hD hD'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hk'
      exact (hdis l hl l' hl').mpr (h3 l hl l' hl' (fun h => hll (by rw [h])) ((hnon l).mp hD)
        ((hnon l').mp hD'))
    · intro k hk h0
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨l', hl', hD, hm⟩ := h4 l hl ((hemp l).mp h0)
      exact ⟨_, Finset.mem_image_of_mem _ hl', (hnon l').mpr hD,
        fun hd => hm ((hdis l hl l' hl').mp hd)⟩

/-- **Transport.** Joined weights are transported by maps of sites and bonds that are injective on the
support and on the inventory. -/
theorem joinW_image {φ : Site → Site'} {ψ : Bond → Bond'} {S : Finset Site} {D : Finset Bond} {s : ℕ}
    (hφ : Set.InjOn φ ↑S) (hψ : Set.InjOn ψ ↑D) {W : CLabel Site Bond → ℝ}
    {W' : CLabel Site' Bond' → ℝ}
    (hW : ∀ l : CLabel Site Bond, l.1.1 ⊆ S → l.1.2 ⊆ D → l.2 ≤ s → W' (mapLabel φ ψ l) = W l) :
    joinW W' (S.image φ) (D.image ψ) s = joinW W S D s := by
  have hin : ∀ l ∈ labelsIn S D s, l.1.1 ⊆ S ∧ l.1.2 ⊆ D ∧ l.2 ≤ s := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hl
    obtain ⟨h3, h4⟩ := Finset.mem_product.mp h1
    exact ⟨Finset.mem_powerset.mp h3, Finset.mem_powerset.mp h4,
      Nat.lt_succ_iff.mp (Finset.mem_range.mp h2)⟩
  have hinj : ∀ l ∈ labelsIn S D s, ∀ l' ∈ labelsIn S D s,
      mapLabel φ ψ l = mapLabel φ ψ l' → l = l' := by
    intro l hl l' hl' h
    simp only [mapLabel, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (image_inj_of_subset hφ (hin l hl).1 (hin l' hl').1 h.1.1)
      (image_inj_of_subset hψ (hin l hl).2.1 (hin l' hl').2.1 h.1.2)) h.2
  have hU : ∀ C : Finset (CLabel Site Bond), unionSupp (C.image (mapLabel φ ψ)) =
      (unionSupp C).image φ := by
    intro C; ext y
    simp only [unionSupp, Finset.mem_biUnion, Finset.mem_image, mapLabel]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, ⟨l, hl, hx⟩, rfl⟩
    · rintro ⟨x, ⟨l, hl, hx⟩, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, Finset.mem_image_of_mem φ hx⟩
  have hI : ∀ C : Finset (CLabel Site Bond), unionInv (C.image (mapLabel φ ψ)) =
      (unionInv C).image ψ := by
    intro C; ext y
    simp only [unionInv, Finset.mem_biUnion, Finset.mem_image, mapLabel]
    constructor
    · rintro ⟨_, ⟨l, hl, rfl⟩, hy⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨x, ⟨l, hl, hx⟩, rfl⟩
    · rintro ⟨x, ⟨l, hl, hx⟩, rfl⟩
      exact ⟨_, ⟨l, hl, rfl⟩, Finset.mem_image_of_mem ψ hx⟩
  symm
  refine Finset.sum_bij (fun C _ => C.image (mapLabel φ ψ)) ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hC
    have h1 := Finset.mem_powerset.mp h1
    rw [Prod.mk.injEq] at h3
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_⟩
    · intro l' hl'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hl'
      obtain ⟨h5, h6, h7⟩ := hin l (h1 hl)
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (Finset.image_subset_image h5),
          Finset.mem_powerset.mpr (Finset.image_subset_image h6)⟩,
        Finset.mem_range.mpr (Nat.lt_succ_of_le h7)⟩
    · exact (joined_image_iff hφ hψ fun l hl => ⟨(hin l (h1 hl)).1, (hin l (h1 hl)).2.1⟩).mpr h2
    · rw [hU, hI, h3.1, h3.2]
    · unfold sumLoad
      rw [Finset.sum_image fun l hl l' hl' h => hinj l (h1 hl) l' (h1 hl') h]
      exact h4
  · intro C hC C' hC' h
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    have h1' := Finset.mem_powerset.mp (Finset.mem_filter.mp hC').1
    exact image_inj_of_subset (S := labelsIn S D s) (fun l hl l' hl' h => hinj l hl l' hl' h) h1 h1' h
  · intro C' hC'
    obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.mp hC'
    have h1 := Finset.mem_powerset.mp h1
    rw [Prod.mk.injEq] at h3
    have h5 : C' ⊆ (labelsIn S D s).image (mapLabel φ ψ) := by
      intro l' hl'
      obtain ⟨h6, h7⟩ := Finset.mem_product.mp (h1 hl')
      obtain ⟨h8, h9⟩ := Finset.mem_product.mp h6
      obtain ⟨A, hA, hA'⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp h8)
      obtain ⟨B, hB, hB'⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp h9)
      refine Finset.mem_image.mpr ⟨((A, B), l'.2), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_powerset.mpr (by exact_mod_cast hA), Finset.mem_powerset.mpr (by exact_mod_cast hB)⟩,
        h7⟩, ?_⟩
      exact Prod.ext (Prod.ext hA' hB') rfl
    obtain ⟨C, hC, rfl⟩ := Finset.subset_image_iff.mp h5
    have hC : C ⊆ labelsIn S D s := by exact_mod_cast hC
    have hsubS : unionSupp C ⊆ S := Finset.biUnion_subset.mpr fun l hl => (hin l (hC hl)).1
    have hsubD : unionInv C ⊆ D := Finset.biUnion_subset.mpr fun l hl => (hin l (hC hl)).2.1
    refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, ?_, ?_, ?_⟩, rfl⟩
    · exact (joined_image_iff hφ hψ fun l hl => ⟨(hin l (hC hl)).1, (hin l (hC hl)).2.1⟩).mp h2
    · rw [hU, hI] at h3
      rw [image_inj_of_subset hφ hsubS subset_rfl h3.1, image_inj_of_subset hψ hsubD subset_rfl h3.2]
    · unfold sumLoad at h4 ⊢
      rwa [Finset.sum_image fun l hl l' hl' h => hinj l (hC hl) l' (hC hl') h] at h4
  · intro C hC
    have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
    rw [Finset.prod_image fun l hl l' hl' h => hinj l (h1 hl) l' (h1 hl') h]
    exact Finset.prod_congr rfl fun l hl => (hW l (hin l (h1 hl)).1 (hin l (h1 hl)).2.1
      (hin l (h1 hl)).2.2).symm

end Transport

/-! ### Norm -/

/-- The sum over connected sets of labels that contain a given site. The hypotheses are needed only for
the labels in the finite set `V`. -/
lemma conn_sum_le {ι σ : Type*} [DecidableEq ι] [DecidableEq σ] (supp : ι → Finset σ) (s a : ι → ℝ)
    {K q : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hKq : K * q ≤ 1) (V : Finset ι) (hs : ∀ i ∈ V, 0 ≤ s i)
    (ha : ∀ i ∈ V, 0 ≤ a i) (hcard : ∀ i ∈ V, ((supp i).card : ℝ) ≤ K * s i)
    (hsite : ∀ x : σ, ∑ i ∈ V.filter (fun i => x ∈ supp i), a i * Real.exp (s i) ≤ q) (x : σ) :
    ∑ C ∈ V.powerset.filter (fun C => IsSuppConnected supp C ∧ x ∈ C.biUnion supp), ∏ i ∈ C, a i ≤
      q := by
  let supp' : V → Finset σ := fun i => supp i.1
  have h := (connected_subset_weight_sum_le supp' (fun i => s i.1) (fun i => a i.1) hK hq hKq
    (fun i => hs i.1 i.2) (fun i => ha i.1 i.2) (fun i => hcard i.1 i.2) Finset.univ (fun y => by
      refine le_trans (le_of_eq ?_) (hsite y)
      refine Finset.sum_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ j _ hij => Subtype.ext hij)
        (fun i hi => ?_) (fun _ _ => rfl)
      · exact Finset.mem_filter.mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
        exact ⟨⟨i, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)).2 x
  refine le_trans ?_ h
  have hprod : ∀ C' : Finset V, 0 ≤ ∏ i ∈ C', a i.1 := fun C' =>
    Finset.prod_nonneg fun i _ => ha i.1 i.2
  -- the same sum over subsets of the subtype
  have h1 : ∑ C ∈ V.powerset.filter (fun C => IsSuppConnected supp C ∧ x ∈ C.biUnion supp),
      ∏ i ∈ C, a i = ∑ C' ∈ (Finset.univ : Finset V).powerset.filter
        (fun C' => IsSuppConnected supp' C' ∧ x ∈ C'.biUnion supp'), ∏ i ∈ C', a i.1 := by
    symm
    have hsub : ∀ C' : Finset V, (C'.image Subtype.val) ⊆ V := fun C' i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi; exact j.2
    have hadj : ∀ (C' : Finset V) (u v : V), InSetReach supp' C' u v ↔
        InSetReach supp (C'.image Subtype.val) u.1 v.1 := by
      intro C' u v
      constructor
      · intro hr
        exact hr.lift Subtype.val fun b c hbc =>
          ⟨Finset.mem_image_of_mem _ hbc.1, Finset.mem_image_of_mem _ hbc.2.1, hbc.2.2⟩
      · intro hr
        have key : ∀ w, InSetReach supp (C'.image Subtype.val) u.1 w →
            ∀ hw : w ∈ V, InSetReach supp' C' u ⟨w, hw⟩ := by
          intro w hw
          induction hw with
          | refl => exact fun _ => Relation.ReflTransGen.refl
          | tail _ hstep ih =>
            intro hw
            obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hstep.1
            obtain ⟨c, hc, hc'⟩ := Finset.mem_image.mp hstep.2.1
            subst hb'; subst hc'
            exact (ih b.2).tail ⟨hb, hc, hstep.2.2⟩
        exact key v.1 hr v.2
    refine Finset.sum_bij (fun C' _ => C'.image Subtype.val) ?_ ?_ ?_ ?_
    · intro C' hC'
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hC'
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub C'), ?_, ?_⟩
      · intro u hu v hv
        obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
        exact (hadj C' u' v').mp (h2 u' hu' v' hv')
      · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h3
        exact Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_image_of_mem _ hi, hx⟩
    · intro C' _ C'' _ hCC
      exact Finset.image_injective Subtype.val_injective hCC
    · intro C hC
      obtain ⟨h2, h3, h4⟩ := Finset.mem_filter.mp hC
      have hCV := Finset.mem_powerset.mp h2
      have himg : (V.attach.filter fun i => i.1 ∈ C).image Subtype.val = C := by
        ext i
        constructor
        · intro hi
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
          exact (Finset.mem_filter.mp hj).2
        · intro hi
          exact Finset.mem_image.mpr ⟨⟨i, hCV hi⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_attach _ _, hi⟩, rfl⟩
      refine ⟨V.attach.filter fun i => i.1 ∈ C, Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩, himg⟩
      · intro u hu v hv
        rw [hadj, himg]
        exact h3 u.1 (Finset.mem_filter.mp hu).2 v.1 (Finset.mem_filter.mp hv).2
      · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h4
        exact Finset.mem_biUnion.mpr ⟨⟨i, hCV hi⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_attach _ _, hi⟩, hx⟩
    · intro C' _
      exact (Finset.prod_image fun i _ j _ hij => Subtype.ext hij).symm
  rw [h1]
  have h2 : ∑ i ∈ (Finset.univ : Finset V).filter (fun i => x ∈ supp' i),
      connSubsetWeightSum supp' (fun i => a i.1) Finset.univ i =
      ∑ C' ∈ (Finset.univ : Finset V).powerset, ∑ i ∈ (Finset.univ : Finset V).filter
        (fun i => x ∈ supp' i), if i ∈ C' ∧ IsSuppConnected supp' C' then ∏ j ∈ C', a j.1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold connSubsetWeightSum
    rw [Finset.sum_filter]
  rw [h2, Finset.sum_filter]
  refine Finset.sum_le_sum fun C' _ => ?_
  split_ifs with h3
  · obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h3.2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i : V =>
      if i ∈ C' ∧ IsSuppConnected supp' C' then ∏ j ∈ C', a j.1 else 0)
      (fun i _ => by split_ifs; exacts [hprod C', le_rfl])
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩))
    beta_reduce
    rw [ite_eq_left ⟨hi, h3.1⟩]
  · exact Finset.sum_nonneg fun i _ => by split_ifs; exacts [hprod C', le_rfl]

/-- **Rooted-tree estimate for joined weights.** The cover labels have hit norm at most `w`, the letters
have hit norm at most `η`, with one unit of exponent in reserve. Then the joined weights have hit norm
at most `2 w`. -/
theorem joinW_hit_le {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond] {A K w η : ℝ}
    (hK : 0 ≤ K) (hw : 0 < w) (hwη : w ≤ η) (hKη : K * (2 * η) ≤ 1)
    (N : CLabel Site Bond → ℝ) (hN : ∀ l, 0 ≤ N l)
    (hcard : ∀ l, N l ≠ 0 → ((l.1.1).card : ℝ) ≤ K * l.2)
    (hcov : ∀ (x : Site) (Λ : Finset (CLabel Site Bond)),
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1 ∧ l.1.2.Nonempty), Real.exp ((A + 1) * l.2) * N l ≤ w)
    (hlet : ∀ (x : Site) (Λ : Finset (CLabel Site Bond)),
      ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1 ∧ ¬l.1.2.Nonempty), Real.exp ((A + 1) * l.2) * N l ≤ η)
    (x : Site) (Λ : Finset (CLabel Site Bond)) :
    ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * joinW N l.1.1 l.1.2 l.2 ≤ 2 * w := by
  have hη : 0 < η := lt_of_lt_of_le hw hwη
  let r : ℝ := η / w
  have hr : 1 ≤ r := (one_le_div hw).mpr hwη
  have hr0 : 0 < r := by linarith
  let a : CLabel Site Bond → ℝ := fun l =>
    (if l.1.2.Nonempty then r else 1) * (Real.exp (A * l.2) * N l)
  have ha : ∀ l, 0 ≤ a l := fun l =>
    mul_nonneg (by split_ifs <;> linarith) (mul_nonneg (Real.exp_pos _).le (hN l))
  obtain ⟨V, hV⟩ : ∃ V : Finset (CLabel Site Bond), ∀ l, l ∈ V ↔
      (∃ l' ∈ Λ, l ∈ labelsIn l'.1.1 l'.1.2 l'.2) ∧ N l ≠ 0 :=
    ⟨(Λ.biUnion fun l => labelsIn l.1.1 l.1.2 l.2).filter fun l => N l ≠ 0, fun l => by
      rw [Finset.mem_filter, Finset.mem_biUnion]⟩
  have hsite : ∀ y : Site, ∑ l ∈ V.filter (fun l => y ∈ l.1.1), a l * Real.exp ((l.2 : ℕ) : ℝ) ≤
      2 * η := by
    intro y
    have hexp : ∀ l : CLabel Site Bond, a l * Real.exp ((l.2 : ℕ) : ℝ) =
        (if l.1.2.Nonempty then r else 1) * (Real.exp ((A + 1) * l.2) * N l) := by
      intro l
      have h1 : Real.exp ((A + 1) * l.2) = Real.exp (A * l.2) * Real.exp ((l.2 : ℕ) : ℝ) := by
        rw [← Real.exp_add]; congr 1; ring
      simp only [a, h1]; ring
    rw [Finset.sum_congr rfl fun l _ => hexp l,
      ← Finset.sum_filter_add_sum_filter_not _ (fun l : CLabel Site Bond => l.1.2.Nonempty),
      Finset.filter_filter, Finset.filter_filter]
    have h1 : ∑ l ∈ V.filter (fun l => y ∈ l.1.1 ∧ l.1.2.Nonempty),
        (if l.1.2.Nonempty then r else 1) * (Real.exp ((A + 1) * l.2) * N l) ≤ r * w := by
      rw [Finset.sum_congr rfl fun l hl => by
        rw [ite_eq_left (Finset.mem_filter.mp hl).2.2], ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcov y V) hr0.le
    have h2 : ∑ l ∈ V.filter (fun l => y ∈ l.1.1 ∧ ¬l.1.2.Nonempty),
        (if l.1.2.Nonempty then r else 1) * (Real.exp ((A + 1) * l.2) * N l) ≤ η := by
      rw [Finset.sum_congr rfl fun l hl => by
        rw [ite_eq_right (Finset.mem_filter.mp hl).2.2, one_mul]]
      exact hlet y V
    have h3 : r * w = η := div_mul_cancel₀ η hw.ne'
    linarith
  have hconn := conn_sum_le (fun l : CLabel Site Bond => l.1.1) (fun l => ((l.2 : ℕ) : ℝ)) a hK
    (by linarith) hKη V (fun l _ => Nat.cast_nonneg _) (fun l _ => ha l)
    (fun l hl => hcard l ((hV l).mp hl).2) hsite x
  -- compare the joined weights with the connected sets
  have hmain : r * ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1),
      Real.exp (A * l.2) * joinW N l.1.1 l.1.2 l.2 ≤ 2 * η := by
    refine le_trans ?_ hconn
    rw [Finset.mul_sum]
    have h1 : ∀ l ∈ Λ.filter (fun l => x ∈ l.1.1),
        r * (Real.exp (A * l.2) * joinW N l.1.1 l.1.2 l.2) ≤
          ∑ C ∈ (V.powerset.filter (fun C : Finset (CLabel Site Bond) =>
            IsSuppConnected (fun l : CLabel Site Bond => l.1.1) C ∧
              x ∈ C.biUnion fun l => l.1.1)).filter
            (fun C => ((unionSupp C, unionInv C), sumLoad C) = l), ∏ i ∈ C, a i := by
      intro l hl
      obtain ⟨hlΛ, hx⟩ := Finset.mem_filter.mp hl
      unfold joinW
      rw [Finset.mul_sum, Finset.mul_sum]
      have h2 : ∀ C ∈ (labelsIn l.1.1 l.1.2 l.2).powerset.filter
          (fun C => Joined C ∧ (unionSupp C, unionInv C) = (l.1.1, l.1.2) ∧ sumLoad C = l.2),
          r * (Real.exp (A * l.2) * ∏ i ∈ C, N i) ≤ ∏ i ∈ C, a i := by
        intro C hC
        obtain ⟨-, hJ, -, hs⟩ := Finset.mem_filter.mp hC
        have h3 : ∃ i ∈ C, i.1.2.Nonempty := by
          obtain ⟨i, hi⟩ := hJ.ne
          by_cases h0 : i.1.2 = ∅
          · obtain ⟨i', hi', hD, -⟩ := hJ.adm.meet i hi h0
            exact ⟨i', hi', hD⟩
          · exact ⟨i, hi, Finset.nonempty_iff_ne_empty.mpr h0⟩
        obtain ⟨i₀, hi₀, hD₀⟩ := h3
        have h4 : r ≤ ∏ i ∈ C, (if i.1.2.Nonempty then r else 1) := by
          rw [← Finset.mul_prod_erase C _ hi₀, ite_eq_left hD₀]
          refine le_mul_of_one_le_right hr0.le ?_
          have h6 := prod_le_prod_nonneg (C.erase i₀) (f := fun _ => 1)
            (g := fun i : CLabel Site Bond => if i.1.2.Nonempty then r else 1)
            (fun _ _ => zero_le_one) (fun i _ => by split_ifs <;> linarith)
          rwa [Finset.prod_const_one] at h6
        have h5 : Real.exp (A * l.2) = ∏ i ∈ C, Real.exp (A * i.2) := by
          rw [← Real.exp_sum, ← hs, sumLoad]; push_cast; rw [Finset.mul_sum]
        have h7 : ∏ i ∈ C, a i = (∏ i ∈ C, (if i.1.2.Nonempty then r else 1)) *
            ∏ i ∈ C, (Real.exp (A * i.2) * N i) := Finset.prod_mul_distrib
        rw [h5, ← Finset.prod_mul_distrib, h7]
        exact mul_le_mul_of_nonneg_right h4
          (Finset.prod_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (hN i))
      refine le_trans (Finset.sum_le_sum h2) ?_
      -- drop the sets with a label of weight zero
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg (s :=
        ((labelsIn l.1.1 l.1.2 l.2).powerset.filter
          (fun C => Joined C ∧ (unionSupp C, unionInv C) = (l.1.1, l.1.2) ∧ sumLoad C = l.2)).filter
            fun C => ∀ i ∈ C, N i ≠ 0) ?_ fun C _ _ => Finset.prod_nonneg fun i _ => ha i)
      · symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun C hC hC' => ?_
        have h3 : ∃ i ∈ C, N i = 0 := by
          by_contra h
          push Not at h
          exact hC' (Finset.mem_filter.mpr ⟨hC, h⟩)
        obtain ⟨i, hi, h0⟩ := h3
        exact Finset.prod_eq_zero hi (by simp only [a, h0, mul_zero])
      · intro C hC
        obtain ⟨hC1, hne⟩ := Finset.mem_filter.mp hC
        obtain ⟨hC2, hJ, hSD, hs⟩ := Finset.mem_filter.mp hC1
        rw [Prod.mk.injEq] at hSD
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun i hi => ?_,
          hJ.conn, ?_⟩, ?_⟩
        · exact (hV i).mpr ⟨⟨l, hlΛ, Finset.mem_powerset.mp hC2 hi⟩, hne i hi⟩
        · have h3 : unionSupp C = l.1.1 := hSD.1
          unfold unionSupp at h3
          rw [h3]; exact hx
        · exact Prod.ext (Prod.ext hSD.1 hSD.2) hs
    refine le_trans (Finset.sum_le_sum h1) ?_
    exact Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg fun l _ =>
      Finset.sum_nonneg fun C _ => Finset.prod_nonneg fun i _ => ha i
  have h3 : r * (2 * w) = 2 * η := by
    have : r * w = η := div_mul_cancel₀ η hw.ne'
    linarith
  rw [← h3] at hmain
  exact le_of_mul_le_mul_left hmain hr0

/-- Joined weights are monotone in the absolute values. -/
lemma abs_joinW_le {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]
    {W N : CLabel Site Bond → ℝ} (h : ∀ l, |W l| ≤ N l) (S : Finset Site) (D : Finset Bond) (s : ℕ) :
    |joinW W S D s| ≤ joinW N S D s := by
  unfold joinW
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun C _ => ?_)
  rw [Finset.abs_prod]
  exact prod_le_prod_nonneg C (fun l _ => abs_nonneg _) fun l _ => h l

lemma joinW_nonneg {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond]
    {N : CLabel Site Bond → ℝ} (h : ∀ l, 0 ≤ N l) (S : Finset Site) (D : Finset Bond) (s : ℕ) :
    0 ≤ joinW N S D s :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun l _ => h l

end PCMMassGap
