-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasHitsCount30B
public import PCMMassGap.Proofs.SectionThreeGasExactSum30B
import Mathlib

/-!
# Section 3, the gas of one step: chains of sites on the torus

* `exa_Link r A`: any two sites of `A` are joined by steps of length at most `r` inside `A`.
* `exa_thick_conn`: the `r`-neighborhood of a set with steps of length at most `2 r` is connected.
* `exa_thick_rec`: it has a record, if few balls cover the set.
* `exa_star`: the sites of a star of coordinate paths, with the number of balls that is counted by `starLoad`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- Any two sites of `A` are joined by steps of length at most `r` inside `A`. -/
def exa_Link {n : ℕ} (r : ℕ) (A : Finset (TorusSite n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ torusSiteDist n a b ≤ r) x y

section Link

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma exa_Link.mono {r r' : ℕ} (h : r ≤ r') {A : Finset (TorusSite n)} (hA : exa_Link r A) : exa_Link r' A :=
  fun x hx y hy => Relation.ReflTransGen.mono (fun _ _ hab => ⟨hab.1, hab.2.1, hab.2.2.trans h⟩) _ _ (hA x hx y hy)

omit [NeZero n] in
/-- It is enough to reach every site from one site. -/
lemma exa_link_of {r : ℕ} {A : Finset (TorusSite n)} (c : TorusSite n)
    (h : ∀ y ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ torusSiteDist n a b ≤ r) c y) : exa_Link r A := by
  intro x hx y hy
  have hsymm : ∀ {u v}, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ torusSiteDist n a b ≤ r) u v →
      Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ torusSiteDist n a b ≤ r) v u := fun {u v} huv => by
    induction huv with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, by rw [torusSiteDist_symm]; exact hbc.2.2⟩ ih
  exact (hsymm (h x hx)).trans (h y hy)

/-- A set near one of its sites. -/
lemma exa_link_ball {r : ℕ} {A : Finset (TorusSite n)} {c : TorusSite n} (hc : c ∈ A)
    (h : ∀ y ∈ A, torusSiteDist n c y ≤ r) : exa_Link r A :=
  exa_link_of c fun y hy => Relation.ReflTransGen.single ⟨hc, hy, h y hy⟩

/-- A net of a linked set is linked. -/
lemma exa_link_net {r c r' : ℕ} {A N : Finset (TorusSite n)} (hNA : N ⊆ A) (hA : exa_Link r A)
    (hcov : ∀ a ∈ A, ∃ w ∈ N, torusSiteDist n w a ≤ c) (hr : 2 * c + r ≤ r') : exa_Link r' N := by
  have key : ∀ u v, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ torusSiteDist n a b ≤ r) u v →
      ∀ a ∈ N, torusSiteDist n a u ≤ c → ∀ b ∈ N, torusSiteDist n b v ≤ c →
        Relation.ReflTransGen (fun a b => a ∈ N ∧ b ∈ N ∧ torusSiteDist n a b ≤ r') a b := by
    intro u v huv a ha hau
    induction huv with
    | refl =>
      intro b hb hbu
      refine Relation.ReflTransGen.single ⟨ha, hb, ?_⟩
      have := torusSiteDist_triangle n a u b
      rw [torusSiteDist_symm n u b] at this
      omega
    | @tail v w _ hvw ih =>
      intro b hb hbw
      obtain ⟨b₀, hb₀, hd⟩ := hcov v hvw.1
      refine (ih b₀ hb₀ hd).tail ⟨hb₀, hb, ?_⟩
      have h1 := torusSiteDist_triangle n b₀ v b
      have h2 := torusSiteDist_triangle n v w b
      rw [torusSiteDist_symm n w b] at h2
      have h3 := hvw.2.2
      omega
  intro x hx y hy
  exact key x y (hA x (hNA hx) y (hNA hy)) x hx (by rw [torusSiteDist_self]; exact Nat.zero_le _) y hy
    (by rw [torusSiteDist_self]; exact Nat.zero_le _)

/-! ### 1. Shortest chains -/

lemma exa_zmod_triangle (a b c : ZMod n) : zmodDist n a c ≤ zmodDist n a b + zmodDist n b c := by
  have h := torusSiteDist_triangle n ((a, 0) : TorusSite n) (b, 0) (c, 0)
  unfold torusSiteDist at h
  simp only [zmodDist_self, add_zero] at h
  exact h

/-- A shortest chain on the circle. -/
lemma exa_geod1 (b : ZMod n) : ∀ (k : ℕ) (a : ZMod n), zmodDist n a b = k → Relation.ReflTransGen
    (fun u v => (zmodDist n a u + zmodDist n u b = zmodDist n a b) ∧
      (zmodDist n a v + zmodDist n v b = zmodDist n a b) ∧ zmodDist n u v = 1) a b := by
  intro k
  induction k with
  | zero =>
    intro a h
    obtain ⟨v, hv, hd⟩ := exists_zmod_lift a b
    rw [h, Int.natAbs_eq_zero] at hd
    rw [hd, Int.cast_zero, add_zero] at hv
    rw [hv]
  | succ k ih =>
    intro a h
    obtain ⟨v, hv, hd⟩ := exists_zmod_lift a b
    rw [h] at hd
    obtain ⟨e, he1, he2⟩ : ∃ e : ℤ, e.natAbs = 1 ∧ (e - v).natAbs = k := by
      rcases le_total 0 v with h0 | h0
      · exact ⟨1, rfl, by omega⟩
      · exact ⟨-1, rfl, by omega⟩
    set a' := a + (e : ZMod n) with ha'
    have h1 : zmodDist n a a' ≤ 1 := by
      have := zmodDist_intCast_le (n := n) a 0 e
      rw [Int.cast_zero, add_zero, zero_sub, Int.natAbs_neg, he1] at this
      exact this
    have h2 : zmodDist n a' b ≤ k := by
      have := zmodDist_intCast_le (n := n) a e v
      rwa [hv, he2] at this
    have h3 := exa_zmod_triangle a a' b
    have h4 : zmodDist n a' b = k := by omega
    have h5 : zmodDist n a a' = 1 := by omega
    have h6 := ih a' h4
    refine Relation.ReflTransGen.head ⟨by rw [zmodDist_self, zero_add], by omega, h5⟩ ?_
    refine Relation.ReflTransGen.mono (fun u w huw => ?_) _ _ h6
    obtain ⟨p1, p2, p3⟩ := huw
    have q1 := exa_zmod_triangle a a' u
    have q2 := exa_zmod_triangle a u b
    have q3 := exa_zmod_triangle a a' w
    have q4 := exa_zmod_triangle a w b
    exact ⟨by omega, by omega, p3⟩

/-- A chain of unit steps on a coordinate line. -/
lemma exa_line1 {A : Finset (TorusSite n)} {a b h : ZMod n}
    (hA : ∀ t, zmodDist n a t + zmodDist n t b = zmodDist n a b → (t, h) ∈ A) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ torusSiteDist n u v = 1) (a, h) (b, h) := by
  refine Relation.ReflTransGen.lift (fun t => ((t, h) : TorusSite n)) (fun u v huv => ?_) _ _ (exa_geod1 b _ a rfl)
  refine ⟨hA u huv.1, hA v huv.2.1, ?_⟩
  unfold torusSiteDist
  simp only [zmodDist_self, add_zero]
  exact huv.2.2

lemma exa_line2 {A : Finset (TorusSite n)} {a b h : ZMod n}
    (hA : ∀ t, zmodDist n a t + zmodDist n t b = zmodDist n a b → (h, t) ∈ A) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ torusSiteDist n u v = 1) (h, a) (h, b) := by
  refine Relation.ReflTransGen.lift (fun t => ((h, t) : TorusSite n)) (fun u v huv => ?_) _ _ (exa_geod1 b _ a rfl)
  refine ⟨hA u huv.1, hA v huv.2.1, ?_⟩
  unfold torusSiteDist
  simp only [zmodDist_self, zero_add]
  exact huv.2.2

/-- A shortest chain on the torus. -/
lemma exa_geod {A : Finset (TorusSite n)} {a b : TorusSite n}
    (hA : ∀ z, torusSiteDist n a z + torusSiteDist n z b = torusSiteDist n a b → z ∈ A) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ torusSiteDist n u v = 1) a b := by
  refine (exa_line1 (a := a.1) (b := b.1) (h := a.2) fun t ht => hA _ ?_).trans
    (exa_line2 (a := a.2) (b := b.2) (h := b.1) fun t ht => hA _ ?_)
  · unfold torusSiteDist; simp only [zmodDist_self]; omega
  · unfold torusSiteDist; simp only [zmodDist_self]; omega

/-! ### 2. Neighborhoods -/

/-- The `r`-neighborhood of a set. -/
noncomputable def exa_thick (r : ℕ) (A : Finset (TorusSite n)) : Finset (TorusSite n) :=
  Finset.univ.filter fun Y => ∃ y ∈ A, torusSiteDist n y Y ≤ r

lemma exa_mem_thick {r : ℕ} {A : Finset (TorusSite n)} {Y : TorusSite n} :
    Y ∈ exa_thick r A ↔ ∃ y ∈ A, torusSiteDist n y Y ≤ r := by simp [exa_thick]

lemma exa_conn_symm {A : Finset (TorusSite n)} {a b : TorusSite n}
    (h : Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ torusSiteDist n u v = 1) a b) :
    Relation.ReflTransGen (fun u v => u ∈ A ∧ v ∈ A ∧ torusSiteDist n u v = 1) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, by rw [torusSiteDist_symm]; exact hbc.2.2⟩ ih

/-- **The neighborhood of a linked set is connected.** -/
lemma exa_thick_conn {r : ℕ} {A : Finset (TorusSite n)} (hA : exa_Link (2 * r) A) :
    ∀ O ∈ exa_thick r A, TorusConnected n O (exa_thick r A) := by
  have hball : ∀ y ∈ A, ∀ Y, torusSiteDist n y Y ≤ r →
      Relation.ReflTransGen (fun u v => u ∈ exa_thick r A ∧ v ∈ exa_thick r A ∧ torusSiteDist n u v = 1) y Y :=
    fun y hy Y hY => exa_geod fun z hz => exa_mem_thick.2 ⟨y, hy, by omega⟩
  have hhop : ∀ a b, a ∈ A → b ∈ A → torusSiteDist n a b ≤ 2 * r →
      Relation.ReflTransGen (fun u v => u ∈ exa_thick r A ∧ v ∈ exa_thick r A ∧ torusSiteDist n u v = 1) a b :=
    fun a b ha hb hab => exa_geod fun z hz => by
      by_cases h1 : torusSiteDist n a z ≤ r
      · exact exa_mem_thick.2 ⟨a, ha, h1⟩
      · exact exa_mem_thick.2 ⟨b, hb, by rw [torusSiteDist_symm]; omega⟩
  have hlink : ∀ a ∈ A, ∀ b ∈ A,
      Relation.ReflTransGen (fun u v => u ∈ exa_thick r A ∧ v ∈ exa_thick r A ∧ torusSiteDist n u v = 1) a b := by
    intro a ha b hb
    have h1 := hA a ha b hb
    induction h1 with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (ih hbc.1).trans (hhop _ _ hbc.1 hbc.2.1 hbc.2.2)
  intro O hO Y hY
  obtain ⟨a, ha, h1⟩ := exa_mem_thick.1 hO
  obtain ⟨b, hb, h2⟩ := exa_mem_thick.1 hY
  exact ((exa_conn_symm (hball a ha O h1)).trans (hlink a ha b hb)).trans (hball b hb Y h2)

/-- **Few balls cover the neighborhood.** -/
lemma exa_thick_rec {r s : ℕ} {A N : Finset (TorusSite n)} (hN : N.card ≤ s)
    (hcov : ∀ a ∈ A, ∃ w ∈ N, torusSiteDist n w a ≤ 7 * r) (hl : exa_Link (16 * r) N) :
    TorusRecord n r (exa_thick r A) s := by
  refine ⟨N, hN, fun Y hY => ?_, hl⟩
  obtain ⟨a, ha, h1⟩ := exa_mem_thick.1 hY
  obtain ⟨w, hw, h2⟩ := hcov a ha
  have h3 := torusSiteDist_triangle n Y a w
  rw [torusSiteDist_symm n Y a, torusSiteDist_symm n a w] at h3
  exact ⟨w, hw, by omega⟩

/-- A maximal set of separated sites. -/
lemma exa_max_net (A : Finset (TorusSite n)) (c : ℕ) : ∃ N ⊆ A, (∀ a ∈ A, ∃ w ∈ N, torusSiteDist n w a ≤ c) ∧
    ∀ u ∈ N, ∀ v ∈ N, u ≠ v → c < torusSiteDist n u v := by
  let good : Finset (Finset (TorusSite n)) := A.powerset.filter fun N =>
    ∀ u ∈ N, ∀ v ∈ N, u ≠ v → c < torusSiteDist n u v
  have hne : good.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨N, hN, hmax⟩ := Finset.exists_max_image good Finset.card hne
  obtain ⟨hNA, hsep⟩ := Finset.mem_filter.1 hN
  rw [Finset.mem_powerset] at hNA
  refine ⟨N, hNA, fun z hz => ?_, hsep⟩
  by_contra hno
  push Not at hno
  have hzN : z ∉ N := fun h => by
    have := hno z h; rw [torusSiteDist_self] at this; omega
  have hins : insert z N ∈ good := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hz hNA), ?_⟩
    intro u hu v hv huv
    rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
    · exact absurd (hu.trans hv.symm) huv
    · rw [hu, torusSiteDist_symm]; exact hno v hv
    · rw [hv]; exact hno u hu
    · exact hsep u hu v hv huv
  have := hmax _ hins
  rw [Finset.card_insert_of_notMem hzN] at this
  omega

/-! ### 3. Stars of coordinate paths -/

/-- Separated sites near a site of the circle. -/
lemma exa_sep_card {T : Finset (ZMod n)} {a : ZMod n} {D q : ℕ} (hq : 0 < q) (hT : ∀ c ∈ T, zmodDist n a c ≤ D)
    (hsep : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → 2 * q < zmodDist n c c') : T.card ≤ D / q + 1 := by
  choose v hv hd using fun c : ZMod n => exists_zmod_lift a c
  have h1 : ∀ c ∈ T, (v c + D).toNat / (2 * q) ∈ Finset.range (D / q + 1) := by
    intro c hc
    have h2 := hT c hc
    have h3 := hd c
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (v c + D).toNat / (2 * q) ≤ (2 * D) / (2 * q) := Nat.div_le_div_right (by omega)
      _ = D / q := Nat.mul_div_mul_left _ _ (by norm_num)
  refine (Finset.card_le_card_of_injOn _ h1 ?_).trans (Finset.card_range _).le
  intro c hc c' hc' h2
  by_contra hne
  have h3 := hsep c hc c' hc' hne
  have h4 := zmodDist_intCast_le (n := n) a (v c) (v c')
  rw [hv, hv] at h4
  have k1 := hT c hc
  have k2 := hd c
  have k3 := hT c' hc'
  have k4 := hd c'
  simp only at h2
  have k5 := Nat.div_add_mod (v c + D).toNat (2 * q)
  have k6 := Nat.div_add_mod (v c' + D).toNat (2 * q)
  have k7 := Nat.mod_lt (v c + D).toNat (show 0 < 2 * q by omega)
  have k8 := Nat.mod_lt (v c' + D).toNat (show 0 < 2 * q by omega)
  rw [h2] at k5
  omega

/-- Separated sites on the two coordinate paths between two sites. -/
lemma exa_box_sep {N : Finset (TorusSite n)} {a b : TorusSite n} {q : ℕ} (hq : 0 < q)
    (hsep : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → 2 * q < torusSiteDist n u v) :
    (N.filter fun c => c ∈ boxPath n a b).card ≤ 2 * (torusSiteDist n a b / q) + 4 := by
  have leg1 : ∀ h : ZMod n, (N.filter fun c => c.2 = h ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1).card ≤
      zmodDist n a.1 b.1 / q + 1 := by
    intro h
    have hinj : Set.InjOn Prod.fst (N.filter fun c => c.2 = h ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1 :
        Set (TorusSite n)) := by
      intro c hc c' hc' hcc
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc hc'
      exact Prod.ext hcc (hc.2.1.trans hc'.2.1.symm)
    rw [← Finset.card_image_of_injOn hinj]
    refine exa_sep_card (a := a.1) hq (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
      exact (Finset.mem_filter.1 hc).2.2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hc
      obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hc'
      have h5 := hsep c h1 c' h3 fun hcc => hne (by rw [hcc])
      unfold torusSiteDist at h5
      rwa [h2, h4, zmodDist_self, add_zero] at h5
  have leg2 : ∀ h : ZMod n, (N.filter fun c => c.1 = h ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2).card ≤
      zmodDist n a.2 b.2 / q + 1 := by
    intro h
    have hinj : Set.InjOn Prod.snd (N.filter fun c => c.1 = h ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2 :
        Set (TorusSite n)) := by
      intro c hc c' hc' hcc
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hc hc'
      exact Prod.ext (hc.2.1.trans hc'.2.1.symm) hcc
    rw [← Finset.card_image_of_injOn hinj]
    refine exa_sep_card (a := a.2) hq (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
      exact (Finset.mem_filter.1 hc).2.2
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ht
      obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 ht'
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hc
      obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 hc'
      have h5 := hsep c h1 c' h3 fun hcc => hne (by rw [hcc])
      unfold torusSiteDist at h5
      rwa [h2, h4, zmodDist_self, zero_add] at h5
  have hsub : (N.filter fun c => c ∈ boxPath n a b) ⊆
      ((N.filter fun c => c.2 = a.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1) ∪
        (N.filter fun c => c.2 = b.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1)) ∪
      ((N.filter fun c => c.1 = a.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2) ∪
        (N.filter fun c => c.1 = b.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2)) := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases (Finset.mem_filter.1 h2).2 with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩
    · exact Or.inl (Or.inl ⟨h1, h4, by unfold btw at h3; omega⟩)
    · exact Or.inl (Or.inr ⟨h1, h4, by unfold btw at h3; omega⟩)
    · exact Or.inr (Or.inl ⟨h1, h4, by unfold btw at h3; omega⟩)
    · exact Or.inr (Or.inr ⟨h1, h4, by unfold btw at h3; omega⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le
    ((N.filter fun c => c.2 = a.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1) ∪
        (N.filter fun c => c.2 = b.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1))
      ((N.filter fun c => c.1 = a.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2) ∪
        (N.filter fun c => c.1 = b.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2))
  have h3 := Finset.card_union_le (N.filter fun c => c.2 = a.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1)
    (N.filter fun c => c.2 = b.2 ∧ zmodDist n a.1 c.1 ≤ zmodDist n a.1 b.1)
  have h4 := Finset.card_union_le (N.filter fun c => c.1 = a.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2)
    (N.filter fun c => c.1 = b.1 ∧ zmodDist n a.2 c.2 ≤ zmodDist n a.2 b.2)
  have h5 := leg1 a.2
  have h6 := leg1 b.2
  have h7 := leg2 a.1
  have h8 := leg2 b.1
  have h9 : zmodDist n a.1 b.1 / q + zmodDist n a.2 b.2 / q ≤ torusSiteDist n a b / q := Nat.add_div_le_add_div _ _ _
  omega

/-- A coordinate path is linked to its start. -/
lemma exa_box_link (a b c : TorusSite n) (hc : c ∈ boxPath n a b) :
    Relation.ReflTransGen (fun u v => u ∈ boxPath n a b ∧ v ∈ boxPath n a b ∧ torusSiteDist n u v = 1) a c := by
  have hmem : ∀ z : TorusSite n, z ∈ boxPath n a b ↔
      (btw n a.1 z.1 b.1 ∧ (z.2 = a.2 ∨ z.2 = b.2)) ∨ (btw n a.2 z.2 b.2 ∧ (z.1 = a.1 ∨ z.1 = b.1)) := fun z => by
    unfold boxPath; simp
  have hbt : ∀ {x y t z : ZMod n}, btw n x y z → zmodDist n x t + zmodDist n t y = zmodDist n x y → btw n x t z := by
    intro x y t z h1 h2
    unfold btw at *
    have h3 := exa_zmod_triangle t y z
    have h4 := exa_zmod_triangle x t z
    omega
  have hself : ∀ x z : ZMod n, btw n x z z := fun x z => by unfold btw; rw [zmodDist_self, add_zero]
  rcases (hmem c).1 hc with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · have h3 := exa_line1 (A := boxPath n a b) (a := a.1) (b := c.1) (h := a.2) fun t ht =>
      (hmem _).2 (Or.inl ⟨hbt h1 ht, Or.inl rfl⟩)
    have h4 : ((c.1, a.2) : TorusSite n) = c := Prod.ext rfl h2.symm
    rw [h4] at h3
    exact h3
  · have h3 := exa_line1 (A := boxPath n a b) (a := a.1) (b := c.1) (h := b.2) fun t ht =>
      (hmem _).2 (Or.inl ⟨hbt h1 ht, Or.inr rfl⟩)
    have h4 := exa_line2 (A := boxPath n a b) (a := a.2) (b := b.2) (h := a.1) fun t ht =>
      (hmem _).2 (Or.inr ⟨hbt (hself _ _) ht, Or.inl rfl⟩)
    have h5 := h4.trans h3
    rwa [← h2] at h5
  · have h3 := exa_line2 (A := boxPath n a b) (a := a.2) (b := c.2) (h := a.1) fun t ht =>
      (hmem _).2 (Or.inr ⟨hbt h1 ht, Or.inl rfl⟩)
    have h4 : ((a.1, c.2) : TorusSite n) = c := Prod.ext h2.symm rfl
    rw [h4] at h3
    exact h3
  · have h3 := exa_line2 (A := boxPath n a b) (a := a.2) (b := c.2) (h := b.1) fun t ht =>
      (hmem _).2 (Or.inr ⟨hbt h1 ht, Or.inr rfl⟩)
    have h4 := exa_line1 (A := boxPath n a b) (a := a.1) (b := b.1) (h := a.2) fun t ht =>
      (hmem _).2 (Or.inl ⟨hbt (hself _ _) ht, Or.inl rfl⟩)
    have h5 := h4.trans h3
    rwa [← h2] at h5

end Link

end PCMMassGap
