-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeDefs30B
import Mathlib

/-!
# Section 3: calculus of connected records

`[SharpO4, p. 39]`. A record of load `s` is a connected family of at most `s` balls of radius `8 R` that covers
the support. Loads are monotone, and they add when two supports meet.
-/

@[expose] public section

namespace PCMMassGap

/-! ### 0. Chains in a finite set -/

/-- In a finite set `Z` whose points are linked by steps of length at most `K`, two points have distance at
most `K (|Z| - 1)`. -/
lemma dist_le_of_chain {α : Type*} (d : α → α → ℕ) (h0 : ∀ a, d a a = 0) (hs : ∀ a b, d a b = d b a)
    (ht : ∀ a b c, d a c ≤ d a b + d b c) (Z : Finset α) (K : ℕ) {u v : α} (hu : u ∈ Z)
    (h : Relation.ReflTransGen (fun a b => a ∈ Z ∧ b ∈ Z ∧ d a b ≤ K) u v) :
    v ∈ Z ∧ d u v ≤ K * (Z.card - 1) := by
  classical
  let G : SimpleGraph Z :=
    { Adj := fun a b => a ≠ b ∧ d a b ≤ K
      symm := ⟨fun a b hab => ⟨hab.1.symm, by rw [hs]; exact hab.2⟩⟩
      loopless := ⟨fun a ha => ha.1 rfl⟩ }
  have hreach : ∃ hv : v ∈ Z, G.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction h with
    | refl => exact ⟨hu, SimpleGraph.Reachable.refl _⟩
    | @tail b c _ hbc ih =>
      obtain ⟨hb, hr⟩ := ih
      refine ⟨hbc.2.1, ?_⟩
      by_cases hne : b = c
      · subst hne; exact hr
      · exact hr.trans (SimpleGraph.Adj.reachable
          (show G.Adj ⟨b, hb⟩ ⟨c, hbc.2.1⟩ from ⟨fun he => hne (congrArg Subtype.val he), hbc.2.2⟩))
  obtain ⟨hv, ⟨w⟩⟩ := hreach
  have hwalk : ∀ {a b : Z} (q : G.Walk a b), d a b ≤ K * q.length := by
    intro a b q
    induction q with
    | nil => simp [h0]
    | @cons a b c hab q ih =>
      calc d a c ≤ d a b + d b c := ht _ _ _
        _ ≤ K + K * q.length := Nat.add_le_add hab.2 ih
        _ = K * (SimpleGraph.Walk.cons hab q).length := by rw [SimpleGraph.Walk.length_cons]; ring
  refine ⟨hv, (hwalk w.toPath.1).trans (Nat.mul_le_mul_left K ?_)⟩
  have hlen := w.toPath.2.length_lt
  rw [Fintype.card_coe] at hlen
  omega

/-- `ℓ¹` distance on `ℤ²` as a natural number. -/
def latDistNat (x y : LatticeSite) : ℕ := (x.1 - y.1).natAbs + (x.2 - y.2).natAbs

lemma latDistNat_cast (x y : LatticeSite) : ((latDistNat x y : ℕ) : ℤ) = |x.1 - y.1| + |x.2 - y.2| := by
  unfold latDistNat; push_cast; rfl

lemma latDistNat_le_iff (x y : LatticeSite) (k : ℕ) :
    |x.1 - y.1| + |x.2 - y.2| ≤ (k : ℤ) ↔ latDistNat x y ≤ k := by
  rw [← latDistNat_cast]; exact Int.ofNat_le

lemma latDistNat_triangle (x y z : LatticeSite) : latDistNat x z ≤ latDistNat x y + latDistNat y z := by
  unfold latDistNat; omega

lemma latDistNat_symm (x y : LatticeSite) : latDistNat x y = latDistNat y x := by
  unfold latDistNat; omega

/-! ### 1. Records on `ℤ²` -/

lemma LatRecord.mono {R : ℕ} {X Y : Finset LatticeSite} {s s' : ℕ} (h : LatRecord R X s) (hY : Y ⊆ X)
    (hs : s ≤ s') : LatRecord R Y s' := by
  obtain ⟨Z, h1, h2, h3⟩ := h
  exact ⟨Z, h1.trans hs, fun x hx => h2 x (hY hx), h3⟩

/-- A set inside one ball of radius `8 R` has a record of load `1`. -/
lemma latRecord_of_ball {R : ℕ} {X : Finset LatticeSite} (z : LatticeSite)
    (h : ∀ x ∈ X, |x.1 - z.1| + |x.2 - z.2| ≤ ((8 * R : ℕ) : ℤ)) : LatRecord R X 1 := by
  refine ⟨{z}, by simp, fun x hx => ⟨z, by simp, h x hx⟩, fun u hu v hv => ?_⟩
  rw [Finset.mem_singleton] at hu hv
  rw [hu, hv]

/-- If two sets meet, the loads of their records add. -/
lemma LatRecord.union {R : ℕ} {X Y : Finset LatticeSite} {s s' : ℕ} (hX : LatRecord R X s)
    (hY : LatRecord R Y s') {p : LatticeSite} (hpX : p ∈ X) (hpY : p ∈ Y) :
    LatRecord R (X ∪ Y) (s + s') := by
  classical
  obtain ⟨Z, h1, h2, h3⟩ := hX
  obtain ⟨W, k1, k2, k3⟩ := hY
  obtain ⟨z, hz, hpz⟩ := h2 p hpX
  obtain ⟨w, hw, hpw⟩ := k2 p hpY
  have hzw : |z.1 - w.1| + |z.2 - w.2| ≤ ((16 * R : ℕ) : ℤ) := by
    have e1 : |z.1 - w.1| ≤ |p.1 - z.1| + |p.1 - w.1| := by
      rw [abs_sub_comm p.1 z.1]; exact abs_sub_le z.1 p.1 w.1
    have e2 : |z.2 - w.2| ≤ |p.2 - z.2| + |p.2 - w.2| := by
      rw [abs_sub_comm p.2 z.2]; exact abs_sub_le z.2 p.2 w.2
    push_cast at hpz hpw ⊢
    linarith
  have hwz : |w.1 - z.1| + |w.2 - z.2| ≤ ((16 * R : ℕ) : ℤ) := by
    rw [abs_sub_comm w.1, abs_sub_comm w.2]; exact hzw
  let r : LatticeSite → LatticeSite → Prop := fun a b =>
    a ∈ Z ∪ W ∧ b ∈ Z ∪ W ∧ |a.1 - b.1| + |a.2 - b.2| ≤ ((16 * R : ℕ) : ℤ)
  have hZ : ∀ u ∈ Z, ∀ v ∈ Z, Relation.ReflTransGen r u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b hab => ⟨Finset.mem_union_left _ hab.1,
      Finset.mem_union_left _ hab.2.1, hab.2.2⟩) _ _ (h3 u hu v hv)
  have hW : ∀ u ∈ W, ∀ v ∈ W, Relation.ReflTransGen r u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b hab => ⟨Finset.mem_union_right _ hab.1,
      Finset.mem_union_right _ hab.2.1, hab.2.2⟩) _ _ (k3 u hu v hv)
  have hzr : r z w := ⟨Finset.mem_union_left _ hz, Finset.mem_union_right _ hw, hzw⟩
  have hwr : r w z := ⟨Finset.mem_union_right _ hw, Finset.mem_union_left _ hz, hwz⟩
  refine ⟨Z ∪ W, (Finset.card_union_le _ _).trans (Nat.add_le_add h1 k1), fun x hx => ?_, fun u hu v hv => ?_⟩
  · rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨c, hc, hd⟩ := h2 x h
      exact ⟨c, Finset.mem_union_left _ hc, hd⟩
    · obtain ⟨c, hc, hd⟩ := k2 x h
      exact ⟨c, Finset.mem_union_right _ hc, hd⟩
  · rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp hv with h' | h'
    · exact hZ u h v h'
    · exact ((hZ u h z hz).tail hzr).trans (hW w hw v h')
    · exact ((hW u h w hw).tail hwr).trans (hZ z hz v h')
    · exact hW u h v h'

/-- Image of a record under a map that does not increase distances. -/
lemma LatRecord.image {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s)
    (f : LatticeSite → LatticeSite)
    (hf : ∀ a b : LatticeSite, |(f a).1 - (f b).1| + |(f a).2 - (f b).2| ≤ |a.1 - b.1| + |a.2 - b.2|) :
    LatRecord R (X.image f) s := by
  classical
  obtain ⟨Z, h1, h2, h3⟩ := hX
  refine ⟨Z.image f, Finset.card_image_le.trans h1, fun x hx => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hd⟩ := h2 a ha
    exact ⟨f z, Finset.mem_image_of_mem f hz, (hf a z).trans hd⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (h3 a ha b hb).lift f fun c d hcd =>
      ⟨Finset.mem_image_of_mem f hcd.1, Finset.mem_image_of_mem f hcd.2.1, (hf c d).trans hcd.2.2⟩

lemma squareSym_dist (g : Fin 8) (a b : LatticeSite) :
    |(squareSym g a).1 - (squareSym g b).1| + |(squareSym g a).2 - (squareSym g b).2| =
      |a.1 - b.1| + |a.2 - b.2| := by
  have h1 : |-a.1 - -b.1| = |a.1 - b.1| := by rw [← abs_neg]; congr 1; ring
  have h2 : |-a.2 - -b.2| = |a.2 - b.2| := by rw [← abs_neg]; congr 1; ring
  fin_cases g <;> simp only [squareSym, h1, h2] <;> ring

lemma LatRecord.image_squareSym {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s) (g : Fin 8) :
    LatRecord R (X.image (squareSym g)) s :=
  hX.image _ fun a b => (squareSym_dist g a b).le

lemma LatRecord.translate {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s) (c : LatticeSite) :
    LatRecord R (X.image fun x => (x.1 + c.1, x.2 + c.2)) s :=
  hX.image _ fun a b => by simp

/-- Two points of a set with a record of load `s` have distance at most `16 R s`. -/
lemma LatRecord.dist_le {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s) {x y : LatticeSite}
    (hx : x ∈ X) (hy : y ∈ X) : |x.1 - y.1| + |x.2 - y.2| ≤ ((16 * R * s : ℕ) : ℤ) := by
  obtain ⟨Z, h1, h2, h3⟩ := hX
  obtain ⟨z, hz, hxz⟩ := h2 x hx
  obtain ⟨w, hw, hyw⟩ := h2 y hy
  have hc := (dist_le_of_chain latDistNat (fun a => by simp [latDistNat]) latDistNat_symm
    (fun a b c => latDistNat_triangle a b c) Z (16 * R) hz
    (Relation.ReflTransGen.mono (fun a b hab => ⟨hab.1, hab.2.1, (latDistNat_le_iff a b _).mp hab.2.2⟩)
      _ _ (h3 z hz w hw))).2
  rw [latDistNat_le_iff] at hxz hyw ⊢
  have hpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨z, hz⟩
  have e1 := latDistNat_triangle x z y
  have e2 := latDistNat_triangle z w y
  rw [latDistNat_symm w y] at e2
  have e3 : 16 * R * (Z.card - 1) + 16 * R = 16 * R * Z.card := by
    obtain ⟨k, hk⟩ : ∃ k, Z.card = k + 1 := ⟨Z.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]; ring
  have e4 : 16 * R * Z.card ≤ 16 * R * s := Nat.mul_le_mul_left _ h1
  omega

/-- A set with a record of load `s` has at most `s (16 R + 1)²` sites. -/
lemma LatRecord.card_le {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s) :
    X.card ≤ s * (16 * R + 1) ^ 2 := by
  classical
  obtain ⟨Z, h1, h2, -⟩ := hX
  let box : LatticeSite → Finset LatticeSite := fun z =>
    Finset.Icc (z.1 - 8 * R) (z.1 + 8 * R) ×ˢ Finset.Icc (z.2 - 8 * R) (z.2 + 8 * R)
  have hsub : X ⊆ Z.biUnion box := fun x hx => by
    obtain ⟨z, hz, hd⟩ := h2 x hx
    push_cast at hd
    have a1 := abs_nonneg (x.1 - z.1)
    have a2 := abs_nonneg (x.2 - z.2)
    obtain ⟨b1, b2⟩ := abs_le.mp (show |x.1 - z.1| ≤ 8 * R by linarith)
    obtain ⟨b3, b4⟩ := abs_le.mp (show |x.2 - z.2| ≤ 8 * R by linarith)
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩, Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩⟩⟩
  have hbox : ∀ z, (box z).card = (16 * R + 1) ^ 2 := fun z => by
    have e : ∀ a : ℤ, (Finset.Icc (a - 8 * R) (a + 8 * R)).card = 16 * R + 1 := fun a => by
      rw [Int.card_Icc]; omega
    simp only [box, Finset.card_product, e]; ring
  calc X.card ≤ (Z.biUnion box).card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ Z, (box z).card := Finset.card_biUnion_le
    _ = Z.card * (16 * R + 1) ^ 2 := by simp [hbox]
    _ ≤ s * (16 * R + 1) ^ 2 := Nat.mul_le_mul_right _ h1

/-! ### 2. Records on the torus -/

lemma TorusRecord.mono {n R : ℕ} {X Y : Finset (TorusSite n)} {s s' : ℕ} (h : TorusRecord n R X s)
    (hY : Y ⊆ X) (hs : s ≤ s') : TorusRecord n R Y s' := by
  obtain ⟨Z, h1, h2, h3⟩ := h
  exact ⟨Z, h1.trans hs, fun x hx => h2 x (hY hx), h3⟩

/-- A set inside one ball of radius `8 R` has a record of load `1`. -/
lemma torusRecord_of_ball {n R : ℕ} {X : Finset (TorusSite n)} (z : TorusSite n)
    (h : ∀ x ∈ X, torusSiteDist n x z ≤ 8 * R) : TorusRecord n R X 1 := by
  refine ⟨{z}, by simp, fun x hx => ⟨z, by simp, h x hx⟩, fun u hu v hv => ?_⟩
  rw [Finset.mem_singleton] at hu hv
  rw [hu, hv]

/-- If two sets meet, the loads of their records add. -/
lemma TorusRecord.union {n R : ℕ} [NeZero n] {X Y : Finset (TorusSite n)} {s s' : ℕ}
    (hX : TorusRecord n R X s) (hY : TorusRecord n R Y s') {p : TorusSite n} (hpX : p ∈ X) (hpY : p ∈ Y) :
    TorusRecord n R (X ∪ Y) (s + s') := by
  classical
  obtain ⟨Z, h1, h2, h3⟩ := hX
  obtain ⟨W, k1, k2, k3⟩ := hY
  obtain ⟨z, hz, hpz⟩ := h2 p hpX
  obtain ⟨w, hw, hpw⟩ := k2 p hpY
  have hzw : torusSiteDist n z w ≤ 16 * R := by
    have h := torusSiteDist_triangle n z p w
    rw [torusSiteDist_symm n z p] at h
    omega
  let r : TorusSite n → TorusSite n → Prop := fun a b =>
    a ∈ Z ∪ W ∧ b ∈ Z ∪ W ∧ torusSiteDist n a b ≤ 16 * R
  have hZ : ∀ u ∈ Z, ∀ v ∈ Z, Relation.ReflTransGen r u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b hab => ⟨Finset.mem_union_left _ hab.1,
      Finset.mem_union_left _ hab.2.1, hab.2.2⟩) _ _ (h3 u hu v hv)
  have hW : ∀ u ∈ W, ∀ v ∈ W, Relation.ReflTransGen r u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b hab => ⟨Finset.mem_union_right _ hab.1,
      Finset.mem_union_right _ hab.2.1, hab.2.2⟩) _ _ (k3 u hu v hv)
  have hzr : r z w := ⟨Finset.mem_union_left _ hz, Finset.mem_union_right _ hw, hzw⟩
  have hwr : r w z := ⟨Finset.mem_union_right _ hw, Finset.mem_union_left _ hz,
    (torusSiteDist_symm n w z).trans_le hzw⟩
  refine ⟨Z ∪ W, (Finset.card_union_le _ _).trans (Nat.add_le_add h1 k1), fun x hx => ?_, fun u hu v hv => ?_⟩
  · rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨c, hc, hd⟩ := h2 x h
      exact ⟨c, Finset.mem_union_left _ hc, hd⟩
    · obtain ⟨c, hc, hd⟩ := k2 x h
      exact ⟨c, Finset.mem_union_right _ hc, hd⟩
  · rcases Finset.mem_union.mp hu with h | h <;> rcases Finset.mem_union.mp hv with h' | h'
    · exact hZ u h v h'
    · exact ((hZ u h z hz).tail hzr).trans (hW w hw v h')
    · exact ((hW u h w hw).tail hwr).trans (hZ z hz v h')
    · exact hW u h v h'

/-- Two points of a set with a record of load `s` have distance at most `16 R s`. -/
lemma TorusRecord.dist_le {n R : ℕ} [NeZero n] {X : Finset (TorusSite n)} {s : ℕ} (hX : TorusRecord n R X s)
    {x y : TorusSite n} (hx : x ∈ X) (hy : y ∈ X) : torusSiteDist n x y ≤ 16 * R * s := by
  obtain ⟨Z, h1, h2, h3⟩ := hX
  obtain ⟨z, hz, hxz⟩ := h2 x hx
  obtain ⟨w, hw, hyw⟩ := h2 y hy
  have hc := (dist_le_of_chain (torusSiteDist n) (torusSiteDist_self n) (torusSiteDist_symm n)
    (torusSiteDist_triangle n) Z (16 * R) hz (h3 z hz w hw)).2
  have hpos : 1 ≤ Z.card := Finset.card_pos.mpr ⟨z, hz⟩
  have e1 := torusSiteDist_triangle n x z y
  have e2 := torusSiteDist_triangle n z w y
  rw [torusSiteDist_symm n w y] at e2
  have e3 : 16 * R * (Z.card - 1) + 16 * R = 16 * R * Z.card := by
    obtain ⟨k, hk⟩ : ∃ k, Z.card = k + 1 := ⟨Z.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]; ring
  have e4 : 16 * R * Z.card ≤ 16 * R * s := Nat.mul_le_mul_left _ h1
  omega

/-- A set with a record of load `s` has at most `s (16 R + 1)²` sites. -/
lemma TorusRecord.card_le {n R : ℕ} [NeZero n] {X : Finset (TorusSite n)} {s : ℕ} (hX : TorusRecord n R X s) :
    X.card ≤ s * (16 * R + 1) ^ 2 := by
  classical
  obtain ⟨Z, h1, h2, -⟩ := hX
  let ball : TorusSite n → Finset (TorusSite n) := fun z =>
    Finset.univ.filter fun y => torusSiteDist n z y ≤ 8 * R
  have hsub : X ⊆ Z.biUnion ball := fun x hx => by
    obtain ⟨z, hz, hd⟩ := h2 x hx
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (torusSiteDist_symm n z x).trans_le hd⟩⟩
  have hball : ∀ z ∈ Z, (ball z).card ≤ (16 * R + 1) ^ 2 := fun z _ => by
    have h := torusSiteDist_ball_card_le n z (8 * R)
    rwa [show 2 * (8 * R) + 1 = 16 * R + 1 by ring] at h
  calc X.card ≤ (Z.biUnion ball).card := Finset.card_le_card hsub
    _ ≤ Z.card * (16 * R + 1) ^ 2 := Finset.card_biUnion_le_card_mul _ _ _ hball
    _ ≤ s * (16 * R + 1) ^ 2 := Nat.mul_le_mul_right _ h1

lemma zmodDist_intCast_le {n : ℕ} [NeZero n] (o : ZMod n) (a b : ℤ) :
    zmodDist n (o + (a : ZMod n)) (o + (b : ZMod n)) ≤ (a - b).natAbs := by
  have key : ∀ k : ℕ, ((k : ℕ) : ZMod n).val ≤ k := fun k => by
    rw [ZMod.val_natCast]; exact Nat.mod_le _ _
  unfold zmodDist
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  rcases le_total b a with h | h
  · refine (min_le_left _ _).trans ?_
    have e : ((a : ZMod n) - (b : ZMod n)) = (((a - b).natAbs : ℕ) : ZMod n) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
    rw [e]; exact key _
  · refine (min_le_right _ _).trans ?_
    have e : ((b : ZMod n) - (a : ZMod n)) = (((a - b).natAbs : ℕ) : ZMod n) := by
      rw [← Int.cast_natCast, show ((a - b).natAbs : ℤ) = b - a by omega]; push_cast; ring
    rw [e]; exact key _

lemma torusSiteDist_proj_le {n : ℕ} [NeZero n] (o : TorusSite n) (a b : LatticeSite) :
    torusSiteDist n (o + projTorus n a) (o + projTorus n b) ≤ latDistNat a b :=
  Nat.add_le_add (zmodDist_intCast_le o.1 a.1 b.1) (zmodDist_intCast_le o.2 a.2 b.2)

/-- The image of a support on the torus keeps its record. -/
lemma LatRecord.image_torus {n R : ℕ} [NeZero n] {X : Finset LatticeSite} {s : ℕ} (hX : LatRecord R X s)
    (o : TorusSite n) : TorusRecord n R (X.image fun x => o + projTorus n x) s := by
  classical
  obtain ⟨Z, h1, h2, h3⟩ := hX
  let f : LatticeSite → TorusSite n := fun x => o + projTorus n x
  have hf : ∀ a b : LatticeSite, torusSiteDist n (f a) (f b) ≤ latDistNat a b := torusSiteDist_proj_le o
  refine ⟨Z.image f, Finset.card_image_le.trans h1, fun x hx => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, hd⟩ := h2 a ha
    exact ⟨f z, Finset.mem_image_of_mem f hz, (hf a z).trans ((latDistNat_le_iff a z _).mp hd)⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact (h3 a ha b hb).lift f fun c d hcd => ⟨Finset.mem_image_of_mem f hcd.1,
      Finset.mem_image_of_mem f hcd.2.1, (hf c d).trans ((latDistNat_le_iff c d _).mp hcd.2.2)⟩

end PCMMassGap
