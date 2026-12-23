-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeStep30B
public import PCMMassGap.Proofs.SectionThreeRecord30B
import Mathlib

/-!
# Section 3, the cover: placing sets of `ℤ²` on the torus

A finite set of `ℤ²` is small at period `m` if its diameter is at most `m / 4`. The placement
`x ↦ o + x mod m` is injective on small sets, respects bonds and masks, and every small set of the torus
is the placement of exactly one small set that contains the origin.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

/-- Placement of `ℤ²` on the torus with the origin at `o`. -/
def torMap {m : ℕ} (o : TorusSite m) (x : LatticeSite) : TorusSite m := o + projTorus m x

/-- Placement of bonds. -/
def torBond {m : ℕ} (o : TorusSite m) (e : LatticeBond) : TorusBond m := (o + projTorus m e.1, e.2)

/-- Translation by `a`. -/
def latTr (a x : LatticeSite) : LatticeSite := (a.1 + x.1, a.2 + x.2)

/-- Translation of bonds. -/
def bondTr (a : LatticeSite) (e : LatticeBond) : LatticeBond := (latTr a e.1, e.2)

/-- Inverse translation. -/
def latNeg (a : LatticeSite) : LatticeSite := (-a.1, -a.2)

/-- Every bond of `D` has both ends in `S`. -/
def BondsIn (D : Finset LatticeBond) (S : Finset LatticeSite) : Prop :=
  ∀ e ∈ D, e.1 ∈ S ∧ latBondTip e ∈ S

/-- Every bond of `D` has both ends in `S`, on the torus. -/
def TorBondsIn {m : ℕ} (D : Finset (TorusBond m)) (S : Finset (TorusSite m)) : Prop :=
  ∀ e ∈ D, bondEnd1 e ∈ S ∧ bondEnd2 e ∈ S

/-- Diameter at most `m / 4`. -/
def LatSmall (m : ℕ) (S : Finset LatticeSite) : Prop := ∀ x ∈ S, ∀ y ∈ S, 4 * latDistNat x y ≤ m

/-- Diameter at most `m / 4` on the torus. -/
def TorSmall (m : ℕ) (S : Finset (TorusSite m)) : Prop := ∀ x ∈ S, ∀ y ∈ S, 4 * torusSiteDist m x y ≤ m

/-! ### 1. Translations -/

lemma latTr_neg (a x : LatticeSite) : latTr a (latTr (latNeg a) x) = x := by
  ext <;> simp [latTr, latNeg]

lemma latTr_neg' (a x : LatticeSite) : latTr (latNeg a) (latTr a x) = x := by
  ext <;> simp [latTr, latNeg]

lemma latTr_injective (a : LatticeSite) : Function.Injective (latTr a) := fun x y h => by
  rw [← latTr_neg' a x, h, latTr_neg']

lemma bondTr_neg (a : LatticeSite) (e : LatticeBond) : bondTr a (bondTr (latNeg a) e) = e := by
  unfold bondTr; rw [latTr_neg]

lemma bondTr_neg' (a : LatticeSite) (e : LatticeBond) : bondTr (latNeg a) (bondTr a e) = e := by
  unfold bondTr; rw [latTr_neg']

lemma bondTr_injective (a : LatticeSite) : Function.Injective (bondTr a) := fun x y h => by
  rw [← bondTr_neg' a x, h, bondTr_neg']

lemma latBondTip_tr (a : LatticeSite) (e : LatticeBond) : latBondTip (bondTr a e) = latTr a (latBondTip e) := by
  unfold latBondTip bondTr latTr
  split_ifs <;> ext <;> simp <;> ring

lemma latTr_self_neg (a : LatticeSite) : latTr (latNeg a) a = (0, 0) := by ext <;> simp [latTr, latNeg]

lemma latDistNat_tr (a x y : LatticeSite) : latDistNat (latTr a x) (latTr a y) = latDistNat x y := by
  unfold latDistNat latTr; congr 2 <;> ring

lemma latTr_zero (a : LatticeSite) : latTr a (0, 0) = a := by ext <;> simp [latTr]

lemma projTorus_tr (m : ℕ) (a x : LatticeSite) : projTorus m (latTr a x) = projTorus m a + projTorus m x := by
  unfold projTorus latTr; ext <;> simp

lemma torMap_tr {m : ℕ} (o : TorusSite m) (a x : LatticeSite) :
    torMap (torMap o a) x = torMap o (latTr a x) := by
  unfold torMap; rw [projTorus_tr, add_assoc]

lemma torBond_tr {m : ℕ} (o : TorusSite m) (a : LatticeSite) (e : LatticeBond) :
    torBond (torMap o a) e = torBond o (bondTr a e) := by
  unfold torBond bondTr; rw [projTorus_tr]; unfold torMap; rw [add_assoc]

lemma torMap_zero {m : ℕ} (o : TorusSite m) : torMap o (0, 0) = o := by
  unfold torMap projTorus; ext <;> simp

lemma anchoredCfg_torMap {M : PCMGroupRep} {m : ℕ} (V : TorusConfig M m) (o : TorusSite m)
    (a : LatticeSite) : anchoredCfg V (torMap o a) = fun x => anchoredCfg V o (latTr a x) := by
  funext x
  exact congrArg V (torMap_tr o a x)

/-! ### 2. Injectivity -/

lemma projTorus_inj {m : ℕ} {x y : LatticeSite} (h : projTorus m x = projTorus m y)
    (hd : latDistNat x y < m) : x = y := by
  have key : ∀ a b : ℤ, ((a : ℤ) : ZMod m) = (b : ZMod m) → (a - b).natAbs < m → a = b := by
    intro a b hab hlt
    have h1 : (m : ℤ) ∣ a - b := by
      have h2 := (ZMod.intCast_eq_intCast_iff_dvd_sub b a m).mp hab.symm
      exact h2
    have h3 : a - b = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast hlt)
    linarith
  unfold latDistNat at hd
  exact Prod.ext (key _ _ (congrArg Prod.fst h) (by omega)) (key _ _ (congrArg Prod.snd h) (by omega))

lemma torMap_inj {m : ℕ} (o : TorusSite m) {x y : LatticeSite} (h : torMap o x = torMap o y)
    (hd : latDistNat x y < m) : x = y := projTorus_inj (add_left_cancel h) hd

lemma LatSmall.injOn {m : ℕ} [NeZero m] {S : Finset LatticeSite} (hS : LatSmall m S) (o : TorusSite m) :
    Set.InjOn (torMap o) ↑S := fun x hx y hy h => torMap_inj o h (by
  have h1 := hS x hx y hy
  have h2 : 0 < m := NeZero.pos m
  omega)

lemma LatSmall.injOn_bond {m : ℕ} [NeZero m] {S : Finset LatticeSite} (hS : LatSmall m S)
    (o : TorusSite m) {D : Finset LatticeBond} (hD : BondsIn D S) : Set.InjOn (torBond o) ↑D := by
  intro e he f hf h
  have h1 : (torBond o e).2 = (torBond o f).2 := by rw [h]
  have h2 : (torBond o e).1 = (torBond o f).1 := by rw [h]
  exact Prod.ext (hS.injOn o (hD e he).1 (hD f hf).1 h2) h1

lemma LatSmall.mono {m : ℕ} {S S' : Finset LatticeSite} (hS : LatSmall m S) (h : S' ⊆ S) :
    LatSmall m S' := fun x hx y hy => hS x (h hx) y (h hy)

lemma TorSmall.mono {m : ℕ} {S S' : Finset (TorusSite m)} (hS : TorSmall m S) (h : S' ⊆ S) :
    TorSmall m S' := fun x hx y hy => hS x (h hx) y (h hy)

lemma latSmall_of_record {m R s : ℕ} {S : Finset LatticeSite} (hs : IsShort m R s)
    (hS : LatRecord R S s) : LatSmall m S := fun x hx y hy => by
  have h1 := (latDistNat_le_iff x y _).mp (hS.dist_le hx hy)
  unfold IsShort at hs
  have h2 : 64 * s * R = 4 * (16 * R * s) := by ring
  omega

lemma torSmall_of_record {m R s : ℕ} [NeZero m] {S : Finset (TorusSite m)} (hs : IsShort m R s)
    (hS : TorusRecord m R S s) : TorSmall m S := fun x hx y hy => by
  have h1 := hS.dist_le hx hy
  unfold IsShort at hs
  have h2 : 64 * s * R = 4 * (16 * R * s) := by ring
  omega

/-! ### 3. Lifts -/

lemma zmodDist_eq_of_near {m : ℕ} [NeZero m] (o : ZMod m) (a b : ℤ) (h : 2 * (a - b).natAbs ≤ m) :
    zmodDist m (o + (a : ZMod m)) (o + (b : ZMod m)) = (a - b).natAbs := by
  refine le_antisymm (zmodDist_intCast_le o a b) ?_
  have hm : 0 < m := NeZero.pos m
  have key : ∀ k : ℕ, 2 * k ≤ m → k ≤ ((k : ℕ) : ZMod m).val ∧ k ≤ (-((k : ℕ) : ZMod m)).val := by
    intro k hk
    have h1 : ((k : ℕ) : ZMod m).val = k := ZMod.val_natCast_of_lt (by omega)
    refine ⟨h1.ge, ?_⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · omega
    · have hne : ((k : ℕ) : ZMod m) ≠ 0 := fun h => by
        rw [h, ZMod.val_zero] at h1; omega
      have : NeZero ((k : ℕ) : ZMod m) := ⟨hne⟩
      rw [ZMod.val_neg_of_ne_zero, h1]; omega
  obtain ⟨k1, k2⟩ := key _ h
  unfold zmodDist
  rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]
  rcases le_total b a with hab | hab
  · have e : ((a : ZMod m) - (b : ZMod m)) = (((a - b).natAbs : ℕ) : ZMod m) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]; push_cast; ring
    have e' : ((b : ZMod m) - (a : ZMod m)) = -(((a - b).natAbs : ℕ) : ZMod m) := by rw [← e]; ring
    rw [e, e']; exact le_min k1 k2
  · have e : ((b : ZMod m) - (a : ZMod m)) = (((a - b).natAbs : ℕ) : ZMod m) := by
      rw [← Int.cast_natCast, show ((a - b).natAbs : ℤ) = b - a by omega]; push_cast; ring
    have e' : ((a : ZMod m) - (b : ZMod m)) = -(((a - b).natAbs : ℕ) : ZMod m) := by rw [← e]; ring
    rw [e, e']; exact le_min k2 k1

lemma torusSiteDist_torMap {m : ℕ} [NeZero m] (o : TorusSite m) (x y : LatticeSite)
    (h : 2 * latDistNat x y ≤ m) : torusSiteDist m (torMap o x) (torMap o y) = latDistNat x y := by
  unfold latDistNat at h ⊢
  exact congrArg₂ (· + ·) (zmodDist_eq_of_near o.1 x.1 y.1 (by omega))
    (zmodDist_eq_of_near o.2 x.2 y.2 (by omega))

lemma exists_zmod_lift {m : ℕ} [NeZero m] (o x : ZMod m) :
    ∃ a : ℤ, o + (a : ZMod m) = x ∧ a.natAbs = zmodDist m o x := by
  unfold zmodDist
  rcases le_total (o - x).val (x - o).val with h | h
  · refine ⟨-((o - x).val : ℤ), ?_, ?_⟩
    · push_cast; rw [ZMod.natCast_zmod_val]; ring
    · rw [min_eq_left h, Int.natAbs_neg, Int.natAbs_natCast]
  · refine ⟨((x - o).val : ℤ), ?_, ?_⟩
    · push_cast; rw [ZMod.natCast_zmod_val]; ring
    · rw [min_eq_right h, Int.natAbs_natCast]

/-- Every site of the torus is the placement of a site at the same distance from the origin. -/
lemma exists_torMap_eq {m : ℕ} [NeZero m] (o x : TorusSite m) :
    ∃ y : LatticeSite, torMap o y = x ∧ latDistNat y (0, 0) = torusSiteDist m o x := by
  obtain ⟨a, ha, ha'⟩ := exists_zmod_lift o.1 x.1
  obtain ⟨b, hb, hb'⟩ := exists_zmod_lift o.2 x.2
  refine ⟨(a, b), Prod.ext ha hb, ?_⟩
  unfold latDistNat torusSiteDist
  simp only [sub_zero]
  rw [ha', hb']

/-- The sites of the ball of radius `m / 4` that are placed in `S`. -/
noncomputable def liftSet {m : ℕ} (o : TorusSite m) (S : Finset (TorusSite m)) : Finset LatticeSite :=
  (latticeBall (m / 4)).filter fun x => torMap o x ∈ S

/-- The bonds inside `liftSet` that are placed in `D`. -/
noncomputable def liftBonds {m : ℕ} (o : TorusSite m) (S : Finset (TorusSite m))
    (D : Finset (TorusBond m)) : Finset LatticeBond :=
  (liftSet o S ×ˢ (Finset.univ : Finset Bool)).filter
    fun e => latBondTip e ∈ liftSet o S ∧ torBond o e ∈ D

lemma mem_latticeBall_div (m : ℕ) (x : LatticeSite) :
    x ∈ latticeBall (m / 4) ↔ 4 * latDistNat x (0, 0) ≤ m := by
  rw [mem_latticeBall_iff]
  have h := latDistNat_cast x (0, 0)
  simp only [sub_zero] at h
  rw [← h]
  constructor
  · intro h1
    have h2 : latDistNat x (0, 0) ≤ m / 4 := by exact_mod_cast h1
    omega
  · intro h1
    exact_mod_cast (show latDistNat x (0, 0) ≤ m / 4 by omega)

lemma mem_liftSet {m : ℕ} {o : TorusSite m} {S : Finset (TorusSite m)} {x : LatticeSite} :
    x ∈ liftSet o S ↔ 4 * latDistNat x (0, 0) ≤ m ∧ torMap o x ∈ S := by
  unfold liftSet; rw [Finset.mem_filter, mem_latticeBall_div]

lemma mem_liftBonds {m : ℕ} {o : TorusSite m} {S : Finset (TorusSite m)} {D : Finset (TorusBond m)}
    {e : LatticeBond} : e ∈ liftBonds o S D ↔
      e.1 ∈ liftSet o S ∧ latBondTip e ∈ liftSet o S ∧ torBond o e ∈ D := by
  unfold liftBonds; simp [Finset.mem_filter, Finset.mem_product]

lemma liftBonds_in {m : ℕ} (o : TorusSite m) (S : Finset (TorusSite m)) (D : Finset (TorusBond m)) :
    BondsIn (liftBonds o S D) (liftSet o S) := fun _ he =>
  ⟨(mem_liftBonds.mp he).1, (mem_liftBonds.mp he).2.1⟩

lemma torMap_tip {m : ℕ} (o : TorusSite m) (e : LatticeBond) :
    torMap o (latBondTip e) = bondEnd2 (torBond o e) := by
  unfold torMap latBondTip bondEnd2 torBond projTorus stepX stepY
  split_ifs <;> ext <;> simp <;> ring

/-- A small set that contains the origin is the lift of its placement. -/
lemma liftSet_image {m : ℕ} [NeZero m] (o : TorusSite m) {S : Finset LatticeSite} (hS : LatSmall m S)
    (h0 : ((0, 0) : LatticeSite) ∈ S) : liftSet o (S.image (torMap o)) = S := by
  have hm : 0 < m := NeZero.pos m
  ext x
  rw [mem_liftSet]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h2
    have h3 := hS y hy _ h0
    have h4 := latDistNat_triangle y (0, 0) x
    rw [latDistNat_symm (0, 0) x] at h4
    rwa [torMap_inj o hxy (by omega)] at hy
  · exact fun hx => ⟨hS x hx _ h0, Finset.mem_image_of_mem _ hx⟩

lemma liftBonds_image {m : ℕ} [NeZero m] (o : TorusSite m) {S : Finset LatticeSite} (hS : LatSmall m S)
    (h0 : ((0, 0) : LatticeSite) ∈ S) {D : Finset LatticeBond} (hD : BondsIn D S) :
    liftBonds o (S.image (torMap o)) (D.image (torBond o)) = D := by
  ext e
  rw [mem_liftBonds, liftSet_image o hS h0]
  constructor
  · rintro ⟨h1, -, h3⟩
    obtain ⟨f, hf, hef⟩ := Finset.mem_image.mp h3
    have h5 : (torBond o f).2 = (torBond o e).2 := by rw [hef]
    have h6 : (torBond o f).1 = (torBond o e).1 := by rw [hef]
    have h4 : f = e := Prod.ext (hS.injOn o (hD f hf).1 h1 h6) h5
    exact h4 ▸ hf
  · exact fun he => ⟨(hD e he).1, (hD e he).2, Finset.mem_image_of_mem _ he⟩

/-- A small set of the torus is the placement of its lift, seen from each of its sites. -/
lemma image_liftSet {m : ℕ} [NeZero m] {S : Finset (TorusSite m)} (hS : TorSmall m S) {o : TorusSite m}
    (ho : o ∈ S) : (liftSet o S).image (torMap o) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_liftSet.mp hy).2
  · intro hx
    obtain ⟨y, hy, hd⟩ := exists_torMap_eq o x
    exact Finset.mem_image.mpr ⟨y, mem_liftSet.mpr ⟨by rw [hd]; exact hS o ho x hx, hy ▸ hx⟩, hy⟩

lemma zero_mem_liftSet {m : ℕ} {S : Finset (TorusSite m)} {o : TorusSite m} (ho : o ∈ S) :
    ((0, 0) : LatticeSite) ∈ liftSet o S :=
  mem_liftSet.mpr ⟨by simp [latDistNat], by rwa [torMap_zero]⟩

/-- The lift of a small set of the torus is small. -/
lemma latSmall_liftSet {m : ℕ} [NeZero m] {S : Finset (TorusSite m)} (hS : TorSmall m S)
    (o : TorusSite m) : LatSmall m (liftSet o S) := by
  intro x hx y hy
  obtain ⟨h1, h2⟩ := mem_liftSet.mp hx
  obtain ⟨h3, h4⟩ := mem_liftSet.mp hy
  have h5 := latDistNat_triangle x (0, 0) y
  rw [latDistNat_symm (0, 0) y] at h5
  rw [← torusSiteDist_torMap o x y (by omega)]
  exact hS _ h2 _ h4

/-- Bonds inside the placement of a small set come from bonds inside the set. -/
lemma exists_bond_lift {m : ℕ} (hm : 4 ≤ m) (o : TorusSite m) {S : Finset LatticeSite}
    (hS : LatSmall m S) {e : TorusBond m} (h1 : bondEnd1 e ∈ S.image (torMap o))
    (h2 : bondEnd2 e ∈ S.image (torMap o)) :
    ∃ f : LatticeBond, f.1 ∈ S ∧ latBondTip f ∈ S ∧ torBond o f = e := by
  obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h1
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp h2
  have h3 : torBond o (x, e.2) = e := Prod.ext hx' rfl
  have h4 : latBondTip (x, e.2) = y := by
    refine torMap_inj o ?_ ?_
    · rw [torMap_tip, h3, hy']
    · have h5 := latDistNat_triangle (latBondTip (x, e.2)) x y
      have h6 : latDistNat (latBondTip (x, e.2)) x = 1 := by
        unfold latBondTip latDistNat; split_ifs <;> simp
      have h7 := hS x hx y hy
      omega
  exact ⟨(x, e.2), hx, h4 ▸ hy, h3⟩

lemma image_liftBonds {m : ℕ} [NeZero m] (hm : 4 ≤ m) {S : Finset (TorusSite m)} (hS : TorSmall m S)
    {o : TorusSite m} (ho : o ∈ S) {D : Finset (TorusBond m)} (hD : TorBondsIn D S) :
    (liftBonds o S D).image (torBond o) = D := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    exact (mem_liftBonds.mp hf).2.2
  · intro he
    obtain ⟨h1, h2⟩ := hD e he
    rw [← image_liftSet hS ho] at h1 h2
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_bond_lift hm o (latSmall_liftSet hS o) h1 h2
    exact Finset.mem_image.mpr ⟨f, mem_liftBonds.mpr ⟨hf1, hf2, hf3 ▸ he⟩, hf3⟩

/-! ### 4. Chords and masks -/

lemma torusBondChord_torBond {M : PCMGroupRep} {m : ℕ} [NeZero m] (V : TorusConfig M m)
    (o : TorusSite m) (e : LatticeBond) :
    torusBondChord M m V (torBond o e) = latBondChord M (anchoredCfg V o) e := by
  have h := torMap_tip o e
  unfold torusBondChord torusEdgeChord latBondChord
  change M.chordDist (V (torBond o e).1) (V (bondEnd2 (torBond o e))) = _
  rw [← h]; rfl

lemma goodOn_iff_torus {M : PCMGroupRep} {m : ℕ} [NeZero m] (hm : 4 ≤ m) (t : ℝ) (V : TorusConfig M m)
    (o : TorusSite m) {S : Finset LatticeSite} (hS : LatSmall m S) :
    GoodOnTorus M m t (S.image (torMap o)) V ↔ GoodOn M t S (anchoredCfg V o) := by
  constructor
  · intro h e h1 h2
    rw [← torusBondChord_torBond]
    exact h _ (Finset.mem_image_of_mem _ h1) (by rw [← torMap_tip]; exact Finset.mem_image_of_mem _ h2)
  · intro h e h1 h2
    obtain ⟨f, hf1, hf2, rfl⟩ := exists_bond_lift hm o hS h1 h2
    rw [torusBondChord_torBond]
    exact h f hf1 hf2

lemma smallOn_of_torus {M : PCMGroupRep} {m : ℕ} [NeZero m] (t : ℝ) (V : TorusConfig M m)
    (o : TorusSite m) {S : Finset LatticeSite} (h : SmallOnTorus M m t (S.image (torMap o)) V) :
    SmallOn M t S (anchoredCfg V o) := by
  intro e h1 h2
  rw [← torusBondChord_torBond]
  exact h _ (Finset.mem_image_of_mem _ h1) (by rw [← torMap_tip]; exact Finset.mem_image_of_mem _ h2)

/-- If no bond of `Bad` lies inside `X`, the set `X` is good. -/
lemma goodOnTorus_of_no_bad {M : PCMGroupRep} {m : ℕ} [NeZero m] (t : ℝ) (V : TorusConfig M m)
    {X : Finset (TorusSite m)} (h : ∀ e ∈ badBonds M m t V, bondEnd1 e ∉ X) :
    GoodOnTorus M m t X V := by
  intro e h1 _
  by_contra h2
  exact h e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp h2⟩) h1

/-- The placement of a connected set is connected. -/
lemma torusConnected_image {m : ℕ} [NeZero m] (hm : 4 ≤ m) (o : TorusSite m) {S : Finset LatticeSite}
    (hS : LatConnected S) : TorusConnected m o (S.image (torMap o)) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := (hS y hy).lift (p := fun u v => u ∈ S.image (torMap o) ∧ v ∈ S.image (torMap o) ∧
    torusSiteDist m u v = 1) (torMap o) fun a b hab => ⟨Finset.mem_image_of_mem _ hab.1,
      Finset.mem_image_of_mem _ hab.2.1, by
        have h1 : latDistNat a b = 1 := by
          have h2 := latDistNat_cast a b
          rw [hab.2.2] at h2
          exact_mod_cast h2
        rw [torusSiteDist_torMap o a b (by omega), h1]⟩
  have h' : Relation.ReflTransGen (fun u v => u ∈ S.image (torMap o) ∧ v ∈ S.image (torMap o) ∧
    torusSiteDist m u v = 1) (torMap o (0, 0)) (torMap o y) := h
  rwa [torMap_zero] at h'

end PCMMassGap
