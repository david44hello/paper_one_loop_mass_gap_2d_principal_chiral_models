-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasLiftCov30B
import Mathlib

/-!
# Section 3, bounds of the parts: the weight of a component of bad bonds

`v1.tex` lines 1280-1286, `[SharpO4, Section 7.1]`. A component `D` of bad bonds and the ball around it give a
weight that depends only on the chords inside the ball and on distances of bonds. So it has the same form on every
torus and on `ℤ²`.

* `genW`: the weight for an abstract set of bonds, with its transport under a map of bonds (`genW_map`).
* `latW`, `layerW`: the weight on `ℤ²` and on the tori.
* `layer_bridge`: for a short load both agree.
-/

@[expose] public section

namespace PCMMassGap

namespace Bd

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep}

/-! ### 1. The weight for an abstract set of bonds -/

/-- The weight of the bad bonds `D` inside the set `E` of bonds, for the chords `c` and the bond distance `δ`: the
excess energy of the bad bonds, and the masked rows that they switch off. It is zero unless all bonds of `D`
are bad. -/
noncomputable def genW {B : Type*} (c0 d0 t Rs β : ℝ) (c : B → ℝ) (δ : B → B → ℕ) (E D : Finset B) : ℝ :=
  if ∀ f ∈ D, t < c f then
    Real.exp (-β * ((∑ f ∈ D, (c f ^ 2 / 2 - d0 * t * c f)) +
      ∑ e ∈ E.filter (fun e => c e ≤ t ∧ ∃ f ∈ D, t * Real.exp ((δ e f : ℝ) / Rs) < c f),
        (1 - c0) * c e ^ 2 / 2))
  else 0

/-- Transport of the weight under a map of bonds that is injective on `E`. -/
lemma genW_map {B B' : Type*} [DecidableEq B'] {c0 d0 t Rs β : ℝ} {c : B → ℝ} {c' : B' → ℝ} {δ : B → B → ℕ}
    {δ' : B' → B' → ℕ} {E D : Finset B} (φ : B → B') (hDE : D ⊆ E) (hφ : Set.InjOn φ ↑E)
    (hc : ∀ e ∈ E, c' (φ e) = c e) (hδ : ∀ e ∈ E, ∀ f ∈ D, δ' (φ e) (φ f) = δ e f) :
    genW c0 d0 t Rs β c' δ' (E.image φ) (D.image φ) = genW c0 d0 t Rs β c δ E D := by
  have hg : (∀ f ∈ D.image φ, t < c' f) ↔ ∀ f ∈ D, t < c f := by
    rw [Finset.forall_mem_image]
    exact forall₂_congr fun f hf => by rw [hc f (hDE hf)]
  have h1 : ∑ f ∈ D.image φ, (c' f ^ 2 / 2 - d0 * t * c' f) = ∑ f ∈ D, (c f ^ 2 / 2 - d0 * t * c f) := by
    rw [Finset.sum_image (hφ.mono (Finset.coe_subset.mpr hDE))]
    exact Finset.sum_congr rfl fun f hf => by rw [hc f (hDE hf)]
  have hp : ∀ e ∈ E, (c' (φ e) ≤ t ∧ ∃ f ∈ D.image φ, t * Real.exp ((δ' (φ e) f : ℝ) / Rs) < c' f) ↔
      (c e ≤ t ∧ ∃ f ∈ D, t * Real.exp ((δ e f : ℝ) / Rs) < c f) := fun e he => by
    rw [hc e he, Finset.exists_mem_image]
    refine and_congr_right fun _ => exists_congr fun f => and_congr_right fun hf => ?_
    rw [hδ e he f hf, hc f (hDE hf)]
  have h2 : ∑ e ∈ (E.image φ).filter (fun e => c' e ≤ t ∧ ∃ f ∈ D.image φ,
        t * Real.exp ((δ' e f : ℝ) / Rs) < c' f), (1 - c0) * c' e ^ 2 / 2 =
      ∑ e ∈ E.filter (fun e => c e ≤ t ∧ ∃ f ∈ D, t * Real.exp ((δ e f : ℝ) / Rs) < c f),
        (1 - c0) * c e ^ 2 / 2 := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_image hφ]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases h : c e ≤ t ∧ ∃ f ∈ D, t * Real.exp ((δ e f : ℝ) / Rs) < c f
    · rw [ite_eq_left h, ite_eq_left ((hp e he).mpr h), hc e he]
    · rw [ite_eq_right h, ite_eq_right fun h' => h ((hp e he).mp h')]
  unfold genW
  by_cases h : ∀ f ∈ D, t < c f
  · rw [ite_eq_left h, ite_eq_left (hg.mpr h), h1, h2]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hg.mp h')]

/-- The weight reads the chords of `E` only. -/
lemma genW_congr {B : Type*} {c0 d0 t Rs β : ℝ} {c c' : B → ℝ} {δ : B → B → ℕ} {E D : Finset B} (hDE : D ⊆ E)
    (hc : ∀ e ∈ E, c' e = c e) : genW c0 d0 t Rs β c' δ E D = genW c0 d0 t Rs β c δ E D := by
  have h := genW_map (c0 := c0) (d0 := d0) (t := t) (Rs := Rs) (β := β) (δ := δ) (δ' := δ) (E := E) (D := D)
    (c := c) (c' := c') id hDE (Set.injOn_id _) hc fun _ _ _ _ => rfl
  rwa [Finset.image_id, Finset.image_id] at h

lemma genW_measurable {Ω B : Type*} [MeasurableSpace Ω] (c0 d0 t Rs β : ℝ) {c : Ω → B → ℝ}
    (hc : ∀ e, Measurable fun ω => c ω e) (δ : B → B → ℕ) (E D : Finset B) :
    Measurable fun ω => genW c0 d0 t Rs β (c ω) δ E D := by
  unfold genW
  simp only [Finset.sum_filter]
  refine Measurable.ite ?_ (Real.measurable_exp.comp (measurable_const.mul ((Finset.measurable_sum _ fun f _ =>
    (((hc f).pow_const 2).div_const 2).sub (measurable_const.mul (hc f))).add
      (Finset.measurable_sum _ fun e _ => Measurable.ite ?_
        ((measurable_const.mul ((hc e).pow_const 2)).div_const 2) measurable_const)))) measurable_const
  · have h1 : {ω | ∀ f ∈ D, t < c ω f} = ⋂ f ∈ D, {ω | t < c ω f} := by ext ω; simp
    rw [h1]
    exact Finset.measurableSet_biInter _ fun f _ => measurableSet_lt measurable_const (hc f)
  · have h1 : {ω | c ω e ≤ t ∧ ∃ f ∈ D, t * Real.exp ((δ e f : ℝ) / Rs) < c ω f} =
        {ω | c ω e ≤ t} ∩ ⋃ f ∈ D, {ω | t * Real.exp ((δ e f : ℝ) / Rs) < c ω f} := by ext ω; simp
    rw [h1]
    exact (measurableSet_le (hc e) measurable_const).inter
      (Finset.measurableSet_biUnion _ fun f _ => measurableSet_lt measurable_const (hc f))

/-- Transport of connectedness under a map that is injective on the set. -/
lemma connectedFinset_image {B B' : Type*} [DecidableEq B'] {adj : B → B → Prop} {adj' : B' → B' → Prop} {D : Finset B} (φ : B → B')
    (hφ : Set.InjOn φ ↑D) (h : ∀ a ∈ D, ∀ b ∈ D, (adj' (φ a) (φ b) ↔ adj a b)) :
    IsConnectedFinset adj' (D.image φ) ↔ IsConnectedFinset adj D := by
  constructor
  · intro hc u hu v hv
    have key : ∀ w', Relation.ReflTransGen (fun a b => a ∈ D.image φ ∧ b ∈ D.image φ ∧ adj' a b) (φ u) w' →
        ∃ w ∈ D, φ w = w' ∧ Relation.ReflTransGen (fun a b => a ∈ D ∧ b ∈ D ∧ adj a b) u w := by
      intro w' hw
      induction hw with
      | refl => exact ⟨u, hu, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hs ih =>
        obtain ⟨w, hw, rfl, hr⟩ := ih
        obtain ⟨z, hz, hzb⟩ := Finset.mem_image.mp hs.2.1
        refine ⟨z, hz, hzb, hr.tail ⟨hw, hz, (h w hw z hz).mp ?_⟩⟩
        rw [hzb]; exact hs.2.2
    obtain ⟨w, hw, hwv, hr⟩ := key _ (hc _ (Finset.mem_image_of_mem φ hu) _ (Finset.mem_image_of_mem φ hv))
    rwa [hφ hw hv hwv] at hr
  · intro hc u' hu v' hv
    obtain ⟨u, hu1, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp hv
    exact (hc u hu1 v hv1).lift φ fun a b hab => ⟨Finset.mem_image_of_mem φ hab.1, Finset.mem_image_of_mem φ hab.2.1,
      (h a hab.1 b hab.2.1).mpr hab.2.2⟩

/-! ### 2. Bonds of the plane -/

/-- Least distance of the ends of two bonds of `ℤ²`. -/
def latEnd (e f : LatticeBond) : ℕ :=
  min (min (latDistNat e.1 f.1) (latDistNat e.1 (latBondTip f)))
    (min (latDistNat (latBondTip e) f.1) (latDistNat (latBondTip e) (latBondTip f)))

/-- Distance of two bonds of `ℤ²`, as `symmBondDist` on the torus. -/
def latBD (e f : LatticeBond) : ℕ := if e = f then 0 else latEnd e f + 1

/-- Sites within distance `r` of an end of a bond of `D`. -/
noncomputable def latPad (r : ℕ) (D : Finset LatticeBond) : Finset LatticeSite :=
  D.biUnion fun f => (latticeBall r).image (latTr f.1) ∪ (latticeBall r).image (latTr (latBondTip f))

lemma mem_ball_image {r : ℕ} {x z : LatticeSite} : x ∈ (latticeBall r).image (latTr z) ↔ latDistNat x z ≤ r := by
  have h0 : ∀ y : LatticeSite, y ∈ latticeBall r ↔ latDistNat y (0, 0) ≤ r := fun y => by
    rw [mem_latticeBall_iff, ← latDistNat_le_iff]; simp only [sub_zero]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [latDistNat_symm, latDistNat_tr_self]; exact (h0 y).mp hy
  · intro h
    refine ⟨latTr (latNeg z) x, (h0 _).mpr ?_, latTr_neg z x⟩
    rwa [← latDistNat_tr_self z, latTr_neg, latDistNat_symm]

lemma mem_latPad {r : ℕ} {D : Finset LatticeBond} {x : LatticeSite} :
    x ∈ latPad r D ↔ ∃ f ∈ D, latDistNat x f.1 ≤ r ∨ latDistNat x (latBondTip f) ≤ r := by
  unfold latPad
  simp only [Finset.mem_biUnion, Finset.mem_union, mem_ball_image]

/-- Bonds of `ℤ²` with both ends in `X`. -/
def inB (X : Finset LatticeSite) : Finset LatticeBond :=
  (X ×ˢ (Finset.univ : Finset Bool)).filter fun e => latBondTip e ∈ X

lemma mem_inB {X : Finset LatticeSite} {e : LatticeBond} : e ∈ inB X ↔ e.1 ∈ X ∧ latBondTip e ∈ X := by
  unfold inB; simp

/-- The label `(X, D, s)` belongs to a component on `ℤ²`: `D` is connected at distance `2 r`, `X` is the ball
around it and `s` the number of its bonds. -/
def LatCond (r : ℕ) (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ) : Prop :=
  D.Nonempty ∧ IsConnectedFinset (fun a b => latEnd a b ≤ 2 * r) D ∧ X = latPad r D ∧ s = D.card

/-- The weight on `ℤ²`. -/
noncomputable def latW (c0 d0 t Rs β : ℝ) (r : ℕ) (X : Finset LatticeSite) (D : Finset LatticeBond) (s : ℕ)
    (q : LatticeSite → M.G) : ℝ :=
  if LatCond r X D s then genW c0 d0 t Rs β (latBondChord M q) latBD (inB X) D else 0

/-- Bonds of the torus with both ends in `X`. -/
noncomputable def torB {m : ℕ} [NeZero m] (X : Finset (TorusSite m)) : Finset (TorusBond m) :=
  Finset.univ.filter fun e => bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X

lemma mem_torB {m : ℕ} [NeZero m] {X : Finset (TorusSite m)} {e : TorusBond m} :
    e ∈ torB X ↔ bondEnd1 e ∈ X ∧ bondEnd2 e ∈ X := by
  unfold torB; simp

/-- The label `(X, D, s)` belongs to a component on the torus. -/
def TorCond {m : ℕ} [NeZero m] (r : ℕ) (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ) : Prop :=
  D.Nonempty ∧ IsConnectedFinset (fun a b => endpointMinDist m a b ≤ 2 * r) D ∧ X = paddedSpinSupp r D ∧ s = D.card

/-- The weights of the components on all tori. -/
noncomputable def layerW (M : PCMGroupRep) (c0 d0 t Rs β : ℝ) (r : ℕ) : SeedW M := fun m _ X D s V =>
  if TorCond r X D s then genW c0 d0 t Rs β (torusBondChord M m V) (symmBondDist m) (torB X) D else 0

lemma latW_local {c0 d0 t Rs β : ℝ} {r : ℕ} {X : Finset LatticeSite} {D : Finset LatticeBond} {s : ℕ}
    (hD : BondsIn D X) {q q' : LatticeSite → M.G} (h : ∀ x ∈ X, q x = q' x) :
    latW c0 d0 t Rs β r X D s q = latW c0 d0 t Rs β r X D s q' := by
  unfold latW
  split_ifs
  · refine genW_congr (fun e he => mem_inB.mpr (hD e he)) fun e he => ?_
    obtain ⟨h1, h2⟩ := mem_inB.mp he
    unfold latBondChord
    rw [h _ h1, h _ h2]
  · rfl

/-! ### 3. The square group on the plane -/

lemma latDistNat_sq (g : Fin 8) (a b : LatticeSite) :
    latDistNat (squareSym g a) (squareSym g b) = latDistNat a b := by
  have h := squareSym_dist g a b
  rw [← latDistNat_cast, ← latDistNat_cast] at h
  exact_mod_cast h

lemma squareBond_inv_right (g : Fin 8) (e : LatticeBond) :
    squareBond g (squareBond (squareSymInv g) e) = e := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d <;> fin_cases g <;> simp [squareBond, squareSym, squareSymInv, latBondTip]

lemma latEnd_sq (g : Fin 8) (e f : LatticeBond) : latEnd (squareBond g e) (squareBond g f) = latEnd e f := by
  unfold latEnd
  rcases squareBond_ends g e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases squareBond_ends g f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rw [h1, h2, h3, h4] <;> simp only [latDistNat_sq] <;> omega

lemma latPad_sq (g : Fin 8) (r : ℕ) (D : Finset LatticeBond) :
    latPad r (D.image (squareBond g)) = (latPad r D).image (squareSym g) := by
  have key : ∀ (x : LatticeSite) (f : LatticeBond),
      (latDistNat (squareSym g x) (squareBond g f).1 ≤ r ∨ latDistNat (squareSym g x) (latBondTip (squareBond g f)) ≤ r) ↔
        (latDistNat x f.1 ≤ r ∨ latDistNat x (latBondTip f) ≤ r) := fun x f => by
    rcases squareBond_ends g f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h3, h4, latDistNat_sq, latDistNat_sq]
    exact or_comm
  ext y
  obtain ⟨x, rfl⟩ : ∃ x, squareSym g x = y := ⟨_, squareSym_inv_right g y⟩
  rw [(squareSym_injective g).mem_finset_image, mem_latPad, mem_latPad, Finset.exists_mem_image]
  exact exists_congr fun f => and_congr_right fun _ => key x f

lemma inB_sq (g : Fin 8) (X : Finset LatticeSite) :
    inB (X.image (squareSym g)) = (inB X).image (squareBond g) := by
  have key : ∀ f, squareBond g f ∈ inB (X.image (squareSym g)) ↔ f ∈ inB X := fun f => by
    rw [mem_inB, mem_inB]
    rcases squareBond_ends g f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h3, h4, (squareSym_injective g).mem_finset_image, (squareSym_injective g).mem_finset_image]
    exact and_comm
  ext e
  obtain ⟨f, rfl⟩ : ∃ f, squareBond g f = e := ⟨_, squareBond_inv_right g e⟩
  rw [key, (squareBond_injective g).mem_finset_image]

/-- The weight on `ℤ²` is covariant under the square group. -/
lemma latW_sq {c0 d0 t Rs β : ℝ} {r : ℕ} (g : Fin 8) {X : Finset LatticeSite} {D : Finset LatticeBond} {s : ℕ}
    (hD : BondsIn D X) (q : LatticeSite → M.G) :
    latW c0 d0 t Rs β r (X.image (squareSym g)) (D.image (squareBond g)) s q =
      latW c0 d0 t Rs β r X D s fun x => q (squareSym g x) := by
  have hc : LatCond r (X.image (squareSym g)) (D.image (squareBond g)) s ↔ LatCond r X D s := by
    unfold LatCond
    rw [Finset.image_nonempty, connectedFinset_image (adj := fun a b => latEnd a b ≤ 2 * r)
      (adj' := fun a b => latEnd a b ≤ 2 * r) (squareBond g) (squareBond_injective g).injOn
      (fun a _ b _ => by rw [latEnd_sq]), latPad_sq, (Finset.image_injective (squareSym_injective g)).eq_iff,
      Finset.card_image_of_injective _ (squareBond_injective g)]
  unfold latW
  by_cases h : LatCond r X D s
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h), inB_sq]
    refine genW_map (squareBond g) (fun e he => mem_inB.mpr (hD e he)) (squareBond_injective g).injOn
      (fun e _ => (latBondChord_square g q e).symm) fun e _ f _ => ?_
    unfold latBD
    rw [latEnd_sq]
    exact if_congr (squareBond_injective g).eq_iff rfl rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hc.mp h')]

/-! ### 4. From the plane to the torus -/

lemma bondEnd1_torBond {m : ℕ} (o : TorusSite m) (e : LatticeBond) : bondEnd1 (torBond o e) = torMap o e.1 := rfl

/-- The ball around the placement of `D` is the placement of the ball around `D`. -/
lemma paddedSpinSupp_torBond {m : ℕ} [NeZero m] (o : TorusSite m) (r : ℕ) (D : Finset LatticeBond) :
    paddedSpinSupp r (D.image (torBond o)) = (latPad r D).image (torMap o) := by
  have key : ∀ (x : TorusSite m) (z : LatticeSite), torusSiteDist m x (torMap o z) ≤ r ↔
      ∃ y, latDistNat y z ≤ r ∧ torMap o y = x := fun x z => by
    constructor
    · intro h
      obtain ⟨y, hy, hd⟩ := exists_torMap_eq (torMap o z) x
      refine ⟨latTr z y, ?_, by rw [← torMap_tr]; exact hy⟩
      rw [latDistNat_symm, latDistNat_tr_self, hd, torusSiteDist_symm]; exact h
    · rintro ⟨y, hy, rfl⟩
      exact (torusSiteDist_proj_le o y z).trans hy
  ext x
  unfold paddedSpinSupp
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨-, f', hf', h⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    rw [bondEnd1_torBond, ← torMap_tip, key, key] at h
    rcases h with ⟨y, hy, hx⟩ | ⟨y, hy, hx⟩
    · exact ⟨y, mem_latPad.mpr ⟨f, hf, Or.inl hy⟩, hx⟩
    · exact ⟨y, mem_latPad.mpr ⟨f, hf, Or.inr hy⟩, hx⟩
  · rintro ⟨y, hy, hx⟩
    obtain ⟨f, hf, h⟩ := mem_latPad.mp hy
    refine ⟨Finset.mem_univ _, torBond o f, Finset.mem_image_of_mem _ hf, ?_⟩
    rw [bondEnd1_torBond, ← torMap_tip, key, key]
    exact h.imp (fun h => ⟨y, h, hx⟩) fun h => ⟨y, h, hx⟩

/-- Bonds inside the placement of a set of diameter less than `m - 1` come from bonds inside the set. -/
lemma bond_lift_bd {m : ℕ} (o : TorusSite m) {S : Finset LatticeSite}
    (hS : ∀ x ∈ S, ∀ y ∈ S, latDistNat x y + 1 < m) {e : TorusBond m}
    (h1 : bondEnd1 e ∈ S.image (torMap o)) (h2 : bondEnd2 e ∈ S.image (torMap o)) :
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

/-- **Independence of the period.** For a short load the weight on the torus is the weight on `ℤ²`. -/
theorem layer_bridge {c0 d0 t Rs β : ℝ} {r R m s : ℕ} [NeZero m] (hm : 4 ≤ m) (hr : r ≤ 8 * R)
    (hs : IsShort m R s) (o : TorusSite m) {X : Finset LatticeSite} {D : Finset LatticeBond}
    (hX : ∀ x ∈ X, latDistNat x (0, 0) ≤ 16 * R * s) (hD : BondsIn D X) (V : TorusConfig M m) :
    layerW M c0 d0 t Rs β r m (X.image (torMap o)) (D.image (torBond o)) s V =
      latW c0 d0 t Rs β r X D s (anchoredCfg V o) := by
  have hN : 4 * (16 * R * s) < m := by unfold IsShort at hs; calc _ = 64 * s * R := by ring
    _ < m := hs
  have hd : ∀ x ∈ X, ∀ y ∈ X, 2 * latDistNat x y < m := fun x hx y hy => by
    have h1 := latDistNat_triangle x (0, 0) y
    rw [latDistNat_symm (0, 0) y] at h1
    have h2 := hX x hx
    have h3 := hX y hy
    omega
  have hinj : Set.InjOn (torMap o) ↑X := fun x hx y hy h => torMap_inj o h (by have := hd x hx y hy; omega)
  have hinjB : Set.InjOn (torBond o) ↑(inB X) := fun e he f hf h => by
    have h1 : (torBond o e).1 = (torBond o f).1 := by rw [h]
    have h2 : (torBond o e).2 = (torBond o f).2 := by rw [h]
    exact Prod.ext (hinj (mem_inB.mp he).1 (mem_inB.mp hf).1 h1) h2
  have hDX : D ⊆ inB X := fun e he => mem_inB.mpr (hD e he)
  have hdist : ∀ x ∈ X, ∀ y ∈ X, torusSiteDist m (torMap o x) (torMap o y) = latDistNat x y := fun x hx y hy =>
    torusSiteDist_torMap o x y (hd x hx y hy).le
  have hend : ∀ e ∈ inB X, ∀ f ∈ inB X, endpointMinDist m (torBond o e) (torBond o f) = latEnd e f := by
    intro e he f hf
    obtain ⟨e1, e2⟩ := mem_inB.mp he
    obtain ⟨f1, f2⟩ := mem_inB.mp hf
    unfold endpointMinDist latEnd
    rw [bondEnd1_torBond, bondEnd1_torBond, ← torMap_tip, ← torMap_tip, hdist _ e1 _ f1, hdist _ e1 _ f2,
      hdist _ e2 _ f1, hdist _ e2 _ f2]
  have hpad : 1 ≤ s → (X.image (torMap o) = paddedSpinSupp r (D.image (torBond o)) ↔ X = latPad r D) := by
    intro hs1
    have hRs : R ≤ R * s := Nat.le_mul_of_pos_right _ hs1
    have hxy : ∀ x ∈ X, ∀ y ∈ latPad r D, latDistNat x y < m := fun x hx y hy => by
      obtain ⟨f, hf, h⟩ := mem_latPad.mp hy
      have h0 : ∃ z ∈ X, latDistNat y z ≤ r := by
        rcases h with h | h
        exacts [⟨_, (hD f hf).1, h⟩, ⟨_, (hD f hf).2, h⟩]
      obtain ⟨z, hz, h⟩ := h0
      have h1 := latDistNat_triangle x z y
      rw [latDistNat_symm z y] at h1
      have h2 := hd x hx z hz
      have h3 : 16 * R * s = 16 * (R * s) := by ring
      omega
    rw [paddedSpinSupp_torBond]
    refine ⟨fun h => Finset.Subset.antisymm (fun x hx => ?_) fun y hy => ?_, fun h => by rw [← h]⟩
    · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h ▸ Finset.mem_image_of_mem (torMap o) hx)
      rwa [torMap_inj o hyx.symm (hxy x hx y hy)]
    · obtain ⟨x, hx, hyx⟩ := Finset.mem_image.mp (h.symm ▸ Finset.mem_image_of_mem (torMap o) hy)
      rwa [← torMap_inj o hyx (hxy x hx y hy)]
  have hcond : TorCond r (X.image (torMap o)) (D.image (torBond o)) s ↔ LatCond r X D s := by
    unfold TorCond LatCond
    rw [Finset.image_nonempty, connectedFinset_image (adj := fun a b => latEnd a b ≤ 2 * r)
      (adj' := fun a b => endpointMinDist m a b ≤ 2 * r) (torBond o) (hinjB.mono (Finset.coe_subset.mpr hDX))
      (fun a ha b hb => by rw [hend a (hDX ha) b (hDX hb)]),
      Finset.card_image_of_injOn (hinjB.mono (Finset.coe_subset.mpr hDX))]
    refine and_congr_right fun h1 => and_congr_right fun _ => and_congr_left fun h3 => hpad ?_
    rw [h3]; exact Finset.card_pos.mpr h1
  unfold layerW latW
  by_cases h : LatCond r X D s
  · rw [ite_eq_left h, ite_eq_left (hcond.mpr h)]
    have hE : torB (X.image (torMap o)) = (inB X).image (torBond o) := by
      ext e
      constructor
      · intro he
        obtain ⟨h1, h2⟩ := mem_torB.mp he
        obtain ⟨f, f1, f2, hf⟩ := bond_lift_bd o (fun x hx y hy => by have := hd x hx y hy; omega) h1 h2
        exact Finset.mem_image.mpr ⟨f, mem_inB.mpr ⟨f1, f2⟩, hf⟩
      · intro he
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
        rw [mem_torB]
        obtain ⟨f1, f2⟩ := mem_inB.mp hf
        exact ⟨Finset.mem_image_of_mem _ f1, by rw [← torMap_tip]; exact Finset.mem_image_of_mem _ f2⟩
    rw [hE]
    refine genW_map (torBond o) hDX hinjB (fun e _ => torusBondChord_torBond V o e) fun e he f hf => ?_
    unfold symmBondDist latBD
    rw [hend e he f (hDX hf)]
    by_cases hef : e = f
    · rw [ite_eq_left hef, ite_eq_left (by rw [hef])]
    · rw [ite_eq_right hef, ite_eq_right fun h' => hef (hinjB he (hDX hf) h')]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (hcond.mp h')]

end Bd

end PCMMassGap
