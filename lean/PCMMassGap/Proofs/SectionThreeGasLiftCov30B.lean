-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasLiftBase30B
import Mathlib

/-!
# Section 3, the gas of one step: lifting weights with an inventory

`v1.tex` lines 1151-1165, `[SharpO4, pp. 39-41]`. No kernel and no density enters.

A label `l` of the plane is read on one torus on which its load is short. By `SeedW.lat_eq` every other torus
of this kind gives the same value. The pair of these activities is regular, and `ActPair.toCov` anchors each
label at all its sites.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

variable {M : PCMGroupRep} {L : ℕ} {Cadm H A cap : ℝ} {w : SeedW M}

/-- The weights for every number `m`, zero for `m = 0`. -/
noncomputable def SeedW.at (w : SeedW M) (m : ℕ) (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ)
    (V : TorusConfig M m) : ℝ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩; w m X D s V

lemma SeedW.at_eq (w : SeedW M) (m : ℕ) [NeZero m] (X : Finset (TorusSite m)) (D : Finset (TorusBond m)) (s : ℕ)
    (V : TorusConfig M m) : w.at m X D s V = w m X D s V := by
  unfold SeedW.at
  rw [dite_eq_right (NeZero.ne m)]

/-- An admitted period on which the load `s` is short. -/
noncomputable def liftPer (M : PCMGroupRep) (L : ℕ) (Cadm H : ℝ) (s : ℕ) : ℕ :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose

lemma liftPer_level (s : ℕ) : LevelPeriod M L Cadm H (liftPer M L Cadm H s) :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose_spec.1

lemma liftPer_short (s : ℕ) : IsShort (liftPer M L Cadm H s) (levelRad H) s :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose_spec.2

lemma levelPeriod_neZero {m : ℕ} (hm : LevelPeriod M L Cadm H m) : NeZero m :=
  ⟨by have := levelPeriod_four_le hm; omega⟩

/-- The value of a weight on the placement of a label, seen from its site `a`. -/
noncomputable def SeedW.seen (w : SeedW M) (m : ℕ) (a : LatticeSite) (l : LLab) (U : TorusConfig M m) : ℝ :=
  w.at m ((unTr a l).1.1.image (projTorus m)) ((unTr a l).1.2.image fun e => (projTorus m e.1, e.2)) l.2 U

/-- The activity of a label of the plane. -/
noncomputable def SeedW.lat (w : SeedW M) (L : ℕ) (Cadm H : ℝ) (l : LLab) (q : LatticeSite → M.G) : ℝ :=
  if h : LLab.Ok (levelRad H) l then
    w.seen (liftPer M L Cadm H l.2) h.2.1.choose l
      (liftCfg _ (unTr h.2.1.choose l).1.1 fun x => q (latTr h.2.1.choose x))
  else 0

/-- The placement of a label is a translate of its placement seen from `a`. -/
lemma SeedW.torLabel_eq (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m)
    (o : TorusSite m) (a : LatticeSite) {l : LLab} (hs : IsShort m (levelRad H) l.2) (V : TorusConfig M m) :
    w m (torLabel o l).1.1 (torLabel o l).1.2 l.2 V = w.seen m a l fun y => V (y + torMap o a) := by
  unfold SeedW.seen
  rw [SeedW.at_eq, ← hw.transl m hm _ _ _ hs (torMap o a) V]
  have h1 : ∀ x, projTorus m (latTr (latNeg a) x) + torMap o a = torMap o x := fun x => by
    have h2 := torMap_tr o a (latTr (latNeg a) x)
    rw [latTr_neg] at h2
    rw [← h2]; unfold torMap; exact add_comm _ _
  congr 1
  · change l.1.1.image (torMap o) = _
    simp only [unTr, mapLabel, Finset.image_image]
    exact Finset.image_congr fun x _ => (h1 x).symm
  · change l.1.2.image (torBond o) = _
    simp only [unTr, mapLabel, Finset.image_image]
    refine Finset.image_congr fun e _ => ?_
    simp only [Function.comp, bondTr]
    exact Prod.ext (h1 e.1).symm rfl

/-- **Independence of the period and of the site.** -/
lemma SeedW.lat_eq (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) {l : LLab}
    (hl : LLab.Ok (levelRad H) l) (hs : IsShort m (levelRad H) l.2) (a : LatticeSite)
    (U : TorusConfig M m) (q : LatticeSite → M.G)
    (hU : ∀ x ∈ (unTr a l).1.1, U (projTorus m x) = q (latTr a x)) :
    w.lat L Cadm H l q = w.seen m a l U := by
  unfold SeedW.lat
  rw [dite_eq_left hl]
  set b := hl.2.1.choose with hb
  have hbl : b ∈ l.1.1 := hl.2.1.choose_spec
  set n := liftPer M L Cadm H l.2 with hn
  have hnl : LevelPeriod M L Cadm H n := liftPer_level l.2
  have hns : IsShort n (levelRad H) l.2 := liftPer_short l.2
  haveI : NeZero n := levelPeriod_neZero hnl
  have hOk := hl.unTr b
  -- from the site `a` to the site `b` on the torus of side `m`
  have h1 : w.seen m a l U = w.seen m b l fun y => U (y + torMap 0 b - torMap 0 a) := by
    rw [← SeedW.torLabel_eq hw hm 0 b hs fun y => U (y - torMap 0 a), SeedW.torLabel_eq hw hm 0 a hs]
    congr 1
    funext y
    rw [add_sub_cancel_right]
  rw [h1]
  unfold SeedW.seen
  rw [SeedW.at_eq, SeedW.at_eq]
  refine hw.period n m hnl hm _ _ _ hns hs (unTr_zero_mem hbl) (hOk.abs_le (unTr_zero_mem hbl))
    hOk.2.2.1 _ _ fun x hx => ?_
  rw [liftCfg_apply (latSmall_of_record hns hOk.2.2.2) _ hx]
  have h2 : projTorus m x + torMap 0 b - torMap 0 a = projTorus m (latTr (latNeg a) (latTr b x)) := by
    unfold torMap
    rw [projTorus_tr, projTorus_tr]
    have h3 : projTorus m (latNeg a) = -projTorus m a := by unfold projTorus latNeg; ext <;> simp
    rw [h3]; abel
  rw [h2, hU _ (unTr_mem.mpr (by rw [latTr_neg]; exact unTr_mem.mp hx)), latTr_neg]

/-- The activity of a label is the weight of its placement. -/
lemma SeedW.lat_place (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) {l : LLab}
    (hl : LLab.Ok (levelRad H) l) (hs : IsShort m (levelRad H) l.2) (o : TorusSite m) (V : TorusConfig M m)
    (q : LatticeSite → M.G) (hV : ∀ x ∈ l.1.1, V (torMap o x) = q x) :
    w.lat L Cadm H l q = w m (torLabel o l).1.1 (torLabel o l).1.2 l.2 V := by
  obtain ⟨a, -⟩ := hl.2.1
  rw [SeedW.torLabel_eq hw hm o a hs]
  refine SeedW.lat_eq hw hm hl hs a _ q fun x hx => ?_
  rw [← hV _ (unTr_mem.mp hx), ← torMap_tr]
  unfold torMap
  exact congrArg V (add_comm _ _)

/-- A configuration that reads `q` at the placement of the label from `0`. -/
lemma SeedW.lat_cfg (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) {l : LLab}
    (hl : LLab.Ok (levelRad H) l) (hs : IsShort m (levelRad H) l.2) (q : LatticeSite → M.G) :
    w.lat L Cadm H l q = w m (torLabel 0 l).1.1 (torLabel 0 l).1.2 l.2 (liftCfg m l.1.1 q) := by
  refine SeedW.lat_place hw hm hl hs 0 _ q fun x hx => ?_
  unfold torMap
  rw [zero_add]
  exact liftCfg_apply (latSmall_of_record hs hl.2.2.2) q hx

/-- The pair of activities on the plane and on the tori. -/
noncomputable def SeedW.pair (w : SeedW M) (L : ℕ) (Cadm H : ℝ) : ActPair M where
  lat := w.lat L Cadm H
  tor m l V := w.at m l.1.1 l.1.2 l.2 V

lemma SeedW.lat_ne_zero {l : LLab} {q : LatticeSite → M.G} (h : w.lat L Cadm H l q ≠ 0) :
    LLab.Ok (levelRad H) l := by
  by_contra h1
  exact h (by unfold SeedW.lat; rw [dite_eq_right h1])

/-- The shape of a label on the torus. -/
lemma SeedW.tor_ok (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m) {l : TLab m}
    {V : TorusConfig M m} (h : w m l.1.1 l.1.2 l.2 V ≠ 0) : TLab.Ok (levelRad H) l ∧ l.1.2.Nonempty := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hw.shape m hm _ _ _ V h
  exact ⟨⟨h1, h2, h4, h5⟩, h3⟩

/-- For finitely many labels there is a torus on which all are short and the placement is injective. -/
lemma exists_common_period (M : PCMGroupRep) (L : ℕ) (Cadm H : ℝ) (Λ : Finset LLab) :
    ∃ m : ℕ, LevelPeriod M L Cadm H m ∧ (∀ l ∈ Λ, IsShort m (levelRad H) l.2) ∧
      LatSmall m (Λ.biUnion fun l => l.1.1) := by
  set U : Finset LatticeSite := Λ.biUnion fun l => l.1.1
  obtain ⟨m, hm, hk⟩ := lift_exists_period M L Cadm H
    (∑ l ∈ Λ, 64 * l.2 * levelRad H + ∑ p ∈ U ×ˢ U, 4 * latDistNat p.1 p.2)
  refine ⟨m, hm, fun l hl => ?_, fun x hx y hy => ?_⟩
  · have h1 := Finset.single_le_sum (f := fun l : LLab => 64 * l.2 * levelRad H) (fun _ _ => Nat.zero_le _) hl
    unfold IsShort
    omega
  · have h1 := Finset.single_le_sum (f := fun p : LatticeSite × LatticeSite => 4 * latDistNat p.1 p.2)
      (fun _ _ => Nat.zero_le _) (Finset.mk_mem_product hx hy)
    simp only at h1
    omega

/-- The placement is injective on labels inside a small set. -/
lemma torLabel_injOn {m : ℕ} [NeZero m] {U : Finset LatticeSite} (hU : LatSmall m U) (o : TorusSite m) {l l' : LLab}
    (h1 : l.1.1 ⊆ U) (h1' : l'.1.1 ⊆ U) (h2 : BondsIn l.1.2 l.1.1) (h2' : BondsIn l'.1.2 l'.1.1)
    (h : torLabel o l = torLabel o l') : l = l' := by
  have hs : ∀ {X Y : Finset LatticeSite}, X ⊆ U → Y ⊆ U → X.image (torMap o) = Y.image (torMap o) → X ⊆ Y := by
    intro X Y hX hY hXY x hx
    have h3 : torMap o x ∈ Y.image (torMap o) := hXY ▸ Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp h3
    rwa [hU.injOn o (hY hy) (hX hx) hyx] at hy
  have hb : ∀ {l l' : LLab}, l.1.1 ⊆ U → l'.1.1 ⊆ U → BondsIn l.1.2 l.1.1 → BondsIn l'.1.2 l'.1.1 →
      l.1.2.image (torBond o) = l'.1.2.image (torBond o) → l.1.2 ⊆ l'.1.2 := by
    intro l l' hX hY hB hB' hD e he
    have h3 : torBond o e ∈ l'.1.2.image (torBond o) := hD ▸ Finset.mem_image_of_mem _ he
    obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp h3
    have h4 : (torBond o f).2 = (torBond o e).2 := by rw [hfe]
    have h5 : (torBond o f).1 = (torBond o e).1 := by rw [hfe]
    have h6 : f = e := Prod.ext (hU.injOn o (hY (hB' f hf).1) (hX (hB e he).1) h5) h4
    exact h6 ▸ hf
  have e1 : l.1.1.image (torMap o) = l'.1.1.image (torMap o) := congrArg (fun l : TLab m => l.1.1) h
  have e2 : l.1.2.image (torBond o) = l'.1.2.image (torBond o) := congrArg (fun l : TLab m => l.1.2) h
  have e3 : l.2 = l'.2 := congrArg (fun l : TLab m => l.2) h
  exact Prod.ext (Prod.ext ((hs h1 h1' e1).antisymm (hs h1' h1 e1.symm))
    ((hb h1 h1' h2 h2' e2).antisymm (hb h1' h1 h2' h2 e2.symm))) e3

/-- The pair of activities is regular. -/
theorem SeedW.pair_reg (hw : w.Exact L Cadm H) (hb : w.Bound L Cadm H A cap) :
    (w.pair L Cadm H).Reg (levelRad H) (LevelPeriod M L Cadm H) A cap := by
  -- the least bound of a label
  let N : LLab → ℝ := fun l => ⨆ q : LatticeSite → M.G, |w.lat L Cadm H l q|
  have hNle : ∀ {m : ℕ} [NeZero m], LevelPeriod M L Cadm H m →
      ∀ N' : (Finset (TorusSite m) × Finset (TorusBond m)) × ℕ → ℝ, (∀ X D s V, |w m X D s V| ≤ N' ((X, D), s)) →
      ∀ l, LLab.Ok (levelRad H) l → IsShort m (levelRad H) l.2 → ∀ q, |w.lat L Cadm H l q| ≤ N' (torLabel 0 l) := by
    intro m _ hm N' hN' l hl hs q
    rw [SeedW.lat_cfg hw hm hl hs]
    exact hN' _ _ _ _
  have hbdd : ∀ l, BddAbove (Set.range fun q : LatticeSite → M.G => |w.lat L Cadm H l q|) := by
    intro l
    by_cases hl : LLab.Ok (levelRad H) l
    · have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
      have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
      obtain ⟨N', -, h2, -⟩ := hb _ hm
      exact ⟨N' (torLabel 0 l), fun _ ⟨q, hq⟩ => hq ▸ hNle hm N' h2 l hl (liftPer_short l.2) q⟩
    · refine ⟨0, fun _ ⟨q, hq⟩ => hq ▸ ?_⟩
      have h1 : w.lat L Cadm H l q = 0 := by by_contra h; exact hl (SeedW.lat_ne_zero h)
      simp only [h1, abs_zero, le_refl]
  constructor
  · exact fun l q h => SeedW.lat_ne_zero h
  · intro l q q' h
    change w.lat L Cadm H l q = w.lat L Cadm H l q'
    by_cases hl : LLab.Ok (levelRad H) l
    · have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
      have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
      have hs := liftPer_short (M := M) (L := L) (Cadm := Cadm) (H := H) l.2
      rw [SeedW.lat_cfg hw hm hl hs q]
      symm
      refine SeedW.lat_place hw hm hl hs 0 _ q' fun x hx => ?_
      unfold torMap
      rw [zero_add, liftCfg_apply (latSmall_of_record hs hl.2.2.2) q hx, h x hx]
    · unfold SeedW.lat; rw [dite_eq_right hl, dite_eq_right hl]
  · intro l
    change Measurable (w.lat L Cadm H l)
    by_cases hl : LLab.Ok (levelRad H) l
    · have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
      have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
      have h1 : w.lat L Cadm H l = fun q => w _ (torLabel 0 l).1.1 (torLabel 0 l).1.2 l.2
          (liftCfg (liftPer M L Cadm H l.2) l.1.1 q) :=
        funext fun q => SeedW.lat_cfg hw hm hl (liftPer_short l.2) q
      rw [h1]
      exact (hw.meas _ hm _ _ _).comp (measurable_liftCfg _ _)
    · have h1 : w.lat L Cadm H l = fun _ => 0 := funext fun q => by unfold SeedW.lat; rw [dite_eq_right hl]
      rw [h1]; exact measurable_const
  · intro l u v q
    change w.lat L Cadm H l (fun x => u * q x * v) = w.lat L Cadm H l q
    by_cases hl : LLab.Ok (levelRad H) l
    · have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
      have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
      have hs := liftPer_short (M := M) (L := L) (Cadm := Cadm) (H := H) l.2
      rw [SeedW.lat_cfg hw hm hl hs q, ← hw.spin _ hm _ _ _ hs u v]
      refine SeedW.lat_place hw hm hl hs 0 _ _ fun x hx => ?_
      unfold torMap
      rw [zero_add, liftCfg_apply (latSmall_of_record hs hl.2.2.2) q hx]
    · unfold SeedW.lat; rw [dite_eq_right hl, dite_eq_right hl]
  · intro l g q
    change w.lat L Cadm H (mapLabel (squareSym g) (squareBond g) l) q = w.lat L Cadm H l fun x => q (squareSym g x)
    by_cases hl : LLab.Ok (levelRad H) l
    · have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
      have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
      have hs := liftPer_short (M := M) (L := L) (Cadm := Cadm) (H := H) l.2
      obtain ⟨a, ha⟩ := hl.2.1
      have hOk := hl.unTr a
      have hOkg := (hl.square g).unTr (squareSym g a)
      let U : TorusConfig M (liftPer M L Cadm H l.2) :=
        liftCfg _ (unTr (squareSym g a) (mapLabel (squareSym g) (squareBond g) l)).1.1
          fun x => q (latTr (squareSym g a) x)
      have hU : ∀ x ∈ (unTr (squareSym g a) (mapLabel (squareSym g) (squareBond g) l)).1.1,
          U (projTorus _ x) = q (latTr (squareSym g a) x) := fun x hx =>
        liftCfg_apply (latSmall_of_record hs hOkg.2.2.2) _ hx
      rw [SeedW.lat_eq hw hm (hl.square g) hs (squareSym g a) U q hU,
        SeedW.lat_eq hw hm hl hs a (fun y => U (coarseTurn _ g y)) (fun x => q (squareSym g x)) fun x hx => ?_]
      · unfold SeedW.seen
        rw [SeedW.at_eq, SeedW.at_eq, unTr_square]
        exact hw.square _ hm _ _ _ hs (unTr_zero_mem ha) (hOk.abs_le (unTr_zero_mem ha)) hOk.2.2.1 g U
      · have h1 : coarseTurn (liftPer M L Cadm H l.2) g (projTorus _ x) = projTorus _ (squareSym g x) :=
          (vac_proj_sym _ g x).symm
        rw [h1, hU, squareSym_tr]
        rw [unTr_square]
        exact Finset.mem_image_of_mem _ hx
    · have hl' : ¬LLab.Ok (levelRad H) (mapLabel (squareSym g) (squareBond g) l) := fun h => hl h.of_square
      unfold SeedW.lat; rw [dite_eq_right hl, dite_eq_right hl']
  · refine ⟨N, fun l => Real.iSup_nonneg fun q => abs_nonneg _, fun l h => ?_, fun l q => le_ciSup (hbdd l) q,
      fun x Λ => ?_⟩
    · by_contra hl
      refine h ?_
      have h1 : ∀ q, |w.lat L Cadm H l q| = 0 := fun q => by
        unfold SeedW.lat; rw [dite_eq_right hl, abs_zero]
      simp only [N, h1, ciSup_const]
    · -- one torus for the whole sum
      set Λ' := (Λ.filter fun l => x ∈ l.1.1).filter fun l => LLab.Ok (levelRad H) l with hΛ'
      obtain ⟨m, hm, hsh, hsm⟩ := exists_common_period M L Cadm H Λ'
      have : NeZero m := levelPeriod_neZero hm
      obtain ⟨N', h1, h2, h3⟩ := hb m hm
      have h4 : ∑ l ∈ Λ.filter (fun l => x ∈ l.1.1), Real.exp (A * l.2) * N l =
          ∑ l ∈ Λ', Real.exp (A * l.2) * N l := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hl' => ?_
        have h5 : ¬LLab.Ok (levelRad H) l := fun h => hl' (Finset.mem_filter.mpr ⟨hl, h⟩)
        have h6 : ∀ q, |w.lat L Cadm H l q| = 0 := fun q => by
          unfold SeedW.lat; rw [dite_eq_right h5, abs_zero]
        simp only [N, h6, ciSup_const, mul_zero]
      have hinj : Set.InjOn (torLabel (0 : TorusSite m)) (Λ' : Set LLab) := fun l hl l' hl' h =>
        torLabel_injOn hsm 0 (Finset.subset_biUnion_of_mem (fun l : LLab => l.1.1) hl)
          (Finset.subset_biUnion_of_mem (fun l : LLab => l.1.1) hl')
          (Finset.mem_filter.mp hl).2.2.2.1 (Finset.mem_filter.mp hl').2.2.2.1 h
      rw [h4]
      calc ∑ l ∈ Λ', Real.exp (A * l.2) * N l
          ≤ ∑ l ∈ Λ', Real.exp (A * (torLabel (0 : TorusSite m) l).2) * N' (torLabel 0 l) :=
            Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
              (ciSup_le fun q => hNle hm N' h2 l (Finset.mem_filter.mp hl).2 (hsh l hl) q) (Real.exp_pos _).le
        _ = ∑ l ∈ Λ'.image (torLabel (0 : TorusSite m)), Real.exp (A * l.2) * N' l :=
            (Finset.sum_image (f := fun l : TLab m => Real.exp (A * l.2) * N' l) hinj).symm
        _ = ∑ l ∈ (Λ'.image (torLabel (0 : TorusSite m))).filter (fun l => torMap 0 x ∈ l.1.1),
              Real.exp (A * l.2) * N' l := by
            rw [Finset.filter_true_of_mem fun l hl => ?_]
            obtain ⟨l', hl', rfl⟩ := Finset.mem_image.mp hl
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp (Finset.mem_filter.mp hl').1).2
        _ ≤ cap := h3 _ _
  · intro m _ hm l V h
    change w.at m l.1.1 l.1.2 l.2 V ≠ 0 at h
    rw [SeedW.at_eq] at h
    exact (SeedW.tor_ok hw hm h).1
  · intro m _ hm l V V' h
    change w.at m l.1.1 l.1.2 l.2 V = w.at m l.1.1 l.1.2 l.2 V'
    rw [SeedW.at_eq, SeedW.at_eq]
    exact hw.loc m hm _ _ _ V V' h
  · intro m _ hm l
    change Measurable fun V => w.at m l.1.1 l.1.2 l.2 V
    simp only [SeedW.at_eq]
    exact hw.meas m hm _ _ _
  · intro m _ hm
    obtain ⟨N', h1, h2, h3⟩ := hb m hm
    refine ⟨fun l => if TLab.Ok (levelRad H) l then N' l else 0, fun l => ?_, fun l h => ?_, fun l V => ?_,
      fun x Λ => ?_⟩
    · dsimp only; split_ifs; exacts [h1 l, le_rfl]
    · by_contra hl; exact h (by dsimp only; rw [ite_eq_right hl])
    · change |w.at m l.1.1 l.1.2 l.2 V| ≤ _
      rw [SeedW.at_eq]
      by_cases h : w m l.1.1 l.1.2 l.2 V = 0
      · rw [h, abs_zero]; dsimp only; split_ifs; exacts [h1 l, le_rfl]
      · dsimp only; rw [ite_eq_left (SeedW.tor_ok hw hm h).1]; exact h2 _ _ _ V
    · refine le_trans (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) (h3 x Λ)
      dsimp only; split_ifs; exacts [le_rfl, h1 l]
  · intro m _ hm o l V hs hsm hB
    change w.at m (torLabel o l).1.1 (torLabel o l).1.2 (torLabel o l).2 V = w.lat L Cadm H l _
    rw [SeedW.at_eq]
    by_cases hl : LLab.Ok (levelRad H) l
    · exact (SeedW.lat_place hw hm hl hs o V _ fun x _ => rfl).symm
    · unfold SeedW.lat
      rw [dite_eq_right hl]
      by_contra h
      obtain ⟨⟨h1, h2, -, h4⟩, -⟩ := SeedW.tor_ok hw hm h
      have h5 : l.1.1.Nonempty := Finset.image_nonempty.mp h2
      exact hl ⟨h1, h5, hB, latRecord_of_torus hs o hsm h5 h4⟩

/-- **G7b. Lifting of weights with an inventory.** Weights on all tori with the exact properties and a uniform norm
are the weights of one family of covering labels. A label is anchored at every site of its support with equal
weight, so the site-hit norm of the bulk labels is the norm of the weights.

O4: p. 41, (5.9). -/
theorem lift_cov (M : PCMGroupRep) {L : ℕ} (hL : 2 ≤ L) {Cadm H A cap : ℝ} (hcap : 0 ≤ cap)
    (hR : 1 ≤ levelRad H) (hA : 0 ≤ A) (w : SeedW M)
    (hw : w.Exact L Cadm H) (hb : w.Bound L Cadm H A cap) :
    ∃ G : CovFamily M, G.Reg L Cadm H A cap ∧
      ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ V X D,
        G.torusWeight (levelRad H) m V X D = ∑' s : ℕ, w m X D s V := by
  have hP := SeedW.pair_reg hw hb
  have hD' : ∀ m, LevelPeriod M L Cadm H m → ∀ (l : TLab m) V, (w.pair L Cadm H).tor m l V ≠ 0 →
      l.1.2.Nonempty := by
    intro m hm l V h
    have : NeZero m := levelPeriod_neZero hm
    change w.at m l.1.1 l.1.2 l.2 V ≠ 0 at h
    rw [SeedW.at_eq] at h
    exact (SeedW.tor_ok hw hm h).2
  have hD : ∀ (l : LLab) q, (w.pair L Cadm H).lat l q ≠ 0 → l.1.2.Nonempty := by
    intro l q h
    have hl := SeedW.lat_ne_zero h
    have hm : LevelPeriod M L Cadm H (liftPer M L Cadm H l.2) := liftPer_level l.2
    have : NeZero (liftPer M L Cadm H l.2) := levelPeriod_neZero hm
    change w.lat L Cadm H l q ≠ 0 at h
    rw [SeedW.lat_cfg hw hm hl (liftPer_short l.2)] at h
    exact Finset.image_nonempty.mp (SeedW.tor_ok hw hm h).2
  have hG := toCov_reg_of_periods hP hD hD'
  refine ⟨_, hG, fun m _ hm V X D => ?_⟩
  rw [torusWeight_eq hG hA hR m hm]
  refine tsum_congr fun s => ?_
  rw [covAct_toCov hP hm (levelPeriod_four_le hm)]
  exact SeedW.at_eq w m _ _ _ _

end PCMMassGap
