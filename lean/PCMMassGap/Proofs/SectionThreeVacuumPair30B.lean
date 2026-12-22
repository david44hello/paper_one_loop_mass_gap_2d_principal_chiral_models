-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, the vacuum part: smooth activity pairs and error families

* `ActPair.Smooth`: an activity pair with empty inventories, connected supports and eight normalized
  derivatives, measured from every site of the support.
* `ActPair.vacErr`: the error family of such a pair. Every label is anchored at each of its sites with
  equal weight.
* `toErr_reg`, `toErr_isCorrection`: the family is regular, or a correction.
* `toErr_setWeight`, `toErr_torusSum`, `toErr_bareSum`: its sums on the torus.
* `ErrFamily.add`: sums of families.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical MeasureTheory

variable {M : PCMGroupRep}

/-! ### 1. Smooth pairs -/

/-- Any two sites of `X` are joined by nearest-neighbor steps inside `X`. -/
def LatConn (X : Finset LatticeSite) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen
    (fun a b => a ∈ X ∧ b ∈ X ∧ |a.1 - b.1| + |a.2 - b.2| = 1) u v

/-- Any two sites of `X` are joined by nearest-neighbor steps inside `X`, on the torus. -/
def TorConn (m : ℕ) (X : Finset (TorusSite m)) : Prop :=
  ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen
    (fun a b => a ∈ X ∧ b ∈ X ∧ torusSiteDist m a b = 1) u v

lemma LatConn.union {X Y : Finset LatticeSite} (hX : LatConn X) (hY : LatConn Y) {p : LatticeSite}
    (h1 : p ∈ X) (h2 : p ∈ Y) : LatConn (X ∪ Y) := by
  have hX' : ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen
      (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ |a.1 - b.1| + |a.2 - b.2| = 1) u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩)
      _ _ (hX u hu v hv)
  have hY' : ∀ u ∈ Y, ∀ v ∈ Y, Relation.ReflTransGen
      (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ |a.1 - b.1| + |a.2 - b.2| = 1) u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩)
      _ _ (hY u hu v hv)
  intro u hu v hv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hX' u hu v hv
  · exact (hX' u hu p h1).trans (hY' p h2 v hv)
  · exact (hY' u hu p h2).trans (hX' p h1 v hv)
  · exact hY' u hu v hv

lemma TorConn.union {m : ℕ} {X Y : Finset (TorusSite m)} (hX : TorConn m X) (hY : TorConn m Y)
    {p : TorusSite m} (h1 : p ∈ X) (h2 : p ∈ Y) : TorConn m (X ∪ Y) := by
  have hX' : ∀ u ∈ X, ∀ v ∈ X, Relation.ReflTransGen
      (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ torusSiteDist m a b = 1) u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2.1, h.2.2⟩)
      _ _ (hX u hu v hv)
  have hY' : ∀ u ∈ Y, ∀ v ∈ Y, Relation.ReflTransGen
      (fun a b => a ∈ X ∪ Y ∧ b ∈ X ∪ Y ∧ torusSiteDist m a b = 1) u v := fun u hu v hv =>
    Relation.ReflTransGen.mono (fun a b h => ⟨Finset.mem_union_right _ h.1, Finset.mem_union_right _ h.2.1, h.2.2⟩)
      _ _ (hY u hu v hv)
  intro u hu v hv
  rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
  · exact hX' u hu v hv
  · exact (hX' u hu p h1).trans (hY' p h2 v hv)
  · exact (hY' u hu p h2).trans (hX' p h1 v hv)
  · exact hY' u hu v hv

/-- Labels with a nonzero activity have an empty inventory and a connected support. -/
structure ActPair.Plain (Per : ℕ → Prop) (P : ActPair M) : Prop where
  lat : ∀ l q, P.lat l q ≠ 0 → l.1.2 = ∅ ∧ LatConn l.1.1
  tor : ∀ m [NeZero m], Per m → ∀ l V, P.tor m l V ≠ 0 → l.1.2 = ∅ ∧ TorConn m l.1.1

/-- Eight normalized derivatives of every label, at every site of its support, with norm at most `w` for
the support exponent `A`. -/
structure ActPair.Smooth (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) (R : ℕ)
    (Per : ℕ → Prop) (A w : ℝ) (P : ActPair M) : Prop where
  lat : ∃ N : LLab → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → LLab.Ok R l) ∧
    (∀ l, ∀ a ∈ l.1.1, C8Bound M T (fun x => (latDistNat a x : ℝ)) t {q | SmallOn M (4 * t) l.1.1 q}
      (P.lat l) (N l)) ∧ HitLe A w N
  tor : ∀ m [NeZero m], Per m → ∃ N : TLab m → ℝ, (∀ l, 0 ≤ N l) ∧ (∀ l, N l ≠ 0 → TLab.Ok R l) ∧
    (∀ l, ∀ a ∈ l.1.1, C8Bound M T (fun x => (torusSiteDist m a x : ℝ)) t
      {V | SmallOnTorus M m (4 * t) l.1.1 V} (P.tor m l) (N l)) ∧ HitLe A w N

variable {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {t : ℝ} {R : ℕ} {Per : ℕ → Prop}
  {A w : ℝ} {P Q : ActPair M}

lemma ActPair.Smooth.mono {A' w' : ℝ} (h : P.Smooth T t R Per A' w) (hA : A ≤ A') (hw : w ≤ w') :
    P.Smooth T t R Per A w' := by
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    exact ⟨N, h1, h2, h3, h4.mono h1 hA hw⟩
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    exact ⟨N, h1, h2, h3, h4.mono h1 hA hw⟩

/-! ### 2. The error family of a pair -/

/-- The error family of a pair: every label is anchored at each of its sites with weight `1 / |X|`. -/
noncomputable def ActPair.vacErr (R : ℕ) (P : ActPair M) : ErrFamily M where
  bulk X s q := if ((0, 0) : LatticeSite) ∈ X then ((X.card : ℝ))⁻¹ * P.lat ((X, ∅), s) q else 0
  wind n o X s V := if o ∈ X ∧ ¬IsShort n R s then ((X.card : ℝ))⁻¹ * P.tor n ((X, ∅), s) V else 0

lemma latNorm_eq_dist (x : LatticeSite) : latNorm x = (latDistNat (0, 0) x : ℝ) := by
  rw [latDistNat_symm]
  unfold latNorm
  rw [← Int.cast_natCast (R := ℝ), latDistNat_cast]
  simp

/-- Shape, locality and symmetry of the family of a pair. -/
theorem toErr_str (h : P.Str R Per) (hp : P.Plain Per) : (P.vacErr R).Str R Per := by
  constructor
  · intro X s h1
    obtain ⟨q, hq⟩ := Function.ne_iff.mp h1
    simp only [ActPair.vacErr, Pi.zero_apply] at hq
    split_ifs at hq with h0
    · have h2 := right_ne_zero_of_mul hq
      obtain ⟨h3, -, -, h5⟩ := h.lat_shape _ q h2
      exact ⟨h3, h0, fun x hx => (hp.lat _ q h2).2 _ h0 _ hx, h5⟩
    · exact absurd rfl hq
  · intro X s q q' h1
    simp only [ActPair.vacErr]
    rw [h.lat_local ((X, ∅), s) q q' h1]
  · intro X s
    simp only [ActPair.vacErr]
    split_ifs
    · exact (h.lat_meas _).const_mul _
    · exact measurable_const
  · intro X s u v q
    simp only [ActPair.vacErr, h.lat_spin]
  · intro X s g q
    have h1 : ((0, 0) : LatticeSite) ∈ X.image (squareSym g) ↔ ((0, 0) : LatticeSite) ∈ X := by
      constructor
      · intro h
        obtain ⟨x, hx, hx'⟩ := Finset.mem_image.mp h
        rw [← squareSym_zero g] at hx'
        rwa [squareSym_injective g hx'] at hx
      · intro h
        rw [← squareSym_zero g]; exact Finset.mem_image_of_mem _ h
    have h2 := h.lat_square ((X, ∅), s) g q
    simp only [mapLabel, Finset.image_empty] at h2
    simp only [ActPair.vacErr, h1, Finset.card_image_of_injective _ (squareSym_injective g), h2]
  · intro m _ hm o X s h1
    obtain ⟨V, hV⟩ := Function.ne_iff.mp h1
    simp only [ActPair.vacErr, Pi.zero_apply] at hV
    split_ifs at hV with h0
    · have h2 := right_ne_zero_of_mul hV
      obtain ⟨h3, -, -, h5⟩ := h.tor_shape m hm _ V h2
      exact ⟨h3, h0.2, h0.1, fun x hx => (hp.tor m hm _ V h2).2 _ h0.1 _ hx, h5⟩
    · exact absurd rfl hV
  · intro m _ hm o X s V V' h1
    simp only [ActPair.vacErr]
    rw [h.tor_local m hm ((X, ∅), s) V V' h1]
  · intro m _ hm o X s
    simp only [ActPair.vacErr]
    split_ifs
    · exact (h.tor_meas m hm _).const_mul _
    · exact measurable_const

/-- The sum over the labels at one anchor is at most the site-hit norm. -/
lemma sum_anchor_le {Site Bond : Type*} [DecidableEq Site] [DecidableEq Bond] {N : CLabel Site Bond → ℝ}
    (h0 : ∀ l, 0 ≤ N l) (h : HitLe A w N) (o : Site) (S : Finset (Finset Site × ℕ)) :
    ∑ l ∈ S, Real.exp (A * l.2) * (if o ∈ l.1 then ((l.1.card : ℝ))⁻¹ * N ((l.1, ∅), l.2) else 0) ≤ w := by
  have hinj : Function.Injective fun l : Finset Site × ℕ => (((l.1, (∅ : Finset Bond)), l.2) : CLabel Site Bond) :=
    fun l l' h => by
      simp only [Prod.mk.injEq, and_true] at h
      exact Prod.ext h.1 h.2
  refine le_trans ?_ (h o (S.image fun l => ((l.1, ∅), l.2)))
  rw [Finset.sum_filter, Finset.sum_image fun x _ y _ hxy => hinj hxy]
  refine Finset.sum_le_sum fun l _ => ?_
  dsimp only
  split_ifs with ho
  · refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    refine mul_le_of_le_one_left (h0 _) (inv_le_one_of_one_le₀ ?_)
    exact_mod_cast Finset.card_pos.mpr ⟨o, ho⟩
  · rw [mul_zero]

/-- **The family of a smooth pair is regular.** -/
theorem toErr_reg {L : ℕ} {Cadm P' H : ℝ}
    (h : P.Str (levelRad H) (LevelPeriod M L Cadm H)) (hp : P.Plain (LevelPeriod M L Cadm H))
    (hs : P.Smooth T (terminalCutoff P' H) (levelRad H) (LevelPeriod M L Cadm H) A w) :
    (P.vacErr (levelRad H)).Reg T L Cadm P' H A w := by
  have h' := toErr_str h hp
  refine ⟨h'.bulk_shape, h'.bulk_local, h'.bulk_meas, h'.bulk_spin, h'.bulk_square, ?_, h'.wind_shape,
    h'.wind_local, h'.wind_meas, ?_⟩
  · obtain ⟨N, h1, h2, h3, h4⟩ := hs.lat
    refine ⟨fun l => if ((0, 0) : LatticeSite) ∈ l.1 then ((l.1.card : ℝ))⁻¹ * N ((l.1, ∅), l.2) else 0,
      fun l => ?_, fun X s => ?_, fun S => sum_anchor_le h1 h4 _ S⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (h1 _)
      · exact le_rfl
    · simp only [ActPair.vacErr]
      by_cases h0 : ((0, 0) : LatticeSite) ∈ X
      · simp only [h0, ite_true]
        have h5 := (h3 ((X, ∅), s) (0, 0) h0).const_mul ((X.card : ℝ))⁻¹
        rw [abs_of_nonneg (by positivity)] at h5
        have h6 : (fun x : LatticeSite => (latDistNat (0, 0) x : ℝ)) = latNorm :=
          funext fun x => (latNorm_eq_dist x).symm
        rwa [h6] at h5
      · simp only [h0, ite_false]
        exact C8Bound.zero le_rfl
  · intro m _ hm o
    obtain ⟨N, h1, h2, h3, h4⟩ := hs.tor m hm
    refine ⟨fun l => if o ∈ l.1 then ((l.1.card : ℝ))⁻¹ * N ((l.1, ∅), l.2) else 0,
      fun l => ?_, fun X s => ?_, fun S => sum_anchor_le h1 h4 _ S⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (h1 _)
      · exact le_rfl
    · simp only [ActPair.vacErr]
      by_cases h0 : o ∈ X
      · by_cases h7 : IsShort m (levelRad H) s
        · simp only [h0, h7, not_true, and_false, ite_false, ite_true]
          exact C8Bound.zero (mul_nonneg (by positivity) (h1 _))
        · simp only [h0, h7, not_false_iff, and_true, ite_true]
          have h5 := (h3 ((X, ∅), s) o h0).const_mul ((X.card : ℝ))⁻¹
          rwa [abs_of_nonneg (by positivity)] at h5
      · simp only [h0, false_and, ite_false]
        exact C8Bound.zero le_rfl

/-- The family of a bounded pair is bounded. -/
theorem toErr_bdd (h : P.Reg R Per A w) (hp : P.Plain Per) : (P.vacErr R).Bdd R Per A w := by
  have h' := toErr_str h.str hp
  refine ⟨h'.bulk_shape, h'.bulk_local, h'.bulk_meas, h'.bulk_spin, h'.bulk_square, ?_, h'.wind_shape,
    h'.wind_local, h'.wind_meas, ?_⟩
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    refine ⟨fun l => if ((0, 0) : LatticeSite) ∈ l.1 then ((l.1.card : ℝ))⁻¹ * N ((l.1, ∅), l.2) else 0,
      fun l => ?_, fun X s q => ?_, fun S => sum_anchor_le h1 h4 _ S⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (h1 _)
      · exact le_rfl
    · simp only [ActPair.vacErr]
      split_ifs
      · rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (h3 _ q) (by positivity)
      · rw [abs_zero]
  · intro m _ hm o
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    refine ⟨fun l => if o ∈ l.1 then ((l.1.card : ℝ))⁻¹ * N ((l.1, ∅), l.2) else 0,
      fun l => ?_, fun X s V => ?_, fun S => sum_anchor_le h1 h4 _ S⟩
    · dsimp only; split_ifs
      · exact mul_nonneg (by positivity) (h1 _)
      · exact le_rfl
    · simp only [ActPair.vacErr]
      by_cases h0 : o ∈ X
      · by_cases h7 : IsShort m R s
        · simp only [h0, h7, not_true, and_false, ite_false, ite_true, abs_zero]
          exact mul_nonneg (by positivity) (h1 _)
        · simp only [h0, h7, not_false_iff, and_true, ite_true]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (h3 _ V) (by positivity)
      · simp only [h0, false_and, ite_false, abs_zero]; exact le_rfl

/-- A bounded pair that vanishes on good supports gives a correction. -/
theorem toErr_isCorrection {L : ℕ} {Cadm P' H : ℝ}
    (h : P.Reg (levelRad H) (LevelPeriod M L Cadm H) A w) (hp : P.Plain (LevelPeriod M L Cadm H))
    (h1 : ∀ l q, GoodOn M (terminalCutoff P' H) l.1.1 q → P.lat l q = 0)
    (h2 : ∀ m [NeZero m], LevelPeriod M L Cadm H m → ∀ l V, GoodOnTorus M m (terminalCutoff P' H) l.1.1 V →
      P.tor m l V = 0) :
    (P.vacErr (levelRad H)).IsCorrection L Cadm P' H A w := by
  have h' := toErr_bdd h hp
  refine ⟨h'.bulk_shape, h'.bulk_local, h'.bulk_meas, h'.bulk_spin, h'.bulk_square, fun X s q hg => ?_,
    h'.bulk_bound, h'.wind_shape, h'.wind_local, h'.wind_meas, fun m _ hm o X s V hg => ?_, h'.wind_bound⟩
  · simp only [ActPair.vacErr, h1 ((X, ∅), s) q hg, mul_zero, ite_self]
  · simp only [ActPair.vacErr, h2 m hm ((X, ∅), s) V hg, mul_zero, ite_self]

/-! ### 3. Sums on the torus -/

/-- A short label of the torus, seen from a good anchor, has the activity of its lift. -/
lemma ActPair.Str.vac_lat_lift (hP : P.Str R Per) {m : ℕ} [NeZero m] (hm : Per m) {o : TorusSite m} {l : TLab m}
    (hg : GoodLift o l) (hs : IsShort m R l.2) (V : TorusConfig M m) :
    P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
  have hB : BondsIn (liftLabel o l).1.2 (liftLabel o l).1.1 := liftBonds_in o _ _
  have key : LatSmall m (liftLabel o l).1.1 → P.lat (liftLabel o l) (anchoredCfg V o) = P.tor m l V := by
    intro h
    have h1 := hP.compat m hm o (liftLabel o l) V hs h hB
    rw [hg] at h1; exact h1.symm
  by_cases h1 : P.lat (liftLabel o l) (anchoredCfg V o) = 0
  · by_cases h2 : P.tor m l V = 0
    · rw [h1, h2]
    · exact key (latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm l V h2).2.2.2) o)
  · exact key (latSmall_of_record hs (hP.lat_shape _ _ h1).2.2.2)

/-- The pair of the family of a pair has the same activities on the torus. -/
lemma errAct_vacErr (hP : P.Str R Per) {m : ℕ} [NeZero m] (hm : Per m) (hm4 : 4 ≤ m) (X : Finset (TorusSite m))
    (s : ℕ) (V : TorusConfig M m) :
    (errAct R (P.vacErr R)).tor m ((X, ∅), s) V = P.tor m ((X, ∅), s) V := by
  set l : TLab m := ((X, ∅), s) with hl
  have hempty : ∀ o, (liftLabel o l).1.2 = ∅ := fun o => by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    exact absurd (mem_liftBonds.mp he).2.2 (Finset.notMem_empty _)
  simp only [errAct, anchoredAct]
  split_ifs with hs
  · have h1 : ∀ o ∈ l.1.1.filter (fun o => GoodLift o l),
        (if (liftLabel o l).1.2 = ∅ then (P.vacErr R).bulk (liftLabel o l).1.1 (liftLabel o l).2
          (anchoredCfg V o) else 0) = ((l.1.1.card : ℝ))⁻¹ * P.tor m l V := by
      intro o ho
      obtain ⟨ho, hg⟩ := Finset.mem_filter.mp ho
      have h0 : ((0, 0) : LatticeSite) ∈ (liftLabel o l).1.1 := zero_mem_liftSet ho
      have hlab : (((liftLabel o l).1.1, (∅ : Finset LatticeBond)), (liftLabel o l).2) = liftLabel o l :=
        Prod.ext (Prod.ext rfl (hempty o).symm) rfl
      rw [ite_eq_left (hempty o)]
      simp only [ActPair.vacErr]
      rw [ite_eq_left h0, hlab, hP.vac_lat_lift hm hg hs V]
      by_cases h2 : P.tor m l V = 0
      · rw [h2, mul_zero, mul_zero]
      · have h3 := latSmall_liftSet (torSmall_of_record hs (hP.tor_shape m hm l V h2).2.2.2) o
        have h4 : (torLabel o (liftLabel o l)).1.1 = l.1.1 := by rw [hg]
        have h5 : l.1.1.card = (liftLabel o l).1.1.card := by
          rw [← h4]; exact Finset.card_image_of_injOn (h3.injOn o)
        rw [h5]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    by_cases h2 : P.tor m l V = 0
    · rw [h2, mul_zero, mul_zero]
    · have hOk := hP.tor_shape m hm l V h2
      rw [Finset.filter_true_of_mem fun o ho => goodLift_of_ok hm4 hOk hs ho]
      have h5 : (l.1.1.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hOk.2.1).ne'
      field_simp
  · rw [errWind_eq, ite_eq_left (rfl : l.1.2 = ∅)]
    simp only [ActPair.vacErr]
    have h1 : ∀ o : TorusSite m, (if o ∈ l.1.1 ∧ ¬IsShort m R l.2 then
        ((l.1.1.card : ℝ))⁻¹ * P.tor m ((l.1.1, ∅), l.2) V else 0) =
        if o ∈ l.1.1 then ((l.1.1.card : ℝ))⁻¹ * P.tor m l V else 0 := fun o => by
      simp only [hs, not_false_iff, and_true]; rfl
    rw [Finset.sum_congr rfl fun o _ => h1 o, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    by_cases h2 : P.tor m l V = 0
    · rw [h2, mul_zero, mul_zero]
    · have h5 : (l.1.1.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (hP.tor_shape m hm l V h2).2.1).ne'
      field_simp

/-- The sum of a pair over all supports and loads. -/
noncomputable def ActPair.total (P : ActPair M) (m : ℕ) (V : TorusConfig M m) : ℝ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩
    ∑ X : Finset (TorusSite m), ∑' s : ℕ, P.tor m ((X, ∅), s) V

/-- The sum of a pair over all good supports and all loads. -/
noncomputable def ActPair.goodTotal (P : ActPair M) (t : ℝ) (m : ℕ) (V : TorusConfig M m) : ℝ :=
  if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩
    ∑ X : Finset (TorusSite m), if GoodOnTorus M m t X V then ∑' s : ℕ, P.tor m ((X, ∅), s) V else 0

lemma ActPair.total_eq (P : ActPair M) (m : ℕ) [NeZero m] (V : TorusConfig M m) :
    P.total m V = ∑ X : Finset (TorusSite m), ∑' s : ℕ, P.tor m ((X, ∅), s) V := by
  unfold ActPair.total; rw [dite_eq_right (NeZero.ne m)]

lemma ActPair.goodTotal_eq (P : ActPair M) (t : ℝ) (m : ℕ) [NeZero m] (V : TorusConfig M m) :
    P.goodTotal t m V = ∑ X : Finset (TorusSite m),
      if GoodOnTorus M m t X V then ∑' s : ℕ, P.tor m ((X, ∅), s) V else 0 := by
  unfold ActPair.goodTotal; rw [dite_eq_right (NeZero.ne m)]

section Sums

variable {L : ℕ} {Cadm P' H : ℝ}

/-- Weight of a support in the family of a pair, on good supports. -/
theorem toErr_setWeight (hR : 1 ≤ levelRad H) (hA : 0 ≤ A) (ht : 0 < terminalCutoff P' H)
    (h : P.Str (levelRad H) (LevelPeriod M L Cadm H)) (hp : P.Plain (LevelPeriod M L Cadm H))
    (hs : P.Smooth T (terminalCutoff P' H) (levelRad H) (LevelPeriod M L Cadm H) A w) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (hm4 : 4 ≤ m) (V : TorusConfig M m) (X : Finset (TorusSite m))
    (hX : GoodOnTorus M m (terminalCutoff P' H) X V) :
    (P.vacErr (levelRad H)).setWeight (levelRad H) m V X = ∑' s : ℕ, P.tor m ((X, ∅), s) V := by
  have hreg := toErr_reg h hp hs
  have h1 := masked_setWeight hreg.str (terminalCutoff P' H) m hm4 V X
  have h2 := setWeight_eq (masked_bdd hreg ht) hA hR m hm V X
  rw [h1, maskedReg, ite_eq_left hX] at h2
  rw [h2]
  refine tsum_congr fun s => ?_
  rw [errAct_masked_tor hreg.str _ m hm4, ite_eq_left hX, errAct_vacErr h hm hm4]

/-- The masked torus sum of the family of a pair is the sum over all good supports. -/
theorem toErr_torusSum (hR : 1 ≤ levelRad H) (hA : 0 ≤ A) (ht : 0 < terminalCutoff P' H)
    (h : P.Str (levelRad H) (LevelPeriod M L Cadm H)) (hp : P.Plain (LevelPeriod M L Cadm H))
    (hs : P.Smooth T (terminalCutoff P' H) (levelRad H) (LevelPeriod M L Cadm H) A w) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) (hm4 : 4 ≤ m) (V : TorusConfig M m) :
    (P.vacErr (levelRad H)).torusSum (levelRad H) m (terminalCutoff P' H) V =
      P.goodTotal (terminalCutoff P' H) m V := by
  have hreg := toErr_reg h hp hs
  rw [torusSum_eq_bareSum, bareSum_eq (masked_bdd hreg ht) hA hR m hm V, ActPair.goodTotal_eq]
  refine Finset.sum_congr rfl fun X _ => ?_
  simp only [errAct_masked_tor hreg.str _ m hm4, errAct_vacErr h hm hm4]
  split_ifs
  · rfl
  · exact tsum_zero

/-- The torus sum without masks of the family of a bounded pair. -/
theorem toErr_bareSum (hR : 1 ≤ R) (hA : 0 ≤ A) (h : P.Reg R Per A w) (hp : P.Plain Per) {m : ℕ} [NeZero m]
    (hm : Per m) (hm4 : 4 ≤ m) (V : TorusConfig M m) :
    (P.vacErr R).bareSum R m V = P.total m V := by
  rw [bareSum_eq (toErr_bdd h hp) hA hR m hm V, ActPair.total_eq]
  exact Finset.sum_congr rfl fun X _ => tsum_congr fun s => errAct_vacErr h.str hm hm4 X s V

end Sums

end PCMMassGap
