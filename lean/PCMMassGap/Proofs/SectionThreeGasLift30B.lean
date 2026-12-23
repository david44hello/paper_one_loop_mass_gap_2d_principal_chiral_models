-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasLiftBase30B
import Mathlib

/-!
# Section 3, the gas of one step: lifting weights from the tori to the plane

`v1.tex` lines 1151-1165, `[SharpO4, pp. 39-41]`. No kernel and no density enters.

* `centerLift`: the lift of a site of the torus that is nearest to the origin.
* `AnchoredW.toFam`: a bulk label is read on one torus on which its load is short, at the configuration
  `q ∘ centerLift`. The winding labels are the weights with loads that are not short.
* `lift_err`: this family is regular, and its set weights are the given ones.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
  {Cadm P H A cap : ℝ} {w : AnchoredW M}

/-! ### 1. Lifts of sites and of connected sets -/

/-- The lift of a site seen from `o`, at the same distance from the origin. -/
noncomputable def centerLift {m : ℕ} [NeZero m] (o x : TorusSite m) : LatticeSite := (exists_torMap_eq o x).choose

lemma torMap_centerLift {m : ℕ} [NeZero m] (o x : TorusSite m) : torMap o (centerLift o x) = x :=
  (exists_torMap_eq o x).choose_spec.1

lemma centerLift_dist {m : ℕ} [NeZero m] (o x : TorusSite m) :
    latDistNat (centerLift o x) (0, 0) = torusSiteDist m o x := (exists_torMap_eq o x).choose_spec.2

/-- A site near the origin is the lift of its placement. -/
lemma centerLift_torMap {m : ℕ} [NeZero m] (o : TorusSite m) {x : LatticeSite} (hx : 4 * latDistNat x (0, 0) ≤ m) :
    centerLift o (torMap o x) = x := by
  have hm : 0 < m := NeZero.pos m
  have h1 : torusSiteDist m o (torMap o x) = latDistNat x (0, 0) := by
    have h2 := torusSiteDist_torMap o x (0, 0) (by omega)
    rw [torMap_zero] at h2
    rw [← h2]
    exact torusSiteDist_symm m _ _
  refine torMap_inj o (torMap_centerLift o _) ?_
  have h3 := latDistNat_triangle (centerLift o (torMap o x)) (0, 0) x
  rw [centerLift_dist, h1, latDistNat_symm (0, 0) x] at h3
  omega

/-- A connected small set of the torus has a connected lift. -/
lemma latConnected_liftSet {m : ℕ} [NeZero m] {X : Finset (TorusSite m)} {o : TorusSite m} (hX : TorSmall m X)
    (ho : o ∈ X) (hc : TorusConnected m o X) : LatConnected (liftSet o X) := by
  have hmem : ∀ z ∈ X, centerLift o z ∈ liftSet o X := fun z hz =>
    mem_liftSet.mpr ⟨by rw [centerLift_dist]; exact hX o ho z hz, by rwa [torMap_centerLift]⟩
  intro x hx
  obtain ⟨h1, h2⟩ := mem_liftSet.mp hx
  have h3 := (hc _ h2).lift (p := fun u v => u ∈ liftSet o X ∧ v ∈ liftSet o X ∧ |u.1 - v.1| + |u.2 - v.2| = 1)
    (centerLift o) fun a b hab => by
      refine ⟨hmem a hab.1, hmem b hab.2.1, ?_⟩
      have h4 : 2 * latDistNat (centerLift o a) (centerLift o b) ≤ m := by
        have h5 := latDistNat_triangle (centerLift o a) (0, 0) (centerLift o b)
        rw [latDistNat_symm (0, 0) (centerLift o b), centerLift_dist, centerLift_dist] at h5
        have h6 := hX o ho a hab.1
        have h7 := hX o ho b hab.2.1
        omega
      have h5 := torusSiteDist_torMap o _ _ h4
      rw [torMap_centerLift, torMap_centerLift, hab.2.2] at h5
      rw [← latDistNat_cast, ← h5]; rfl
  have h4 : centerLift o o = (0, 0) := by
    have h5 := centerLift_torMap o (x := ((0, 0) : LatticeSite)) (by simp [latDistNat])
    rwa [torMap_zero] at h5
  simp only [Function.onFun] at h3
  rw [h4, centerLift_torMap o h1] at h3
  exact h3

/-! ### 2. The family -/

/-- The weights for every number `m`, zero for `m = 0`. -/
noncomputable def AnchoredW.at (w : AnchoredW M) (m : ℕ) (O : TorusSite m) (X : Finset (TorusSite m)) (s : ℕ)
    (V : TorusConfig M m) : ℝ := if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩; w m O X s V

lemma AnchoredW.at_eq (w : AnchoredW M) (m : ℕ) [NeZero m] (O : TorusSite m) (X : Finset (TorusSite m)) (s : ℕ) :
    w.at m O X s = w m O X s := by
  funext V
  unfold AnchoredW.at
  rw [dite_eq_right (NeZero.ne m)]

/-- An admitted period, larger than four, on which the load `s` is short. -/
noncomputable def famPer (M : PCMGroupRep) (L : ℕ) (Cadm H : ℝ) (s : ℕ) : ℕ :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose

lemma famPer_level (s : ℕ) : LevelPeriod M L Cadm H (famPer M L Cadm H s) :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose_spec.1

lemma famPer_short (s : ℕ) : IsShort (famPer M L Cadm H s) (levelRad H) s :=
  (lift_exists_period M L Cadm H (64 * s * levelRad H)).choose_spec.2

instance famPer_neZero (s : ℕ) : NeZero (famPer M L Cadm H s) :=
  ⟨by have := levelPeriod_four_le (famPer_level (M := M) (L := L) (Cadm := Cadm) (H := H) s); omega⟩

/-- The family of regular errors with the given weights. -/
noncomputable def AnchoredW.toFam (w : AnchoredW M) (L : ℕ) (Cadm H : ℝ) : ErrFamily M where
  bulk X s q := if BulkShape (levelRad H) X s then
    w (famPer M L Cadm H s) 0 (X.image (torMap 0)) s fun y => q (centerLift 0 y) else 0
  wind n o X s V := if IsShort n (levelRad H) s then 0 else w.at n o X s V

lemma BulkShape.small {R : ℕ} {X : Finset LatticeSite} {s m : ℕ} (h : BulkShape R X s) (hs : IsShort m R s) :
    LatSmall m X := latSmall_of_record hs h.2.2.2

lemma BulkShape.near {R : ℕ} {X : Finset LatticeSite} {s m : ℕ} (h : BulkShape R X s) (hs : IsShort m R s) :
    ∀ x ∈ X, 4 * latDistNat x (0, 0) ≤ m := fun x hx => h.small hs x hx _ h.2.1

lemma image_torMap_zero {m : ℕ} (X : Finset LatticeSite) :
    X.image (torMap (0 : TorusSite m)) = X.image (projTorus m) :=
  Finset.image_congr fun x _ => by unfold torMap; exact zero_add _

/-- **Independence of the period.** The bulk weight can be read on every torus on which the load is short. -/
lemma AnchoredW.bulk_eq (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m)
    {X : Finset LatticeSite} {s : ℕ} (hX : BulkShape (levelRad H) X s) (hs : IsShort m (levelRad H) s)
    (U : TorusConfig M m) (q : LatticeSite → M.G) (hU : ∀ x ∈ X, U (torMap 0 x) = q x) :
    (w.toFam L Cadm H).bulk X s q = w m 0 (X.image (torMap 0)) s U := by
  have hns := famPer_short (M := M) (L := L) (Cadm := Cadm) (H := H) s
  change (if BulkShape (levelRad H) X s then _ else _) = _
  rw [ite_eq_left hX, image_torMap_zero, image_torMap_zero]
  refine hw.period _ m (famPer_level s) hm X s hns hs hX.2.1 (fun x hx => ?_) _ _ fun x hx => ?_
  · simpa using hX.2.2.2.dist_le hx hX.2.1
  · have h1 : ∀ n : ℕ, projTorus n x = torMap (0 : TorusSite n) x := fun n => by
      unfold torMap; exact (zero_add _).symm
    rw [h1, h1, centerLift_torMap 0 (hX.near hns x hx), hU x hx]

/-- The weight at the anchor `o` is the bulk weight of the configuration seen from `o`. -/
lemma AnchoredW.place_eq (hw : w.Exact L Cadm H) {m : ℕ} [NeZero m] (hm : LevelPeriod M L Cadm H m)
    {X : Finset LatticeSite} {s : ℕ} (hX : BulkShape (levelRad H) X s) (hs : IsShort m (levelRad H) s)
    (o : TorusSite m) (V : TorusConfig M m) :
    w m o (X.image (torMap o)) s V = (w.toFam L Cadm H).bulk X s (anchoredCfg V o) := by
  rw [AnchoredW.bulk_eq hw hm hX hs (fun x => V (x + o)) _ fun x _ => ?_, ← hw.transl m hm 0 _ s hs o V, zero_add,
    Finset.image_image]
  · congr 1
    exact Finset.image_congr fun x _ => by simp only [Function.comp, torMap, zero_add]; exact add_comm _ _
  · unfold torMap anchoredCfg
    rw [zero_add, add_comm]

lemma BulkShape.square {R : ℕ} {X : Finset LatticeSite} {s : ℕ} (h : BulkShape R X s) (g : Fin 8) :
    BulkShape R (X.image (squareSym g)) s := by
  refine ⟨h.1, ?_, ?_, h.2.2.2.image_squareSym g⟩
  · rw [← squareSym_zero g]; exact Finset.mem_image_of_mem _ h.2.1
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have h1 := (h.2.2.1 y hy).lift (p := fun u v => u ∈ X.image (squareSym g) ∧ v ∈ X.image (squareSym g) ∧
      |u.1 - v.1| + |u.2 - v.2| = 1) (squareSym g) fun a b hab =>
        ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, by rw [squareSym_dist]; exact hab.2.2⟩
    simp only [Function.onFun] at h1
    rwa [squareSym_zero] at h1

lemma image_square_inv (g : Fin 8) (X : Finset LatticeSite) :
    (X.image (squareSym g)).image (squareSym (vac_inv g)) = X := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
  simp only [Function.comp, id]
  rw [vac_squareSym_eq, vac_squareSym_eq, vac_act_mul, vac_inv_mul, vac_act_zero]

/-! ### 3. The derivatives of a bulk label -/

/-- The bound of a weight on one torus is a bound of the bulk label. -/
lemma AnchoredW.bulk_C8 (hw : w.Exact L Cadm H) (ht : 0 < terminalCutoff P H) {m : ℕ} [NeZero m]
    (hm : LevelPeriod M L Cadm H m) {X : Finset LatticeSite} {s : ℕ} (hX : BulkShape (levelRad H) X s)
    (hs : IsShort m (levelRad H) s) {K : ℝ}
    (hK : C8Bound M T (fun x => (torusSiteDist m 0 x : ℝ)) (terminalCutoff P H)
      {V | SmallOnTorus M m (4 * terminalCutoff P H) (X.image (torMap 0)) V} (w m 0 (X.image (torMap 0)) s) K) :
    C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) X q}
      ((w.toFam L Cadm H).bulk X s) K := by
  have hlift : ∀ x ∈ X, centerLift (0 : TorusSite m) (torMap 0 x) = x := fun x hx =>
    centerLift_torMap 0 (hX.near hs x hx)
  have hnorm : ∀ y : TorusSite m, latNorm (centerLift 0 y) = (torusSiteDist m 0 y : ℝ) := fun y => by
    rw [← centerLift_dist, latNorm_eq]
  have h1 := hK.pullback (dist := latNorm) (dom := {q | SmallOn M (4 * terminalCutoff P H) X q})
    (centerLift (0 : TorusSite m))
    (fun y => by rw [hnorm]; exact ⟨by positivity, le_rfl⟩) fun q hq e h1 h2 => ?_
  · exact h1.congr (funext fun q => AnchoredW.bulk_eq hw hm hX hs _ q fun x hx => congrArg q (hlift x hx))
  · obtain ⟨f, hf1, hf2, rfl⟩ := exists_bond_lift (levelPeriod_four_le hm) 0 (hX.small hs) h1 h2
    rw [torusBondChord_torBond]
    have h3 : latBondChord M (anchoredCfg (fun y => q (centerLift 0 y)) (0 : TorusSite m)) f = latBondChord M q f := by
      unfold latBondChord anchoredCfg
      exact congrArg₂ M.chordDist (congrArg q (hlift _ hf1)) (congrArg q (hlift _ hf2))
    rw [h3]
    exact hq f hf1 hf2

/-- The least bound of eight derivatives. -/
noncomputable def leastC8 (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (P H : ℝ) (F : ErrFamily M)
    (l : Finset LatticeSite × ℕ) : ℝ :=
  sInf {K : ℝ | 0 ≤ K ∧ C8Bound M T latNorm (terminalCutoff P H)
    {q | SmallOn M (4 * terminalCutoff P H) l.1 q} (F.bulk l.1 l.2) K}

lemma leastC8_nonneg (F : ErrFamily M) (l : Finset LatticeSite × ℕ) : 0 ≤ leastC8 T P H F l :=
  Real.sInf_nonneg fun _ h => h.1

lemma leastC8_le {F : ErrFamily M} {l : Finset LatticeSite × ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) l.1 q}
      (F.bulk l.1 l.2) K) : leastC8 T P H F l ≤ K := csInf_le ⟨0, fun _ h => h.1⟩ ⟨hK, h⟩

lemma leastC8_bound {F : ErrFamily M} {l : Finset LatticeSite × ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) l.1 q}
      (F.bulk l.1 l.2) K) :
    C8Bound M T latNorm (terminalCutoff P H) {q | SmallOn M (4 * terminalCutoff P H) l.1 q}
      (F.bulk l.1 l.2) (leastC8 T P H F l) := fun r v hv q hq =>
  ⟨(h r v hv q hq).1, fun hr => le_csInf ⟨K, hK, h⟩ fun _ hK' => (hK'.2 r v hv q hq).2 hr⟩

/-- **G7a. Lifting of anchored weights.** Weights on all tori with the exact properties and a uniform norm are the
weights of one family of regular errors. The bulk label `(X, s)` is the weight of the image of `X` on a
torus whose period is large against `s`, at the configuration read off `ℤ²` in the centered cell. The
winding labels are the weights with loads that are not short.

O4: pp. 39-41. -/
theorem lift_err (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 2 ≤ L) {Cadm P H A cap : ℝ} (hcap : 0 ≤ cap) (hR : 1 ≤ levelRad H)
    (ht : 0 < terminalCutoff P H) (w : AnchoredW M)
    (hw : w.Exact L Cadm H) (hb : w.Bound T L Cadm P H A cap) :
    ∃ F : ErrFamily M, F.Reg T L Cadm P H A cap ∧
      ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H m → ∀ V X,
        F.setWeight (levelRad H) m V X = w.total m V X := by
  have hzero : ∀ {X s}, ¬BulkShape (levelRad H) X s → (w.toFam L Cadm H).bulk X s = fun _ => 0 := fun h =>
    funext fun q => ite_eq_right h
  have hsome : ∀ l : Finset LatticeSite × ℕ, ∃ K : ℝ, 0 ≤ K ∧ C8Bound M T latNorm (terminalCutoff P H)
      {q | SmallOn M (4 * terminalCutoff P H) l.1 q} ((w.toFam L Cadm H).bulk l.1 l.2) K := by
    intro l
    by_cases hX : BulkShape (levelRad H) l.1 l.2
    · obtain ⟨N, h1, h2, -⟩ := hb _ (famPer_level l.2) 0
      exact ⟨_, h1 _, AnchoredW.bulk_C8 hw ht (famPer_level l.2) hX (famPer_short l.2) (h2 _ l.2)⟩
    · exact ⟨0, le_rfl, by rw [hzero hX]; exact C8Bound.zero le_rfl⟩
  refine ⟨w.toFam L Cadm H, ?_, fun m _ hm V X => ?_⟩
  · constructor
    · intro X s h
      by_contra h1
      exact h (hzero h1)
    · intro X s q q' h
      by_cases hX : BulkShape (levelRad H) X s
      · rw [AnchoredW.bulk_eq hw (famPer_level s) hX (famPer_short s) (fun y => q (centerLift 0 y)) q' fun x hx => ?_]
        · exact ite_eq_left hX
        · rw [centerLift_torMap 0 (hX.near (famPer_short s) x hx), h x hx]
      · rw [hzero hX]
    · intro X s
      by_cases hX : BulkShape (levelRad H) X s
      · have h1 : (w.toFam L Cadm H).bulk X s = fun q => w (famPer M L Cadm H s) 0 (X.image (torMap 0)) s
            fun y => q (centerLift 0 y) := funext fun q => ite_eq_left hX
        rw [h1]
        exact (hw.meas _ (famPer_level s) _ _ _).comp (measurable_pi_iff.mpr fun y => measurable_pi_apply _)
      · rw [hzero hX]; exact measurable_const
    · intro X s u v q
      by_cases hX : BulkShape (levelRad H) X s
      · change (if BulkShape (levelRad H) X s then _ else _) = if BulkShape (levelRad H) X s then _ else _
        rw [ite_eq_left hX, ite_eq_left hX]
        exact hw.spin _ (famPer_level s) _ _ _ (famPer_short s) u v _
      · rw [hzero hX]
    · intro X s g q
      by_cases hX : BulkShape (levelRad H) X s
      · have hns := famPer_short (M := M) (L := L) (Cadm := Cadm) (H := H) s
        rw [AnchoredW.bulk_eq hw (famPer_level s) (hX.square g) hns (fun y => q (centerLift 0 y)) q fun x hx =>
            congrArg q (centerLift_torMap 0 ((hX.square g).near hns x hx)),
          AnchoredW.bulk_eq hw (famPer_level s) hX hns (fun y => q (centerLift 0 (coarseTurn _ g y))) _ fun x hx => ?_]
        · rw [← hw.square _ (famPer_level s) _ s hns g fun y => q (centerLift 0 y)]
          congr 1
          rw [Finset.image_image, Finset.image_image]
          refine Finset.image_congr fun x _ => ?_
          simp only [Function.comp, torMap, zero_add]
          exact vac_proj_sym _ g x
        · have h1 : coarseTurn (famPer M L Cadm H s) g (torMap 0 x) = torMap 0 (squareSym g x) := by
            unfold torMap; rw [zero_add, zero_add]; exact (vac_proj_sym _ g x).symm
          rw [h1, centerLift_torMap 0 ((hX.square g).near hns _ (Finset.mem_image_of_mem _ hx))]
      · have hX' : ¬BulkShape (levelRad H) (X.image (squareSym g)) s := fun h => hX (by
          have h1 := h.square (vac_inv g)
          rwa [image_square_inv] at h1)
        rw [hzero hX, hzero hX']
    · refine ⟨leastC8 T P H (w.toFam L Cadm H), leastC8_nonneg _, fun X s => ?_, fun Λ => ?_⟩
      · obtain ⟨K, hK, h⟩ := hsome (X, s)
        exact leastC8_bound (l := (X, s)) hK h
      · -- one torus for the whole sum
        set Λ' := Λ.filter fun l => BulkShape (levelRad H) l.1 l.2 with hΛ'
        obtain ⟨m, hm, hk⟩ := lift_exists_period M L Cadm H (∑ l ∈ Λ', 64 * l.2 * levelRad H)
        have hsh : ∀ l ∈ Λ', IsShort m (levelRad H) l.2 := fun l hl => by
          have h1 := Finset.single_le_sum (f := fun l : Finset LatticeSite × ℕ => 64 * l.2 * levelRad H)
            (fun _ _ => Nat.zero_le _) hl
          unfold IsShort
          omega
        have : NeZero m := ⟨by have := levelPeriod_four_le hm; omega⟩
        obtain ⟨N, h1, h2, h3⟩ := hb m hm 0
        have h4 : ∑ l ∈ Λ, Real.exp (A * l.2) * leastC8 T P H (w.toFam L Cadm H) l =
            ∑ l ∈ Λ', Real.exp (A * l.2) * leastC8 T P H (w.toFam L Cadm H) l := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun l hl hl' => ?_
          have h5 : ¬BulkShape (levelRad H) l.1 l.2 := fun h => hl' (Finset.mem_filter.mpr ⟨hl, h⟩)
          have h6 : leastC8 T P H (w.toFam L Cadm H) l = 0 := le_antisymm
            (leastC8_le le_rfl (by rw [hzero h5]; exact C8Bound.zero le_rfl)) (leastC8_nonneg _ _)
          rw [h6, mul_zero]
        let φ : Finset LatticeSite × ℕ → Finset (TorusSite m) × ℕ := fun l => (l.1.image (torMap 0), l.2)
        have hinj : Set.InjOn φ (Λ' : Set (Finset LatticeSite × ℕ)) := by
          intro l hl l' hl' h
          have hX := (Finset.mem_filter.mp hl).2
          have hX' := (Finset.mem_filter.mp hl').2
          have e1 : l.1.image (torMap (0 : TorusSite m)) = l'.1.image (torMap 0) :=
            congrArg (fun p : Finset (TorusSite m) × ℕ => p.1) h
          have e2 : l.2 = l'.2 := congrArg (fun p : Finset (TorusSite m) × ℕ => p.2) h
          refine Prod.ext ?_ e2
          rw [← liftSet_image (0 : TorusSite m) (hX.small (hsh l hl)) hX.2.1,
            ← liftSet_image (0 : TorusSite m) (hX'.small (hsh l' hl')) hX'.2.1, e1]
        rw [h4]
        calc ∑ l ∈ Λ', Real.exp (A * l.2) * leastC8 T P H (w.toFam L Cadm H) l
            ≤ ∑ l ∈ Λ', Real.exp (A * (φ l).2) * N (φ l) :=
              Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left (leastC8_le (h1 _)
                (AnchoredW.bulk_C8 hw ht hm (Finset.mem_filter.mp hl).2 (hsh l hl) (h2 _ l.2))) (Real.exp_pos _).le
          _ = ∑ l ∈ Λ'.image φ, Real.exp (A * l.2) * N l :=
              (Finset.sum_image (f := fun l : Finset (TorusSite m) × ℕ => Real.exp (A * l.2) * N l) hinj).symm
          _ ≤ cap := h3 _
    · intro n _ hn o X s h
      obtain ⟨V, hV⟩ := Function.ne_iff.mp h
      change (if IsShort n (levelRad H) s then 0 else w.at n o X s V) ≠ 0 at hV
      split_ifs at hV with hs
      · exact absurd rfl hV
      · rw [AnchoredW.at_eq] at hV
        obtain ⟨h1, h2, h3, h4⟩ := hw.shape n hn o X s V hV
        exact ⟨h1, hs, h2, h3, h4⟩
    · intro n _ hn o X s V V' h
      change (if IsShort n (levelRad H) s then 0 else w.at n o X s V) =
        if IsShort n (levelRad H) s then 0 else w.at n o X s V'
      rw [AnchoredW.at_eq, hw.loc n hn o X s V V' h]
    · intro n _ hn o X s
      change Measurable fun V => if IsShort n (levelRad H) s then 0 else w.at n o X s V
      split_ifs
      · exact measurable_const
      · rw [AnchoredW.at_eq]; exact hw.meas n hn o X s
    · intro n _ hn o
      obtain ⟨N, h1, h2, h3⟩ := hb n hn o
      refine ⟨N, h1, fun X s => ?_, h3⟩
      by_cases hs : IsShort n (levelRad H) s
      · have h4 : (w.toFam L Cadm H).wind n o X s = fun _ => 0 := funext fun V => ite_eq_left hs
        rw [h4]; exact C8Bound.zero (h1 _)
      · have h4 : (w.toFam L Cadm H).wind n o X s = w n o X s := funext fun V => by
          rw [← AnchoredW.at_eq w]; exact ite_eq_right hs
        rw [h4]; exact h2 X s
  · -- the weights of the supports
    unfold ErrFamily.setWeight AnchoredW.total
    refine Finset.sum_congr rfl fun o _ => ?_
    obtain ⟨s₀, hs₀⟩ := hw.fin m hm
    let f : Finset LatticeSite × ℕ → ℝ := fun l =>
      if IsShort m (levelRad H) l.2 ∧ l.1.image (fun x => o + projTorus m x) = X then
        (w.toFam L Cadm H).bulk l.1 l.2 (anchoredCfg V o) else 0
    let i : ℕ → Finset LatticeSite × ℕ := fun s => (liftSet o X, s)
    have hi : Function.Injective i := fun s s' h => (Prod.mk.inj h).2
    have hsupp : Function.support f ⊆ Set.range i := by
      intro l hl
      have h1 : f l ≠ 0 := hl
      simp only [f] at h1
      split_ifs at h1 with h2
      · have hX : BulkShape (levelRad H) l.1 l.2 := by
          by_contra h3; exact h1 (congrFun (hzero h3) _)
        refine ⟨l.2, Prod.ext ?_ rfl⟩
        change liftSet o X = l.1
        rw [← h2.2]
        exact liftSet_image o (hX.small h2.1) hX.2.1
      · exact absurd rfl h1
    -- the short part and the winding part at one load
    have hone : ∀ s, f (i s) + (w.toFam L Cadm H).wind m o X s V = w m o X s V := by
      intro s
      have hwd : (w.toFam L Cadm H).wind m o X s V = if IsShort m (levelRad H) s then 0 else w m o X s V := by
        rw [← AnchoredW.at_eq w]; rfl
      rw [hwd]
      by_cases hs : IsShort m (levelRad H) s
      · rw [ite_eq_left hs, add_zero]
        by_cases hgood : BulkShape (levelRad H) (liftSet o X) s ∧ (liftSet o X).image (torMap o) = X
        · have h1 : f (i s) = (w.toFam L Cadm H).bulk (liftSet o X) s (anchoredCfg V o) := ite_eq_left ⟨hs, hgood.2⟩
          rw [h1, ← AnchoredW.place_eq hw hm hgood.1 hs o V, hgood.2]
        · have h1 : f (i s) = 0 := by
            simp only [f, i]
            split_ifs with h2
            · exact congrFun (hzero fun h3 => hgood ⟨h3, h2.2⟩) _
            · rfl
          rw [h1]
          by_contra h2
          obtain ⟨h3, h4, h5, h6⟩ := hw.shape m hm o X s V (Ne.symm h2)
          have h7 := torSmall_of_record hs h6
          have h8 := image_liftSet h7 h4
          exact hgood ⟨⟨h3, zero_mem_liftSet h4, latConnected_liftSet h7 h4 h5,
            latRecord_of_torus hs o (latSmall_liftSet h7 o) ⟨_, zero_mem_liftSet h4⟩ (by rw [h8]; exact h6)⟩, h8⟩
      · have h1 : f (i s) = 0 := ite_eq_right fun h => hs h.1
        rw [h1, zero_add, ite_eq_right hs]
    have hfin : ∀ g : ℕ → ℝ, (∀ s, s₀ < s → g s = 0) → Summable g := fun g hg =>
      summable_of_ne_finset_zero (s := Finset.range (s₀ + 1)) fun s hs =>
        hg s (by rw [Finset.mem_range] at hs; omega)
    have hw0 : ∀ s, s₀ < s → (w.toFam L Cadm H).wind m o X s V = 0 := fun s hs => by
      change (if IsShort m (levelRad H) s then 0 else w.at m o X s V) = 0
      rw [AnchoredW.at_eq, hs₀ o X s V hs]; split_ifs <;> rfl
    have hf0 : ∀ s, s₀ < s → f (i s) = 0 := fun s hs => by
      have h1 := hone s
      rwa [hw0 s hs, add_zero, hs₀ o X s V hs] at h1
    change ∑' l, f l + ∑' s, (w.toFam L Cadm H).wind m o X s V = _
    rw [← hi.tsum_eq hsupp, ← (hfin _ hf0).tsum_add (hfin _ hw0)]
    exact tsum_congr hone

end PCMMassGap
