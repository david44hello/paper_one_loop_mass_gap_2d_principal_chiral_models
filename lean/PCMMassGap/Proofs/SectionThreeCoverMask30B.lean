-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCoverClusAct30B
import Mathlib

/-!
# Section 3, the cover: masks

* Good sets are measurable, invariant under multiplication, and covariant under translations and the square
  group.
* `ErrFamily.masked`: an error family with its masks written into the labels. It is bounded everywhere.
* `badAct`: the part of a pair on supports that contain a bad bond.
* `errAct_str`: the structure of the pair of an error family, without bounds.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical MeasureTheory

variable {M : PCMGroupRep}

/-! ### 1. Chords -/

lemma chordDist_comm_cov (M : PCMGroupRep) (u v : M.G) : M.chordDist u v = M.chordDist v u := by
  have h : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, frobNormSq (-A) = frobNormSq A := by
    intro A; unfold frobNormSq frobInner; simp
  unfold PCMGroupRep.chordDist
  rw [← h, neg_sub]

lemma measurable_chordDist_one_cov (M : PCMGroupRep) : Measurable fun g : M.G => M.chordDist g 1 := by
  have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.conjTranspose) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  exact (Real.continuous_sqrt.comp (hfrob.comp (M.ρ_continuous.sub continuous_const))).measurable

lemma measurable_chordDist_cov (M : PCMGroupRep) {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → M.G}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => M.chordDist (f ω) (g ω) := by
  have h1 : (fun ω => M.chordDist (f ω) (g ω)) = fun ω => M.chordDist ((g ω)⁻¹ * f ω) 1 := by
    funext ω
    have h2 := chordDist_mul_left M (g ω) ((g ω)⁻¹ * f ω) 1
    rw [mul_inv_cancel_left, mul_one] at h2; exact h2
  rw [h1]
  exact (measurable_chordDist_one_cov M).comp (hg.inv.mul hf)

lemma latBondChord_mul (q : LatticeSite → M.G) (u v : M.G) (e : LatticeBond) :
    latBondChord M (fun x => u * q x * v) e = latBondChord M q e := by
  unfold latBondChord; rw [chordDist_mul_right, chordDist_mul_left]

lemma measurable_latBondChord (e : LatticeBond) :
    Measurable fun q : LatticeSite → M.G => latBondChord M q e :=
  measurable_chordDist_cov M (measurable_pi_apply _) (measurable_pi_apply _)

lemma latBondChord_square (g : Fin 8) (q : LatticeSite → M.G) (e : LatticeBond) :
    latBondChord M (fun x => q (squareSym g x)) e = latBondChord M q (squareBond g e) := by
  unfold latBondChord
  rcases squareBond_ends g e with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, chordDist_comm_cov]

/-! ### 2. Good sets -/

lemma goodOn_mul (t : ℝ) (X : Finset LatticeSite) (q : LatticeSite → M.G) (u v : M.G) :
    GoodOn M t X (fun x => u * q x * v) ↔ GoodOn M t X q := by
  unfold GoodOn; simp only [latBondChord_mul]

lemma measurableSet_goodOn (t : ℝ) (X : Finset LatticeSite) : MeasurableSet {q | GoodOn M t X q} := by
  unfold GoodOn
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_latBondChord e) measurable_const

lemma measurableSet_goodOnTorus {m : ℕ} [NeZero m] (t : ℝ) (X : Finset (TorusSite m)) :
    MeasurableSet {V | GoodOnTorus M m t X V} := by
  unfold GoodOnTorus
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le ?_ measurable_const
  exact measurable_chordDist_cov M (measurable_pi_apply _) (measurable_pi_apply _)

lemma goodOn_local (t : ℝ) (X : Finset LatticeSite) {q q' : LatticeSite → M.G} (h : ∀ x ∈ X, q x = q' x) :
    GoodOn M t X q ↔ GoodOn M t X q' := by
  unfold GoodOn latBondChord
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  rw [h _ h1, h _ h2]

lemma goodOnTorus_local {m : ℕ} [NeZero m] (t : ℝ) (X : Finset (TorusSite m)) {V V' : TorusConfig M m}
    (h : ∀ x ∈ X, V x = V' x) : GoodOnTorus M m t X V ↔ GoodOnTorus M m t X V' := by
  unfold GoodOnTorus
  refine forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  have h3 : ∀ V : TorusConfig M m, torusBondChord M m V e = M.chordDist (V (bondEnd1 e)) (V (bondEnd2 e)) :=
    fun _ => rfl
  rw [h3, h3, h _ h1, h _ h2]

lemma GoodOn.mono {t : ℝ} {X Y : Finset LatticeSite} {q : LatticeSite → M.G} (h : GoodOn M t Y q)
    (hXY : X ⊆ Y) : GoodOn M t X q := fun e h1 h2 => h e (hXY h1) (hXY h2)

lemma GoodOnTorus.mono {m : ℕ} [NeZero m] {t : ℝ} {X Y : Finset (TorusSite m)} {V : TorusConfig M m}
    (h : GoodOnTorus M m t Y V) (hXY : X ⊆ Y) : GoodOnTorus M m t X V :=
  fun e h1 h2 => h e (hXY h1) (hXY h2)

lemma goodOn_tr (t : ℝ) (X : Finset LatticeSite) (a : LatticeSite) (q : LatticeSite → M.G) :
    GoodOn M t (X.image (latTr (latNeg a))) (fun x => q (latTr a x)) ↔ GoodOn M t X q := by
  have hmem : ∀ x, latTr (latNeg a) x ∈ X.image (latTr (latNeg a)) ↔ x ∈ X := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      exact latTr_injective _ hxy ▸ hy, fun h => Finset.mem_image_of_mem _ h⟩
  have hch : ∀ e, latBondChord M (fun x => q (latTr a x)) (bondTr (latNeg a) e) = latBondChord M q e := by
    intro e
    unfold latBondChord
    beta_reduce
    rw [latBondTip_tr, latTr_neg, show (bondTr (latNeg a) e).1 = latTr (latNeg a) e.1 from rfl, latTr_neg]
  constructor
  · intro h e h1 h2
    rw [← hch]
    exact h _ ((hmem _).mpr h1) (by rw [latBondTip_tr]; exact (hmem _).mpr h2)
  · intro h e h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, bondTr (latNeg a) f = e := ⟨bondTr a e, bondTr_neg' a e⟩
    rw [hch]
    rw [latBondTip_tr] at h2
    exact h f ((hmem _).mp h1) ((hmem _).mp h2)

lemma squareSym_inv_left (g : Fin 8) (x : LatticeSite) : squareSym (squareSymInv g) (squareSym g x) = x := by
  fin_cases g <;> simp [squareSym, squareSymInv]

lemma squareSym_inv_right (g : Fin 8) (x : LatticeSite) : squareSym g (squareSym (squareSymInv g) x) = x := by
  fin_cases g <;> simp [squareSym, squareSymInv]

lemma goodOn_square (t : ℝ) (X : Finset LatticeSite) (g : Fin 8) (q : LatticeSite → M.G) :
    GoodOn M t (X.image (squareSym g)) q ↔ GoodOn M t X (fun x => q (squareSym g x)) := by
  have hmem : ∀ x, squareSym g x ∈ X.image (squareSym g) ↔ x ∈ X := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h
      exact squareSym_injective g hxy ▸ hy, fun h => Finset.mem_image_of_mem _ h⟩
  constructor
  · intro h e h1 h2
    rw [latBondChord_square]
    refine h _ ?_ ?_ <;> rcases squareBond_ends g e with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3]; exact (hmem _).mpr h1
    · rw [h3]; exact (hmem _).mpr h2
    · rw [h4]; exact (hmem _).mpr h2
    · rw [h4]; exact (hmem _).mpr h1
  · intro h e h1 h2
    have h0 : ∀ y, y ∈ X.image (squareSym g) → squareSym (squareSymInv g) y ∈ X := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      rwa [squareSym_inv_left]
    have h5 := h (squareBond (squareSymInv g) e)
    unfold latBondChord at h5 ⊢
    rcases squareBond_ends (squareSymInv g) e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h3, h4] at h5 <;> beta_reduce at h5 <;> rw [squareSym_inv_right, squareSym_inv_right] at h5
    · exact h5 (h0 _ h1) (h0 _ h2)
    · rw [chordDist_comm_cov]; exact h5 (h0 _ h2) (h0 _ h1)

lemma smallOn_of_goodOn {t : ℝ} (ht : 0 < t) {X : Finset LatticeSite} {q : LatticeSite → M.G}
    (h : GoodOn M t X q) : SmallOn M (4 * t) X q := fun e h1 h2 => (h e h1 h2).trans_lt (by linarith)

lemma smallOnTorus_of_goodOnTorus {m : ℕ} [NeZero m] {t : ℝ} (ht : 0 < t) {X : Finset (TorusSite m)}
    {V : TorusConfig M m} (h : GoodOnTorus M m t X V) : SmallOnTorus M m (4 * t) X V :=
  fun e h1 h2 => (h e h1 h2).trans_lt (by linarith)

/-! ### 3. The part of a pair on bad supports -/

variable {R : ℕ} {Per : ℕ → Prop} {A w : ℝ} {P Q : ActPair M}

/-- The part of a pair on supports that contain a bond with chord above `t`. -/
noncomputable def badAct (t : ℝ) (P : ActPair M) : ActPair M where
  lat l q := if GoodOn M t l.1.1 q then 0 else P.lat l q
  tor m l V := if h : m = 0 then 0 else haveI : NeZero m := ⟨h⟩
    if GoodOnTorus M m t l.1.1 V then 0 else P.tor m l V

lemma badAct_tor (t : ℝ) (P : ActPair M) (m : ℕ) [NeZero m] (l : TLab m) (V : TorusConfig M m) :
    (badAct t P).tor m l V = if GoodOnTorus M m t l.1.1 V then 0 else P.tor m l V := by
  simp only [badAct]; rw [dite_eq_right (NeZero.ne m)]

lemma badAct_str (hPer : ∀ m, Per m → 4 ≤ m) (t : ℝ) (h : P.Str R Per) : (badAct t P).Str R Per := by
  constructor
  · intro l q h1
    simp only [badAct] at h1
    split_ifs at h1
    · exact absurd rfl h1
    · exact h.lat_shape l q h1
  · intro l q q' h1
    simp only [badAct, goodOn_local t l.1.1 h1, h.lat_local l q q' h1]
  · intro l
    exact Measurable.ite (measurableSet_goodOn t l.1.1) measurable_const (h.lat_meas l)
  · intro l u v q
    simp only [badAct, goodOn_mul, h.lat_spin]
  · intro l g q
    have h1 : GoodOn M t (mapLabel (squareSym g) (squareBond g) l).1.1 q ↔
        GoodOn M t l.1.1 (fun x => q (squareSym g x)) := goodOn_square t l.1.1 g q
    simp only [badAct, h1, h.lat_square]
  · intro m _ hm l V h1
    rw [badAct_tor] at h1
    split_ifs at h1
    · exact absurd rfl h1
    · exact h.tor_shape m hm l V h1
  · intro m _ hm l q q' h1
    rw [badAct_tor, badAct_tor]
    simp only [goodOnTorus_local t l.1.1 h1, h.tor_local m hm l q q' h1]
  · intro m _ hm l
    have h1 : (badAct t P).tor m l = fun V => if GoodOnTorus M m t l.1.1 V then 0 else P.tor m l V :=
      funext fun V => badAct_tor t P m l V
    rw [h1]
    exact Measurable.ite (measurableSet_goodOnTorus t l.1.1) measurable_const (h.tor_meas m hm l)
  · intro m _ hm o l V hs hS hD
    rw [badAct_tor]
    have h1 : GoodOnTorus M m t (torLabel o l).1.1 V ↔ GoodOn M t l.1.1 (anchoredCfg V o) :=
      goodOn_iff_torus (hPer m hm) t V o hS
    simp only [badAct, h1, h.compat m hm o l V hs hS hD]

lemma badAct_reg (hPer : ∀ m, Per m → 4 ≤ m) (t : ℝ) (h : P.Reg R Per A w) :
    (badAct t P).Reg R Per A w := by
  refine (badAct_str hPer t h.str).reg ?_ fun m _ hm => ?_
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat_bound
    refine ⟨N, h1, h2, fun l q => ?_, h4⟩
    simp only [badAct]; split_ifs
    · rw [abs_zero]; exact h1 l
    · exact h3 l q
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.tor_bound m hm
    refine ⟨N, h1, h2, fun l q => ?_, h4⟩
    rw [badAct_tor]; split_ifs
    · rw [abs_zero]; exact h1 l
    · exact h3 l q

/-! ### 4. Structure of the pair of an error family -/

/-- Shape, locality and symmetry of an error family, without bounds. -/
structure ErrFamily.Str (R : ℕ) (Per : ℕ → Prop) (F : ErrFamily M) : Prop where
  bulk_shape : ∀ X s, F.bulk X s ≠ 0 → BulkShape R X s
  bulk_local : ∀ X s, DependsOnSites X (F.bulk X s)
  bulk_meas : ∀ X s, Measurable (F.bulk X s)
  bulk_spin : ∀ X s (u v : M.G) q, F.bulk X s (fun x => u * q x * v) = F.bulk X s q
  bulk_square : ∀ X s (g : Fin 8) q,
    F.bulk (X.image (squareSym g)) s q = F.bulk X s (fun x => q (squareSym g x))
  wind_shape : ∀ n [NeZero n], Per n → ∀ o X s, F.wind n o X s ≠ 0 → WindShape R n o X s
  wind_local : ∀ n [NeZero n], Per n → ∀ o X s, DependsOnSites X (F.wind n o X s)
  wind_meas : ∀ n [NeZero n], Per n → ∀ o X s, Measurable (F.wind n o X s)

lemma ErrFamily.Reg.str {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
    {Cadm P H A cap : ℝ} {F : ErrFamily M} (h : F.Reg T L Cadm P H A cap) :
    F.Str (levelRad H) (LevelPeriod M L Cadm H) :=
  ⟨h.bulk_shape, h.bulk_local, h.bulk_meas, h.bulk_spin, h.bulk_square, h.wind_shape, h.wind_local,
    h.wind_meas⟩

lemma ErrFamily.Str.bulk_ok {F : ErrFamily M} (hF : F.Str R Per) (l : LLab) (q : LatticeSite → M.G)
    (h : (if l.1.2 = ∅ then F.bulk l.1.1 l.2 q else 0) ≠ 0) :
    LLab.Ok R l ∧ ((0, 0) : LatticeSite) ∈ l.1.1 := by
  split_ifs at h with hD
  · obtain ⟨h1, h2, -, h4⟩ := hF.bulk_shape _ _ (fun h0 => h (by rw [h0]; rfl))
    exact ⟨⟨h1, ⟨_, h2⟩, fun e he => by rw [hD] at he; exact absurd he (Finset.notMem_empty e), h4⟩, h2⟩
  · exact absurd rfl h

lemma ErrFamily.Str.wind_ok {F : ErrFamily M} (hF : F.Str R Per) (m : ℕ) [NeZero m] (hm : Per m)
    (l : TLab m) (V : TorusConfig M m) (h : errWind F m l V ≠ 0) :
    TLab.Ok R l ∧ ¬IsShort m R l.2 := by
  rw [errWind_eq] at h
  split_ifs at h with hD
  · obtain ⟨o, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨h1, h2, h3, -, h5⟩ := hF.wind_shape m hm o _ _ (fun h0 => h1 (by rw [h0]; rfl))
    exact ⟨⟨h1, ⟨_, h3⟩, fun e he => by rw [hD] at he; exact absurd he (Finset.notMem_empty e), h5⟩, h2⟩
  · exact absurd rfl h

/-- The pair of an error family has all the structure of an activity pair, also without bounds. -/
theorem errAct_str {F : ErrFamily M} (hF : F.Str R Per) : (errAct R F).Str R Per := by
  constructor
  · intro l q h
    obtain ⟨a, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact latOk_of_unTr (hF.bulk_ok _ _ h1).1
  · intro l q q' h
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    split_ifs
    · refine hF.bulk_local _ _ _ _ fun x hx => ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      beta_reduce
      rw [latTr_neg]; exact h y hy
    · rfl
  · intro l
    refine Finset.measurable_fun_sum _ fun a _ => ?_
    dsimp only
    split_ifs
    · exact (hF.bulk_meas _ _).comp (measurable_pi_iff.mpr fun x => measurable_pi_apply _)
    · exact measurable_const
  · intro l u v q
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [hF.bulk_spin _ _ u v fun x => q (latTr a x)]
  · intro l g q
    change ∑ a ∈ l.1.1.image (squareSym g), _ = _
    rw [Finset.sum_image fun x _ y _ h => squareSym_injective g h]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : unTr (squareSym g a) (mapLabel (squareSym g) (squareBond g) l) =
        mapLabel (squareSym g) (squareBond g) (unTr a l) := by
      have h2 : latNeg (squareSym g a) = squareSym g (latNeg a) := by
        fin_cases g <;> simp [squareSym, latNeg]
      simp only [unTr, mapLabel, Finset.image_image, h2]
      refine Prod.ext (Prod.ext (Finset.image_congr fun x _ => ?_) (Finset.image_congr fun e _ => ?_)) rfl
      · exact (squareSym_tr g _ x).symm
      · exact (squareBond_tr g _ e).symm
    rw [h1]
    simp only [mapLabel, Finset.image_eq_empty]
    split_ifs
    · rw [hF.bulk_square]; simp only [squareSym_tr]
    · rfl
  · intro m _ hm l V h
    simp only [errAct, anchoredAct] at h
    split_ifs at h with hs
    · obtain ⟨o, ho, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      exact torOk_of_lift (Finset.mem_filter.mp ho).2 (hF.bulk_ok _ _ h1).1
    · exact (hF.wind_ok m hm l V h).1
  · intro m _ hm l V V' h
    simp only [errAct, anchoredAct]
    split_ifs with hs
    · refine Finset.sum_congr rfl fun o _ => ?_
      split_ifs
      · exact hF.bulk_local _ _ _ _ fun x hx => h _ (mem_liftSet.mp hx).2
      · rfl
    · rw [errWind_eq, errWind_eq]
      simp only [fun o => hF.wind_local m hm o l.1.1 l.2 V V' h]
  · intro m _ hm l
    simp only [errAct, anchoredAct]
    split_ifs with hs
    · refine Finset.measurable_fun_sum _ fun o _ => ?_
      split_ifs
      · exact (hF.bulk_meas _ _).comp (measurable_pi_iff.mpr fun x => measurable_pi_apply _)
      · exact measurable_const
    · have h1 : errWind F m l = fun V => if l.1.2 = ∅ then ∑ o : TorusSite m, F.wind m o l.1.1 l.2 V
          else 0 := funext fun V => errWind_eq F m l V
      rw [h1]
      split_ifs
      · exact Finset.measurable_fun_sum _ fun o _ => hF.wind_meas m hm o _ _
      · exact measurable_const
  · intro m _ hm o l V hs hS hD
    have hs' : IsShort m R (torLabel o l).2 := hs
    simp only [errAct, anchoredAct]
    rw [ite_eq_left hs']
    have hSim : (torLabel o l).1.1.filter (fun o' => GoodLift o' (torLabel o l)) =
        l.1.1.image (torMap o) := by
      refine Finset.filter_true_of_mem fun o' ho' => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ho'
      exact (liftLabel_torLabel o hS hD ha).2
    rw [hSim, Finset.sum_image fun x hx y hy h => hS.injOn o hx hy h]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [(liftLabel_torLabel o hS hD ha).1, anchoredCfg_torMap]

/-! ### 5. Masked families -/

/-- An error family with the masks written into the labels. -/
noncomputable def ErrFamily.masked (t : ℝ) (F : ErrFamily M) : ErrFamily M where
  bulk X s q := if GoodOn M t X q then F.bulk X s q else 0
  wind n o X s V := if h : n = 0 then 0 else haveI : NeZero n := ⟨h⟩
    if GoodOnTorus M n t X V then F.wind n o X s V else 0

lemma masked_wind (t : ℝ) (F : ErrFamily M) (n : ℕ) [NeZero n] (o : TorusSite n) (X : Finset (TorusSite n))
    (s : ℕ) (V : TorusConfig M n) :
    (F.masked t).wind n o X s V = if GoodOnTorus M n t X V then F.wind n o X s V else 0 := by
  simp only [ErrFamily.masked]; rw [dite_eq_right (NeZero.ne n)]

theorem masked_bdd {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ}
    {Cadm P H A cap : ℝ} {F : ErrFamily M} (h : F.Reg T L Cadm P H A cap) (ht : 0 < terminalCutoff P H) :
    (F.masked (terminalCutoff P H)).Bdd (levelRad H) (LevelPeriod M L Cadm H) A cap := by
  set t := terminalCutoff P H with htdef
  have hw : ∀ n [NeZero n] o X s, (F.masked t).wind n o X s =
      fun V => if GoodOnTorus M n t X V then F.wind n o X s V else 0 := fun n _ o X s =>
    funext fun V => masked_wind t F n o X s V
  constructor
  · intro X s h1
    refine h.bulk_shape X s fun h0 => h1 ?_
    funext q; simp only [ErrFamily.masked, h0]; simp
  · intro X s q q' h1
    simp only [ErrFamily.masked, goodOn_local t X h1, h.bulk_local X s q q' h1]
  · exact fun X s => Measurable.ite (measurableSet_goodOn t X) (h.bulk_meas X s) measurable_const
  · intro X s u v q
    simp only [ErrFamily.masked, goodOn_mul, h.bulk_spin]
  · intro X s g q
    simp only [ErrFamily.masked, goodOn_square, h.bulk_square]
  · obtain ⟨N, h1, h2, h3⟩ := h.bulk_bound
    refine ⟨N, h1, fun X s q => ?_, h3⟩
    simp only [ErrFamily.masked]
    split_ifs with hg
    · exact (h2 X s).abs_le (smallOn_of_goodOn ht hg)
    · rw [abs_zero]; exact h1 _
  · intro n _ hn o X s h1
    refine h.wind_shape n hn o X s fun h0 => h1 ?_
    rw [hw]; funext V; rw [h0]; simp
  · intro n _ hn o X s V V' h1
    rw [masked_wind, masked_wind]
    simp only [goodOnTorus_local t X h1, h.wind_local n hn o X s V V' h1]
  · intro n _ hn o X s
    rw [hw]
    exact Measurable.ite (measurableSet_goodOnTorus t X) (h.wind_meas n hn o X s) measurable_const
  · intro n _ hn o
    obtain ⟨N, h1, h2, h3⟩ := h.wind_bound n hn o
    refine ⟨N, h1, fun X s V => ?_, h3⟩
    rw [masked_wind]
    split_ifs with hg
    · exact (h2 X s).abs_le (smallOnTorus_of_goodOnTorus ht hg)
    · rw [abs_zero]; exact h1 _

/-- The torus sum of a family with its masks is the bare sum of the masked family. -/
lemma torusSum_eq_bareSum (F : ErrFamily M) (R n : ℕ) [NeZero n] (t : ℝ) (V : TorusConfig M n) :
    F.torusSum R n t V = (F.masked t).bareSum R n V := by
  unfold ErrFamily.torusSum ErrFamily.anchorSum ErrFamily.bareSum
  refine Finset.sum_congr rfl fun o _ => ?_
  congr 1
  · refine tsum_congr fun l => ?_
    simp only [ErrFamily.masked]
    by_cases h1 : IsShort n R l.2 <;> by_cases h2 : GoodOn M t l.1 (anchoredCfg V o) <;> simp [h1, h2]
  · exact tsum_congr fun l => (masked_wind t F n o l.1 l.2 V).symm

/-- The pair of the masked family is the masked pair, on `ℤ²`. -/
lemma errAct_masked_lat (t : ℝ) (F : ErrFamily M) (l : LLab) (q : LatticeSite → M.G) :
    (errAct R (F.masked t)).lat l q = if GoodOn M t l.1.1 q then (errAct R F).lat l q else 0 := by
  simp only [errAct, anchoredAct, ErrFamily.masked]
  have hg : ∀ a, GoodOn M t (unTr a l).1.1 (fun x => q (latTr a x)) ↔ GoodOn M t l.1.1 q :=
    fun a => goodOn_tr t l.1.1 a q
  by_cases h : GoodOn M t l.1.1 q
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left ((hg a).mpr h)]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right fun h1 => h ((hg a).mp h1), ite_self]

/-- The pair of the masked family is the masked pair, on the torus. -/
lemma errAct_masked_tor {F : ErrFamily M} (hF : F.Str R Per) (t : ℝ) (m : ℕ) [NeZero m] (hm4 : 4 ≤ m)
    (l : TLab m) (V : TorusConfig M m) :
    (errAct R (F.masked t)).tor m l V =
      if GoodOnTorus M m t l.1.1 V then (errAct R F).tor m l V else 0 := by
  simp only [errAct, anchoredAct]
  split_ifs with hs hg hg
  · refine Finset.sum_congr rfl fun o ho => ?_
    have hS : (liftLabel o l).1.1.image (torMap o) = l.1.1 :=
      congrArg (fun l => l.1.1) (Finset.mem_filter.mp ho).2
    split_ifs
    · simp only [ErrFamily.masked]
      rw [ite_eq_left]
      intro e h1 h2
      rw [← torusBondChord_torBond]
      refine hg _ ?_ ?_
      · rw [← hS]; exact Finset.mem_image_of_mem _ h1
      · rw [← torMap_tip, ← hS]; exact Finset.mem_image_of_mem _ h2
    · rfl
  · refine Finset.sum_eq_zero fun o ho => ?_
    have hS : (liftLabel o l).1.1.image (torMap o) = l.1.1 :=
      congrArg (fun l => l.1.1) (Finset.mem_filter.mp ho).2
    by_contra h
    split_ifs at h with hD
    · simp only [ErrFamily.masked] at h
      split_ifs at h with hg'
      · have h1 := (hF.bulk_ok (liftLabel o l) (anchoredCfg V o) (by rwa [ite_eq_left hD])).1
        refine hg ?_
        rw [← hS]
        exact (goodOn_iff_torus hm4 t V o (latSmall_of_record hs h1.2.2.2)).mpr hg'
      · exact h rfl
    · exact h rfl
  · rw [errWind_eq, errWind_eq]
    split_ifs
    · exact Finset.sum_congr rfl fun o _ => by rw [masked_wind, ite_eq_left hg]
    · rfl
  · rw [errWind_eq]
    split_ifs
    · exact Finset.sum_eq_zero fun o _ => by rw [masked_wind, ite_eq_right hg]
    · rfl

/-- The weight of a support in the masked family. -/
lemma masked_setWeight {F : ErrFamily M} (hF : F.Str R Per) (t : ℝ) (m : ℕ) [NeZero m] (hm4 : 4 ≤ m)
    (V : TorusConfig M m) (X : Finset (TorusSite m)) :
    (F.masked t).setWeight R m V X = maskedReg M m t V (F.setWeight R m V) X := by
  unfold maskedReg ErrFamily.setWeight
  have hsum : ∀ o : TorusSite m, ∑' s : ℕ, (F.masked t).wind m o X s V =
      if GoodOnTorus M m t X V then ∑' s : ℕ, F.wind m o X s V else 0 := by
    intro o
    simp only [masked_wind]
    split_ifs
    · rfl
    · exact tsum_zero
  have hbulk : ∀ o : TorusSite m, (∑' l : Finset LatticeSite × ℕ, if IsShort m R l.2 ∧
      l.1.image (fun x => o + projTorus m x) = X then (F.masked t).bulk l.1 l.2 (anchoredCfg V o) else 0) =
      if GoodOnTorus M m t X V then ∑' l : Finset LatticeSite × ℕ, (if IsShort m R l.2 ∧
        l.1.image (fun x => o + projTorus m x) = X then F.bulk l.1 l.2 (anchoredCfg V o) else 0) else 0 := by
    intro o
    have hterm : ∀ l : Finset LatticeSite × ℕ, (if IsShort m R l.2 ∧
        l.1.image (fun x => o + projTorus m x) = X then (F.masked t).bulk l.1 l.2 (anchoredCfg V o) else 0) =
        if GoodOnTorus M m t X V then (if IsShort m R l.2 ∧
          l.1.image (fun x => o + projTorus m x) = X then F.bulk l.1 l.2 (anchoredCfg V o) else 0) else 0 := by
      intro l
      by_cases hc : IsShort m R l.2 ∧ l.1.image (fun x => o + projTorus m x) = X
      · rw [ite_eq_left hc, ite_eq_left hc]
        by_cases h0 : F.bulk l.1 l.2 (anchoredCfg V o) = 0
        · simp [ErrFamily.masked, h0]
        · have h1 := hF.bulk_shape l.1 l.2 fun h => h0 (by rw [h]; rfl)
          have h2 := goodOn_iff_torus hm4 t V o (latSmall_of_record hc.1 h1.2.2.2)
          have h3 : l.1.image (torMap o) = X := hc.2
          rw [h3] at h2
          simp only [ErrFamily.masked, h2]
      · rw [ite_eq_right hc, ite_eq_right hc, ite_self]
    simp only [hterm]
    split_ifs
    · rfl
    · exact tsum_zero
  simp only [hsum, hbulk]
  split_ifs
  · rfl
  · simp

end PCMMassGap
