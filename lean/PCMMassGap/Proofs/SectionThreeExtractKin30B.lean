-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeExtractKer30B
public import PCMMassGap.Proofs.SectionThreeExtractLabel30B
import Mathlib

/-!
# Section 3, extraction: the retained energy as a sum over anchors and pairs

* `lmask`: the mask of the second part of the energy, read on `ℤ²`. For a period `n` it agrees with the mask on
  the torus, because the chords are bounded and the factor `exp(dist / R_*)` is large outside the ball.
* `kinEnergy_eq_sum`: the energy is `∑_o ∑_(y, z) pairEnergy (y, z)`, seen from the anchor `o`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

variable {M : PCMGroupRep}

/-! ### 1. The mask on `ℤ²` -/

lemma tip_axis (j : Fin 2) : latBondTip (((0, 0) : LatticeSite), decide (j = 1)) = ax j := by
  fin_cases j <;> simp [latBondTip, ax, unitAxisStep]

/-- Distance between the bond at the origin in direction `j` and a bond of `ℤ²`. -/
def latMinDist (j : Fin 2) (f : LatticeBond) : ℕ :=
  min (min (latDistNat (0, 0) f.1) (latDistNat (0, 0) (latBondTip f)))
    (min (latDistNat (ax j) f.1) (latDistNat (ax j) (latBondTip f)))

/-- The bond metric of `symmBondDist`, on `ℤ²`. -/
def latSymm (j : Fin 2) (f : LatticeBond) : ℕ :=
  if f = ((0, 0), decide (j = 1)) then 0 else latMinDist j f + 1

/-- The mask of the row in direction `j` at the origin. -/
def lmask (M : PCMGroupRep) (R : ℕ) (t Rs : ℝ) (j : Fin 2) (q : LatticeSite → M.G) : Prop :=
  ∀ f : LatticeBond, f.1 ∈ latticeBall (8 * R) → latBondTip f ∈ latticeBall (8 * R) →
    latBondChord M q f ≤ t * Real.exp ((latSymm j f : ℝ) / Rs)

lemma lmask_of_good {R : ℕ} {t Rs : ℝ} (ht : 0 ≤ t) (hRs : 0 < Rs) (j : Fin 2) {q : LatticeSite → M.G}
    (h : GoodOn M t (latticeBall (8 * R)) q) : lmask M R t Rs j q := fun f h1 h2 =>
  (h f h1 h2).trans (le_mul_of_one_le_right ht (Real.one_le_exp (by positivity)))

lemma lmask_local {R : ℕ} {t Rs : ℝ} (j : Fin 2) {q q' : LatticeSite → M.G}
    (h : ∀ x ∈ latticeBall (8 * R), q x = q' x) : lmask M R t Rs j q ↔ lmask M R t Rs j q' := by
  unfold lmask latBondChord
  refine forall_congr' fun f => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  rw [h _ h1, h _ h2]

lemma lmask_spin {R : ℕ} {t Rs : ℝ} (j : Fin 2) (u v : M.G) (q : LatticeSite → M.G) :
    lmask M R t Rs j (fun x => u * q x * v) ↔ lmask M R t Rs j q := by
  unfold lmask latBondChord
  simp only [chordDist_mul_right, chordDist_mul_left]

lemma measurableSet_lmask (R : ℕ) (t Rs : ℝ) (j : Fin 2) :
    MeasurableSet {q : LatticeSite → M.G | lmask M R t Rs j q} := by
  unfold lmask
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun e => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (measurable_chord _ _) measurable_const

lemma exists_zmod_lift {n : ℕ} [NeZero n] (a b : ZMod n) : ∃ k : ℤ, b = a + (k : ZMod n) ∧
    k.natAbs = zmodDist n a b := by
  unfold zmodDist
  rcases min_choice (a - b).val (b - a).val with h | h
  · refine ⟨-((a - b).val : ℤ), ?_, by rw [h, Int.natAbs_neg, Int.natAbs_natCast]⟩
    push_cast
    rw [ZMod.natCast_zmod_val]; ring
  · refine ⟨((b - a).val : ℤ), ?_, by rw [h, Int.natAbs_natCast]⟩
    push_cast
    rw [ZMod.natCast_zmod_val]; ring

lemma exists_torus_lift {n : ℕ} [NeZero n] (a b : TorusSite n) : ∃ k : LatticeSite, b = place a k ∧
    len k = torusSiteDist n a b := by
  obtain ⟨k₁, h1, h1'⟩ := exists_zmod_lift a.1 b.1
  obtain ⟨k₂, h2, h2'⟩ := exists_zmod_lift a.2 b.2
  exact ⟨(k₁, k₂), Prod.ext h1 h2, by unfold len torusSiteDist; rw [h1', h2']⟩

lemma place_add {n : ℕ} (o : TorusSite n) (u k : LatticeSite) : place o (u + k) = place (place o u) k := by
  unfold place projTorus
  ext <;> simp [add_assoc]

lemma len_add_le (u k : LatticeSite) : len (u + k) ≤ len u + len k := by
  unfold len; simp only [Prod.fst_add, Prod.snd_add]; omega

lemma latDistNat_add (u k : LatticeSite) : latDistNat u (u + k) = len k := by
  unfold latDistNat len; simp only [Prod.fst_add, Prod.snd_add]; omega

lemma symmBondDist_le {n : ℕ} [NeZero n] (x : TorusSite n) (j : Fin 2) (f : LatticeBond) :
    symmBondDist n (x, decide (j = 1)) (place x f.1, f.2) ≤ latSymm j f := by
  have hx : ((x, decide (j = 1)) : TorusBond n) = (place x (((0, 0) : LatticeSite), decide (j = 1)).1, decide (j = 1)) := by
    rw [place_zero]
  unfold latSymm
  split_ifs with h
  · rw [h, hx, symmBondDist_self]
  · unfold symmBondDist
    split_ifs
    · exact Nat.zero_le _
    · refine Nat.succ_le_succ ?_
      have e1 : bondEnd1 ((x, decide (j = 1)) : TorusBond n) = place x (0, 0) := (place_zero x).symm
      have e2 : bondEnd2 ((x, decide (j = 1)) : TorusBond n) = place x (ax j) := by
        have h1 := place_tip x (((0, 0) : LatticeSite), decide (j = 1))
        rw [tip_axis] at h1
        simp only [place_zero] at h1
        exact h1
      unfold endpointMinDist latMinDist
      rw [e1, e2, place_tip]
      exact min_le_min (min_le_min (torusSiteDist_proj_le x _ _) (torusSiteDist_proj_le x _ _))
        (min_le_min (torusSiteDist_proj_le x _ _) (torusSiteDist_proj_le x _ _))

/-- Every bond of the torus near `x` has a lift with the same distance. -/
lemma exists_bond_lift {n R : ℕ} [NeZero n] (x : TorusSite n) (j : Fin 2) (f : TorusBond n)
    (h : symmBondDist n (x, decide (j = 1)) f + 3 ≤ 8 * R) : ∃ f' : LatticeBond, (place x f'.1, f'.2) = f ∧
      latSymm j f' ≤ symmBondDist n (x, decide (j = 1)) f ∧
      f'.1 ∈ latticeBall (8 * R) ∧ latBondTip f' ∈ latticeBall (8 * R) := by
  by_cases hf : ((x, decide (j = 1)) : TorusBond n) = f
  · refine ⟨((0, 0), decide (j = 1)), by rw [← hf]; simp only [place_zero], ?_, zero_mem_ball _, ?_⟩
    · unfold latSymm; rw [ite_eq_left rfl]; exact Nat.zero_le _
    · rw [tip_axis, mem_ball, len_ax]; omega
  · have e1 : bondEnd1 ((x, decide (j = 1)) : TorusBond n) = place x (0, 0) := (place_zero x).symm
    have e2 : bondEnd2 ((x, decide (j = 1)) : TorusBond n) = place x (ax j) := by
      have h1 := place_tip x (((0, 0) : LatticeSite), decide (j = 1))
      rw [tip_axis] at h1
      simp only [place_zero] at h1
      exact h1
    have hs : symmBondDist n (x, decide (j = 1)) f = endpointMinDist n (x, decide (j = 1)) f + 1 := by
      unfold symmBondDist; rw [ite_eq_right hf]
    rw [hs] at h ⊢
    set D := endpointMinDist n (x, decide (j = 1)) f with hD
    -- lift of one end of the bond
    have key : ∀ (u : LatticeSite) (b : Bool), len u ≤ 1 →
        torusSiteDist n (place x u) (if b then bondEnd2 f else bondEnd1 f) = D →
        ∃ f' : LatticeBond, (place x f'.1, f'.2) = f ∧
          latDistNat u (if b then latBondTip f' else f'.1) ≤ D ∧
          f'.1 ∈ latticeBall (8 * R) ∧ latBondTip f' ∈ latticeBall (8 * R) := by
      intro u b hu hd
      obtain ⟨k, hk, hk'⟩ := exists_torus_lift (place x u) (if b then bondEnd2 f else bondEnd1 f)
      rw [hd] at hk'
      rw [← place_add] at hk
      have hl := len_add_le u k
      have htip : ∀ e : LatticeBond, len (latBondTip e) ≤ len e.1 + 1 := fun e => by
        rcases e with ⟨⟨a, b⟩, c⟩; cases c <;> simp [latBondTip, len] <;> omega
      cases b with
      | false =>
        refine ⟨(u + k, f.2), Prod.ext hk.symm rfl, ?_, ?_, ?_⟩
        · simp only [Bool.false_eq_true, ite_false]; rw [latDistNat_add, hk']
        · rw [mem_ball]; simp only; omega
        · rw [mem_ball]
          have := htip (u + k, f.2)
          simp only at this; omega
      | true =>
        simp only [ite_true] at hk
        let s : LatticeSite := if f.2 then (0, 1) else (1, 0)
        have hs1 : latBondTip (u + k - s, f.2) = u + k := by
          simp only [latBondTip, s]
          split_ifs <;> ext <;> simp
        have hp : place x (u + k - s) = f.1 := by
          have h1 := place_tip x (u + k - s, f.2)
          rw [hs1, ← hk] at h1
          exact add_right_cancel h1
        refine ⟨(u + k - s, f.2), Prod.ext hp rfl, ?_, ?_, ?_⟩
        · simp only [ite_true]; rw [hs1, latDistNat_add, hk']
        · rw [mem_ball]
          have h2 : len (u + k - s) ≤ len (u + k) + 1 := by
            simp only [s, len]; split_ifs <;> simp <;> omega
          simp only; omega
        · rw [hs1, mem_ball]; omega
    have hfin : ∀ f' : LatticeBond, latMinDist j f' ≤ D → latSymm j f' ≤ D + 1 := fun f' hf' => by
      unfold latSymm; split_ifs <;> omega
    have hmin : D = min (min (torusSiteDist n (place x (0, 0)) (bondEnd1 f)) (torusSiteDist n (place x (0, 0)) (bondEnd2 f)))
        (min (torusSiteDist n (place x (ax j)) (bondEnd1 f)) (torusSiteDist n (place x (ax j)) (bondEnd2 f))) := by
      rw [hD]; unfold endpointMinDist; rw [e1, e2]
    have hcase : ∃ (u : LatticeSite) (b : Bool), (u = (0, 0) ∨ u = ax j) ∧
        torusSiteDist n (place x u) (if b then bondEnd2 f else bondEnd1 f) = D := by
      rcases min_choice (min (torusSiteDist n (place x (0, 0)) (bondEnd1 f)) (torusSiteDist n (place x (0, 0)) (bondEnd2 f)))
        (min (torusSiteDist n (place x (ax j)) (bondEnd1 f)) (torusSiteDist n (place x (ax j)) (bondEnd2 f)))
        with h1 | h1
      · rcases min_choice (torusSiteDist n (place x (0, 0)) (bondEnd1 f)) (torusSiteDist n (place x (0, 0)) (bondEnd2 f))
          with h2 | h2
        · exact ⟨(0, 0), false, Or.inl rfl, by rw [hmin, h1, h2]; rfl⟩
        · exact ⟨(0, 0), true, Or.inl rfl, by rw [hmin, h1, h2]; rfl⟩
      · rcases min_choice (torusSiteDist n (place x (ax j)) (bondEnd1 f)) (torusSiteDist n (place x (ax j)) (bondEnd2 f))
          with h2 | h2
        · exact ⟨ax j, false, Or.inr rfl, by rw [hmin, h1, h2]; rfl⟩
        · exact ⟨ax j, true, Or.inr rfl, by rw [hmin, h1, h2]; rfl⟩
    obtain ⟨u, b, hu, hd⟩ := hcase
    have hu1 : len u ≤ 1 := by
      rcases hu with rfl | rfl
      · simp [len]
      · exact (len_ax j).le
    obtain ⟨f', h1, h2, h3, h4⟩ := key u b hu1 hd
    refine ⟨f', h1, hfin f' (le_trans ?_ h2), h3, h4⟩
    unfold latMinDist
    rcases hu with rfl | rfl <;> cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)

/-- The mask on the torus is the mask on `ℤ²`, seen from the anchor. -/
theorem mask_iff {n R : ℕ} [NeZero n] {t Rs : ℝ} (ht : 0 < t) (hRs : 0 < Rs)
    (hD : 2 * Real.sqrt M.repDim ≤ t * Real.exp ((8 * R - 3 : ℝ) / Rs)) (V : TorusConfig M n) (x : TorusSite n)
    (j : Fin 2) : printedBondMask M n t Rs V (x, decide (j = 1)) = true ↔ lmask M R t Rs j (anchoredCfg V x) := by
  unfold printedBondMask
  rw [decide_eq_true_iff]
  constructor
  · intro h f _ _
    rw [← bondChord_place]
    refine (h _).trans ?_
    gcongr
    exact symmBondDist_le x j f
  · intro h f
    by_cases hd : symmBondDist n (x, decide (j = 1)) f + 3 ≤ 8 * R
    · obtain ⟨f', rfl, h1, h2, h3⟩ := exists_bond_lift x j f hd
      rw [bondChord_place]
      refine (h f' h2 h3).trans ?_
      gcongr
    · have h1 : torusBondChord M n V f ≤ 2 * Real.sqrt M.repDim := chordDist_le_two_sqrt_repDim M _ _
      refine h1.trans (hD.trans ?_)
      gcongr
      have h2 : (8 * R : ℝ) < symmBondDist n (x, decide (j = 1)) f + 3 := by exact_mod_cast not_le.mp hd
      linarith

/-! ### 2. One row -/

/-- Scalar product of the relative matrices of `y` and `z`. -/
noncomputable def ip (M : PCMGroupRep) (p : LatticeSite × LatticeSite) (q : LatticeSite → M.G) : ℝ :=
  ∑ k, rel M (unitMat M.repDim k) p.1 q * rel M (unitMat M.repDim k) p.2 q

lemma fold_row {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (j : Fin 2)
    (x : TorusSite n) (φ : TorusSite n → ℝ) :
    ∑ y : TorusSite n, torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y * φ y =
      ∑' z : LatticeSite, auxKer fam h j z * φ (place x z) := by
  have hsa : Summable (auxKer fam h j) := (auxKer_mom fam h j).summable fam.hm_op.le
  have hφ : ∃ C, ∀ y, |φ y| ≤ C := ⟨∑ y, |φ y|, fun y =>
    Finset.single_le_sum (f := fun y => |φ y|) (fun y _ => abs_nonneg _) (Finset.mem_univ y)⟩
  obtain ⟨C, hC⟩ := hφ
  let F : LatticeSite → ℝ := fun v => auxKer fam h j (v - liftSite x) * φ (projTorus n v)
  have hF : Summable F := by
    have h1 : Summable fun v => auxKer fam h j (v - liftSite x) := (Equiv.subRight (liftSite x)).summable_iff.mpr hsa
    refine Summable.of_norm_bounded (h1.norm.mul_right C) fun v => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
  have hF' : Summable fun p : TorusSite n × LatticeSite => F (torusLatticeEquiv n p) :=
    (torusLatticeEquiv n).summable_iff.mpr hF
  have hproj : ∀ p : TorusSite n × LatticeSite, projTorus n (torusLatticeEquiv n p) = p.1 := fun p => by
    have h1 := (torusLatticeEquiv n).symm_apply_apply p
    exact congrArg Prod.fst h1
  have e1 : ∀ y : TorusSite n, torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y * φ y =
      ∑' k, F (torusLatticeEquiv n (y, k)) := fun y => by
    unfold torusXAt
    rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [F, hproj]
    rw [X_ker_eq]
    rfl
  simp only [e1]
  rw [← tsum_fintype (L := .unconditional _), ← hF'.tsum_prod, (torusLatticeEquiv n).tsum_eq F,
    ← (Equiv.addRight (liftSite x)).tsum_eq F]
  refine tsum_congr fun z => ?_
  simp only [F, Equiv.coe_addRight, add_sub_cancel_right]
  congr 2
  have h2 : projTorus n (z + liftSite x) = projTorus n z + projTorus n (liftSite x) := by
    unfold projTorus; ext <;> simp
  rw [h2, projTorus_lift, add_comm]; rfl

lemma frobNormSq_mul_unit {N : ℕ} (Z U : Matrix (Fin N) (Fin N) ℂ) (hU : U * Uᴴ = 1) :
    frobNormSq (Z * U) = frobNormSq Z := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_mul, ← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, hU, one_mul]

lemma ip_bound (M : PCMGroupRep) : ∃ C : ℝ, 0 ≤ C ∧ (∀ p q, |ip M p q| ≤ C) := by
  let b : Fin M.repDim × Fin M.repDim × Bool → ℝ := fun k =>
    Real.sqrt (frobNormSq (unitMat M.repDim k)) * (2 * Real.sqrt M.repDim)
  have hb : ∀ k, 0 ≤ b k := fun k => by positivity
  refine ⟨∑ k, b k * b k, Finset.sum_nonneg fun k _ => mul_nonneg (hb k) (hb k), fun p q => ?_⟩
  unfold ip
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (abs_rel_le _ _ _) (abs_rel_le _ _ _) (abs_nonneg _) (hb k)

lemma summable_pair_ip {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (j : Fin 2)
    (q : LatticeSite → M.G) : Summable fun p : LatticeSite × LatticeSite =>
      auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q := by
  obtain ⟨C, hC, hip⟩ := ip_bound M
  refine (auxKer_mom fam h j).summable_pair (C := C) fun p => (hip p q).trans (le_mul_of_one_le_right hC ?_)
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (mul_nonneg fam.hm_op.le (latNorm_nonneg _)))
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latNorm_nonneg _)))

/-- The square of a matrix whose coordinates are sums over sites. -/
lemma frob_pairs {N : ℕ} (Z U : Matrix (Fin N) (Fin N) ℂ) (hU : U * Uᴴ = 1) (a : LatticeSite → ℝ)
    (r : Fin N × Fin N × Bool → LatticeSite → ℝ) (hr : ∀ k, Summable fun z => a z * r k z)
    (hc : ∀ k, frobInner (unitMat N k) (Z * U) = ∑' z, a z * r k z) :
    frobNormSq Z = ∑' p : LatticeSite × LatticeSite, a p.1 * a p.2 * ∑ k, r k p.1 * r k p.2 := by
  have hpair : ∀ k, (∑' z, a z * r k z) * (∑' z, a z * r k z) =
      ∑' p : LatticeSite × LatticeSite, a p.1 * r k p.1 * (a p.2 * r k p.2) := fun k =>
    tsum_mul_tsum_of_summable_norm (hr k).norm (hr k).norm
  have hps : ∀ k, Summable fun p : LatticeSite × LatticeSite => a p.1 * r k p.1 * (a p.2 * r k p.2) := fun k =>
    summable_mul_of_summable_norm (hr k).norm (hr k).norm
  rw [← frobNormSq_mul_unit Z U hU]
  unfold frobNormSq
  rw [← unit_basis]
  simp only [hc, hpair]
  rw [← Summable.tsum_finsetSum fun k _ => hps k]
  refine tsum_congr fun p => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Coordinates of one row, turned back by the spin at its site. -/
lemma row_coord {n : ℕ} [NeZero n] (X : TorusSite n → ℝ) (hX : ∑ y, X y = 0) (V : TorusConfig M n)
    (u : M.G) (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobInner B ((∑ y, (X y : ℂ) • (M.ρ (V y) - 1)) * (M.ρ u)ᴴ) =
      ∑ y, X y * frobInner B (M.ρ (V y) * (M.ρ u)ᴴ - 1) := by
  have h1 : (∑ y, (X y : ℂ) • (M.ρ (V y) - 1)) * (M.ρ u)ᴴ = ∑ y, X y • (M.ρ (V y) * (M.ρ u)ᴴ - 1) := by
    have h2 : ∀ y, ((X y : ℂ) • (M.ρ (V y) - 1)) * (M.ρ u)ᴴ =
        X y • (M.ρ (V y) * (M.ρ u)ᴴ - 1) + X y • (1 - (M.ρ u)ᴴ) := fun y => by
      rw [Matrix.smul_mul, sub_mul, one_mul, ← smul_add, sub_add_sub_cancel]
      exact Complex.coe_smul _ _
    rw [Finset.sum_mul, Finset.sum_congr rfl fun y _ => h2 y, Finset.sum_add_distrib, ← Finset.sum_smul, hX,
      zero_smul, add_zero]
  rw [h1, frobInner_sum_right']
  exact Finset.sum_congr rfl fun y _ => frobInner_smul_right' _ _ _

/-- The square of one row is a sum over pairs. -/
theorem row_sq {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n] (j : Fin 2)
    (x : TorusSite n) (V : TorusConfig M n) :
    frobNormSq (∑ y : TorusSite n, (torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1)) =
      ∑' p : LatticeSite × LatticeSite, auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p (anchoredCfg V x) := by
  have hU1 : (M.ρ (V x))ᴴ * ((M.ρ (V x))ᴴ)ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact M.ρ_unitary _
  have hq0 : anchoredCfg V x (0, 0) = V x := by
    change V (place x (0, 0)) = V x
    rw [place_zero]
  have hXsum : ∑ y, torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y = 0 := by
    have h1 := fold_row fam h n j x fun _ => 1
    simp only [mul_one] at h1
    exact h1.trans (auxKer_sum fam h j)
  have hsa : Summable (auxKer fam h j) := (auxKer_mom fam h j).summable fam.hm_op.le
  refine frob_pairs _ (M.ρ (V x))ᴴ hU1 (auxKer fam h j) (fun k z => rel M (unitMat M.repDim k) z (anchoredCfg V x))
    (fun k => Summable.of_norm_bounded (hsa.norm.mul_right (Real.sqrt (frobNormSq (unitMat M.repDim k)) *
      (2 * Real.sqrt M.repDim))) fun z => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (abs_rel_le _ _ _) (norm_nonneg _)) fun k => ?_
  rw [row_coord _ hXsum, fold_row fam h n j x fun y =>
    frobInner (unitMat M.repDim k) (M.ρ (V y) * (M.ρ (V x))ᴴ - 1)]
  refine tsum_congr fun z => ?_
  unfold rel
  rw [hq0]
  rfl

/-! ### 3. The energy as a sum over pairs -/

section

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Twice the direct energy of the bond from the origin along the first axis. -/
noncomputable def dirS (M : PCMGroupRep) (c0 d0 t : ℝ) (q : LatticeSite → M.G) : ℝ :=
  2 * if M.chordDist (q (ax 0)) (q (0, 0)) ≤ t then c0 / 2 * M.chordDist (q (ax 0)) (q (0, 0)) ^ 2
    else d0 * t * M.chordDist (q (ax 0)) (q (0, 0))

/-- Energy of the pair `(y, z)`, before the mean over the turns. -/
noncomputable def pairOne (M : PCMGroupRep) (h R : ℕ) (d0 t : ℝ) (p : LatticeSite × LatticeSite)
    (q : LatticeSite → M.G) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 2, auxKer fam h j p.1 * auxKer fam h j p.2 *
      (if lmask M R t (maskLen fam) j q then ip M p q else 0) +
    if p = (ax 0, ax 0) then dirS M fam.c0 d0 t q else 0

/-- Energy of the pair `(y, z)`. -/
noncomputable def pairEnergy (M : PCMGroupRep) (h R : ℕ) (d0 t : ℝ) (p : LatticeSite × LatticeSite)
    (q : LatticeSite → M.G) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, pairOne fam M h R d0 t p fun x => q (squareSym g x)

lemma tsum_pairOne (h R : ℕ) (d0 t : ℝ) (q : LatticeSite → M.G) :
    (Summable fun p => pairOne fam M h R d0 t p q) ∧ ∑' p, pairOne fam M h R d0 t p q =
      (1 / 2 : ℝ) * ∑ j : Fin 2, (if lmask M R t (maskLen fam) j q then
        ∑' p : LatticeSite × LatticeSite, auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q else 0) +
      dirS M fam.c0 d0 t q := by
  have h1 : ∀ j : Fin 2, Summable fun p : LatticeSite × LatticeSite => auxKer fam h j p.1 * auxKer fam h j p.2 *
      (if lmask M R t (maskLen fam) j q then ip M p q else 0) := fun j => by
    split_ifs
    · exact summable_pair_ip fam h j q
    · simp
  have h2 : Summable fun p : LatticeSite × LatticeSite => if p = (ax 0, ax 0) then dirS M fam.c0 d0 t q else 0 :=
    summable_of_ne_finset_zero (s := {(ax 0, ax 0)}) fun p hp => by rw [ite_eq_right (by simpa using hp)]
  have h3 := (summable_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 2))) => h1 j).mul_left (1 / 2 : ℝ)
  refine ⟨h3.add h2, ?_⟩
  unfold pairOne
  rw [h3.tsum_add h2, tsum_mul_left, Summable.tsum_finsetSum fun j _ => h1 j, tsum_ite_eq]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rfl
  · simp

lemma summable_pairEnergy (h R : ℕ) (d0 t : ℝ) (q : LatticeSite → M.G) :
    (Summable fun p => pairEnergy fam M h R d0 t p q) ∧ ∑' p, pairEnergy fam M h R d0 t p q =
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑' p, pairOne fam M h R d0 t p fun x => q (squareSym g x) := by
  have h1 : ∀ g : Fin 8, Summable fun p => pairOne fam M h R d0 t p fun x => q (squareSym g x) :=
    fun g => (tsum_pairOne fam h R d0 t _).1
  refine ⟨(summable_sum fun g _ => h1 g).mul_left _, ?_⟩
  unfold pairEnergy
  rw [tsum_mul_left, Summable.tsum_finsetSum fun g _ => h1 g]

/-! ### 4. Turns of the torus -/

/-- A turn of the torus about `0` as a permutation. -/
def torusTurn (n : ℕ) (g : Fin 8) : TorusSite n ≃ TorusSite n where
  toFun := squareAct 0 g
  invFun := squareAct 0 (turnInv g)
  left_inv x := by rcases x with ⟨a, b⟩; fin_cases g <;> simp [squareAct, turnInv]
  right_inv x := by rcases x with ⟨a, b⟩; fin_cases g <;> simp [squareAct, turnInv]

lemma anchored_turn {n : ℕ} (V : TorusConfig M n) (g : Fin 8) (o : TorusSite n) :
    anchoredCfg (fun x => V (squareAct 0 g x)) o =
      fun z => anchoredCfg V (torusTurn n g o) (squareSym g z) := by
  funext z
  unfold anchoredCfg
  refine congrArg V ?_
  rcases o with ⟨a, b⟩; rcases z with ⟨c, d⟩
  change squareAct 0 g ((a, b) + projTorus n (c, d)) = squareAct 0 g (a, b) + projTorus n (squareSym g (c, d))
  fin_cases g <;> simp [squareAct, squareSym, projTorus, add_comm]

lemma aux_eq {n R : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t)
    (hD : 2 * Real.sqrt M.repDim ≤ t * Real.exp ((8 * R - 3 : ℝ) / maskLen fam)) (h : ℕ) (V : TorusConfig M n) :
    auxEnergy fam h n t V = ∑ x : TorusSite n, (1 / 2 : ℝ) * ∑ j : Fin 2,
      (if lmask M R t (maskLen fam) j (anchoredCfg V x) then ∑' p : LatticeSite × LatticeSite,
        auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p (anchoredCfg V x) else 0) := by
  have hRs : 0 < maskLen fam := by unfold maskLen; have := fam.hm_op; positivity
  unfold auxEnergy
  rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [mask_iff ht hRs hD V x j]
  split_ifs
  · exact row_sq fam h n j x V
  · rfl

lemma direct_eq {n : ℕ} [NeZero n] (c0 d0 t : ℝ) (V : TorusConfig M n) :
    printedDirectEnergy M c0 d0 n t V =
      ∑ x : TorusSite n, (1 / 8 : ℝ) * ∑ g : Fin 8, dirS M c0 d0 t fun z => anchoredCfg V x (squareSym g z) := by
  let S : ℝ → ℝ := fun r => if r ≤ t then c0 / 2 * r ^ 2 else d0 * t * r
  let e : LatticeSite → ℝ := fun z => ∑ x : TorusSite n, S (M.chordDist (V (place x z)) (V x))
  have hS : ∀ (x : TorusSite n) (g : Fin 8), dirS M c0 d0 t (fun z => anchoredCfg V x (squareSym g z)) =
      2 * S (M.chordDist (V (place x (squareSym g (ax 0)))) (V x)) := fun x g => by
    unfold dirS
    simp only [sym_zero]
    have h0 : anchoredCfg V x (0, 0) = V x := by
      change V (place x (0, 0)) = V x; rw [place_zero]
    rw [h0]; rfl
  have hneg : ∀ z : LatticeSite, e (-z) = e z := fun z => by
    simp only [e]
    let τ : TorusSite n ≃ TorusSite n := Equiv.addRight (projTorus n z)
    rw [← τ.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : place (τ x) (-z) = x := by
      change x + projTorus n z + projTorus n (-z) = x
      have h2 : projTorus n (-z) = -projTorus n z := by unfold projTorus; ext <;> simp
      rw [h2, add_neg_cancel_right]
    rw [h1, chordDist_symm_def]; rfl
  have h1 : ∑ x : TorusSite n, (1 / 8 : ℝ) * ∑ g : Fin 8, dirS M c0 d0 t (fun z => anchoredCfg V x (squareSym g z)) =
      (1 / 8 : ℝ) * ∑ g : Fin 8, 2 * e (squareSym g (ax 0)) := by
    simp only [hS]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [e, Finset.mul_sum]
  rw [h1, Fin.sum_univ_eight]
  have a0 : squareSym 0 (ax 0) = (1, 0) := by simp [squareSym, ax, unitAxisStep]
  have a1 : squareSym 1 (ax 0) = (0, 1) := by simp [squareSym, ax, unitAxisStep]
  have a2 : squareSym 2 (ax 0) = -(1, 0) := by simp [squareSym, ax, unitAxisStep]
  have a3 : squareSym 3 (ax 0) = -(0, 1) := by simp [squareSym, ax, unitAxisStep]
  have a4 : squareSym 4 (ax 0) = (1, 0) := by simp [squareSym, ax, unitAxisStep]
  have a5 : squareSym 5 (ax 0) = (0, 1) := by simp [squareSym, ax, unitAxisStep]
  have a6 : squareSym 6 (ax 0) = -(1, 0) := by simp [squareSym, ax, unitAxisStep]
  have a7 : squareSym 7 (ax 0) = -(0, 1) := by simp [squareSym, ax, unitAxisStep]
  rw [a0, a1, a2, a3, a4, a5, a6, a7, hneg, hneg]
  have h2 : printedDirectEnergy M c0 d0 n t V = e (1, 0) + e (0, 1) := by
    unfold printedDirectEnergy
    simp only [e]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have p1 : place x (1, 0) = x + stepX n := by unfold place projTorus stepX; ext <;> simp
    have p2 : place x (0, 1) = x + stepY n := by unfold place projTorus stepY; ext <;> simp
    rw [p1, p2, chordDist_symm_def M (V (x + stepX n)), chordDist_symm_def M (V (x + stepY n))]
    rfl
  rw [h2]; ring

/-- **The retained energy, as a sum over anchors and pairs.** -/
theorem kinEnergy_eq_sum {n R : ℕ} [NeZero n] {t : ℝ} (ht : 0 < t)
    (hD : 2 * Real.sqrt M.repDim ≤ t * Real.exp ((8 * R - 3 : ℝ) / maskLen fam)) (d0 : ℝ) (h : ℕ)
    (V : TorusConfig M n) :
    kinEnergy fam d0 h n t V = ∑ x : TorusSite n, ∑' p, pairEnergy fam M h R d0 t p (anchoredCfg V x) := by
  let Q : (LatticeSite → M.G) → ℝ := fun q => (1 / 2 : ℝ) * ∑ j : Fin 2,
    (if lmask M R t (maskLen fam) j q then ∑' p : LatticeSite × LatticeSite,
      auxKer fam h j p.1 * auxKer fam h j p.2 * ip M p q else 0)
  have h1 : ∀ q : LatticeSite → M.G, ∑' p, pairEnergy fam M h R d0 t p q =
      (1 / 8 : ℝ) * ∑ g : Fin 8, Q (fun x => q (squareSym g x)) +
        (1 / 8 : ℝ) * ∑ g : Fin 8, dirS M fam.c0 d0 t fun x => q (squareSym g x) := fun q => by
    rw [(summable_pairEnergy fam h R d0 t q).2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun g _ => (tsum_pairOne fam h R d0 t _).2
  have h2 : ∀ g : Fin 8, auxEnergy fam h n t (fun x => V (squareAct 0 g x)) =
      ∑ x : TorusSite n, Q fun z => anchoredCfg V x (squareSym g z) := fun g => by
    rw [aux_eq fam ht hD]
    simp only [anchored_turn]
    exact (torusTurn n g).sum_comp fun x => Q fun z => anchoredCfg V x (squareSym g z)
  unfold kinEnergy
  simp only [h1, h2]
  rw [direct_eq, Finset.sum_add_distrib, add_comm]
  congr 1
  rw [Finset.sum_comm, Finset.mul_sum]

end

end Extract

end PCMMassGap
