-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactFit30B
import Mathlib

/-!
# Section 3, the gas of one step: two charts of the same lattice region

A finite set `W` of `ℤ²` of small diameter is placed on two tori, by two charts. The placements are carried to each
other by two inverse local similarities (`exa_chart_fit`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-! ### 1. Lifts to the lattice -/

lemma exa_lat_self (a v : LatticeSite) : latDistNat a (latAdd a v) = latDistNat v (0, 0) := by
  unfold latDistNat latAdd; simp

/-- Every site is the placement of a lattice site at the same distance from a given one. -/
lemma exa_cc_lift {n : ℕ} [NeZero n] (s : Fin 8) (o a : LatticeSite) (Y : TorusSite n) :
    ∃ v, latDistNat v (0, 0) = torusSiteDist n (exa_cc n s o a) Y ∧ exa_cc n s o (latAdd a v) = Y := by
  set Y'' := (vac_turn (0 : ZMod n) s).symm Y with hY''
  have hY' : Y = coarseTurn n s Y'' := ((vac_turn (0 : ZMod n) s).apply_symm_apply Y).symm
  obtain ⟨v, hv, hvd⟩ := exists_torMap_eq (projTorus n (latAdd a o)) Y''
  refine ⟨v, ?_, ?_⟩
  · rw [hvd, hY']; unfold exa_cc; rw [exa_Sim.exa_dist_turnC]
  · rw [hY', ← hv]
    unfold exa_cc torMap
    congr 1
    refine Prod.ext ?_ ?_ <;> simp [projTorus, latAdd] <;> ring

lemma exa_cc_near {n : ℕ} [NeZero n] (s : Fin 8) (o a b : LatticeSite) :
    torusSiteDist n (exa_cc n s o a) (exa_cc n s o b) ≤ latDistNat a b := by
  unfold exa_cc
  rw [exa_Sim.exa_dist_turnC]
  have h1 := torusSiteDist_proj_le (n := n) 0 (latAdd a o) (latAdd b o)
  rw [zero_add, zero_add] at h1
  refine h1.trans (le_of_eq ?_)
  unfold latDistNat latAdd; simp

/-- The chart is injective on sites at distance below the period. -/
lemma exa_cc_inj' {n : ℕ} {s : Fin 8} {o a b : LatticeSite} (h : latDistNat a b < n)
    (hab : exa_cc n s o a = exa_cc n s o b) : a = b := by
  have h1 : projTorus n (latAdd a o) = projTorus n (latAdd b o) := (vac_turn (0 : ZMod n) s).injective hab
  have h2 := projTorus_inj h1 (by
    have : latDistNat (latAdd a o) (latAdd b o) = latDistNat a b := by unfold latDistNat latAdd; simp
    omega)
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst h2; simp only [latAdd] at this; linarith
  · have := congrArg Prod.snd h2; simp only [latAdd] at this; linarith

/-- A lattice site near `W` whose placement lies in the placement of `W` lies in `W`. -/
lemma exa_mem_of_cc {n : ℕ} {W : Finset LatticeSite} (hW : exa_Small n W) {s : Fin 8} {o a c : LatticeSite}
    (ha : a ∈ W) (hc : 2 * latDistNat a c ≤ n) (h : exa_cc n s o c ∈ W.image (exa_cc n s o)) : c ∈ W := by
  obtain ⟨b, hb, hbc⟩ := Finset.mem_image.1 h
  have h1 := hW a ha b hb
  have h2 := latDistNat_triangle b a c
  rw [latDistNat_symm b a] at h2
  rwa [← exa_cc_inj' (by omega) hbc]

/-! ### 2. Coordinate paths -/

/-- `c` lies on one of the two shortest coordinate paths from `a` to `b` in the plane. -/
def exa_latBox (a b c : LatticeSite) : Prop :=
  ((a.1 - c.1).natAbs + (c.1 - b.1).natAbs = (a.1 - b.1).natAbs ∧ (c.2 = a.2 ∨ c.2 = b.2)) ∨
    ((a.2 - c.2).natAbs + (c.2 - b.2).natAbs = (a.2 - b.2).natAbs ∧ (c.1 = a.1 ∨ c.1 = b.1))

lemma exa_zd {n : ℕ} [NeZero n] (a b o : ℤ) (h : 2 * (a - b).natAbs ≤ n) :
    zmodDist n ((a + o : ℤ) : ZMod n) ((b + o : ℤ) : ZMod n) = (a - b).natAbs ∧
      zmodDist n (0 - ((a + o : ℤ) : ZMod n)) (0 - ((b + o : ℤ) : ZMod n)) = (a - b).natAbs := by
  have h1 := zmodDist_eq_of_near (m := n) 0 (a + o) (b + o) (by rw [show a + o - (b + o) = a - b by ring]; exact h)
  have h2 := zmodDist_eq_of_near (m := n) 0 (-(a + o)) (-(b + o)) (by
    rw [show -(a + o) - -(b + o) = -(a - b) by ring, Int.natAbs_neg]; exact h)
  rw [show a + o - (b + o) = a - b by ring, zero_add, zero_add] at h1
  rw [show -(a + o) - -(b + o) = -(a - b) by ring, Int.natAbs_neg, zero_add, zero_add] at h2
  refine ⟨h1, ?_⟩
  rw [← h2]
  congr 1 <;> push_cast <;> ring

lemma exa_zeq {n : ℕ} [NeZero n] (a b o : ℤ) (h : 2 * (a - b).natAbs ≤ n) :
    (((a + o : ℤ) : ZMod n) = ((b + o : ℤ) : ZMod n) ↔ a = b) ∧
      ((0 - ((a + o : ℤ) : ZMod n)) = 0 - ((b + o : ℤ) : ZMod n) ↔ a = b) := by
  obtain ⟨h1, h2⟩ := exa_zd a b o h
  constructor
  · refine ⟨fun hab => ?_, fun hab => by rw [hab]⟩
    rw [hab, zmodDist_self] at h1; omega
  · refine ⟨fun hab => ?_, fun hab => by rw [hab]⟩
    rw [hab, zmodDist_self] at h2; omega

/-- The coordinate paths of the torus come from those of the plane. -/
lemma exa_box_lat {n : ℕ} [NeZero n] (s : Fin 8) (o : LatticeSite) {a b c : LatticeSite} (hab : 2 * latDistNat a b ≤ n)
    (hac : 2 * latDistNat a c ≤ n) (hcb : 2 * latDistNat c b ≤ n) :
    exa_cc n s o c ∈ boxPath n (exa_cc n s o a) (exa_cc n s o b) ↔ exa_latBox a b c := by
  unfold latDistNat at hab hac hcb
  obtain ⟨p1, p2⟩ := exa_zd (n := n) a.1 c.1 o.1 (by omega)
  obtain ⟨p3, p4⟩ := exa_zd (n := n) c.1 b.1 o.1 (by omega)
  obtain ⟨p5, p6⟩ := exa_zd (n := n) a.1 b.1 o.1 (by omega)
  obtain ⟨q1, q2⟩ := exa_zd (n := n) a.2 c.2 o.2 (by omega)
  obtain ⟨q3, q4⟩ := exa_zd (n := n) c.2 b.2 o.2 (by omega)
  obtain ⟨q5, q6⟩ := exa_zd (n := n) a.2 b.2 o.2 (by omega)
  obtain ⟨r1, r2⟩ := exa_zeq (n := n) c.1 a.1 o.1 (by omega)
  obtain ⟨r3, r4⟩ := exa_zeq (n := n) c.1 b.1 o.1 (by omega)
  obtain ⟨r5, r6⟩ := exa_zeq (n := n) c.2 a.2 o.2 (by omega)
  obtain ⟨r7, r8⟩ := exa_zeq (n := n) c.2 b.2 o.2 (by omega)
  unfold exa_latBox boxPath
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  unfold exa_cc btw projTorus latAdd coarseTurn
  fin_cases s <;>
    simp only [squareAct, p1, p2, p3, p4, p5, p6, q1, q2, q3, q4, q5, q6, r1, r2, r3, r4, r5, r6, r7, r8] <;>
    first | exact Iff.rfl | exact or_comm

lemma exa_box_dist {n : ℕ} [NeZero n] {a b c : TorusSite n} (h : c ∈ boxPath n a b) :
    torusSiteDist n a c ≤ torusSiteDist n a b := by
  have h0 : ∀ x : ZMod n, zmodDist n x x = 0 := fun x => zmodDist_self n x
  unfold torusSiteDist
  rcases (Finset.mem_filter.1 h).2 with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · unfold btw at h1; rw [h2, h0]; omega
  · unfold btw at h1; rw [h2]; omega
  · unfold btw at h1; rw [h2, h0]; omega
  · unfold btw at h1; rw [h2]; omega

lemma exa_chS_mul (s₁ s₂ : Fin 8) : vac_mul (exa_chS s₂ s₁) (exa_chS s₁ s₂) = 0 := by
  unfold exa_chS; revert s₁ s₂; decide

lemma exa_coarseTurn_add {n : ℕ} (s : Fin 8) (Y : TorusSite n) (z : LatticeSite) :
    coarseTurn n s (Y + projTorus n z) = coarseTurn n s Y + projTorus n (squareSym s z) := by
  unfold coarseTurn
  rw [vac_act_add, vac_proj_sym]

/-- A step from a placed site. -/
lemma exa_cc_add {n : ℕ} (s : Fin 8) (o a z : LatticeSite) :
    exa_cc n s o a + projTorus n (squareSym s z) = exa_cc n s o (latAdd a z) := by
  unfold exa_cc
  rw [← exa_coarseTurn_add, ← exa_proj_add]
  congr 2
  refine Prod.ext ?_ ?_ <;> simp only [latAdd] <;> ring

lemma exa_chS_sq (s₁ s₂ : Fin 8) (z : LatticeSite) :
    squareSym (exa_chS s₁ s₂) (squareSym s₁ z) = squareSym s₂ z := by
  rcases z with ⟨a, b⟩
  revert a b
  fin_cases s₁ <;> fin_cases s₂ <;> intro a b <;> simp [squareSym, exa_chS, vac_inv, vac_mul]

section Fit

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m m' : ℕ} [NeZero m] [NeZero m'] {W : Finset LatticeSite}
  {s₁ s₂ : Fin 8} {o₁ o₂ : LatticeSite}

/-- The coordinate paths between placed sites are carried along. -/
lemma exa_chart_box (hW : exa_Small m W) (hW' : exa_Small m' W) {a b : LatticeSite} (ha : a ∈ W) (hb : b ∈ W)
    (hbox : boxPath m (exa_cc m s₁ o₁ a) (exa_cc m s₁ o₁ b) ⊆ W.image (exa_cc m s₁ o₁)) :
    boxPath m' (exa_cc m' s₂ o₂ a) (exa_cc m' s₂ o₂ b) =
      (boxPath m (exa_cc m s₁ o₁ a) (exa_cc m s₁ o₁ b)).image (exa_chC m m' W s₁ s₂ o₁ o₂) := by
  have hab := hW a ha b hb
  have hab' := hW' a ha b hb
  ext Y'
  rw [Finset.mem_image]
  constructor
  · intro hY'
    obtain ⟨v, hv, rfl⟩ := exa_cc_lift s₂ o₂ a Y'
    have h1 := exa_box_dist hY'
    have h2 := exa_cc_near (n := m') s₂ o₂ a b
    have h3 := exa_lat_self a v
    have h4 := latDistNat_triangle (latAdd a v) a b
    rw [latDistNat_symm (latAdd a v) a] at h4
    have h5 := (exa_box_lat (n := m') s₂ o₂ (a := a) (b := b) (c := latAdd a v) (by omega) (by omega) (by omega)).1 hY'
    have h6 := (exa_box_lat (n := m) s₁ o₁ (a := a) (b := b) (c := latAdd a v) (by omega) (by omega) (by omega)).2 h5
    have h7 := exa_mem_of_cc hW ha (by omega) (hbox h6)
    exact ⟨_, h6, exa_chC_cc hW h7⟩
  · rintro ⟨Y, hY, rfl⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (hbox hY)
    rw [exa_chC_cc hW hc]
    have h1 := hW a ha c hc
    have h2 := hW c hc b hb
    have h1' := hW' a ha c hc
    have h2' := hW' c hc b hb
    exact (exa_box_lat s₂ o₂ (by omega) (by omega) (by omega)).2
      ((exa_box_lat s₁ o₁ (by omega) (by omega) (by omega)).1 hY)

lemma exa_chart_core (hW : exa_Small m W) (hR : 64 * 𝒟.R ≤ m) (hRR : 𝒟.R' ≤ 𝒟.R) {a : LatticeSite} (ha : a ∈ W)
    (hc : exa_Core 𝒟 (W.image (exa_cc m s₁ o₁)) (exa_cc m s₁ o₁ a)) :
    exa_Core 𝒟 (W.image (exa_cc m' s₂ o₂)) (exa_cc m' s₂ o₂ a) := by
  intro Z' hZ'
  obtain ⟨v, hv, rfl⟩ := exa_cc_lift s₂ o₂ a Z'
  refine Finset.mem_image_of_mem _ ?_
  have h1 := exa_cc_near (n := m) s₁ o₁ a (latAdd a v)
  have h2 := exa_lat_self a v
  exact exa_mem_of_cc hW ha (by omega) (hc _ (by omega))

lemma exa_disp_le {n L : ℕ} {d : LatticeSite} (h : 4 * latDistNat d (0, 0) + 8 ≤ n) (q₁ q₂ : Fin L × Fin L) :
    4 * latDistNat (0, 0) (exa_disp L q₁ d q₂) ≤ n * L := by
  have key : ∀ (a : ℤ) (r r' : Fin L), ((L : ℤ) * a + r'.val - r.val).natAbs ≤ L * a.natAbs + L := by
    intro a r r'
    have h1 := r.isLt
    have h2 := r'.isLt
    have h4 : ((L : ℤ) * a).natAbs = L * a.natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
    omega
  have h5 : latDistNat d (0, 0) = d.1.natAbs + d.2.natAbs := by unfold latDistNat; simp
  have h6 : latDistNat (0, 0) (exa_disp L q₁ d q₂) =
      ((L : ℤ) * d.1 + q₂.1.val - q₁.1.val).natAbs + ((L : ℤ) * d.2 + q₂.2.val - q₁.2.val).natAbs := by
    unfold latDistNat exa_disp; simp only [zero_sub, Int.natAbs_neg]
  rw [h6]
  calc _ ≤ 4 * ((L * d.1.natAbs + L) + (L * d.2.natAbs + L)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (key _ _ _) (key _ _ _))
    _ = (4 * (d.1.natAbs + d.2.natAbs) + 8) * L := by ring
    _ ≤ n * L := Nat.mul_le_mul_right _ (by omega)

variable (hW : exa_Small m W) (hW' : exa_Small m' W) (hsc : exa_Scales 𝒟) (hm : 64 * 𝒟.R ≤ m)
  (hm' : 64 * 𝒟.R ≤ m') (hRR : 𝒟.R' ≤ 𝒟.R)

include hsc hRR in
lemma exa_e_le : exa_e 𝒟 ≤ 𝒟.R := by
  have h1 := hsc.budget; omega

include hsc in
lemma exa_chart_reg (Y : TorusSite m)
    (hY : exa_reg ((W.image (exa_cc m s₁ o₁)).filter (exa_Core 𝒟 (W.image (exa_cc m s₁ o₁)))) (60 * exa_e 𝒟) Y) :
    ∃ a ∈ W, exa_cc m s₁ o₁ a = Y := by
  obtain ⟨b, hb, hd⟩ := hY
  exact Finset.mem_image.1 ((Finset.mem_filter.1 hb).2 Y (hd.trans hsc.budget))

/-- The similarity between the two placements of `W`. -/
noncomputable def exa_ch (s₁ s₂ : Fin 8) (o₁ o₂ : LatticeSite) : exa_Sim 𝒟 m m' :=
  exa_chartSim (s₁ := s₁) (s₂ := s₂) (o₁ := o₁) (o₂ := o₂) hW hW' hsc hm hm' (exa_e_le hsc hRR)
    ((W.image (exa_cc m s₁ o₁)).filter (exa_Core 𝒟 (W.image (exa_cc m s₁ o₁)))) (60 * exa_e 𝒟)
    (exa_chart_reg hsc)

lemma exa_ch_C (s₁ s₂ : Fin 8) (o₁ o₂ : LatticeSite) {a : LatticeSite} (ha : a ∈ W) :
    (exa_ch hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂).C (exa_cc m s₁ o₁ a) = exa_cc m' s₂ o₂ a := exa_chC_cc hW ha

/-- **Two charts of one region.** -/
theorem exa_chart_fit (s₁ s₂ : Fin 8) (o₁ o₂ : LatticeSite) :
    exa_Fit (exa_ch hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂) (exa_ch hW' hW hsc hm' hm hRR s₂ s₁ o₂ o₁)
      (W.image (exa_cc m s₁ o₁)) (W.image (exa_cc m' s₂ o₂)) where
  turn := by
    change exa_chS s₂ s₁ = vac_inv (exa_chS s₁ s₂)
    unfold exa_chS
    revert s₁ s₂; decide
  mem := by
    rintro Y ⟨b, hb, hd⟩
    exact (Finset.mem_filter.1 hb).2 Y (by have := hsc.budget; omega)
  deep := fun {Y} hY => ⟨Y, Finset.mem_filter.2 ⟨hY.mem, hY⟩, by rw [torusSiteDist_self]; omega⟩
  map := by
    intro Y hY
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha]
    exact Finset.mem_image_of_mem _ ha
  inv := by
    intro Y hY
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha, exa_ch_C hW' hW hsc hm' hm hRR s₂ s₁ o₂ o₁ ha]
  invF := by
    intro x hx
    obtain ⟨p, hp⟩ := vac_exists_pt x
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 hx
    rw [hp, ← hax]
    change exa_chF 𝒟 m' m W s₂ s₁ o₂ o₁ (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂ (vac_pt m 𝒟.L (exa_cc m s₁ o₁ a) p)) = _
    rw [exa_chF_pt, exa_chF_pt, exa_chC_cc hW ha, exa_chC_cc hW' ha, exa_blk_mul]
    rw [exa_chS_mul, exa_blk_zero]
  dist := by
    intro Y Z hY hZ
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hZ
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha, exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ hb,
      exa_cc_dist (hW' a ha b hb), exa_cc_dist (hW a ha b hb)]
  core := by
    intro Y hY
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY.mem
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha]
    exact exa_chart_core hW hm hRR ha hY
  box := by
    intro Y Z hY hZ hbox
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hZ
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha, exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ hb]
    exact exa_chart_box hW hW' ha hb hbox
  addX := by
    intro Y z hz hY hYz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hY
    have h1 : squareSym s₁ (squareSym (vac_inv s₁) z) = z := exa_sq_inv' s₁ z
    set w := squareSym (vac_inv s₁) z with hw
    have hwz : latDistNat w (0, 0) ≤ 1 := by
      refine le_trans (le_of_eq ?_) hz
      have h2 := exa_sub_norm (vac_inv s₁) (0, 0) z
      have h3 : latAdd z (latNeg (0, 0)) = z := by refine Prod.ext ?_ ?_ <;> simp [latAdd, latNeg]
      rw [h3] at h2
      rw [hw, h2, latDistNat_symm]
    rw [← h1, exa_cc_add] at hYz ⊢
    have h4 : latAdd a w ∈ W := exa_mem_of_cc hW ha (by rw [exa_lat_self]; have := hW a ha a ha; omega) hYz
    rw [exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ ha, exa_ch_C hW hW' hsc hm hm' hRR s₁ s₂ o₁ o₂ h4,
      ← exa_cc_add]
    congr 2
    exact (exa_chS_sq s₁ s₂ w).symm
  tailF := by
    intro g i y₀ y hy hz
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.1 hy.mem
    obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 hz.mem
    obtain ⟨q₁, e1, e2⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
    obtain ⟨q₂, e3, e4⟩ := exa_rcF (𝒟 := 𝒟) (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
    change (𝒟.cutModel fun r => 4 * r ≤ (m' : ℝ) * 𝒟.L).kerX m' (i, exa_rowF (exa_chS s₁ s₂)
      (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) g y₀) (exa_rowF (exa_chS s₁ s₂) (exa_chF 𝒟 m m' W s₁ s₂ o₁ o₂) g y) = _
    rw [exa_shift_eq _ a b] at e3 e4
    rw [e2, e4]
    conv_rhs => rw [e1, e3]
    have hd : 4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m := by
      rw [exa_sub_norm]; exact hW a ha b hb
    have hd' : 4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m' := by
      rw [exa_sub_norm]; exact hW' a ha b hb
    have key : ∀ (n : ℕ) [NeZero n], 64 * 𝒟.R ≤ n → ∀ (c d : LatticeSite), 4 * latDistNat d (0, 0) + 8 ≤ n →
        (𝒟.cutModel fun r => 4 * r ≤ (n : ℝ) * 𝒟.L).kerX n (i, vac_pt n 𝒟.L (projTorus n c) q₁)
          (vac_pt n 𝒟.L (projTorus n (latAdd c d)) q₂) = 𝒟.fam.X_ker 𝒟.h (i, (0, 0)) (exa_disp 𝒟.L q₁ d q₂) := by
      intro n _ hn c d hcd
      have hL : 0 < 𝒟.L := NeZero.pos _
      have hn0 : 0 < n * 𝒟.L := Nat.mul_pos (NeZero.pos n) hL
      rw [exa_kerX_val hsc hn (cut := fun r => 4 * r ≤ (n : ℝ) * 𝒟.L) (ρ := n * 𝒟.L / 4) (by omega) (fun k hk => by
        have h1 : 4 * k ≤ n * 𝒟.L := by exact_mod_cast hk
        omega) i c d hcd q₁ q₂]
      exact ite_eq_left (by exact_mod_cast exa_disp_le hcd q₁ q₂)
    rw [key m' hm' _ _ hd', key m hm _ _ hd]
  tailC := by
    intro g i y₀ y hy hz
    obtain ⟨a, ha, hay⟩ := Finset.mem_image.1 hy.mem
    obtain ⟨b, hb, hbz⟩ := Finset.mem_image.1 hz.mem
    obtain ⟨e1, e2⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW ha hay.symm
    obtain ⟨e3, e4⟩ := exa_rcC (m' := m') (s₂ := s₂) (o₂ := o₂) hW hb hbz.symm
    change (𝒟.cutModel fun r => 4 * r ≤ (m' : ℝ) * 𝒟.L).kerX' m' (i, exa_rowC (exa_chS s₁ s₂)
      (exa_chC m m' W s₁ s₂ o₁ o₂) g y₀) (exa_rowC (exa_chS s₁ s₂) (exa_chC m m' W s₁ s₂ o₁ o₂) g y) = _
    rw [exa_shift_eq _ a b] at e3 e4
    rw [e2, e4]
    conv_rhs => rw [e1, e3]
    have hd : 4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m := by
      rw [exa_sub_norm]; exact hW a ha b hb
    have hd' : 4 * latDistNat (squareSym (exa_chH s₁ g) (latAdd b (latNeg a))) (0, 0) + 8 ≤ m' := by
      rw [exa_sub_norm]; exact hW' a ha b hb
    have key : ∀ (n : ℕ) [NeZero n], 64 * 𝒟.R ≤ n → ∀ (c d : LatticeSite), 4 * latDistNat d (0, 0) + 8 ≤ n →
        (𝒟.cutModel fun r => 4 * r ≤ (n : ℝ) * 𝒟.L).kerX' n (i, projTorus n c)
          (projTorus n (latAdd c d)) = 𝒟.fam.X_ker (𝒟.h + 1) (i, (0, 0)) d := by
      intro n _ hn c d hcd
      have hL : 0 < 𝒟.L := NeZero.pos _
      have hn0 : 0 < n := NeZero.pos n
      rw [exa_kerX'_val hsc (cut := fun r => 4 * r ≤ (n : ℝ) * 𝒟.L) (ρ := n / 4) (by omega) (fun k hk => by
        have h1 : 4 * (𝒟.L * k) ≤ n * 𝒟.L := by exact_mod_cast hk
        have h2 : 4 * k ≤ n := Nat.le_of_mul_le_mul_right (by linarith) hL
        omega) i c d hcd]
      refine ite_eq_left ?_
      have h3 : latDistNat (0, 0) d = latDistNat d (0, 0) := latDistNat_symm _ _
      have h4 : 4 * (𝒟.L * latDistNat (0, 0) d) ≤ n * 𝒟.L := by
        rw [h3]; nlinarith
      exact_mod_cast h4
    rw [key m' hm' _ _ hd', key m hm _ _ hd]

end Fit

end PCMMassGap
