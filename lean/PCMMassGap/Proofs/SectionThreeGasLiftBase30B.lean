-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeCoverRaw30B
public import PCMMassGap.Proofs.SectionThreeVacuumTurn30B
import Mathlib

/-!
# Section 3, the gas of one step: from the tori to the plane, common tools

* `lift_exists_period`: admitted periods are unbounded.
* `latRecord_of_torus`: a record of a small support on the torus lifts to a record on the plane.
* `liftCfg`: a configuration of the torus that reads a configuration of the plane on a finite set.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Classical

/-- Admitted periods are unbounded. -/
lemma lift_exists_period (M : PCMGroupRep) (L : ℕ) (Cadm H : ℝ) (k : ℕ) :
    ∃ m : ℕ, LevelPeriod M L Cadm H m ∧ k < m := by
  obtain ⟨n, hn⟩ := exists_nat_ge (Cadm * (Nat.ceil ((Real.log (H + blockGamma M L)) ^ 2) : ℝ))
  have h1 : n + k + 2 < 2 ^ (n + k + 2) := Nat.lt_two_pow_self
  refine ⟨2 ^ (n + k + 2), ⟨⟨n + k + 2, by omega, rfl⟩, hn.trans ?_⟩, by omega⟩
  exact_mod_cast (by omega : n ≤ 2 ^ (n + k + 2))

lemma latDistNat_tr_self (a w : LatticeSite) : latDistNat a (latTr a w) = latDistNat w (0, 0) := by
  conv_lhs => rw [← latTr_zero a]
  rw [show latTr (latTr a (0, 0)) w = latTr a w by rw [latTr_zero], latDistNat_tr, latDistNat_symm]

/-- A record of the placement of a small set lifts to the plane, for a short load. The centers need not lie in the
set, but they are near it. -/
lemma latRecord_of_torus {m R s : ℕ} [NeZero m] (hs : IsShort m R s) (o : TorusSite m)
    {X : Finset LatticeSite} (hX : LatSmall m X) (hne : X.Nonempty)
    (h : TorusRecord m R (X.image (torMap o)) s) : LatRecord R X s := by
  obtain ⟨Z, hZc, hZx, hZl⟩ := h
  obtain ⟨a, ha⟩ := hne
  have hself : ∀ z : TorusSite m, torusSiteDist m z z = 0 := fun z => by
    simp [torusSiteDist, zmodDist]
  -- the centers are near the placement of `a`
  have hnear : ∀ z ∈ Z, torusSiteDist m (torMap o a) z ≤ 16 * R * s := by
    intro z hz
    have h1 : TorusRecord m R (insert z (X.image (torMap o))) s := by
      refine ⟨Z, hZc, fun x hx => ?_, hZl⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨x, hz, by rw [hself]; exact Nat.zero_le _⟩
      · exact hZx x hx
    exact h1.dist_le (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)) (Finset.mem_insert_self _ _)
  choose y hy hyd using fun z : TorusSite m => exists_torMap_eq (torMap o a) z
  have hys : ∀ z ∈ Z, 4 * latDistNat (y z) (0, 0) ≤ m := fun z hz => by
    have h1 := hnear z hz
    unfold IsShort at hs
    rw [hyd]
    have h2 : 64 * s * R = 4 * (16 * R * s) := by ring
    omega
  have hym : ∀ z, torMap o (latTr a (y z)) = z := fun z => by rw [← torMap_tr]; exact hy z
  refine ⟨Z.image fun z => latTr a (y z), Finset.card_image_le.trans hZc, fun x hx => ?_, ?_⟩
  · obtain ⟨z, hz, hzd⟩ := hZx _ (Finset.mem_image_of_mem _ hx)
    refine ⟨latTr a (y z), Finset.mem_image_of_mem _ hz, (latDistNat_le_iff _ _ _).mpr ?_⟩
    have h1 : 2 * latDistNat x (latTr a (y z)) ≤ m := by
      have h2 := latDistNat_triangle x a (latTr a (y z))
      rw [latDistNat_tr_self] at h2
      have h3 := hX x hx a ha
      have h4 := hys z hz
      omega
    rw [← torusSiteDist_torMap o _ _ h1, hym]
    exact hzd
  · intro u hu v hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hv
    refine (hZl z hz z' hz').lift (fun z => latTr a (y z)) fun b c hbc =>
      ⟨Finset.mem_image_of_mem _ hbc.1, Finset.mem_image_of_mem _ hbc.2.1, (latDistNat_le_iff _ _ _).mpr ?_⟩
    have h1 : 2 * latDistNat (latTr a (y b)) (latTr a (y c)) ≤ m := by
      rw [latDistNat_tr]
      have h2 := latDistNat_triangle (y b) (0, 0) (y c)
      rw [latDistNat_symm (0, 0)] at h2
      have h3 := hys b hbc.1
      have h4 := hys c hbc.2.1
      omega
    rw [← torusSiteDist_torMap o _ _ h1, hym, hym]
    exact hbc.2.2

variable {M : PCMGroupRep}

/-- A configuration of the torus that reads `q` on the placement of `X`, and `1` elsewhere. -/
noncomputable def liftCfg (m : ℕ) (X : Finset LatticeSite) (q : LatticeSite → M.G) : TorusConfig M m :=
  fun y => if h : ∃ x ∈ X, projTorus m x = y then q h.choose else 1

lemma liftCfg_apply {m : ℕ} [NeZero m] {X : Finset LatticeSite} (hX : LatSmall m X) (q : LatticeSite → M.G)
    {x : LatticeSite} (hx : x ∈ X) : liftCfg m X q (projTorus m x) = q x := by
  have h : ∃ z ∈ X, projTorus m z = projTorus m x := ⟨x, hx, rfl⟩
  unfold liftCfg
  rw [dite_eq_left h]
  obtain ⟨h1, h2⟩ := h.choose_spec
  refine congrArg q (projTorus_inj h2 ?_)
  have h3 := hX _ h1 _ hx
  have h4 : 0 < m := NeZero.pos m
  omega

lemma measurable_liftCfg (m : ℕ) (X : Finset LatticeSite) :
    Measurable fun q : LatticeSite → M.G => (liftCfg m X q : TorusConfig M m) := by
  refine measurable_pi_iff.mpr fun y => ?_
  unfold liftCfg
  by_cases h : ∃ x ∈ X, projTorus m x = y
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

/-- The shape of a label is invariant under the symmetries of the square. -/
lemma LLab.Ok.square {R : ℕ} {l : LLab} (h : LLab.Ok R l) (g : Fin 8) :
    LLab.Ok R (mapLabel (squareSym g) (squareBond g) l) := by
  refine ⟨h.1, h.2.1.image _, fun e he => ?_, h.2.2.2.image_squareSym g⟩
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨h1, h2⟩ := h.2.2.1 f hf
  rcases squareBond_ends g f with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
  · exact ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩

lemma latNeg_square (g : Fin 8) (a : LatticeSite) : latNeg (squareSym g a) = squareSym g (latNeg a) := by
  fin_cases g <;> simp [latNeg, squareSym]

/-- Moving a site to the origin commutes with the symmetries of the square. -/
lemma unTr_square (g : Fin 8) (a : LatticeSite) (l : LLab) :
    unTr (squareSym g a) (mapLabel (squareSym g) (squareBond g) l) =
      mapLabel (squareSym g) (squareBond g) (unTr a l) := by
  have h1 : ∀ x, latTr (latNeg (squareSym g a)) (squareSym g x) = squareSym g (latTr (latNeg a) x) := fun x => by
    rw [squareSym_tr, latNeg_square]
  have h2 : ∀ e, bondTr (latNeg (squareSym g a)) (squareBond g e) = squareBond g (bondTr (latNeg a) e) :=
    fun e => by rw [squareBond_tr, latNeg_square]
  unfold unTr mapLabel
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · simp only [Finset.image_image]
    exact Finset.image_congr fun x _ => h1 x
  · simp only [Finset.image_image]
    exact Finset.image_congr fun e _ => h2 e

/-- The shape holds for a label if it holds for a turned one. -/
lemma LLab.Ok.of_square {R : ℕ} {l : LLab} {g : Fin 8}
    (h : LLab.Ok R (mapLabel (squareSym g) (squareBond g) l)) : LLab.Ok R l := by
  refine ⟨h.1, Finset.image_nonempty.mp h.2.1, fun e he => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := h.2.2.1 _ (Finset.mem_image_of_mem _ he)
    have key : ∀ x, squareSym g x ∈ l.1.1.image (squareSym g) → x ∈ l.1.1 := fun x hx => by
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
      rwa [squareSym_injective g hzx] at hz
    rcases squareBond_ends g e with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h1 <;> rw [e2] at h2
    · exact ⟨key _ h1, key _ h2⟩
    · exact ⟨key _ h2, key _ h1⟩
  · have h1 := h.2.2.2.image_squareSym (vac_inv g)
    have h2 : (l.1.1.image (squareSym g)).image (squareSym (vac_inv g)) = l.1.1 := by
      rw [Finset.image_image]
      refine (Finset.image_congr fun x _ => ?_).trans Finset.image_id
      simp only [Function.comp, id]
      rw [vac_squareSym_eq, vac_squareSym_eq, vac_act_mul, vac_inv_mul, vac_act_zero]
    change LatRecord R ((l.1.1.image (squareSym g)).image (squareSym (vac_inv g))) l.2 at h1
    rwa [h2] at h1

/-- The sites of a label that contains `a`, moved by `-a`. -/
lemma unTr_mem {a x : LatticeSite} {l : LLab} : x ∈ (unTr a l).1.1 ↔ latTr a x ∈ l.1.1 := by
  constructor
  · intro h
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
    rwa [latTr_neg]
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, latTr_neg' a x⟩

lemma unTr_zero_mem {a : LatticeSite} {l : LLab} (ha : a ∈ l.1.1) : ((0, 0) : LatticeSite) ∈ (unTr a l).1.1 :=
  unTr_mem.mpr (by rwa [latTr_zero])

lemma LLab.Ok.unTr {R : ℕ} {l : LLab} (h : LLab.Ok R l) (a : LatticeSite) :
    LLab.Ok R (PCMMassGap.unTr a l) := by
  refine ⟨h.1, h.2.1.image _, fun e he => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨h1, h2⟩ := h.2.2.1 f hf
    exact ⟨Finset.mem_image_of_mem _ h1, by rw [latBondTip_tr]; exact Finset.mem_image_of_mem _ h2⟩
  · refine h.2.2.2.image _ fun u v => ?_
    simp only [latTr]
    rw [add_sub_add_left_eq_sub, add_sub_add_left_eq_sub]

/-- A label at the origin lies in the ball that belongs to its load. -/
lemma LLab.Ok.abs_le {R : ℕ} {l : LLab} (h : LLab.Ok R l) (h0 : ((0, 0) : LatticeSite) ∈ l.1.1) :
    ∀ x ∈ l.1.1, |x.1| + |x.2| ≤ ((16 * R * l.2 : ℕ) : ℤ) := fun x hx => by
  simpa using h.2.2.2.dist_le hx h0

end PCMMassGap
