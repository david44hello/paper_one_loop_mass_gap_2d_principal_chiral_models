-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeRecord30B
public import PCMMassGap.Proofs.SectionThreeC8Calculus30B
public import PCMMassGap.Proofs.SectionThreeTests30B
import Mathlib

/-!
# Section 3, extraction: turns, paths and supports on `ℤ²`

* composition of the eight symmetries of the square;
* balls and paths: connectedness, records, and the chord between the ends of a path;
* `pairSupp`: the support of a pair of sites `(y, z)`, a ball together with the paths to all turns of
  `y` and `z`. Its load grows like `(|y| + |z|) / R`.
-/

@[expose] public section

namespace PCMMassGap

namespace Extract

open scoped BigOperators Matrix
open Classical

/-! ### 1. The eight symmetries -/

/-- Composition table of the eight symmetries: first `g`, then `s`. -/
def turnMul (s g : Fin 8) : Fin 8 :=
  (![![0, 1, 2, 3, 4, 5, 6, 7], ![1, 2, 3, 0, 5, 6, 7, 4], ![2, 3, 0, 1, 6, 7, 4, 5],
    ![3, 0, 1, 2, 7, 4, 5, 6], ![4, 7, 6, 5, 0, 3, 2, 1], ![5, 4, 7, 6, 1, 0, 3, 2],
    ![6, 5, 4, 7, 2, 1, 0, 3], ![7, 6, 5, 4, 3, 2, 1, 0]] : Fin 8 → Fin 8 → Fin 8) s g

/-- Inverse of a symmetry. -/
def turnInv (g : Fin 8) : Fin 8 := (![0, 3, 2, 1, 4, 5, 6, 7] : Fin 8 → Fin 8) g

lemma turnMul_inv (g : Fin 8) : turnMul g (turnInv g) = 0 := by revert g; decide
lemma turnInv_mul (g : Fin 8) : turnMul (turnInv g) g = 0 := by revert g; decide

lemma sym_mul (s g : Fin 8) (x : LatticeSite) :
    squareSym s (squareSym g x) = squareSym (turnMul s g) x := by
  rcases x with ⟨a, b⟩
  fin_cases s <;> fin_cases g <;> simp [squareSym, turnMul]

lemma sym_id (x : LatticeSite) : squareSym 0 x = x := rfl

lemma sym_zero (g : Fin 8) : squareSym g (0, 0) = (0, 0) := by
  fin_cases g <;> simp [squareSym]

/-- `ℓ¹` length of a site, as a natural number. -/
def len (x : LatticeSite) : ℕ := x.1.natAbs + x.2.natAbs

lemma len_sym (g : Fin 8) (x : LatticeSite) : len (squareSym g x) = len x := by
  rcases x with ⟨a, b⟩
  fin_cases g <;> simp [squareSym, len, add_comm]

lemma latNorm_eq_len (x : LatticeSite) : latNorm x = (len x : ℝ) := by
  unfold latNorm len
  push_cast [Nat.cast_natAbs]
  rfl

lemma latNorm_nonneg (x : LatticeSite) : 0 ≤ latNorm x := by
  rw [latNorm_eq_len]; exact Nat.cast_nonneg _

lemma latNorm_zero : latNorm (0, 0) = 0 := by simp [latNorm]

lemma latNorm_sym (g : Fin 8) (x : LatticeSite) : latNorm (squareSym g x) = latNorm x := by
  rw [latNorm_eq_len, latNorm_eq_len, len_sym]

/-- A symmetry of `ℤ²` as a permutation. -/
def symEquiv (g : Fin 8) : LatticeSite ≃ LatticeSite where
  toFun := squareSym g
  invFun := squareSym (turnInv g)
  left_inv x := by rw [sym_mul, turnInv_mul, sym_id]
  right_inv x := by rw [sym_mul, turnMul_inv, sym_id]

@[simp] lemma symEquiv_apply (g : Fin 8) (x : LatticeSite) : symEquiv g x = squareSym g x := rfl

/-- Composition of indices as a permutation. -/
def turnEquiv (s : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun := fun g => turnMul g s
  invFun := fun g => turnMul g (turnInv s)
  left_inv g := by revert g s; decide
  right_inv g := by revert g s; decide

/-- Composition of indices as a permutation, on the other side. -/
def turnEquiv' (s : Fin 8) : Fin 8 ≃ Fin 8 where
  toFun := fun g => turnMul s g
  invFun := fun g => turnMul (turnInv s) g
  left_inv g := by revert g s; decide
  right_inv g := by revert g s; decide

/-- A mean over the eight turns is invariant. -/
lemma sum_turn {E : Type*} [AddCommMonoid E] (s : Fin 8) (F : (LatticeSite → LatticeSite) → E) :
    ∑ g : Fin 8, F (fun x => squareSym s (squareSym g x)) = ∑ g : Fin 8, F (squareSym g) := by
  have h : ∀ g : Fin 8, (fun x => squareSym s (squareSym g x)) = squareSym (turnMul s g) :=
    fun g => funext fun x => sym_mul s g x
  simp_rw [h]
  exact (turnEquiv' s).sum_comp fun g => F (squareSym g)

/-! ### 2. Balls -/

lemma mem_ball (n : ℕ) (x : LatticeSite) : x ∈ latticeBall n ↔ len x ≤ n := by
  rw [mem_latticeBall_iff]
  unfold len
  simp only [Int.abs_eq_natAbs]
  omega

lemma zero_mem_ball (n : ℕ) : ((0, 0) : LatticeSite) ∈ latticeBall n := by
  rw [mem_ball]; simp [len]

lemma ball_mono {n k : ℕ} (h : n ≤ k) : latticeBall n ⊆ latticeBall k := fun x hx => by
  rw [mem_ball] at hx ⊢; omega

lemma ball_image_sym (n : ℕ) (g : Fin 8) : (latticeBall n).image (squareSym g) = latticeBall n := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_ball] at hy ⊢; rwa [len_sym]
  · intro hx
    refine ⟨squareSym (turnInv g) x, ?_, ?_⟩
    · rw [mem_ball] at hx ⊢; rwa [len_sym]
    · rw [sym_mul, turnMul_inv, sym_id]

/-- Linked by nearest-neighbor steps inside `X`. -/
def StepIn (X : Finset LatticeSite) (u v : LatticeSite) : Prop :=
  u ∈ X ∧ v ∈ X ∧ |u.1 - v.1| + |u.2 - v.2| = 1

lemma latConnected_iff (X : Finset LatticeSite) :
    LatConnected X ↔ ∀ x ∈ X, Relation.ReflTransGen (StepIn X) ((0, 0) : LatticeSite) x := Iff.rfl

lemma StepIn.mono {X Y : Finset LatticeSite} (h : X ⊆ Y) {u v : LatticeSite} (huv : StepIn X u v) :
    StepIn Y u v := ⟨h huv.1, h huv.2.1, huv.2.2⟩

lemma reach_mono {X Y : Finset LatticeSite} (h : X ⊆ Y) {u v : LatticeSite}
    (huv : Relation.ReflTransGen (StepIn X) u v) : Relation.ReflTransGen (StepIn Y) u v :=
  Relation.ReflTransGen.mono (fun _ _ hab => hab.mono h) _ _ huv

lemma latConnected_union {X Y : Finset LatticeSite} (hX : LatConnected X) (hY : LatConnected Y) :
    LatConnected (X ∪ Y) := fun x hx => by
  rcases Finset.mem_union.mp hx with h | h
  · exact reach_mono Finset.subset_union_left (hX x h)
  · exact reach_mono Finset.subset_union_right (hY x h)

lemma latConnected_biUnion {ι : Type*} (s : Finset ι) (X : ι → Finset LatticeSite)
    (h : ∀ i ∈ s, LatConnected (X i)) : LatConnected (s.biUnion X) := fun x hx => by
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
  exact reach_mono (Finset.subset_biUnion_of_mem X hi) (h i hi x hx)

lemma latConnected_image {X : Finset LatticeSite} (hX : LatConnected X) (g : Fin 8) :
    LatConnected (X.image (squareSym g)) := fun x hx => by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have h := (hX y hy).lift (p := StepIn (X.image (squareSym g))) (squareSym g) fun a b hab =>
    ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, by
      rw [squareSym_dist]; exact hab.2.2⟩
  change Relation.ReflTransGen (StepIn (X.image (squareSym g))) (squareSym g (0, 0)) (squareSym g y) at h
  rwa [sym_zero] at h

/-! ### 3. Paths -/

/-- The horizontal segment from the origin to `(a, 0)`. -/
def seg (a : ℤ) : Finset LatticeSite := (Finset.uIcc 0 a).image fun b => (b, 0)

/-- The path from the origin along the first axis to `(y₁, 0)`, then along the second one to `y`. -/
def path (y : LatticeSite) : Finset LatticeSite :=
  seg y.1 ∪ (seg y.2).image fun x => (y.1 + x.2, x.1)

lemma mem_seg {a : ℤ} {x : LatticeSite} : x ∈ seg a ↔ x.2 = 0 ∧ (0 ≤ x.1 ∧ x.1 ≤ a ∨ a ≤ x.1 ∧ x.1 ≤ 0) := by
  unfold seg
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨rfl, by have h := Finset.mem_uIcc.mp hb; simp only; omega⟩
  · rintro ⟨h0, h⟩
    exact ⟨x.1, Finset.mem_uIcc.mpr (by omega), by ext <;> simp [h0]⟩

lemma mem_path {y x : LatticeSite} : x ∈ path y ↔
    (x.2 = 0 ∧ (0 ≤ x.1 ∧ x.1 ≤ y.1 ∨ y.1 ≤ x.1 ∧ x.1 ≤ 0)) ∨
      (x.1 = y.1 ∧ (0 ≤ x.2 ∧ x.2 ≤ y.2 ∨ y.2 ≤ x.2 ∧ x.2 ≤ 0)) := by
  unfold path
  rw [Finset.mem_union, mem_seg, Finset.mem_image]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, hb, rfl⟩
    rw [mem_seg] at hb
    exact ⟨by simp [hb.1], hb.2⟩
  · rintro ⟨h0, h⟩
    exact ⟨(x.2, 0), mem_seg.mpr ⟨rfl, h⟩, by ext <;> simp [h0]⟩

lemma self_mem_path (y : LatticeSite) : y ∈ path y := by
  rw [mem_path]; right; exact ⟨rfl, by omega⟩

lemma zero_mem_path (y : LatticeSite) : ((0, 0) : LatticeSite) ∈ path y := by
  rw [mem_path]; left; exact ⟨rfl, by simp only; omega⟩

lemma path_subset_ball (y : LatticeSite) : path y ⊆ latticeBall (len y) := fun x hx => by
  rw [mem_ball]; rw [mem_path] at hx; unfold len; omega

/-- Induction along the path: a relation that holds along all steps inside `X ⊇ path y` accumulates. -/
lemma path_induct {X : Finset LatticeSite} {y : LatticeSite} (hX : path y ⊆ X)
    (p : LatticeSite → ℕ → Prop) (h0 : p (0, 0) 0)
    (hs : ∀ u v k, StepIn X u v → p u k → p v (k + 1)) :
    ∀ x ∈ path y, p x (len x) := by
  have key : ∀ (k : ℕ) (x : LatticeSite), len x = k → x ∈ path y → p x k := by
    intro k
    induction k with
    | zero =>
      rintro ⟨a, b⟩ hk _
      unfold len at hk
      have ha : a = 0 := by simp only at hk; omega
      have hb : b = 0 := by simp only at hk; omega
      rw [ha, hb]; exact h0
    | succ k ih =>
      rintro ⟨a, b⟩ hk hx
      unfold len at hk
      have hx' := mem_path.mp hx
      simp only at hk hx'
      have step : ∀ a' b' : ℤ, len (a', b') = k → ((a', b') : LatticeSite) ∈ path y →
          |a' - a| + |b' - b| = 1 → p (a, b) (k + 1) := fun a' b' h1 h2 h3 =>
        hs (a', b') (a, b) k ⟨hX h2, hX hx, h3⟩ (ih _ h1 h2)
      rcases lt_trichotomy b 0 with hb | hb | hb
      · refine step a (b + 1) (by simp only [len]; omega) (mem_path.mpr (by simp only; omega)) ?_
        simp
      · rcases lt_trichotomy a 0 with ha | ha | ha
        · refine step (a + 1) b (by simp only [len]; omega) (mem_path.mpr (by simp only; omega)) ?_
          simp
        · omega
        · refine step (a - 1) b (by simp only [len]; omega) (mem_path.mpr (by simp only; omega)) ?_
          simp
      · refine step a (b - 1) (by simp only [len]; omega) (mem_path.mpr (by simp only; omega)) ?_
        simp
  exact fun x hx => key _ x rfl hx

lemma path_connected (y : LatticeSite) : LatConnected (path y) :=
  path_induct subset_rfl (fun x _ => Relation.ReflTransGen (StepIn (path y)) ((0, 0) : LatticeSite) x)
    Relation.ReflTransGen.refl fun _ _ _ huv hu => hu.tail huv

lemma path_subset_of_mem_ball {n : ℕ} {y : LatticeSite} (hy : y ∈ latticeBall n) :
    path y ⊆ latticeBall n :=
  (path_subset_ball y).trans (ball_mono ((mem_ball n y).mp hy))

lemma ball_connected (n : ℕ) : LatConnected (latticeBall n) := fun x hx =>
  reach_mono (path_subset_of_mem_ball hx) (path_connected x x (self_mem_path x))

/-- A nearest-neighbor step is a bond, read in one of its two directions. -/
lemma exists_bond_of_step {u v : LatticeSite} (h : |u.1 - v.1| + |u.2 - v.2| = 1) :
    ∃ e : LatticeBond, (e.1 = u ∧ latBondTip e = v) ∨ (e.1 = v ∧ latBondTip e = u) := by
  rcases u with ⟨a, b⟩; rcases v with ⟨c, d⟩
  simp only [Int.abs_eq_natAbs] at h
  have hc : (c = a + 1 ∧ d = b) ∨ (a = c + 1 ∧ d = b) ∨ (c = a ∧ d = b + 1) ∨ (c = a ∧ b = d + 1) := by
    omega
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨((a, d), false), Or.inl ⟨rfl, by simp [latBondTip]⟩⟩
  · exact ⟨((c, d), false), Or.inr ⟨rfl, by simp [latBondTip]⟩⟩
  · exact ⟨((c, b), true), Or.inl ⟨rfl, by simp [latBondTip]⟩⟩
  · exact ⟨((c, d), true), Or.inr ⟨rfl, by simp [latBondTip]⟩⟩

/-! ### 4. Chords along paths -/

lemma chord_nonneg (M : PCMGroupRep) (u v : M.G) : 0 ≤ M.chordDist u v := Real.sqrt_nonneg _

/-- Off the diagonal of a path the chord grows at most linearly. -/
lemma chord_le_of_path {M : PCMGroupRep} {r : ℝ} {X : Finset LatticeSite} {y : LatticeSite}
    (hX : path y ⊆ X) {q : LatticeSite → M.G}
    (hq : ∀ e : LatticeBond, e.1 ∈ X → latBondTip e ∈ X → latBondChord M q e ≤ r) :
    M.chordDist (q y) (q (0, 0)) ≤ r * latNorm y := by
  rw [latNorm_eq_len]
  refine path_induct hX (fun x k => M.chordDist (q x) (q (0, 0)) ≤ r * (k : ℝ)) ?_ ?_ y (self_mem_path y)
  · rw [chordDist_self']; simp
  · intro u v k huv hu
    have hstep : M.chordDist (q v) (q u) ≤ r := by
      obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_bond_of_step huv.2.2
      · have h := hq e (h1 ▸ huv.1) (h2 ▸ huv.2.1)
        unfold latBondChord at h
        rw [h1, h2] at h
        rwa [chordDist_symm_def]
      · have h := hq e (h1 ▸ huv.2.1) (h2 ▸ huv.1)
        unfold latBondChord at h
        rwa [h1, h2] at h
    have ht := chordDist_triangle M (q v) (q u) (q (0, 0))
    push_cast
    linarith

/-! ### 5. Records of paths -/

lemma seg_record {R : ℕ} (hR : 1 ≤ R) (a : ℤ) : LatRecord R (seg a) (a.natAbs / (8 * R) + 1) := by
  set c : ℕ → LatticeSite := fun j => (a.sign * ((8 * R * j : ℕ) : ℤ), 0) with hc
  have h8 : 0 < 8 * R := by omega
  refine ⟨(Finset.range (a.natAbs / (8 * R) + 1)).image c,
    Finset.card_image_le.trans (by simp), fun x hx => ?_, ?_⟩
  · rw [mem_seg] at hx
    have hxa : x.1.natAbs ≤ a.natAbs := by omega
    refine ⟨c (x.1.natAbs / (8 * R)), Finset.mem_image_of_mem c (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right hxa))), ?_⟩
    have h1 := Nat.div_add_mod x.1.natAbs (8 * R)
    have h2 := Nat.mod_lt x.1.natAbs h8
    simp only [hc, hx.1, sub_zero, abs_zero, add_zero]
    set k : ℕ := 8 * R * (x.1.natAbs / (8 * R)) with hk
    have h3 : (k : ℤ) ≤ x.1.natAbs := by exact_mod_cast (show k ≤ x.1.natAbs by omega)
    have h4 : (x.1.natAbs : ℤ) ≤ k + (8 * R : ℕ) := by
      exact_mod_cast (show x.1.natAbs ≤ k + 8 * R by omega)
    rcases lt_trichotomy a 0 with ha | ha | ha
    · rw [Int.sign_eq_neg_one_of_neg ha]
      have hx1 : (x.1.natAbs : ℤ) = -x.1 := by omega
      rw [hx1] at h3 h4
      rw [abs_le]; constructor <;> linarith
    · subst ha
      have hx1 : x.1 = 0 := by omega
      simp [hx1]
    · rw [Int.sign_eq_one_of_pos ha]
      have hx1 : (x.1.natAbs : ℤ) = x.1 := by omega
      rw [hx1] at h3 h4
      rw [abs_le]; constructor <;> linarith
  · set Z := (Finset.range (a.natAbs / (8 * R) + 1)).image c with hZ
    have hlink : ∀ i j : ℕ, |(c i).1 - (c j).1| + |(c i).2 - (c j).2| =
        |a.sign| * |((8 * R * i : ℕ) : ℤ) - ((8 * R * j : ℕ) : ℤ)| := fun i j => by
      simp only [hc, sub_self, abs_zero, add_zero]
      rw [← mul_sub, abs_mul]
    have hsign : |a.sign| ≤ 1 := by
      rcases Int.sign_trichotomy a with h | h | h <;> rw [h] <;> simp
    have hone : ∀ i : ℕ, |(c i).1 - (c (i + 1)).1| + |(c i).2 - (c (i + 1)).2| ≤ ((16 * R : ℕ) : ℤ) := by
      intro i
      rw [hlink]
      have h1 : |((8 * R * i : ℕ) : ℤ) - ((8 * R * (i + 1) : ℕ) : ℤ)| = (8 * R : ℕ) := by
        push_cast
        rw [show (8 * (R : ℤ) * i - 8 * R * (i + 1)) = -(8 * R) by ring, abs_neg, abs_of_nonneg (by positivity)]
      rw [h1]
      calc |a.sign| * ((8 * R : ℕ) : ℤ) ≤ 1 * ((8 * R : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_right hsign (by positivity)
        _ ≤ ((16 * R : ℕ) : ℤ) := by push_cast; linarith [(Int.natCast_nonneg R)]
    have hup : ∀ i : ℕ, i < a.natAbs / (8 * R) + 1 → Relation.ReflTransGen
        (fun u v => u ∈ Z ∧ v ∈ Z ∧ |u.1 - v.1| + |u.2 - v.2| ≤ ((16 * R : ℕ) : ℤ)) (c 0) (c i) ∧
        Relation.ReflTransGen
        (fun u v => u ∈ Z ∧ v ∈ Z ∧ |u.1 - v.1| + |u.2 - v.2| ≤ ((16 * R : ℕ) : ℤ)) (c i) (c 0) := by
      intro i
      induction i with
      | zero => intro _; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
      | succ i ih =>
        intro hi
        have h1 : c i ∈ Z := Finset.mem_image_of_mem c (Finset.mem_range.mpr (by omega))
        have h2 : c (i + 1) ∈ Z := Finset.mem_image_of_mem c (Finset.mem_range.mpr hi)
        obtain ⟨h3, h4⟩ := ih (by omega)
        refine ⟨h3.tail ⟨h1, h2, hone i⟩, Relation.ReflTransGen.head ⟨h2, h1, ?_⟩ h4⟩
        rw [abs_sub_comm (c (i + 1)).1, abs_sub_comm (c (i + 1)).2]; exact hone i
    intro u hu v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact (hup i (Finset.mem_range.mp hi)).2.trans (hup j (Finset.mem_range.mp hj)).1

/-- Load of a path. -/
def pathLoad (R : ℕ) (y : LatticeSite) : ℕ := len y / (8 * R) + 2

lemma path_record {R : ℕ} (hR : 1 ≤ R) (y : LatticeSite) : LatRecord R (path y) (pathLoad R y) := by
  have h2 : LatRecord R ((seg y.2).image fun x => (y.1 + x.2, x.1)) (y.2.natAbs / (8 * R) + 1) :=
    (seg_record hR y.2).image _ fun a b => by
      simp only [add_sub_add_left_eq_sub]; rw [add_comm]
  have hz : ((y.1, 0) : LatticeSite) ∈ seg y.1 := by rw [mem_seg]; exact ⟨rfl, by simp only; omega⟩
  have hz' : ((y.1, 0) : LatticeSite) ∈ (seg y.2).image fun x => (y.1 + x.2, x.1) :=
    Finset.mem_image.mpr ⟨(0, 0), mem_seg.mpr ⟨rfl, by simp only; omega⟩, by simp⟩
  refine ((seg_record hR y.1).union h2 hz hz').mono subset_rfl ?_
  have h3 : y.1.natAbs / (8 * R) + y.2.natAbs / (8 * R) ≤ (y.1.natAbs + y.2.natAbs) / (8 * R) :=
    Nat.div_add_div_le_add_div
  unfold pathLoad len
  omega

/-! ### 6. Supports of pairs -/

/-- Union of the turns of a set. -/
def orbit (X : Finset LatticeSite) : Finset LatticeSite :=
  (Finset.univ : Finset (Fin 8)).biUnion fun g => X.image (squareSym g)

lemma image_sym_sym (X : Finset LatticeSite) (s g : Fin 8) :
    (X.image (squareSym g)).image (squareSym s) = X.image (squareSym (turnMul s g)) := by
  rw [Finset.image_image]
  exact Finset.image_congr fun x _ => sym_mul s g x

lemma orbit_image (X : Finset LatticeSite) (s : Fin 8) : (orbit X).image (squareSym s) = orbit X := by
  unfold orbit
  rw [Finset.biUnion_image]
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, image_sym_sym]
  exact (turnEquiv' s).exists_congr_left.trans
    (exists_congr fun g => by
      change x ∈ X.image (squareSym (turnMul s (turnMul (turnInv s) g))) ↔ _
      rw [show turnMul s (turnMul (turnInv s) g) = g by revert g s; decide])

lemma subset_orbit (X : Finset LatticeSite) (g : Fin 8) : X.image (squareSym g) ⊆ orbit X :=
  Finset.subset_biUnion_of_mem (fun g => X.image (squareSym g)) (Finset.mem_univ g)

lemma orbit_connected {X : Finset LatticeSite} (hX : LatConnected X) : LatConnected (orbit X) :=
  latConnected_biUnion _ _ fun g _ => latConnected_image hX g

lemma record_biUnion {R : ℕ} {ι : Type*} (s : Finset ι) (X : ι → Finset LatticeSite) (k : ι → ℕ)
    (h0 : ∀ i ∈ s, ((0, 0) : LatticeSite) ∈ X i) (hX : ∀ i ∈ s, LatRecord R (X i) (k i)) :
    LatRecord R (insert (0, 0) (s.biUnion X)) (1 + ∑ i ∈ s, k i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.biUnion_empty, Finset.sum_empty, add_zero]
    exact latRecord_of_ball (0, 0) fun x hx => by
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp only [sub_self, abs_zero, add_zero]; positivity
      · simp at hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      fun i hi => hX i (Finset.mem_insert_of_mem hi)
    have h2 := h1.union (hX a (Finset.mem_insert_self a s)) (p := (0, 0))
      (Finset.mem_insert_self _ _) (h0 a (Finset.mem_insert_self a s))
    refine h2.mono (fun x hx => ?_) (by omega)
    rw [Finset.mem_insert, Finset.mem_biUnion] at hx
    rcases hx with rfl | ⟨i, hi, hx⟩
    · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · exact Finset.mem_union_right _ hx
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩))

lemma orbit_record {R : ℕ} {X : Finset LatticeSite} {k : ℕ} (h0 : ((0, 0) : LatticeSite) ∈ X)
    (hX : LatRecord R X k) : LatRecord R (orbit X) (1 + 8 * k) := by
  have h := record_biUnion (R := R) Finset.univ (fun g : Fin 8 => X.image (squareSym g)) (fun _ => k)
    (fun g _ => Finset.mem_image.mpr ⟨(0, 0), h0, sym_zero g⟩) fun g _ => hX.image_squareSym g
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h.mono (Finset.subset_insert _ _) le_rfl

/-- Support of a pair of sites: a ball together with the paths to all turns of the two sites. -/
def pairSupp (R : ℕ) (p : LatticeSite × LatticeSite) : Finset LatticeSite :=
  latticeBall (8 * R) ∪ (orbit (path p.1) ∪ orbit (path p.2))

/-- Load of a pair of sites. -/
def pairLoad (R : ℕ) (p : LatticeSite × LatticeSite) : ℕ :=
  35 + len p.1 / R + len p.2 / R

lemma ball_subset_pairSupp (R : ℕ) (p : LatticeSite × LatticeSite) :
    latticeBall (8 * R) ⊆ pairSupp R p := Finset.subset_union_left

lemma path_sym_subset (R : ℕ) (p : LatticeSite × LatticeSite) (g : Fin 8) :
    (path p.1).image (squareSym g) ⊆ pairSupp R p ∧ (path p.2).image (squareSym g) ⊆ pairSupp R p :=
  ⟨((subset_orbit _ g).trans Finset.subset_union_left).trans Finset.subset_union_right,
    ((subset_orbit _ g).trans Finset.subset_union_right).trans Finset.subset_union_right⟩

lemma sym_mem_pairSupp (R : ℕ) (p : LatticeSite × LatticeSite) (g : Fin 8) :
    squareSym g p.1 ∈ pairSupp R p ∧ squareSym g p.2 ∈ pairSupp R p :=
  ⟨(path_sym_subset R p g).1 (Finset.mem_image_of_mem _ (self_mem_path _)),
    (path_sym_subset R p g).2 (Finset.mem_image_of_mem _ (self_mem_path _))⟩

lemma pairSupp_image (R : ℕ) (p : LatticeSite × LatticeSite) (g : Fin 8) :
    (pairSupp R p).image (squareSym g) = pairSupp R p := by
  unfold pairSupp
  rw [Finset.image_union, Finset.image_union, ball_image_sym, orbit_image, orbit_image]

lemma ball_record (R : ℕ) {n : ℕ} (hn : n ≤ 8 * R) : LatRecord R (latticeBall n) 1 :=
  latRecord_of_ball (0, 0) fun x hx => by
    rw [mem_latticeBall_iff] at hx
    simp only [sub_zero]
    exact hx.trans (by exact_mod_cast hn)

lemma pairSupp_shape {R : ℕ} (hR : 1 ≤ R) (p : LatticeSite × LatticeSite) :
    BulkShape R (pairSupp R p) (pairLoad R p) := by
  refine ⟨by unfold pairLoad; rw [add_assoc]; exact Nat.le_add_right_of_le (by norm_num), ball_subset_pairSupp R p (zero_mem_ball _),
    latConnected_union (ball_connected _) (latConnected_union (orbit_connected (path_connected _))
      (orbit_connected (path_connected _))), ?_⟩
  have h0 : ∀ y, ((0, 0) : LatticeSite) ∈ orbit (path y) := fun y =>
    subset_orbit _ 0 (Finset.mem_image.mpr ⟨(0, 0), zero_mem_path y, sym_zero 0⟩)
  have h1 := orbit_record (zero_mem_path p.1) (path_record hR p.1)
  have h2 := orbit_record (zero_mem_path p.2) (path_record hR p.2)
  refine ((ball_record R le_rfl).union (h1.union h2 (h0 _) (h0 _)) (zero_mem_ball _)
    (Finset.mem_union_left _ (h0 _))).mono subset_rfl ?_
  have h3 : ∀ y : LatticeSite, 8 * (len y / (8 * R)) ≤ len y / R := fun y => by
    rw [mul_comm 8 R, ← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have h4 := h3 p.1
  have h5 := h3 p.2
  unfold pairLoad pathLoad
  omega

lemma pairSupp_finite (R : ℕ) (X : Finset LatticeSite) :
    {p : LatticeSite × LatticeSite | pairSupp R p = X}.Finite := by
  refine (X ×ˢ X).finite_toSet.subset fun p hp => ?_
  have hp' : pairSupp R p = X := hp
  have h := sym_mem_pairSupp R p 0
  rw [hp'] at h
  exact Finset.mem_coe.mpr (Finset.mem_product.mpr h)

end Extract

end PCMMassGap
