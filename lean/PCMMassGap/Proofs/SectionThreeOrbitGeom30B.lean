-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitDecay30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
import Mathlib

/-!
# Section 3, the canonical orbit: letters, positions and weights

A letter is a component of the coarse field `Y` or of the fluctuation `Z`. Positions are measured on the
fine lattice: the coarse site `y` sits at `L y`. The weight of a letter seen from the fine site `p` is
`exp(τ |p - position| / L)`, an exponential in coarse units.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Lattice geometry -/

lemma latDist_nonneg_oc (x y : LatticeSite) : 0 ≤ latDist x y := by unfold latDist; positivity

lemma latDist_self_oc (x : LatticeSite) : latDist x x = 0 := by simp [latDist]

lemma latDist_symm_oc (x y : LatticeSite) : latDist x y = latDist y x := by
  unfold latDist; rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]

lemma latDist_triangle_oc (x z y : LatticeSite) : latDist x y ≤ latDist x z + latDist z y := by
  unfold latDist
  have h1 : |x.1 - y.1| ≤ |x.1 - z.1| + |z.1 - y.1| := abs_sub_le x.1 z.1 y.1
  have h2 : |x.2 - y.2| ≤ |x.2 - z.2| + |z.2 - y.2| := abs_sub_le x.2 z.2 y.2
  have hsum : |x.1 - y.1| + |x.2 - y.2| ≤ (|x.1 - z.1| + |x.2 - z.2|) + (|z.1 - y.1| + |z.2 - y.2|) := by
    omega
  exact_mod_cast hsum

lemma latDist_add_oc (x y a : LatticeSite) : latDist (latAdd x a) (latAdd y a) = latDist x y := by
  unfold latDist latAdd; simp

lemma latDist_scale_oc (L : ℕ) (x y : LatticeSite) :
    latDist (latScale (L : ℤ) x) (latScale (L : ℤ) y) = L * latDist x y := by
  unfold latDist latScale
  have h1 : |(L : ℤ) * x.1 - L * y.1| = L * |x.1 - y.1| := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
  have h2 : |(L : ℤ) * x.2 - L * y.2| = L * |x.2 - y.2| := by
    rw [← mul_sub, abs_mul, Nat.abs_cast]
  rw [h1, h2]; push_cast; ring

lemma latAdd_zero_oc (x : LatticeSite) : latAdd x 0 = x := by simp [latAdd]

lemma latScale_zero_oc (n : ℤ) : latScale n 0 = 0 := by simp [latScale]

lemma latAdd_eq_add (x a : LatticeSite) : latAdd x a = x + a := rfl

/-- Sums of an exponential over the lattice are bounded, uniformly in the center. -/
theorem exists_lattice_exp_bound {κ : ℝ} (hκ : 0 < κ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (x : LatticeSite) (S : Finset LatticeSite),
      ∑ y ∈ S, Real.exp (-κ * latDist x y) ≤ G := by
  have hZ : Summable fun k : ℤ => Real.exp (-κ * ((|k| : ℤ) : ℝ)) := by
    have hgeom : Summable fun n : ℕ => Real.exp (-κ) ^ n :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hnat : Summable fun n : ℕ => Real.exp (-κ * (n : ℝ)) := hgeom.congr fun n => by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  have hprod : Summable fun d : LatticeSite =>
      Real.exp (-κ * ((|d.1| : ℤ) : ℝ)) * Real.exp (-κ * ((|d.2| : ℤ) : ℝ)) :=
    hZ.mul_of_nonneg hZ (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  set g : LatticeSite → ℝ := fun d =>
    Real.exp (-κ * ((|d.1| : ℤ) : ℝ)) * Real.exp (-κ * ((|d.2| : ℤ) : ℝ)) with hg
  have hg0 : ∀ d, 0 ≤ g d := fun d => by positivity
  refine ⟨max 1 (∑' d, g d), le_max_left _ _, fun x S => ?_⟩
  have hinj : Set.InjOn (fun y : LatticeSite => x - y) S := fun a _ b _ h => sub_right_injective h
  calc ∑ y ∈ S, Real.exp (-κ * latDist x y) = ∑ y ∈ S, g (x - y) := Finset.sum_congr rfl fun y _ => by
        rw [hg]; simp only [Prod.fst_sub, Prod.snd_sub]
        rw [← Real.exp_add]; congr 1; unfold latDist; push_cast; ring
    _ = ∑ d ∈ S.image fun y => x - y, g d := (Finset.sum_image hinj).symm
    _ ≤ ∑' d, g d := hprod.sum_le_tsum _ fun d _ => hg0 d
    _ ≤ _ := le_max_right _ _

/-- A finite sum over functions of products of nonnegative terms is at most the product of the bounds. -/
lemma sum_pi_le_of_le {T : Type} [Fintype T] [DecidableEq T] {ι : T → Type} {f : ∀ t, ι t → ℝ}
    (hf : ∀ t i, 0 ≤ f t i) {b : T → ℝ} (hb : ∀ t (S : Finset (ι t)), ∑ i ∈ S, f t i ≤ b t)
    (S : Finset (∀ t, ι t)) : ∑ i ∈ S, ∏ t, f t (i t) ≤ ∏ t, b t := by
  classical
  let U : ∀ t, Finset (ι t) := fun t => S.image fun i => i t
  have hsub : S ⊆ Fintype.piFinset U := fun i hi =>
    Fintype.mem_piFinset.mpr fun t => Finset.mem_image_of_mem _ hi
  calc ∑ i ∈ S, ∏ t, f t (i t) ≤ ∑ i ∈ Fintype.piFinset U, ∏ t, f t (i t) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Finset.prod_nonneg fun t _ => hf _ _
    _ = ∏ t, ∑ i ∈ U t, f t i := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ t, b t := by
        gcongr with t _
        · exact fun t _ => Finset.sum_nonneg fun i _ => hf _ _
        · exact hb t _

/-! ### 2. Letters -/

/-- Letters of the coarse field: a coarse site and a color. -/
abbrev CLeg (d : ℕ) := LatticeSite × Fin d

/-- Letters of the fluctuation: a fine site and a color. -/
abbrev FLeg (d : ℕ) := LatticeSite × Fin d

/-- All letters. -/
abbrev Leg (d : ℕ) := CLeg d ⊕ FLeg d

section Letters

variable {d : ℕ} (L : ℕ)

/-- Position of a letter on the fine lattice. -/
def lpos : Leg d → LatticeSite
  | .inl y => latScale (L : ℤ) y.1
  | .inr x => x.1

/-- Shift of a coarse letter by a coarse site. -/
def shC (O : LatticeSite) (y : CLeg d) : CLeg d := (latAdd y.1 O, y.2)

/-- Shift of a fine letter by a coarse site. -/
def shF (O : LatticeSite) (x : FLeg d) : FLeg d := (latAdd x.1 (latScale (L : ℤ) O), x.2)

/-- Weight of a letter seen from the fine site `p`. -/
noncomputable def lwt (τ : ℝ) (p : LatticeSite) (x : Leg d) : ℝ :=
  Real.exp (τ * (latDist p (lpos L x) / L))

/-- Weight of a coarse letter seen from the origin, in coarse units. -/
noncomputable def cwt (σ : ℝ) (y : CLeg d) : ℝ := Real.exp (σ * latDist 0 y.1)

/-- The coarse letters of a monomial. -/
def cPart (l : List (Leg d)) : List (CLeg d) := l.filterMap Sum.getLeft?

/-- The fine letters of a monomial. -/
def fPart (l : List (Leg d)) : List (FLeg d) := l.filterMap Sum.getRight?

lemma lwt_pos (τ : ℝ) (p : LatticeSite) (x : Leg d) : 0 < lwt L τ p x := Real.exp_pos _

lemma one_le_lwt {τ : ℝ} (hτ : 0 ≤ τ) (p : LatticeSite) (x : Leg d) : 1 ≤ lwt L τ p x :=
  Real.one_le_exp (mul_nonneg hτ (div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)))

lemma cwt_pos (σ : ℝ) (y : CLeg d) : 0 < cwt σ y := Real.exp_pos _

lemma one_le_cwt {σ : ℝ} (hσ : 0 ≤ σ) (y : CLeg d) : 1 ≤ cwt σ y :=
  Real.one_le_exp (mul_nonneg hσ (latDist_nonneg_oc _ _))

/-- Change of the reference site. -/
lemma lwt_le_mul {τ : ℝ} (hτ : 0 ≤ τ) (p q : LatticeSite) (x : Leg d) :
    lwt L τ p x ≤ Real.exp (τ * (latDist p q / L)) * lwt L τ q x := by
  unfold lwt
  rw [← Real.exp_add, ← mul_add, ← add_div]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hτ)
  exact div_le_div_of_nonneg_right (latDist_triangle_oc p q _) (Nat.cast_nonneg _)

@[simp] lemma cPart_nil : cPart ([] : List (Leg d)) = [] := rfl
@[simp] lemma fPart_nil : fPart ([] : List (Leg d)) = [] := rfl
@[simp] lemma cPart_cons_inl (y : CLeg d) (l : List (Leg d)) :
    cPart (.inl y :: l) = y :: cPart l := rfl
@[simp] lemma cPart_cons_inr (x : FLeg d) (l : List (Leg d)) : cPart (.inr x :: l) = cPart l := rfl
@[simp] lemma fPart_cons_inl (y : CLeg d) (l : List (Leg d)) : fPart (.inl y :: l) = fPart l := rfl
@[simp] lemma fPart_cons_inr (x : FLeg d) (l : List (Leg d)) :
    fPart (.inr x :: l) = x :: fPart l := rfl

lemma length_cPart_add_fPart (l : List (Leg d)) : (cPart l).length + (fPart l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp <;> omega

/-- A product over the letters splits into the coarse and the fine letters. -/
lemma mprod_eq_parts (f : Leg d → ℝ) (l : List (Leg d)) :
    mprod f l = mprod (fun y => f (.inl y)) (cPart l) * mprod (fun x => f (.inr x)) (fPart l) := by
  induction l with
  | nil => simp
  | cons x l ih => cases x <;> simp [ih] <;> ring

/-- Sum of the distances of the fine letters from the origin, in coarse units. -/
noncomputable def fRad (l : List (Leg d)) : ℝ :=
  ((fPart l).map fun x => latDist x.1 0 / L).sum

lemma fRad_nonneg (l : List (Leg d)) : 0 ≤ fRad L l :=
  List.sum_nonneg fun a ha => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    exact div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)

lemma le_fRad {l : List (Leg d)} {x : FLeg d} (hx : x ∈ fPart l) : latDist x.1 0 / L ≤ fRad L l :=
  List.single_le_sum (fun a ha => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
    exact div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)) _
    (List.mem_map.mpr ⟨x, hx, rfl⟩)

/-- The weight of the fine letters, seen from the origin. -/
lemma mprod_fine_lwt (τ : ℝ) (l : List (Leg d)) :
    mprod (fun x => lwt L τ 0 (.inr x)) (fPart l) = Real.exp (τ * fRad L l) := by
  unfold fRad
  induction fPart l with
  | nil => simp
  | cons x l ih =>
    rw [mprod_cons, ih, List.map_cons, List.sum_cons, mul_add, Real.exp_add]
    unfold lwt lpos
    rw [latDist_symm_oc]

/-- The weight of the coarse letters, seen from the origin. -/
lemma lwt_inl [NeZero L] (τ : ℝ) (y : CLeg d) : lwt L τ 0 (.inl y : Leg d) = cwt τ y := by
  unfold lwt cwt lpos
  have h := latDist_scale_oc L 0 y.1
  rw [latScale_zero_oc] at h
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [h, mul_div_cancel_left₀ _ hL]

lemma cwt_shC_le {σ : ℝ} (hσ : 0 ≤ σ) (O : LatticeSite) (y : CLeg d) :
    cwt σ (shC O y) ≤ Real.exp (σ * latDist O 0) * cwt σ y := by
  unfold cwt shC
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hσ)
  have h1 := latDist_triangle_oc 0 O (latAdd y.1 O)
  have h2 : latDist O (latAdd y.1 O) = latDist 0 y.1 := by
    have := latDist_add_oc 0 y.1 O
    rwa [show latAdd 0 O = O by simp [latAdd]] at this
  rw [h2, latDist_symm_oc 0 O] at h1
  exact h1

end Letters

end PCMMassGap
