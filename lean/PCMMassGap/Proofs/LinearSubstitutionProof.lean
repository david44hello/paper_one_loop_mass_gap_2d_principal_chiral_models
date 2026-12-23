-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PCMMassGap.Defs.SharpO4Defs

/-!
# The linear substitution bound (`[SharpO4, App. B, Lemma B.1]`)

A proof of the field `sharpO4_appB_linear_substitution` of `SharpO4ClusterBlockInputs`, from the
kernel hypothesis `(B.5)` alone. The steps follow the source.

1. `WLE w F B` says that the weighted `ℓ¹` norm of the row `F` is at most `B` on every finite set.
2. Telescoping along a lattice path gives `(B.9)`: the row `P(o + r, ·) - P(o, ·)` has weighted norm
   at most `|r|₁ (K₁ / L) e^{η (1 + |r|₁ / L)}`, with `η = 2σ`.
3. Telescoping once more gives `(B.10)`: the affine part `r · D P(o, ·)` leaves an error
   `|r|₁² (K₂ / L²) e^{η (1 + |r|₁ / L)}`.
4. In a compensated packet the terms with two affine factors cancel as coefficient arrays, so every
   remaining term carries `L⁻³`.
5. `(B.11)` and `(B.13)` pass between the exponential row weight and the path weight `W_σ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

namespace LinearSubstitution

/-! ### 1. Weighted row bounds -/

/-- Every finite partial sum of `|F| w` is at most `B`. -/
def WLE {ι : Type*} (w F : ι → ℝ) (B : ℝ) : Prop :=
  ∀ S : Finset ι, ∑ z ∈ S, |F z| * w z ≤ B

section Rows

variable {ι : Type*} {w F G : ι → ℝ} {A B : ℝ}

lemma WLE.nonneg (h : WLE w F B) : 0 ≤ B := by simpa using h ∅

lemma WLE.mono (h : WLE w F A) (hAB : A ≤ B) : WLE w F B := fun S => (h S).trans hAB

lemma WLE.congr (h : WLE w F B) (hFG : ∀ z, G z = F z) : WLE w G B := by
  have : G = F := funext hFG
  rwa [this]

lemma WLE.zero : WLE w (fun _ => 0) 0 := fun S => by simp

lemma WLE.add (hw : ∀ z, 0 ≤ w z) (hF : WLE w F A) (hG : WLE w G B) :
    WLE w (fun z => F z + G z) (A + B) := fun S => by
  calc ∑ z ∈ S, |F z + G z| * w z
      ≤ ∑ z ∈ S, (|F z| * w z + |G z| * w z) := Finset.sum_le_sum fun z _ => by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw z)
    _ = ∑ z ∈ S, |F z| * w z + ∑ z ∈ S, |G z| * w z := Finset.sum_add_distrib
    _ ≤ A + B := add_le_add (hF S) (hG S)

lemma WLE.neg (hF : WLE w F A) : WLE w (fun z => -F z) A := fun S => by
  simpa only [abs_neg] using hF S

lemma WLE.smul (hF : WLE w F A) (a : ℝ) : WLE w (fun z => a * F z) (|a| * A) := fun S => by
  calc ∑ z ∈ S, |a * F z| * w z = |a| * ∑ z ∈ S, |F z| * w z := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [abs_mul, mul_assoc]
    _ ≤ |a| * A := mul_le_mul_of_nonneg_left (hF S) (abs_nonneg a)

lemma WLE.sum {κ : Type*} (hw : ∀ z, 0 ≤ w z) (s : Finset κ) {H : κ → ι → ℝ} {C : κ → ℝ}
    (h : ∀ k ∈ s, WLE w (H k) (C k)) : WLE w (fun z => ∑ k ∈ s, H k z) (∑ k ∈ s, C k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WLE.zero : WLE w (fun _ => 0) 0)
  | insert k s hk ih =>
    have h1 := h k (Finset.mem_insert_self k s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hk]
    exact (WLE.add hw h1 h2).congr fun z => Finset.sum_insert hk

/-- Tensor product of two rows. -/
lemma WLE.pair (hw : ∀ z, 0 ≤ w z) (hF : WLE w F A) (hG : WLE w G B) :
    WLE (fun zz : ι × ι => w zz.1 * w zz.2) (fun zz => F zz.1 * G zz.2) (A * B) := by
  classical
  intro S
  have hsub : S ⊆ S.image Prod.fst ×ˢ S.image Prod.snd := fun z hz =>
    Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  calc ∑ z ∈ S, |F z.1 * G z.2| * (w z.1 * w z.2)
      ≤ ∑ z ∈ S.image Prod.fst ×ˢ S.image Prod.snd, |F z.1 * G z.2| * (w z.1 * w z.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          mul_nonneg (abs_nonneg _) (mul_nonneg (hw _) (hw _))
    _ = (∑ x ∈ S.image Prod.fst, |F x| * w x) * ∑ y ∈ S.image Prod.snd, |G y| * w y := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [abs_mul]; ring
    _ ≤ A * B := mul_le_mul (hF _) (hG _)
        (Finset.sum_nonneg fun y _ => mul_nonneg (abs_nonneg _) (hw y)) hF.nonneg

/-- Tensor product of `n` rows. -/
lemma WLE.pi {n : ℕ} (hw : ∀ z, 0 ≤ w z) {H : Fin n → ι → ℝ} {C : Fin n → ℝ}
    (h : ∀ i, WLE w (H i) (C i)) :
    WLE (fun z : Fin n → ι => ∏ i, w (z i)) (fun z => ∏ i, H i (z i)) (∏ i, C i) := by
  classical
  intro S
  have hsub : S ⊆ Fintype.piFinset fun i => S.image fun z => z i := fun z hz =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem (fun z : Fin n → ι => z i) hz
  calc ∑ z ∈ S, |∏ i, H i (z i)| * ∏ i, w (z i)
      = ∑ z ∈ S, ∏ i, (|H i (z i)| * w (z i)) :=
        Finset.sum_congr rfl fun z _ => by rw [Finset.abs_prod, Finset.prod_mul_distrib]
    _ ≤ ∑ z ∈ Fintype.piFinset fun i => S.image fun z => z i, ∏ i, (|H i (z i)| * w (z i)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
          Finset.prod_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hw _)
    _ = ∏ i, ∑ x ∈ S.image fun z => z i, |H i x| * w x :=
        (Finset.prod_univ_sum (fun i => S.image fun z => z i) fun i x => |H i x| * w x).symm
    _ ≤ ∏ i, C i := Finset.prod_le_prod₀
        (fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (abs_nonneg _) (hw x))
        fun i _ => h i _

/-- Change of weight. -/
lemma WLE.weight_le {w' : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : WLE w F B)
    (hw' : ∀ z, w' z ≤ c * w z) : WLE w' F (c * B) := fun S => by
  calc ∑ z ∈ S, |F z| * w' z ≤ ∑ z ∈ S, c * (|F z| * w z) := Finset.sum_le_sum fun z _ => by
        calc |F z| * w' z ≤ |F z| * (c * w z) :=
              mul_le_mul_of_nonneg_left (hw' z) (abs_nonneg _)
          _ = c * (|F z| * w z) := by ring
    _ = c * ∑ z ∈ S, |F z| * w z := (Finset.mul_sum _ _ _).symm
    _ ≤ c * B := mul_le_mul_of_nonneg_left (h S) hc

end Rows

/-- Sum over labels and anchors: a bound for every label kernel gives the bound for the output list,
with one factor for the number of anchors. -/
lemma sum_labels_le {κ ζ : Type*} (S_z : Finset ζ) (S_o : Finset LatticeSite)
    (S_r : LatticeSite → Finset κ) (coeff : LatticeSite → κ → ℝ)
    (ker : LatticeSite → κ → ζ → ℝ) (w : ζ → ℝ) (W : κ → ℝ) {D A N : ℝ} (hw : ∀ z, 0 ≤ w z)
    (hD : 0 ≤ D) (hA0 : 0 ≤ A) (hN : (S_o.card : ℝ) ≤ N)
    (hker : ∀ o ∈ S_o, ∀ r ∈ S_r o, WLE w (ker o r) (D * W r))
    (hA : ∀ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * W r ≤ A) :
    ∑ z ∈ S_z, |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r * ker o r z| * w z ≤ N * (D * A) := by
  have hrow : WLE w (fun z => ∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r * ker o r z)
      (∑ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * (D * W r)) :=
    WLE.sum hw S_o fun o ho => WLE.sum hw (S_r o) fun r hr => (hker o ho r hr).smul (coeff o r)
  calc ∑ z ∈ S_z, |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r * ker o r z| * w z
      ≤ ∑ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * (D * W r) := hrow S_z
    _ ≤ ∑ _o ∈ S_o, D * A := Finset.sum_le_sum fun o ho => by
        calc ∑ r ∈ S_r o, |coeff o r| * (D * W r) = D * ∑ r ∈ S_r o, |coeff o r| * W r := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
          _ ≤ D * A := mul_le_mul_of_nonneg_left (hA o ho) hD
    _ = (S_o.card : ℝ) * (D * A) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * (D * A) := mul_le_mul_of_nonneg_right hN (mul_nonneg hD hA0)

/-! ### 2. The row weight and the anchors of a block -/

/-- `ℓ¹` length of a displacement. -/
noncomputable def len (r : LatticeSite) : ℝ := |(r.1 : ℝ)| + |(r.2 : ℝ)|

lemma len_nonneg (r : LatticeSite) : 0 ≤ len r := add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Row weight `e^{η |z - O|₁}`. -/
noncomputable def rowWt (η : ℝ) (O z : LatticeSite) : ℝ :=
  Real.exp (η * len (z.1 - O.1, z.2 - O.2))

lemma rowWt_nonneg (η : ℝ) (O z : LatticeSite) : 0 ≤ rowWt η O z := (Real.exp_pos _).le

/-- The fine anchor `o` belongs to the block of the coarse site `O`. -/
def InBlock (L : ℕ) (O o : LatticeSite) : Prop :=
  (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
    (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)

/-- One coordinate of a block anchor is within `1/2` of the coarse site in coarse units. -/
lemma coord_center_le {L : ℕ} (hL : 0 < L) {a b : ℤ} (h1 : (L : ℤ) * b ≤ a)
    (h2 : a < (L : ℤ) * (b + 1)) :
    |((a : ℝ) - blockCenterOffset L) / (L : ℝ) - (b : ℝ)| ≤ 1 / 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1' : (L : ℝ) * b ≤ a := by exact_mod_cast h1
  have h2' : (a : ℝ) + 1 ≤ (L : ℝ) * (b + 1) := by exact_mod_cast h2
  have heq : ((a : ℝ) - blockCenterOffset L) / (L : ℝ) - (b : ℝ) =
      ((a : ℝ) - blockCenterOffset L - L * b) / L := by field_simp
  rw [heq, abs_div, abs_of_pos hL', div_le_iff₀ hL', abs_le]
  unfold blockCenterOffset
  constructor <;> linarith

/-- The number of anchors in one block is at most `L²`. -/
lemma card_anchors_le {L : ℕ} {O : LatticeSite} {S_o : Finset LatticeSite}
    (h : ∀ o ∈ S_o, InBlock L O o) : (S_o.card : ℝ) ≤ (L : ℝ) ^ 2 := by
  have hsub : S_o ⊆ Finset.Ico ((L : ℤ) * O.1) ((L : ℤ) * (O.1 + 1)) ×ˢ
      Finset.Ico ((L : ℤ) * O.2) ((L : ℤ) * (O.2 + 1)) := fun o ho => by
    obtain ⟨h1, h2, h3, h4⟩ := h o ho
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, Finset.mem_Ico.mpr ⟨h3, h4⟩⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico] at hc
  have e1 : ((L : ℤ) * (O.1 + 1) - (L : ℤ) * O.1).toNat = L := by
    rw [show (L : ℤ) * (O.1 + 1) - (L : ℤ) * O.1 = (L : ℤ) by ring]; simp
  have e2 : ((L : ℤ) * (O.2 + 1) - (L : ℤ) * O.2).toNat = L := by
    rw [show (L : ℤ) * (O.2 + 1) - (L : ℤ) * O.2 = (L : ℤ) by ring]; simp
  rw [e1, e2] at hc
  calc (S_o.card : ℝ) ≤ ((L * L : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (L : ℝ) ^ 2 := by push_cast; ring

/-- `|z - O|₁ ≤ |z - x / L|₁ + 1 + |x - o|₁ / L` in block-centered coordinates. -/
lemma len_sub_le {L : ℕ} (hL : 0 < L) {O o : LatticeSite} (ho : InBlock L O o)
    (x z : LatticeSite) :
    len (z.1 - O.1, z.2 - O.2) ≤
      siteDistToCoarse L x z + (1 + len (x.1 - o.1, x.2 - o.2) / L) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨h1, h2, h3, h4⟩ := ho
  have c1 := coord_center_le hL h1 h2
  have c2 := coord_center_le hL h3 h4
  have key : ∀ (xi oi zi Oi : ℤ),
      |((oi : ℝ) - blockCenterOffset L) / (L : ℝ) - (Oi : ℝ)| ≤ 1 / 2 →
      |(zi : ℝ) - (Oi : ℝ)| ≤
        |((xi : ℝ) - blockCenterOffset L) / (L : ℝ) - (zi : ℝ)| + 1 / 2 +
          |(xi : ℝ) - (oi : ℝ)| / L := by
    intro xi oi zi Oi hc
    have hsplit : (zi : ℝ) - (Oi : ℝ) =
        -(((xi : ℝ) - blockCenterOffset L) / (L : ℝ) - (zi : ℝ)) +
          (((oi : ℝ) - blockCenterOffset L) / (L : ℝ) - (Oi : ℝ)) +
          ((xi : ℝ) - (oi : ℝ)) / L := by
      field_simp; ring
    have hdiv : |(xi : ℝ) - (oi : ℝ)| / L = |((xi : ℝ) - (oi : ℝ)) / L| := by
      rw [abs_div, abs_of_pos hL']
    rw [hsplit, hdiv]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_neg]
    exact add_le_add le_rfl hc
  have k1 := key x.1 o.1 z.1 O.1 c1
  have k2 := key x.2 o.2 z.2 O.2 c2
  unfold len siteDistToCoarse
  push_cast
  rw [add_div]
  linarith

/-- A row bound centered at the fine site `x` gives a row bound centered at the coarse anchor. -/
lemma WLE.of_base {L : ℕ} (hL : 0 < L) {c η : ℝ} (hη : 0 ≤ η) (hηc : η ≤ c)
    {O o : LatticeSite} (ho : InBlock L O o) {F : LatticeSite → ℝ} {B : ℝ} (x : LatticeSite)
    {m : ℝ} (hm : len (x.1 - o.1, x.2 - o.2) ≤ m)
    (h : ∀ S : Finset LatticeSite,
      ∑ z ∈ S, |F z| * Real.exp (c * siteDistToCoarse L x z) ≤ B) :
    WLE (rowWt η O) F (Real.exp (η * (1 + m / L)) * B) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  refine WLE.weight_le (w := fun z => Real.exp (c * siteDistToCoarse L x z))
    (Real.exp_pos _).le h fun z => ?_
  unfold rowWt
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 := len_sub_le hL ho x z
  have h2 : len (x.1 - o.1, x.2 - o.2) / L ≤ m / L := div_le_div_of_nonneg_right hm hL'.le
  have h3 : 0 ≤ siteDistToCoarse L x z := add_nonneg (abs_nonneg _) (abs_nonneg _)
  calc η * len (z.1 - O.1, z.2 - O.2)
      ≤ η * (siteDistToCoarse L x z + (1 + m / L)) :=
        mul_le_mul_of_nonneg_left (h1.trans (by linarith)) hη
    _ = η * (1 + m / L) + η * siteDistToCoarse L x z := by ring
    _ ≤ η * (1 + m / L) + c * siteDistToCoarse L x z :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hηc h3)

/-! ### 3. Telescoping along lattice paths -/

section Telescope

variable {w : LatticeSite → ℝ}

/-- Telescoping of `n` steps, with a reference row `G` subtracted from every step. -/
lemma telescope_nat (hw : ∀ z, 0 ≤ w z) (f : ℕ → LatticeSite → ℝ) (G : LatticeSite → ℝ) {M : ℝ}
    (n : ℕ) (h : ∀ j < n, WLE w (fun z => f (j + 1) z - f j z - G z) M) :
    WLE w (fun z => f n z - f 0 z - (n : ℝ) * G z) (n * M) := by
  induction n with
  | zero => simpa using (WLE.zero : WLE w (fun _ => 0) 0)
  | succ n ih =>
    have h1 := ih fun j hj => h j (Nat.lt_succ_of_lt hj)
    have h2 := h n (Nat.lt_succ_self n)
    refine ((WLE.add hw h1 h2).congr fun z => ?_).mono (le_of_eq ?_)
    · push_cast; ring
    · push_cast; ring

/-- Telescoping of `k` signed steps on a line. -/
lemma telescope_int (hw : ∀ z, 0 ≤ w z) (f : ℤ → LatticeSite → ℝ) (G : LatticeSite → ℝ) {M : ℝ}
    (k : ℤ) (h : ∀ j : ℤ, |j| ≤ |k| → WLE w (fun z => f (j + 1) z - f j z - G z) M) :
    WLE w (fun z => f k z - f 0 z - (k : ℝ) * G z) (|(k : ℝ)| * M) := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · have := telescope_nat hw (fun j => f (j : ℤ)) G n fun j hj => by
      have hj' : |((j : ℕ) : ℤ)| ≤ |((n : ℕ) : ℤ)| := by
        rw [Nat.abs_cast, Nat.abs_cast]; exact_mod_cast hj.le
      simpa using h j hj'
    refine (this.congr fun z => by simp).mono (le_of_eq ?_)
    simp
  · have := telescope_nat hw (fun j => f ((j : ℤ) - n)) G n fun j hj => by
      have hj' : |((j : ℕ) : ℤ) - n| ≤ |-((n : ℕ) : ℤ)| := by
        rw [abs_neg, Nat.abs_cast, abs_le]; constructor <;> omega
      refine (h _ hj').congr fun z => ?_
      have : (((j + 1 : ℕ) : ℤ) - n) = (j : ℤ) - n + 1 := by push_cast; ring
      rw [this]
    refine (this.neg.congr fun z => ?_).mono (le_of_eq ?_)
    · simp only [sub_self, Nat.cast_zero, zero_sub]; push_cast; ring
    · simp

/-- Telescoping along the path that goes first in direction `e₁` and then in direction `e₂`.
Every base point of the path is within `|r|₁` of `o`. -/
lemma telescope_plane (hw : ∀ z, 0 ≤ w z) (F : LatticeSite → LatticeSite → ℝ)
    (G₁ G₂ : LatticeSite → ℝ) {M : ℝ} (o r : LatticeSite)
    (h₁ : ∀ y : LatticeSite, len (y.1 - o.1, y.2 - o.2) ≤ len r →
      WLE w (fun z => F (y.1 + 1, y.2) z - F y z - G₁ z) M)
    (h₂ : ∀ y : LatticeSite, len (y.1 - o.1, y.2 - o.2) ≤ len r →
      WLE w (fun z => F (y.1, y.2 + 1) z - F y z - G₂ z) M) :
    WLE w (fun z => F (o.1 + r.1, o.2 + r.2) z - F o z - ((r.1 : ℝ) * G₁ z + (r.2 : ℝ) * G₂ z))
      (len r * M) := by
  have cast_le : ∀ {j k : ℤ}, |j| ≤ |k| → |(j : ℝ)| ≤ |(k : ℝ)| := fun {j k} hjk => by
    have : ((|j| : ℤ) : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast hjk
    simpa only [Int.cast_abs] using this
  have t1 := telescope_int hw (fun j => F (o.1 + j, o.2)) G₁ (M := M) r.1 fun j hj => by
    have hl : len ((o.1 + j) - o.1, o.2 - o.2) ≤ len r := by
      unfold len
      have := cast_le hj
      have := abs_nonneg (r.2 : ℝ)
      simp only [add_sub_cancel_left, sub_self, Int.cast_zero, abs_zero]
      linarith
    refine (h₁ (o.1 + j, o.2) hl).congr fun z => ?_
    simp only [add_assoc]
  have t2 := telescope_int hw (fun j => F (o.1 + r.1, o.2 + j)) G₂ (M := M) r.2 fun j hj => by
    have hl : len ((o.1 + r.1) - o.1, (o.2 + j) - o.2) ≤ len r := by
      unfold len
      have := cast_le hj
      simp only [add_sub_cancel_left]
      linarith
    refine (h₂ (o.1 + r.1, o.2 + j) hl).congr fun z => ?_
    simp only [add_assoc]
  refine ((WLE.add hw t1 t2).congr fun z => ?_).mono (le_of_eq ?_)
  · simp only [add_zero]; ring
  · unfold len; ring

end Telescope

/-! ### 4. The rows of the substitution kernel, `(B.9)` and `(B.10)` -/

section Kernel

variable {L : ℕ} {c K1 K2 η : ℝ} {P : LatticeSite → LatticeSite → ℝ} {O o : LatticeSite}

/-- First difference row in direction `e₁`. -/
def D₁ (P : LatticeSite → LatticeSite → ℝ) (x z : LatticeSite) : ℝ := P (x.1 + 1, x.2) z - P x z

/-- First difference row in direction `e₂`. -/
def D₂ (P : LatticeSite → LatticeSite → ℝ) (x z : LatticeSite) : ℝ := P (x.1, x.2 + 1) z - P x z

/-- The error of the affine approximation of the row `P(o + r, ·) - P(o, ·)`. -/
def Err (P : LatticeSite → LatticeSite → ℝ) (o r z : LatticeSite) : ℝ :=
  substKerDiff P o r z - ((r.1 : ℝ) * D₁ P o z + (r.2 : ℝ) * D₂ P o z)

lemma D₁_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (x : LatticeSite) {m : ℝ} (hm : len (x.1 - o.1, x.2 - o.2) ≤ m) :
    WLE (rowWt η O) (D₁ P x) (Real.exp (η * (1 + m / L)) * (K1 / L)) :=
  WLE.of_base hL hη hηc ho x hm fun S => by
    simpa [D₁] using hP.1 x (1, 0) (by simp) S

lemma D₂_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (x : LatticeSite) {m : ℝ} (hm : len (x.1 - o.1, x.2 - o.2) ≤ m) :
    WLE (rowWt η O) (D₂ P x) (Real.exp (η * (1 + m / L)) * (K1 / L)) :=
  WLE.of_base hL hη hηc ho x hm fun S => by
    simpa [D₂] using hP.1 x (0, 1) (by simp) S

/-- `(B.9)`. -/
lemma substKerDiff_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (r : LatticeSite) :
    WLE (rowWt η O) (substKerDiff P o r)
      (len r * (Real.exp (η * (1 + len r / L)) * (K1 / L))) := by
  refine (telescope_plane (rowWt_nonneg η O) P (fun _ => 0) (fun _ => 0) o r
    (fun y hy => ?_) (fun y hy => ?_)).congr fun z => ?_
  · exact (D₁_row hP hL hη hηc ho y hy).congr fun z => by simp [D₁]
  · exact (D₂_row hP hL hη hηc ho y hy).congr fun z => by simp [D₂]
  · simp [substKerDiff]

/-- Differences of the first difference row in direction `e₁` between two points of the path. -/
lemma D₁_diff_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (y : LatticeSite) {m : ℝ} (hm : len (y.1 - o.1, y.2 - o.2) ≤ m) :
    WLE (rowWt η O) (fun z => D₁ P y z - D₁ P o z)
      (m * (Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2))) := by
  have hstep := telescope_plane (rowWt_nonneg η O) (D₁ P) (fun _ => 0) (fun _ => 0)
    (M := Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2)) o (y.1 - o.1, y.2 - o.2)
    (fun x hx => (WLE.of_base hL hη hηc ho x (hx.trans hm) fun S =>
      hP.2 x (1, 0) (by simp) (1, 0) (by simp) S).congr fun z => by simp [D₁])
    (fun x hx => (WLE.of_base hL hη hηc ho x (hx.trans hm) fun S =>
      hP.2 x (0, 1) (by simp) (1, 0) (by simp) S).congr fun z => by simp [D₁])
  have hM : 0 ≤ Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2) :=
    (WLE.of_base hL hη hηc ho y hm fun S =>
      hP.2 y (1, 0) (by simp) (1, 0) (by simp) S).nonneg
  exact (hstep.congr fun z => by simp).mono (mul_le_mul_of_nonneg_right hm hM)

/-- Differences of the first difference row in direction `e₂` between two points of the path. -/
lemma D₂_diff_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (y : LatticeSite) {m : ℝ} (hm : len (y.1 - o.1, y.2 - o.2) ≤ m) :
    WLE (rowWt η O) (fun z => D₂ P y z - D₂ P o z)
      (m * (Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2))) := by
  have hstep := telescope_plane (rowWt_nonneg η O) (D₂ P) (fun _ => 0) (fun _ => 0)
    (M := Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2)) o (y.1 - o.1, y.2 - o.2)
    (fun x hx => (WLE.of_base hL hη hηc ho x (hx.trans hm) fun S =>
      hP.2 x (1, 0) (by simp) (0, 1) (by simp) S).congr fun z => by simp [D₂])
    (fun x hx => (WLE.of_base hL hη hηc ho x (hx.trans hm) fun S =>
      hP.2 x (0, 1) (by simp) (0, 1) (by simp) S).congr fun z => by simp [D₂])
  have hM : 0 ≤ Real.exp (η * (1 + m / L)) * (K2 / (L : ℝ) ^ 2) :=
    (WLE.of_base hL hη hηc ho y hm fun S =>
      hP.2 y (1, 0) (by simp) (1, 0) (by simp) S).nonneg
  exact (hstep.congr fun z => by simp).mono (mul_le_mul_of_nonneg_right hm hM)

/-- `(B.10)`. -/
lemma Err_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (r : LatticeSite) :
    WLE (rowWt η O) (Err P o r)
      (len r * (len r * (Real.exp (η * (1 + len r / L)) * (K2 / (L : ℝ) ^ 2)))) :=
  (telescope_plane (rowWt_nonneg η O) P (D₁ P o) (D₂ P o) o r
    (fun y hy => (D₁_diff_row hP hL hη hηc ho y hy).congr fun z => by simp [D₁])
    (fun y hy => (D₂_diff_row hP hL hη hηc ho y hy).congr fun z => by simp [D₂])).congr
    fun z => by simp [Err, substKerDiff]

/-- The affine part of the row. -/
lemma affine_row (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 0 < L) (hη : 0 ≤ η) (hηc : η ≤ c)
    (ho : InBlock L O o) (r : LatticeSite) :
    WLE (rowWt η O) (fun z => (r.1 : ℝ) * D₁ P o z + (r.2 : ℝ) * D₂ P o z)
      (len r * (Real.exp η * (K1 / L))) := by
  have h0 : len (o.1 - o.1, o.2 - o.2) ≤ 0 := by simp [len]
  have h1 := (D₁_row hP hL hη hηc ho o h0).smul (r.1 : ℝ)
  have h2 := (D₂_row hP hL hη hηc ho o h0).smul (r.2 : ℝ)
  refine (WLE.add (rowWt_nonneg η O) h1 h2).mono (le_of_eq ?_)
  unfold len
  simp only [zero_div, add_zero, mul_one]
  ring

end Kernel

/-! ### 5. The path weight against the exponential row weights, `(B.11)` and `(B.13)` -/

lemma pathWeight_nonneg (σ u : ℝ) : 0 ≤ pathWeight σ u :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Constant of `(B.11)`. -/
noncomputable def cOut (σ : ℝ) : ℝ := 2 / σ ^ 2 * Real.exp (3 * σ)

lemma cOut_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cOut σ := by unfold cOut; positivity

/-- `(B.11)`: `W_σ(1 + t) ≤ C e^{2σt}` for `t ≥ 0`. -/
lemma pathWeight_one_add_le {σ : ℝ} (hσ : 0 < σ) {t : ℝ} (ht : 0 ≤ t) :
    pathWeight σ (1 + t) ≤ cOut σ * Real.exp (2 * σ * t) := by
  have hx : 0 ≤ σ * (2 + t) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 2
  have h2 : (2 + t) ^ 2 ≤ 2 / σ ^ 2 * Real.exp (σ * (2 + t)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [this, div_le_iff₀ (by norm_num)] at h
    nlinarith [h]
  unfold pathWeight cOut
  calc Real.exp (σ * (1 + t)) * (1 + (1 + t)) ^ 2
      = Real.exp (σ * (1 + t)) * (2 + t) ^ 2 := by ring
    _ ≤ Real.exp (σ * (1 + t)) * (2 / σ ^ 2 * Real.exp (σ * (2 + t))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = 2 / σ ^ 2 * (Real.exp (σ * (1 + t)) * Real.exp (σ * (2 + t))) := by ring
    _ = 2 / σ ^ 2 * (Real.exp (3 * σ) * Real.exp (2 * σ * t)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = 2 / σ ^ 2 * Real.exp (3 * σ) * Real.exp (2 * σ * t) := by ring

/-- Constant of `(B.13)`. -/
noncomputable def cIn (σ : ℝ) : ℝ := 24 * (2 / σ) ^ 4 * Real.exp (σ / 2)

lemma cIn_pos {σ : ℝ} (hσ : 0 < σ) : 0 < cIn σ := by unfold cIn; positivity

/-- `(B.13)`: the rescaled exponential leaves room for a sixth power. -/
lemma pow_six_mul_exp_le {σ : ℝ} (hσ : 0 < σ) {L : ℝ} (hL : 4 ≤ L) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ 6 * Real.exp (2 * σ * (u / L)) ≤ cIn σ * pathWeight σ u := by
  have hx : 0 ≤ σ / 2 * (1 + u) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  have h4 : (1 + u) ^ 4 ≤ 24 * (2 / σ) ^ 4 * Real.exp (σ / 2 * (1 + u)) := by
    rw [hf, div_le_iff₀ (by norm_num)] at h
    calc (1 + u) ^ 4 = (2 / σ) ^ 4 * (σ / 2 * (1 + u)) ^ 4 := by field_simp
      _ ≤ (2 / σ) ^ 4 * (Real.exp (σ / 2 * (1 + u)) * 24) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hdiv : u / L ≤ u / 4 := div_le_div_of_nonneg_left hu (by norm_num) hL
  have he : Real.exp (2 * σ * (u / L)) ≤ Real.exp (σ / 2 * u) := by
    refine Real.exp_le_exp.mpr ?_
    calc 2 * σ * (u / L) ≤ 2 * σ * (u / 4) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = σ / 2 * u := by ring
  unfold pathWeight cIn
  calc (1 + u) ^ 6 * Real.exp (2 * σ * (u / L))
      ≤ (1 + u) ^ 6 * Real.exp (σ / 2 * u) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (1 + u) ^ 4 * ((1 + u) ^ 2 * Real.exp (σ / 2 * u)) := by ring
    _ ≤ 24 * (2 / σ) ^ 4 * Real.exp (σ / 2 * (1 + u)) * ((1 + u) ^ 2 * Real.exp (σ / 2 * u)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = 24 * (2 / σ) ^ 4 * (Real.exp (σ / 2 * (1 + u)) * Real.exp (σ / 2 * u)) * (1 + u) ^ 2 := by
        ring
    _ = 24 * (2 / σ) ^ 4 * (Real.exp (σ / 2) * Real.exp (σ * u)) * (1 + u) ^ 2 := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

/-! ### 6. One label of degree `3 ≤ n ≤ 6`, `(B.12)` -/

lemma pathParam_eq {n : ℕ} (r : Fin n → LatticeSite) : pathParam r = 1 + ∑ i, len (r i) := by
  unfold pathParam len
  push_cast
  rfl

/-- Constant for the higher degrees. -/
noncomputable def cHigh (σ K1 : ℝ) : ℝ :=
  cOut σ * ((1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 * cIn σ)

/-- `(B.12)` and `(B.13)` for one label at one anchor. -/
lemma label_row {L : ℕ} {c K1 K2 σ : ℝ} {P : LatticeSite → LatticeSite → ℝ} {O o : LatticeSite}
    (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 4 ≤ L) (hK1 : 0 ≤ K1) (hσ : 0 < σ) (hσc : 2 * σ ≤ c)
    (ho : InBlock L O o) {n : ℕ} (hn : n ≤ 6) (r : Fin n → LatticeSite) :
    WLE (fun z : Fin n → LatticeSite =>
        pathWeight σ (pathParam fun i => ((z i).1 - O.1, (z i).2 - O.2)))
      (fun z => ∏ i : Fin n, substKerDiff P o (r i) (z i))
      (cHigh σ K1 * ((L : ℝ) ^ n)⁻¹ * pathWeight σ (pathParam r)) := by
  have hL0 : 0 < L := by omega
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hη : (0 : ℝ) ≤ 2 * σ := by positivity
  have hsum0 : 0 ≤ ∑ i, len (r i) := Finset.sum_nonneg fun i _ => len_nonneg _
  have hprod := WLE.pi (rowWt_nonneg (2 * σ) O)
    fun i => substKerDiff_row hP hL0 hη hσc ho (r i)
  have hrow := WLE.weight_le
    (w' := fun z : Fin n → LatticeSite =>
      pathWeight σ (pathParam fun i => ((z i).1 - O.1, (z i).2 - O.2)))
    (cOut_pos hσ).le hprod fun z => by
      rw [pathParam_eq]
      refine (pathWeight_one_add_le hσ
        (Finset.sum_nonneg fun i _ => len_nonneg _)).trans (le_of_eq ?_)
      unfold rowWt
      rw [← Real.exp_sum, Finset.mul_sum]
  refine hrow.mono ?_
  have hu : pathParam r = 1 + ∑ i, len (r i) := pathParam_eq r
  have hu1 : 1 ≤ pathParam r := by rw [hu]; linarith
  have hlen : ∀ i, len (r i) ≤ 1 + pathParam r := fun i => by
    have := Finset.single_le_sum (f := fun i => len (r i)) (fun i _ => len_nonneg _)
      (Finset.mem_univ i)
    rw [hu]; linarith
  have h1 : ∏ i, len (r i) ≤ (1 + pathParam r) ^ 6 := by
    calc ∏ i, len (r i) ≤ ∏ _i : Fin n, (1 + pathParam r) :=
          Finset.prod_le_prod₀ (fun i _ => len_nonneg _) fun i _ => hlen i
      _ = (1 + pathParam r) ^ n := by simp
      _ ≤ (1 + pathParam r) ^ 6 := pow_le_pow_right₀ (by linarith) hn
  have h2 : K1 ^ n ≤ (1 + K1) ^ 6 :=
    (pow_le_pow_left₀ hK1 (by linarith) n).trans (pow_le_pow_right₀ (by linarith) hn)
  have h3 : Real.exp (2 * σ) ^ n ≤ Real.exp (2 * σ) ^ 6 :=
    pow_le_pow_right₀ (Real.one_le_exp hη) hn
  have h4 : ∏ i, Real.exp (2 * σ * (len (r i) / L)) ≤ Real.exp (2 * σ * (pathParam r / L)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by rw [hu]; linarith) hLpos.le) hη)
  have hfac : ∏ i, len (r i) * (Real.exp (2 * σ * (1 + len (r i) / L)) * (K1 / L)) =
      (∏ i, len (r i)) * (K1 ^ n * Real.exp (2 * σ) ^ n *
        ∏ i, Real.exp (2 * σ * (len (r i) / L))) * ((L : ℝ) ^ n)⁻¹ := by
    have : ∀ i, len (r i) * (Real.exp (2 * σ * (1 + len (r i) / L)) * (K1 / L)) =
        len (r i) * ((K1 * Real.exp (2 * σ)) * Real.exp (2 * σ * (len (r i) / L))) * (L : ℝ)⁻¹ :=
      fun i => by rw [mul_add, mul_one, Real.exp_add]; ring
    rw [Finset.prod_congr rfl fun i _ => this i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    simp [mul_pow]
  rw [hfac]
  have hE0 : 0 ≤ ∏ i, Real.exp (2 * σ * (len (r i) / L)) :=
    Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hP0 : 0 ≤ ∏ i, len (r i) := Finset.prod_nonneg fun i _ => len_nonneg _
  have hmain : (∏ i, len (r i)) * (K1 ^ n * Real.exp (2 * σ) ^ n *
        ∏ i, Real.exp (2 * σ * (len (r i) / L))) ≤
      (1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 * cIn σ * pathWeight σ (pathParam r) := by
    calc (∏ i, len (r i)) * (K1 ^ n * Real.exp (2 * σ) ^ n *
          ∏ i, Real.exp (2 * σ * (len (r i) / L)))
        ≤ (1 + pathParam r) ^ 6 * ((1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 *
            Real.exp (2 * σ * (pathParam r / L))) := by gcongr
      _ = (1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 *
            ((1 + pathParam r) ^ 6 * Real.exp (2 * σ * (pathParam r / L))) := by ring
      _ ≤ (1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 * (cIn σ * pathWeight σ (pathParam r)) :=
          mul_le_mul_of_nonneg_left (pow_six_mul_exp_le hσ hLr (by linarith)) (by positivity)
      _ = _ := by ring
  unfold cHigh
  calc cOut σ * ((∏ i, len (r i)) * (K1 ^ n * Real.exp (2 * σ) ^ n *
          ∏ i, Real.exp (2 * σ * (len (r i) / L))) * ((L : ℝ) ^ n)⁻¹)
      ≤ cOut σ * ((1 + K1) ^ 6 * Real.exp (2 * σ) ^ 6 * cIn σ * pathWeight σ (pathParam r) *
          ((L : ℝ) ^ n)⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmain (by positivity))
          (cOut_pos hσ).le
    _ = _ := by ring

/-! ### 7. One compensated packet, `(B.14)` -/

/-- Scalar product of two displacements. -/
def dot (r s : LatticeSite) : ℝ := (r.1 : ℝ) * s.1 + (r.2 : ℝ) * s.2

lemma abs_dot_le (r s : LatticeSite) : |dot r s| ≤ len r * len s := by
  unfold dot len
  have h1 := abs_add_le ((r.1 : ℝ) * s.1) ((r.2 : ℝ) * s.2)
  rw [abs_mul, abs_mul] at h1
  nlinarith [abs_nonneg (r.1 : ℝ), abs_nonneg (r.2 : ℝ), abs_nonneg (s.1 : ℝ),
    abs_nonneg (s.2 : ℝ), mul_nonneg (abs_nonneg (r.1 : ℝ)) (abs_nonneg (s.2 : ℝ)),
    mul_nonneg (abs_nonneg (r.2 : ℝ)) (abs_nonneg (s.1 : ℝ))]

lemma len_squareSym (g : Fin 8) (r : LatticeSite) : len (squareSym g r) = len r := by
  fin_cases g <;> simp [squareSym, len, add_comm]

/-- The affine part of the row. -/
def Aff (P : LatticeSite → LatticeSite → ℝ) (o r z : LatticeSite) : ℝ :=
  (r.1 : ℝ) * D₁ P o z + (r.2 : ℝ) * D₂ P o z

/-- The product of two rows without the product of their affine parts. -/
def Rem (P : LatticeSite → LatticeSite → ℝ) (o r s : LatticeSite)
    (zz : LatticeSite × LatticeSite) : ℝ :=
  Aff P o r zz.1 * Err P o s zz.2 + Err P o r zz.1 * Aff P o s zz.2 +
    Err P o r zz.1 * Err P o s zz.2

lemma mul_eq_aff_add_rem (P : LatticeSite → LatticeSite → ℝ) (o r s z z' : LatticeSite) :
    substKerDiff P o r z * substKerDiff P o s z' =
      Aff P o r z * Aff P o s z' + Rem P o r s (z, z') := by
  unfold Rem Err Aff; ring

/-- The two affine parts cancel in a compensated packet, `(B.3)`. -/
lemma affine_cancel (P : LatticeSite → LatticeSite → ℝ) (o r s z z' : LatticeSite) :
    (1 / 8 : ℝ) * ∑ g : Fin 8, Aff P o (squareSym g r) z * Aff P o (squareSym g s) z' =
      dot r s * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, Aff P o e z * Aff P o e z' := by
  have hsteps : ∀ f : LatticeSite → ℝ,
      ∑ e ∈ unitSteps2D, f e = f (1, 0) + (f (-1, 0) + (f (0, 1) + f (0, -1))) := fun f => by
    unfold unitSteps2D
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsteps, Fin.sum_univ_eight]
  simp only [squareSym, Aff, dot]
  push_cast
  ring

/-- A compensated packet is a combination of remainders. -/
lemma packet_eq (P : LatticeSite → LatticeSite → ℝ) (o r s z z' : LatticeSite) :
    (1 / 8 : ℝ) * ∑ g : Fin 8,
        substKerDiff P o (squareSym g r) z * substKerDiff P o (squareSym g s) z' -
      dot r s * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, substKerDiff P o e z * substKerDiff P o e z' =
    (1 / 8 : ℝ) * ∑ g : Fin 8, Rem P o (squareSym g r) (squareSym g s) (z, z') +
      -(dot r s * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, Rem P o e e (z, z')) := by
  simp only [mul_eq_aff_add_rem, Finset.sum_add_distrib, mul_add]
  rw [affine_cancel]
  ring

/-- Product weight for pairs of coarse sites. -/
noncomputable def pw (η : ℝ) (O : LatticeSite) (zz : LatticeSite × LatticeSite) : ℝ :=
  rowWt η O zz.1 * rowWt η O zz.2

lemma pw_nonneg (η : ℝ) (O : LatticeSite) (zz : LatticeSite × LatticeSite) : 0 ≤ pw η O zz :=
  mul_nonneg (rowWt_nonneg _ _ _) (rowWt_nonneg _ _ _)

/-- Constant for the remainder of a product of two rows. -/
noncomputable def cRem (σ K1 K2 : ℝ) : ℝ :=
  Real.exp (2 * σ) ^ 2 * (2 * (K1 * K2) + K2 ^ 2)

lemma cRem_nonneg {σ K1 K2 : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) : 0 ≤ cRem σ K1 K2 := by
  unfold cRem; positivity

/-- Every remainder carries `L⁻³`. -/
lemma Rem_row {L : ℕ} {c K1 K2 σ : ℝ} {P : LatticeSite → LatticeSite → ℝ} {O o : LatticeSite}
    (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 4 ≤ L) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hσ : 0 < σ)
    (hσc : 2 * σ ≤ c) (ho : InBlock L O o) (r s : LatticeSite) {u : ℝ}
    (hu : len r + len s ≤ u) (hu1 : 1 ≤ u) :
    WLE (pw (2 * σ) O) (Rem P o r s)
      (cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * Real.exp (2 * σ * (u / L)))) := by
  have hL0 : 0 < L := by omega
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hη : (0 : ℝ) ≤ 2 * σ := by positivity
  have hw := rowWt_nonneg (2 * σ) O
  have hr0 := len_nonneg r
  have hs0 := len_nonneg s
  have ar := affine_row hP hL0 hη hσc ho r
  have as := affine_row hP hL0 hη hσc ho s
  have er := Err_row hP hL0 hη hσc ho r
  have es := Err_row hP hL0 hη hσc ho s
  have hsum := WLE.add (pw_nonneg (2 * σ) O)
    (WLE.add (pw_nonneg (2 * σ) O) (WLE.pair hw ar es) (WLE.pair hw er as)) (WLE.pair hw er es)
  refine WLE.mono hsum ?_
  have expE : ∀ t : ℝ, Real.exp (2 * σ * (1 + t / L)) =
      Real.exp (2 * σ) * Real.exp (2 * σ * (t / L)) := fun t => by
    rw [← Real.exp_add]; ring_nf
  rw [expE, expE]
  have hru : len r ≤ u := by linarith
  have hsu : len s ≤ u := by linarith
  have exp_le : ∀ t : ℝ, t ≤ u → Real.exp (2 * σ * (t / L)) ≤ Real.exp (2 * σ * (u / L)) :=
    fun t ht => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hLpos.le) hη)
  have hEr := exp_le _ hru
  have hEs := exp_le _ hsu
  have hErs : Real.exp (2 * σ * (len r / L)) * Real.exp (2 * σ * (len s / L)) ≤
      Real.exp (2 * σ * (u / L)) := by
    rw [← Real.exp_add, ← mul_add, ← add_div]; exact exp_le _ hu
  have hu0 : 0 ≤ u := by linarith
  have p1 : len r * len s ^ 2 ≤ u ^ 4 := by
    calc len r * len s ^ 2 ≤ u * u ^ 2 := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have p2 : len r ^ 2 * len s ≤ u ^ 4 := by
    calc len r ^ 2 * len s ≤ u ^ 2 * u := by gcongr
      _ = u ^ 3 := by ring
      _ ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have p3 : len r ^ 2 * len s ^ 2 ≤ u ^ 4 := by
    calc len r ^ 2 * len s ^ 2 ≤ u ^ 2 * u ^ 2 := by gcongr
      _ = u ^ 4 := by ring
  have hLinv : ((L : ℝ) ^ 4)⁻¹ ≤ ((L : ℝ) ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  set X := Real.exp (2 * σ)
  set Er := Real.exp (2 * σ * (len r / L))
  set Es := Real.exp (2 * σ * (len s / L))
  set E := Real.exp (2 * σ * (u / L))
  have hX : 0 < X := Real.exp_pos _
  have hEr0 : 0 < Er := Real.exp_pos _
  have hEs0 : 0 < Es := Real.exp_pos _
  have hE0 : 0 < E := Real.exp_pos _
  have t1 : len r * (X * (K1 / L)) * (len s * (len s * (X * Es * (K2 / (L : ℝ) ^ 2)))) ≤
      X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) := by
    calc _ = X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (len r * len s ^ 2 * Es) := by
          field_simp
      _ ≤ _ := by gcongr
  have t2 : len r * (len r * (X * Er * (K2 / (L : ℝ) ^ 2))) * (len s * (X * (K1 / L))) ≤
      X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) := by
    calc _ = X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (len r ^ 2 * len s * Er) := by
          field_simp
      _ ≤ _ := by gcongr
  have t3 : len r * (len r * (X * Er * (K2 / (L : ℝ) ^ 2))) *
        (len s * (len s * (X * Es * (K2 / (L : ℝ) ^ 2)))) ≤
      X ^ 2 * K2 ^ 2 * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) := by
    calc _ = X ^ 2 * K2 ^ 2 * ((L : ℝ) ^ 4)⁻¹ * (len r ^ 2 * len s ^ 2 * (Er * Es)) := by
          field_simp
      _ ≤ _ := by gcongr
  unfold cRem
  calc _ ≤ X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) +
          X ^ 2 * (K1 * K2) * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) +
          X ^ 2 * K2 ^ 2 * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * E) := add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-- Constant for the compensated packets. -/
noncomputable def cQuad (σ K1 K2 : ℝ) : ℝ :=
  (1 + pathWeight σ 3) * cOut σ * (cRem σ K1 K2 * (1 + 2 ^ 4 * Real.exp (2 * σ)) * cIn σ)

/-- The output weight of a packet, with the cost of its compensation, `(B.15)`. -/
lemma packet_weight_le {σ : ℝ} (hσ : 0 < σ) (O : LatticeSite) (zz : LatticeSite × LatticeSite) :
    pathWeight σ (1 + (len (zz.1.1 - O.1, zz.1.2 - O.2) + len (zz.2.1 - O.1, zz.2.2 - O.2))) +
        |dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)| * pathWeight σ 3 ≤
      (1 + pathWeight σ 3) * cOut σ * pw (2 * σ) O zz := by
  set a := len (zz.1.1 - O.1, zz.1.2 - O.2) with ha
  set b := len (zz.2.1 - O.1, zz.2.2 - O.2) with hb
  have ha0 : 0 ≤ a := len_nonneg _
  have hb0 : 0 ≤ b := len_nonneg _
  have hW3 := pathWeight_nonneg σ 3
  have hd : |dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)| ≤
      pathWeight σ (1 + (a + b)) := by
    refine (abs_dot_le _ _).trans ?_
    rw [← ha, ← hb]
    unfold pathWeight
    have h1 : (1 : ℝ) ≤ Real.exp (σ * (1 + (a + b))) := Real.one_le_exp (by positivity)
    calc a * b ≤ 1 * (1 + (1 + (a + b))) ^ 2 := by nlinarith [mul_nonneg ha0 hb0]
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hout := pathWeight_one_add_le hσ (add_nonneg ha0 hb0)
  have hpw : pw (2 * σ) O zz = Real.exp (2 * σ * (a + b)) := by
    unfold pw rowWt; rw [← Real.exp_add, ← mul_add]
  rw [hpw]
  calc pathWeight σ (1 + (a + b)) +
        |dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)| * pathWeight σ 3
      ≤ pathWeight σ (1 + (a + b)) + pathWeight σ (1 + (a + b)) * pathWeight σ 3 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hW3)
    _ = (1 + pathWeight σ 3) * pathWeight σ (1 + (a + b)) := by ring
    _ ≤ (1 + pathWeight σ 3) * (cOut σ * Real.exp (2 * σ * (a + b))) :=
        mul_le_mul_of_nonneg_left hout (by linarith)
    _ = _ := by ring

/-- `(B.14)` for one compensated packet at one anchor. -/
lemma packet_row {L : ℕ} {c K1 K2 σ : ℝ} {P : LatticeSite → LatticeSite → ℝ} {O o : LatticeSite}
    (hP : SatisfiesAppB5 L c K1 K2 P) (hL : 4 ≤ L) (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2) (hσ : 0 < σ)
    (hσc : 2 * σ ≤ c) (ho : InBlock L O o) (r s : LatticeSite) :
    WLE (fun zz : LatticeSite × LatticeSite =>
        pathWeight σ (1 + (len (zz.1.1 - O.1, zz.1.2 - O.2) +
          len (zz.2.1 - O.1, zz.2.2 - O.2))) +
        |dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)| * pathWeight σ 3)
      (fun zz => (1 / 8 : ℝ) * ∑ g : Fin 8,
          substKerDiff P o (squareSym g r) zz.1 * substKerDiff P o (squareSym g s) zz.2 -
        dot r s * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
          substKerDiff P o e zz.1 * substKerDiff P o e zz.2)
      (cQuad σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * pathWeight σ (1 + (len r + len s))) := by
  have hLr : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hr0 := len_nonneg r
  have hs0 := len_nonneg s
  have hw := pw_nonneg (2 * σ) O
  set u := 1 + (len r + len s) with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith
  have hC0 : 0 ≤ cRem σ K1 K2 := cRem_nonneg hK1 hK2
  set R := cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * Real.exp (2 * σ * (u / L))) with hR
  set R' := cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ * (2 / L))) with hR'
  have g1 := (WLE.sum hw (Finset.univ : Finset (Fin 8)) (C := fun _ => R) fun g _ =>
    Rem_row hP hL hK1 hK2 hσ hσc ho (squareSym g r) (squareSym g s) (u := u)
      (by rw [len_squareSym, len_squareSym, hu]; linarith) hu1).smul (1 / 8 : ℝ)
  have hunit : ∀ e ∈ unitSteps2D, len e = 1 := by
    intro e he
    simp only [unitSteps2D, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [len]
  have g2 := ((WLE.sum hw unitSteps2D (C := fun _ => R') fun e he =>
    Rem_row hP hL hK1 hK2 hσ hσc ho e e (u := 2)
      (by rw [hunit e he]; norm_num) (by norm_num)).smul (dot r s * (1 / 4 : ℝ))).neg
  have hrow := ((WLE.add hw g1 g2).congr fun zz => packet_eq P o r s zz.1 zz.2)
  have hW3 := pathWeight_nonneg σ 3
  refine (WLE.weight_le (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + pathWeight σ 3)
    (cOut_pos hσ).le) hrow (packet_weight_le hσ O)).mono ?_
  have hcard : (unitSteps2D.card : ℝ) = 4 := by
    have : unitSteps2D.card = 4 := by decide
    rw [this]; norm_num
  have hs1 : |(1 / 8 : ℝ)| * ∑ _g : Fin 8, R = R := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      abs_of_pos (by norm_num)]
    push_cast; ring
  have hs2 : |dot r s * (1 / 4 : ℝ)| * ∑ _e ∈ unitSteps2D, R' = |dot r s| * R' := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 4)]
    ring
  rw [hs1, hs2]
  have hdot : |dot r s| ≤ u ^ 4 := by
    refine (abs_dot_le r s).trans ?_
    calc len r * len s ≤ u * u := by
          apply mul_le_mul _ _ hs0 (by linarith) <;> rw [hu] <;> linarith
      _ = u ^ 2 := by ring
      _ ≤ u ^ 4 := pow_le_pow_right₀ hu1 (by norm_num)
  have he2 : Real.exp (2 * σ * (2 / L)) ≤ Real.exp (2 * σ) := by
    refine Real.exp_le_exp.mpr ?_
    have : 2 / (L : ℝ) ≤ 1 := by rw [div_le_one hLpos]; linarith
    calc 2 * σ * (2 / L) ≤ 2 * σ * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 2 * σ := by ring
  have heu : 1 ≤ Real.exp (2 * σ * (u / L)) := Real.one_le_exp (by positivity)
  have hu6 : u ^ 4 * Real.exp (2 * σ * (u / L)) ≤ cIn σ * pathWeight σ u := by
    refine le_trans ?_ (pow_six_mul_exp_le hσ hLr (by linarith : (0 : ℝ) ≤ u))
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc u ^ 4 ≤ (1 + u) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      _ ≤ (1 + u) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLi : 0 ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
  have hu40 : 0 ≤ u ^ 4 := by positivity
  have hsecond : |dot r s| * R' ≤ cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ *
      (2 ^ 4 * Real.exp (2 * σ)) * (u ^ 4 * Real.exp (2 * σ * (u / L))) := by
    have hR'le : R' ≤ cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ)) := by
      rw [hR']; gcongr
    have hR'0 : 0 ≤ cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ)) := by positivity
    calc |dot r s| * R' ≤ u ^ 4 * (cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ))) :=
          (mul_le_mul_of_nonneg_left hR'le (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hdot hR'0)
      _ ≤ (u ^ 4 * Real.exp (2 * σ * (u / L))) *
            (cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ))) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hu40 heu) hR'0
      _ = _ := by ring
  have htotal : R + |dot r s| * R' ≤
      cRem σ K1 K2 * (1 + 2 ^ 4 * Real.exp (2 * σ)) * cIn σ * ((L : ℝ) ^ 3)⁻¹ *
        pathWeight σ u := by
    calc R + |dot r s| * R'
        ≤ cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (u ^ 4 * Real.exp (2 * σ * (u / L))) +
          cRem σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * (2 ^ 4 * Real.exp (2 * σ)) *
            (u ^ 4 * Real.exp (2 * σ * (u / L))) := add_le_add (le_of_eq hR) hsecond
      _ = cRem σ K1 K2 * (1 + 2 ^ 4 * Real.exp (2 * σ)) * ((L : ℝ) ^ 3)⁻¹ *
            (u ^ 4 * Real.exp (2 * σ * (u / L))) := by ring
      _ ≤ cRem σ K1 K2 * (1 + 2 ^ 4 * Real.exp (2 * σ)) * ((L : ℝ) ^ 3)⁻¹ *
            (cIn σ * pathWeight σ u) := mul_le_mul_of_nonneg_left hu6 (by positivity)
      _ = _ := by ring
  unfold cQuad
  calc (1 + pathWeight σ 3) * cOut σ * (R + |dot r s| * R')
      ≤ (1 + pathWeight σ 3) * cOut σ *
          (cRem σ K1 K2 * (1 + 2 ^ 4 * Real.exp (2 * σ)) * cIn σ * ((L : ℝ) ^ 3)⁻¹ *
            pathWeight σ u) :=
        mul_le_mul_of_nonneg_left htotal
          (mul_nonneg (by linarith) (cOut_pos hσ).le)
    _ = _ := by ring

end LinearSubstitution

open LinearSubstitution in
/-- **`[SharpO4, App. B, Lemma B.1]`**: the linear substitution `(B.7)` contracts coefficient lists of
degree `3 ≤ n ≤ 6` by `C_B L^{2 - n}` and compensated quadratic packets by `C_B / L`, in the norm with
weight `W_σ(u) = e^{σu} (1 + u)²`, with `L₀` and `C_B` chosen before `L`, the kernel and the lists. -/
theorem sharpO4_appB_linear_substitution_proof :
    ∀ (c_star K1 K2 σ : ℝ), 0 < c_star → 0 ≤ K1 → 0 ≤ K2 → 0 < σ → σ ≤ c_star / 2 →
      ∃ (L₀ : ℕ) (C_B : ℝ), 16 ≤ L₀ ∧ 0 < C_B ∧
        ∀ (L : ℕ), L₀ ≤ L →
        ∀ (P : LatticeSite → LatticeSite → ℝ), SatisfiesAppB5 L c_star K1 K2 P →
        -- (a) Degrees `3 ≤ n ≤ 6` (`(B.8)` first bound)
        (∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
          ∀ (O : LatticeSite) (S_o : Finset LatticeSite)
            (S_r : LatticeSite → Finset (Fin n → LatticeSite))
            (coeff : LatticeSite → (Fin n → LatticeSite) → ℝ) (A_norm : ℝ),
            0 ≤ A_norm →
            (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
              (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
            (∀ o ∈ S_o, ∑ r ∈ S_r o, |coeff o r| * pathWeight σ (pathParam r) ≤ A_norm) →
            ∀ (S_z : Finset (Fin n → LatticeSite)),
              ∑ z ∈ S_z,
                |∑ o ∈ S_o, ∑ r ∈ S_r o, coeff o r *
                  ∏ i : Fin n, substKerDiff P o (r i) (z i)| *
                  pathWeight σ (pathParam (fun i => ((z i).1 - O.1, (z i).2 - O.2))) ≤
                C_B * (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) * A_norm) ∧
        -- (b) Degree `2` tagged compensated quadratic packets `(B.2)–(B.4)` (`(B.8)` second bound)
        (∀ (O : LatticeSite) (S_o : Finset LatticeSite)
          (S_rs : LatticeSite → Finset (LatticeSite × LatticeSite))
          (coeff : LatticeSite → LatticeSite × LatticeSite → ℝ) (A2_norm : ℝ),
          0 ≤ A2_norm →
          (∀ o ∈ S_o, (L : ℤ) * O.1 ≤ o.1 ∧ o.1 < (L : ℤ) * (O.1 + 1) ∧
            (L : ℤ) * O.2 ≤ o.2 ∧ o.2 < (L : ℤ) * (O.2 + 1)) →
          (∀ o ∈ S_o, ∑ rs ∈ S_rs o,
            |coeff o rs| *
              (pathWeight σ (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) +
               (|(rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ)| : ℝ) * pathWeight σ 3) ≤ A2_norm) →
          ∀ (S_z : Finset (LatticeSite × LatticeSite)),
            ∑ zz ∈ S_z,
              |∑ o ∈ S_o, ∑ rs ∈ S_rs o, coeff o rs *
                ((1 / 8 : ℝ) * ∑ g : Fin 8,
                    substKerDiff P o (squareSym g rs.1) zz.1 *
                    substKerDiff P o (squareSym g rs.2) zz.2 -
                  ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) *
                    (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
                      substKerDiff P o e zz.1 * substKerDiff P o e zz.2)| *
                (pathWeight σ (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| +
                    |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) +
                 (|((zz.1.1 - O.1) * (zz.2.1 - O.1) +
                    (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ)| : ℝ) * pathWeight σ 3) ≤
              (C_B / (L : ℝ)) * A2_norm) := by
  intro c_star K1 K2 σ _hc hK1 hK2 hσ hσc
  have hσc' : 2 * σ ≤ c_star := by linarith
  have hHigh0 : 0 ≤ cHigh σ K1 := by
    have h1 := cOut_pos hσ
    have h2 := cIn_pos hσ
    unfold cHigh; positivity
  have hQuad0 : 0 ≤ cQuad σ K1 K2 := by
    have h1 := cOut_pos hσ
    have h2 := cIn_pos hσ
    have h3 := cRem_nonneg (σ := σ) hK1 hK2
    have h4 := pathWeight_nonneg σ 3
    unfold cQuad; positivity
  refine ⟨16, cHigh σ K1 + cQuad σ K1 K2 + 1, le_rfl, by linarith, fun L hL P hP => ⟨?_, ?_⟩⟩
  · intro n _hn3 hn6 O S_o S_r coeff A_norm hA hblock hcoeff S_z
    have hL4 : 4 ≤ L := by omega
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hmain := sum_labels_le S_z S_o S_r coeff
      (fun o r z => ∏ i : Fin n, substKerDiff P o (r i) (z i))
      (fun z => pathWeight σ (pathParam fun i => ((z i).1 - O.1, (z i).2 - O.2)))
      (fun r => pathWeight σ (pathParam r)) (D := cHigh σ K1 * ((L : ℝ) ^ n)⁻¹)
      (fun z => pathWeight_nonneg _ _) (by positivity) hA (card_anchors_le hblock)
      (fun o ho r _ => label_row hP hL4 hK1 hσ hσc' (hblock o ho) hn6 r) hcoeff
    refine hmain.trans ?_
    have hpow : (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) = (L : ℝ) ^ 2 * ((L : ℝ) ^ n)⁻¹ := by
      rw [zpow_sub₀ hLpos.ne', zpow_natCast, div_eq_mul_inv]
      norm_cast
    rw [hpow]
    calc (L : ℝ) ^ 2 * (cHigh σ K1 * ((L : ℝ) ^ n)⁻¹ * A_norm)
        = cHigh σ K1 * ((L : ℝ) ^ 2 * ((L : ℝ) ^ n)⁻¹ * A_norm) := by ring
      _ ≤ (cHigh σ K1 + cQuad σ K1 K2 + 1) * ((L : ℝ) ^ 2 * ((L : ℝ) ^ n)⁻¹ * A_norm) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
  · intro O S_o S_rs coeff A2_norm hA hblock hcoeff S_z
    have hL4 : 4 ≤ L := by omega
    have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    have hW3 := pathWeight_nonneg σ 3
    have hcoeff' : ∀ o ∈ S_o, ∑ rs ∈ S_rs o,
        |coeff o rs| * pathWeight σ (1 + (len rs.1 + len rs.2)) ≤ A2_norm := fun o ho => by
      refine le_trans (Finset.sum_le_sum fun rs _ => ?_) (hcoeff o ho)
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have he : (1 + ((|rs.1.1| + |rs.1.2| + |rs.2.1| + |rs.2.2| : ℤ) : ℝ)) =
          1 + (len rs.1 + len rs.2) := by unfold len; push_cast; ring
      rw [he]
      exact le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hW3)
    have hmain := sum_labels_le S_z S_o S_rs coeff
      (fun o rs zz => (1 / 8 : ℝ) * ∑ g : Fin 8,
          substKerDiff P o (squareSym g rs.1) zz.1 * substKerDiff P o (squareSym g rs.2) zz.2 -
        dot rs.1 rs.2 * (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D,
          substKerDiff P o e zz.1 * substKerDiff P o e zz.2)
      (fun zz => pathWeight σ (1 + (len (zz.1.1 - O.1, zz.1.2 - O.2) +
          len (zz.2.1 - O.1, zz.2.2 - O.2))) +
        |dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)| * pathWeight σ 3)
      (fun rs => pathWeight σ (1 + (len rs.1 + len rs.2)))
      (D := cQuad σ K1 K2 * ((L : ℝ) ^ 3)⁻¹)
      (fun zz => add_nonneg (pathWeight_nonneg _ _) (mul_nonneg (abs_nonneg _) hW3))
      (by positivity) hA (card_anchors_le hblock)
      (fun o ho rs _ => packet_row hP hL4 hK1 hK2 hσ hσc' (hblock o ho) rs.1 rs.2) hcoeff'
    have hdot : ∀ r s : LatticeSite, ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) = dot r s := fun r s => by
      unfold dot; push_cast; ring
    have hlen : ∀ zz : LatticeSite × LatticeSite,
        (1 + ((|zz.1.1 - O.1| + |zz.1.2 - O.2| + |zz.2.1 - O.1| + |zz.2.2 - O.2| : ℤ) : ℝ)) =
          1 + (len (zz.1.1 - O.1, zz.1.2 - O.2) + len (zz.2.1 - O.1, zz.2.2 - O.2)) := fun zz => by
      unfold len; push_cast; ring
    have hdot' : ∀ zz : LatticeSite × LatticeSite,
        (((zz.1.1 - O.1) * (zz.2.1 - O.1) + (zz.1.2 - O.2) * (zz.2.2 - O.2) : ℤ) : ℝ) =
          dot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2) := fun zz =>
      hdot (zz.1.1 - O.1, zz.1.2 - O.2) (zz.2.1 - O.1, zz.2.2 - O.2)
    simp only [hdot, hlen, hdot']
    refine hmain.trans ?_
    calc (L : ℝ) ^ 2 * (cQuad σ K1 K2 * ((L : ℝ) ^ 3)⁻¹ * A2_norm)
        = cQuad σ K1 K2 * ((L : ℝ)⁻¹ * A2_norm) := by field_simp
      _ ≤ (cHigh σ K1 + cQuad σ K1 K2 + 1) * ((L : ℝ)⁻¹ * A2_norm) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring

end PCMMassGap
