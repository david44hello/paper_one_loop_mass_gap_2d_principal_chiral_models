-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitOrder30B
import Mathlib

/-!
# Section 3, the canonical orbit: matrices that are tangent to first order

`Tan T D R v`: the matrices `R` equal the Lie algebra elements with coordinates `v` up to second order, for bounded
fields. The rules follow the rows of the block step.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The weight one. -/
def w1 {Λ Y : Type} : Y → Λ → ℝ := fun _ _ => 1

namespace UO

variable {Λ X Y : Type} {D : (Λ → ℝ) → Prop} {k k' : ℕ}

/-- Equality is only needed at small fields. -/
lemma congr_ev {w : Y → Λ → ℝ} {f g : Y → (Λ → ℝ) → ℝ} (h : UO D w k f) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hfg : ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r₀) → f y ζ = g y ζ) : UO D w k g := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  exact ⟨C, min r r₀, hC, lt_min hr hr₀, (min_le_left _ _).trans hr1, fun y ζ s hD hs hs1 h2 h3 => by
    rw [← hfg y ζ hD fun l => (h2 l).trans (min_le_right _ _)]
    exact h1 y ζ s hD hs hs1 (fun l => (h2 l).trans (min_le_left _ _)) h3⟩

/-- Boundedness at small fields. -/
lemma bound {f : Y → (Λ → ℝ) → ℝ} (h : UO D w1 k f) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r) → |f y ζ| ≤ C := by
  obtain ⟨C, r, hC, hr, hr1, h1⟩ := h
  exact ⟨C, r, hC, hr, hr1, fun y ζ hD h2 => by
    have := h1 y ζ 1 hD zero_le_one le_rfl h2 fun l => by
      unfold w1; rw [one_mul]; exact (h2 l).trans hr1
    simpa using this⟩

lemma ksum1 {κ : Type} {f : X → (Λ → ℝ) → ℝ} (hf : UO D w1 k f) (t : Y → κ → X) (a : Y → κ → ℝ) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) : UO D w1 k fun y ζ => ∑' j, a y j * f (t y j) ζ :=
  hf.ksum (fun _ _ => le_rfl) t a (fun _ _ => 1) (fun _ _ => le_rfl) (fun _ _ _ => by simp [w1])
    (K := K) fun y S => by simpa using hK y S

lemma move1 {f : X → (Λ → ℝ) → ℝ} (hf : UO D w1 k f) (θ : Y → X) : UO D w1 k fun y => f (θ y) :=
  hf.move (fun _ _ => le_rfl) θ le_rfl fun _ _ => by simp [w1]

lemma leg1 (l : Y → Λ) : UO D w1 1 fun y ζ => ζ (l y) :=
  ⟨1, 1, zero_le_one, one_pos, le_rfl, fun y ζ s _ _ _ _ h => by simpa [w1] using h (l y)⟩

end UO

namespace UOM

variable {Λ X Y : Type} {N : ℕ} {D : (Λ → ℝ) → Prop} {k k' : ℕ}
  {F G : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ}

lemma ksM1 {κ : Type} {F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : UOM D w1 k F) (t : Y → κ → X)
    (a : Y → κ → ℝ) {K : ℝ} (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) :
    UOM D w1 k fun y ζ => PCMMassGap.ksM (a y) fun j => F (t y j) ζ := fun i =>
  ((hF i).ksum1 t a hK).congr fun y ζ _ _ => by rw [matCoord_ksM]

lemma move1 {F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : UOM D w1 k F) (θ : Y → X) :
    UOM D w1 k fun y => F (θ y) := fun i => (hF i).move1 θ

/-- One radius and one bound for all entries. -/
lemma bound (hF : UOM D w1 k F) : ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ r ≤ 1 ∧
    ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r) → ∀ j, |matCoord (F y ζ) j| ≤ C := by
  classical
  choose C r hC hr hr1 h using fun j => (hF j).bound
  have h1 : ∀ S : Finset (MatIdx N), ∃ C' r' : ℝ, 0 ≤ C' ∧ 0 < r' ∧ r' ≤ 1 ∧
      ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r') → ∀ j ∈ S, |matCoord (F y ζ) j| ≤ C' := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, 1, le_rfl, one_pos, le_rfl, fun _ _ _ _ j hj => absurd hj (Finset.notMem_empty j)⟩
    | insert i S hi ih =>
      obtain ⟨C', r', hC', hr', hr1', h'⟩ := ih
      refine ⟨max (C i) C', min (r i) r', le_max_of_le_left (hC i), lt_min (hr i) hr',
        (min_le_left _ _).trans (hr1 i), fun y ζ hD hζ j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (h j y ζ hD fun l => (hζ l).trans (min_le_left _ _)).trans (le_max_left _ _)
      · exact (h' y ζ hD (fun l => (hζ l).trans (min_le_right _ _)) j hj).trans (le_max_right _ _)
  obtain ⟨C', r', h2, h3, h4, h5⟩ := h1 Finset.univ
  exact ⟨C', r', h2, h3, h4, fun y ζ hD hζ j => h5 y ζ hD hζ j (Finset.mem_univ j)⟩

lemma congr_ev {w : Y → Λ → ℝ} (h : UOM D w k F) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hFG : ∀ y ζ, D ζ → (∀ l, |ζ l| ≤ r₀) → F y ζ = G y ζ) : UOM D w k G := fun j =>
  (h j).congr_ev hr₀ fun y ζ h1 h2 => by rw [hFG y ζ h1 h2]

end UOM

lemma matCoord_lieElt {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (v : Fin d → ℝ) (k : MatIdx N) :
    matCoord (lieElt T v) k = ∑ a, v a * matCoord (T a) k := by
  classical
  have h : ∀ S : Finset (Fin d), matCoord (∑ a ∈ S, (v a : ℂ) • T a) k = ∑ a ∈ S, v a * matCoord (T a) k := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty]; unfold matCoord; split_ifs <;> simp
    | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, UM.matCoord_add, UM.matCoord_smul, ih]
  exact h Finset.univ

lemma lieElt_add {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (v w : Fin d → ℝ) :
    lieElt T (fun a => v a + w a) = lieElt T v + lieElt T w := by
  unfold lieElt
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by push_cast; rw [add_smul]

lemma lieElt_smul {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (c : ℝ) (v : Fin d → ℝ) :
    lieElt T (fun a => c * v a) = (c : ℂ) • lieElt T v := by
  unfold lieElt
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => by push_cast; rw [mul_smul]

/-- `R` is the Lie algebra element with coordinates `v` up to second order. -/
def Tan {Λ Y : Type} {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (D : (Λ → ℝ) → Prop)
    (R : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ) (v : Y → (Λ → ℝ) → Fin d → ℝ) : Prop :=
  (∀ a, UO D w1 1 fun y ζ => v y ζ a) ∧ UOM D w1 2 fun y ζ => R y ζ - lieElt T (v y ζ)

namespace Tan

variable {Λ X Y : Type} {d N : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ} {D : (Λ → ℝ) → Prop}
  {R R' : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v v' : Y → (Λ → ℝ) → Fin d → ℝ}

lemma congr (h : Tan T D R v) (hR : ∀ y ζ, R y ζ = R' y ζ) (hv : ∀ y ζ a, v y ζ a = v' y ζ a) :
    Tan T D R' v' := by
  have h1 : R = R' := funext fun y => funext (hR y)
  have h2 : v = v' := funext fun y => funext fun ζ => funext (hv y ζ)
  rwa [h1, h2] at h

lemma order (h : Tan T D R v) : UOM D w1 1 R :=
  ((h.2.mono (by norm_num)).add (UOM.lieElt T h.1)).congr fun y ζ _ _ => by rw [sub_add_cancel]

lemma move (h : Tan T D R v) (θ : X → Y) : Tan T D (fun x => R (θ x)) fun x => v (θ x) :=
  ⟨fun a => (h.1 a).move1 θ, h.2.move1 θ⟩

lemma add (h : Tan T D R v) (h' : Tan T D R' v') :
    Tan T D (fun y ζ => R y ζ + R' y ζ) fun y ζ a => v y ζ a + v' y ζ a :=
  ⟨fun a => (h.1 a).add (h'.1 a), (h.2.add h'.2).congr fun y ζ _ _ => by
    rw [lieElt_add]; exact (add_sub_add_comm _ _ _ _).symm⟩

lemma smul (c : ℝ) (h : Tan T D R v) : Tan T D (fun y ζ => (c : ℂ) • R y ζ) fun y ζ a => c * v y ζ a :=
  ⟨fun a => (h.1 a).smul c, (h.2.smul c).congr fun y ζ _ _ => by rw [lieElt_smul, smul_sub]⟩

lemma sub (h : Tan T D R v) (h' : Tan T D R' v') :
    Tan T D (fun y ζ => R y ζ - R' y ζ) fun y ζ a => v y ζ a - v' y ζ a :=
  (h.add (h'.smul (-1))).congr (fun y ζ => by push_cast; rw [neg_one_smul]; abel) fun y ζ a => by ring

lemma zero : Tan T D (fun (_ : Y) _ => (0 : Matrix (Fin N) (Fin N) ℂ)) fun _ _ _ => 0 := by
  refine ⟨fun a => UO.zero 1, fun j => (UO.zero 2).congr fun y ζ _ _ => ?_⟩
  have : lieElt T (fun _ => (0 : ℝ)) = 0 := lieElt_zero T
  change 0 = matCoord (0 - lieElt T fun _ => (0 : ℝ)) j
  rw [this, sub_zero]; unfold matCoord; split_ifs <;> simp

lemma fsum {κ : Type} (S : Finset κ) {R : κ → Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ}
    {v : κ → Y → (Λ → ℝ) → Fin d → ℝ} (h : ∀ i ∈ S, Tan T D (R i) (v i)) :
    Tan T D (fun y ζ => ∑ i ∈ S, R i y ζ) fun y ζ a => ∑ i ∈ S, v i y ζ a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact zero.congr (fun y ζ => by rw [Finset.sum_empty]) fun y ζ a => by rw [Finset.sum_empty]
  | insert i S hi ih =>
    exact ((h i (Finset.mem_insert_self i S)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).congr
      (fun y ζ => by rw [Finset.sum_insert hi]) fun y ζ a => by rw [Finset.sum_insert hi]

/-- A factor that is the identity to lowest order does not matter. -/
lemma mul_right {q : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (h : Tan T D R v)
    (hq : UOM D w1 1 fun y ζ => q y ζ - 1) : Tan T D (fun y ζ => R y ζ * q y ζ) v :=
  ⟨h.1, (h.2.add (h.order.mul hq)).congr fun y ζ _ _ => by rw [mul_sub, mul_one]; abel⟩

/-- Product of two matrices near the identity. -/
lemma mul_one_add {p q : Y → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hp : Tan T D (fun y ζ => p y ζ - 1) v)
    (hq : Tan T D (fun y ζ => q y ζ - 1) v') :
    Tan T D (fun y ζ => p y ζ * q y ζ - 1) fun y ζ a => v y ζ a + v' y ζ a := by
  have h := hp.add hq
  refine ⟨h.1, (h.2.add (hp.order.mul hq.order)).congr fun y ζ _ _ => ?_⟩
  noncomm_ring

lemma expMat {v : Y → (Λ → ℝ) → Fin d → ℝ} (hv : ∀ a, UO D w1 1 fun y ζ => v y ζ a) :
    Tan T D (fun y ζ => PCMMassGap.expMat T (v y ζ) - 1) v := by
  classical
  refine ⟨hv, fun j => ?_⟩
  obtain ⟨C, r, hC, hr, h⟩ := expMat_first_order T j
  choose B ρ hB hρ hρ1 hb using hv
  -- one bound for all coordinates
  obtain ⟨ρ₀, hρ₀, hρle⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ a, ρ₀ ≤ ρ a := by
    rcases isEmpty_or_nonempty (Fin d) with he | hne
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
        (Finset.lt_inf'_iff _).mpr fun a _ => hρ a, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  set K : ℝ := ∑ a, B a + 1 with hK
  have hKpos : 0 < K := by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => hB a; linarith
  have hBK : ∀ a, B a ≤ K := fun a =>
    (Finset.single_le_sum (fun a _ => hB a) (Finset.mem_univ a)).trans (by linarith)
  refine ⟨C * K ^ 2, min 1 (min ρ₀ (r / K)), by positivity, lt_min one_pos (lt_min hρ₀ (div_pos hr hKpos)),
    min_le_left _ _, fun y ζ s hD hs hs1 h2 h3 => ?_⟩
  -- the scale may be lowered to the size of the field
  set s' : ℝ := min s (r / K) with hs'
  have hs'0 : 0 ≤ s' := le_min hs (div_pos hr hKpos).le
  have h4 : ∀ a, |v y ζ a| ≤ K * s' := fun a => by
    have h5 := hb a y ζ s' hD hs'0 ((min_le_left _ _).trans hs1)
      (fun l => (h2 l).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hρle a)))) fun l => by
        unfold w1; rw [mul_one]
        refine le_min ?_ ((h2 l).trans ((min_le_right _ _).trans (min_le_right _ _)))
        have := h3 l; unfold w1 at this; rwa [mul_one] at this
    rw [pow_one] at h5
    exact h5.trans (mul_le_mul_of_nonneg_right (hBK a) hs'0)
  have h6 := h (v y ζ) (K * s') (by positivity) (by
    calc K * s' ≤ K * (r / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hKpos.le
      _ = r := by field_simp) h4
  calc _ ≤ C * (K * s') ^ 2 := h6
    _ ≤ C * (K * s) ^ 2 := by gcongr; exact min_le_left _ _
    _ = _ := by ring

/-- Kernel sums. -/
lemma ksM {κ : Type} {R : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v : X → (Λ → ℝ) → Fin d → ℝ}
    (h : Tan T D R v) (t : Y → κ → X) (a : Y → κ → ℝ) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) :
    Tan T D (fun y ζ => PCMMassGap.ksM (a y) fun j => R (t y j) ζ)
      fun y ζ b => ∑' j, a y j * v (t y j) ζ b := by
  refine ⟨fun b => (h.1 b).ksum1 t a hK, ?_⟩
  obtain ⟨C, r, hC, hr, _, h1⟩ := h.order.bound
  obtain ⟨C', r', hC', hr', _, h1'⟩ := (UOM.lieElt T h.1).bound
  have hsum : ∀ y, Summable fun j => |a y j| := fun y =>
    summable_of_sum_le (fun _ => abs_nonneg _) (hK y)
  choose B ρ hB hρ _ hb using fun b => (h.1 b).bound
  obtain ⟨ρ₀, hρ₀, hρle⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ b, ρ₀ ≤ ρ b := by
    rcases isEmpty_or_nonempty (Fin d) with he | hne
    · exact ⟨1, one_pos, fun a => (IsEmpty.false a).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty ρ,
        (Finset.lt_inf'_iff _).mpr fun a _ => hρ a, fun a => Finset.inf'_le _ (Finset.mem_univ a)⟩
  refine (h.2.ksM1 t a hK).congr_ev (lt_min hr hρ₀) fun y ζ hD hζ => ?_
  have hs1 : ∀ k, Summable fun j => a y j * matCoord (R (t y j) ζ) k := fun k =>
    Summable.of_norm_bounded ((hsum y).mul_right C) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h1 _ ζ hD (fun l => (hζ l).trans (min_le_left _ _)) k) (abs_nonneg _)
  have hs2 : ∀ b, Summable fun j => a y j * v (t y j) ζ b := fun b =>
    Summable.of_norm_bounded ((hsum y).mul_right (B b)) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hb b _ ζ hD
        fun l => (hζ l).trans ((min_le_right _ _).trans (hρle b))) (abs_nonneg _)
  rw [← matOf_matCoord (PCMMassGap.ksM _ _), ← matOf_matCoord (PCMMassGap.ksM _ _ - _)]
  congr 1
  funext k
  rw [UM.matCoord_sub, matCoord_ksM, matCoord_ksM, matCoord_lieElt]
  simp only [UM.matCoord_sub, matCoord_lieElt, mul_sub]
  rw [Summable.tsum_sub (hs1 k)]
  · congr 1
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Summable.tsum_finsetSum fun b _ => (hs2 b).mul_right _]
    exact Finset.sum_congr rfl fun b _ => by rw [tsum_mul_right]
  · simp only [Finset.mul_sum, ← mul_assoc]
    exact summable_sum fun b _ => (hs2 b).mul_right _

/-- Kernel sums whose kernel annihilates constants. -/
lemma ksM_one {κ : Type} {q : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} {v : X → (Λ → ℝ) → Fin d → ℝ}
    (h : Tan T D (fun x ζ => q x ζ - 1) v) (t : Y → κ → X) (a : Y → κ → ℝ) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) (h0 : ∀ y, ∑' j, a y j = 0) :
    Tan T D (fun y ζ => PCMMassGap.ksM (a y) fun j => q (t y j) ζ)
      fun y ζ b => ∑' j, a y j * v (t y j) ζ b := by
  have h1 := h.ksM t a hK
  refine ⟨h1.1, ?_⟩
  obtain ⟨C, r, hC, hr, _, h2⟩ := h.order.bound
  refine h1.2.congr_ev hr fun y ζ hD hζ => ?_
  congr 1
  change PCMMassGap.ksM (a y) (fun j => q (t y j) ζ - 1) = PCMMassGap.ksM (a y) fun j => q (t y j) ζ
  rw [← matOf_matCoord (PCMMassGap.ksM (a y) fun j => q (t y j) ζ - 1),
    ← matOf_matCoord (PCMMassGap.ksM (a y) fun j => q (t y j) ζ)]
  congr 1
  funext k
  have hsum : Summable (a y) := (summable_of_sum_le (fun _ => abs_nonneg _) (hK y)).of_abs
  have hs1 : Summable fun j => a y j * matCoord (q (t y j) ζ - 1) k :=
    Summable.of_norm_bounded (hsum.abs.mul_right C) fun j => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (h2 _ ζ hD hζ k) (abs_nonneg _)
  rw [matCoord_ksM, matCoord_ksM]
  have h3 : ∀ j, a y j * matCoord (q (t y j) ζ) k = a y j * matCoord (q (t y j) ζ - 1) k +
      a y j * matCoord (1 : Matrix (Fin N) (Fin N) ℂ) k := fun j => by rw [UM.matCoord_sub]; ring
  simp only [h3]
  rw [hs1.tsum_add (hsum.mul_right _), tsum_mul_right, h0, zero_mul, add_zero]

/-- Tangent coordinates. -/
lemma inner (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (h : Tan T D R v) (a : Fin d) :
    UO D w1 2 fun y ζ => frobInner (T a) (R y ζ) - v y ζ a := by
  have h1 := UOM.frobInner (UOM.const (D := D) (w := w1) (T a)) h.2
  rw [zero_add] at h1
  refine h1.congr fun y ζ _ _ => ?_
  rw [frobInner_sub_right_oc]
  congr 1
  unfold PCMMassGap.lieElt
  rw [frobInner_sum_right_oc]
  simp only [frobInner_smul_right_oc, horth]
  simp

/-- The square of a row minus the square of its linear part. -/
lemma sq (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (h : Tan T D R v) {k : ℕ}
    (hk : k ≤ 2) (hv : ∀ a, UO D w1 k fun y ζ => v y ζ a) :
    UO D w1 (k + 2) fun y ζ => frobNormSq (R y ζ) - ∑ a, v y ζ a ^ 2 := by
  have h1 := (UOM.frobInner (UOM.lieElt T hv) h.2).smul 2
  have h2 := (UOM.frobInner h.2 h.2).mono (show k + 2 ≤ 2 + 2 by omega)
  refine (h1.add h2).congr fun y ζ _ _ => ?_
  have e : frobNormSq (R y ζ) = frobNormSq (R y ζ - PCMMassGap.lieElt T (v y ζ)) +
      2 * frobInner (PCMMassGap.lieElt T (v y ζ)) (R y ζ - PCMMassGap.lieElt T (v y ζ)) +
        frobNormSq (PCMMassGap.lieElt T (v y ζ)) := by
    rw [frobNormSq_sub_oc, frobInner_sub_right_oc]
    change _ = _ - _ + _ + 2 * (_ - frobNormSq _) + _
    ring
  have e2 : frobNormSq (PCMMassGap.lieElt T (v y ζ)) = ∑ a, v y ζ a ^ 2 := by
    change frobInner (∑ a, _) (∑ a, _) = _
    rw [frobInner_sum_left_oc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_right_oc]
    simp only [frobInner_smul_left_oc, frobInner_smul_right_oc, horth]
    simp [_root_.sq]
  rw [e, e2]
  change _ = _ + _ + _ - _
  unfold frobNormSq
  ring

end Tan

end PCMMassGap
