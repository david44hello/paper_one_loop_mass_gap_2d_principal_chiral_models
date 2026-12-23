-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCalc30B
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib

/-!
# Section 3, the canonical orbit: Taylor expansions with decaying kernels

`TayAt A w J r B F P` says that the function `F` of the fields has Taylor polynomials `P 0, ..., P J` at
zero. The polynomials are bounded by `B` in the weighted norm. At a field that is at most `r`
everywhere and at most `s ≤ 1` times the weight, the remainder is at most `B s ^ (J + 1)`.
The class is closed under sums against a kernel, products, a change of the anchor, and composition with
a function of finitely many variables that has a Taylor polynomial. All constants are explicit or
uniform in the function, so that they hold for all depths and all anchors at once.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

variable {Λ : Type}

/-- Taylor expansion at zero with weighted bounds. -/
structure TayAt (A : ℝ) (w : Λ → ℝ) (J : ℕ) (r B : ℝ) (F : (Λ → ℝ) → RPair) (P : ℕ → Fam Λ) :
    Prop where
  homog : ∀ j, (P j).Homog j
  norm : ∀ j ≤ J, (P j).NormLe A w B
  rem : ∀ (ζ : Λ → ℝ) (s : ℝ), 0 ≤ s → s ≤ 1 → (∀ x, |ζ x| ≤ r) → (∀ x, |ζ x| ≤ s * w x) →
    ‖F ζ - ∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ ≤ B * s ^ (J + 1)

/-- The function has a Taylor expansion with these bounds. -/
def Tay (A : ℝ) (w : Λ → ℝ) (J : ℕ) (r B : ℝ) (F : (Λ → ℝ) → RPair) : Prop :=
  ∃ P, TayAt A w J r B F P

namespace TayAt

variable {A : ℝ} {w w' : Λ → ℝ} {J : ℕ} {r r' B B' : ℝ} {F G : (Λ → ℝ) → RPair} {P Q : ℕ → Fam Λ}

lemma nonneg (h : TayAt A w J r B F P) : 0 ≤ B := (h.norm 0 (Nat.zero_le _)).nonneg

lemma mono (h : TayAt A w J r B F P) (hB : B ≤ B') (hr : r' ≤ r) : TayAt A w J r' B' F P where
  homog := h.homog
  norm j hj := (h.norm j hj).mono hB
  rem ζ s hs hs1 h1 h2 := (h.rem ζ s hs hs1 (fun x => (h1 x).trans hr) h2).trans
    (mul_le_mul_of_nonneg_right hB (pow_nonneg hs _))

lemma ev_norm_le (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : TayAt A w J r B F P) {j : ℕ} (hj : j ≤ J)
    {ζ : Λ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hζ : ∀ x, |ζ x| ≤ s * w x) : ‖(P j).ev ζ‖ ≤ B * s ^ j :=
  (h.norm j hj).norm_ev_le hA hw (h.homog j) hs hζ

lemma poly_norm_le (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : TayAt A w J r B F P)
    {ζ : Λ → ℝ} {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hζ : ∀ x, |ζ x| ≤ s * w x) :
    ‖∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ ≤ (J + 1) * B := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j ∈ Finset.range (J + 1), ‖(P j).ev ζ‖ ≤ ∑ _j ∈ Finset.range (J + 1), B :=
        Finset.sum_le_sum fun j hj => (h.ev_norm_le hA hw (by simpa [Nat.lt_succ_iff] using hj) hs
          hζ).trans (mul_le_of_le_one_right h.nonneg (pow_le_one₀ hs hs1))
    _ = (J + 1) * B := by simp

lemma norm_le (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : TayAt A w J r B F P) {ζ : Λ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hr : ∀ x, |ζ x| ≤ r) (hζ : ∀ x, |ζ x| ≤ s * w x) :
    ‖F ζ‖ ≤ (J + 2) * B := by
  have h1 := h.rem ζ s hs hs1 hr hζ
  have h2 := h.poly_norm_le hA hw hs hs1 hζ
  have h3 : B * s ^ (J + 1) ≤ B := mul_le_of_le_one_right h.nonneg (pow_le_one₀ hs hs1)
  calc ‖F ζ‖ = ‖(F ζ - ∑ j ∈ Finset.range (J + 1), (P j).ev ζ) +
        ∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (J + 2) * B := by linarith

/-- A function whose constant term vanishes is of order `s`. -/
lemma norm_le_of_zero (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) (h : TayAt A w J r B F P)
    (h0 : ∀ ζ, (P 0).ev ζ = 0) {ζ : Λ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hr : ∀ x, |ζ x| ≤ r) (hζ : ∀ x, |ζ x| ≤ s * w x) :
    ‖F ζ‖ ≤ (J + 1) * B * s := by
  have h1 := h.rem ζ s hs hs1 hr hζ
  have hpow : ∀ j, s ^ (j + 1) ≤ s := fun j => by
    rw [pow_succ]; exact mul_le_of_le_one_left hs (pow_le_one₀ hs hs1)
  have h2 : ‖∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ ≤ J * (B * s) := by
    rw [Finset.sum_range_succ', h0 ζ, add_zero]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ Finset.range J, ‖(P (j + 1)).ev ζ‖ ≤ ∑ _j ∈ Finset.range J, B * s :=
          Finset.sum_le_sum fun j hj => (h.ev_norm_le hA hw
            (Nat.succ_le_iff.mpr (Finset.mem_range.mp hj)) hs hζ).trans
              (mul_le_mul_of_nonneg_left (hpow j) h.nonneg)
      _ = J * (B * s) := by simp
  have h3 : B * s ^ (J + 1) ≤ B * s := mul_le_mul_of_nonneg_left (hpow J) h.nonneg
  calc ‖F ζ‖ = ‖(F ζ - ∑ j ∈ Finset.range (J + 1), (P j).ev ζ) +
        ∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ (J + 1) * B * s := by linarith

/-! ### Constants, letters, sums -/

lemma const (hA : 0 ≤ A) {c : RPair} (hc : pairNorm A c ≤ B) :
    TayAt A w J r B (fun _ => c) fun j => if j = 0 then Fam.const c else Fam.zero where
  homog j := by
    split_ifs with h
    · rw [h]; exact Fam.const_homog c
    · exact Fam.zero_homog j
  norm j _ := by
    split_ifs
    · exact Fam.const_normLe hA hc
    · exact Fam.zero_normLe ((pairNorm_nonneg hA c).trans hc)
  rem ζ s hs _ _ _ := by
    have h1 : ∑ j ∈ Finset.range (J + 1), (if j = 0 then Fam.const c else Fam.zero : Fam Λ).ev ζ =
        c := by
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun h => by simp at h)]
      simp
    rw [h1, sub_self, norm_zero]
    exact mul_nonneg ((pairNorm_nonneg hA c).trans hc) (pow_nonneg hs _)

lemma leg (hw : ∀ x, 0 ≤ w x) (hJ : 1 ≤ J) {x : Λ} (hx : w x ≤ B) :
    TayAt A w J r B (fun ζ => (ζ x, ζ x)) fun j => if j = 1 then Fam.leg x else Fam.zero where
  homog j := by
    split_ifs with h
    · rw [h]; exact Fam.leg_homog x
    · exact Fam.zero_homog j
  norm j _ := by
    split_ifs
    · exact Fam.leg_normLe hw hx
    · exact Fam.zero_normLe ((hw x).trans hx)
  rem ζ s hs _ _ _ := by
    have h1 : ∑ j ∈ Finset.range (J + 1), (if j = 1 then Fam.leg x else Fam.zero : Fam Λ).ev ζ =
        (ζ x, ζ x) := by
      rw [Finset.sum_eq_single 1 (fun j _ hj => by simp [hj])
        (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
      simp
    rw [h1, sub_self, norm_zero]
    exact mul_nonneg ((hw x).trans hx) (pow_nonneg hs _)

/-- Sum of functions against a summable kernel. -/
lemma ksum {κ : Type} (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hr : r ≤ 1) {a : κ → RPair}
    {F : κ → (Λ → ℝ) → RPair} {P : κ → ℕ → Fam Λ} {b : κ → ℝ}
    (h : ∀ k, TayAt A w J r (b k) (F k) (P k))
    (hb : ∀ S : Finset κ, ∑ k ∈ S, pairNorm A (a k) * b k ≤ B) :
    TayAt A w J r B (fun ζ => ∑' k, a k * F k ζ)
      fun j => Fam.sigma fun k => (P k j).smul (a k) where
  homog j := Fam.sigma_homog fun k => Fam.smul_homog ((h k).homog j)
  norm j hj := by
    have hw : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
    exact Fam.sigma_normLe hA hw (fun k => Fam.smul_normLe hA hw le_rfl ((h k).norm j hj)) hb
  rem ζ s hs hs1 h1 h2 := by
    have hw : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
    have hbs : Summable fun k => pairNorm A (a k) * b k :=
      summable_of_sum_le (fun k => mul_nonneg (pairNorm_nonneg hA _) (h k).nonneg) hb
    have hab : ∀ k, ‖a k‖ * b k ≤ pairNorm A (a k) * b k := fun k =>
      mul_le_mul_of_nonneg_right (norm_le_pairNorm hA _) (h k).nonneg
    have hF : Summable fun k => a k * F k ζ := Summable.of_norm_bounded
      (g := fun k => (J + 2) * (pairNorm A (a k) * b k)) (hbs.mul_left _) fun k => by
        calc ‖a k * F k ζ‖ ≤ ‖a k‖ * ‖F k ζ‖ := norm_mul_le _ _
          _ ≤ ‖a k‖ * ((J + 2) * b k) :=
            mul_le_mul_of_nonneg_left ((h k).norm_le hA hw hs hs1 h1 h2) (norm_nonneg _)
          _ = (J + 2) * (‖a k‖ * b k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hab k) (by positivity)
    have hterm : ∀ j ∈ Finset.range (J + 1), Summable
        ((Fam.sigma fun k => (P k j).smul (a k)).term ζ) := fun j hj =>
      (Fam.sigma_normLe hA hw (fun k => Fam.smul_normLe hA hw le_rfl
        ((h k).norm j (by simpa [Nat.lt_succ_iff] using hj))) hb).summable_ev hA hw
          (Fam.sigma_homog fun k => Fam.smul_homog ((h k).homog j)) h2
    have hev : ∀ j ∈ Finset.range (J + 1), (Fam.sigma fun k => (P k j).smul (a k)).ev ζ =
        ∑' k, a k * (P k j).ev ζ := fun j hj => by
      rw [Fam.sigma_ev _ _ (hterm j hj)]
      exact tsum_congr fun k => Fam.smul_ev _ _ _ (((h k).norm j
        (by simpa [Nat.lt_succ_iff] using hj)).summable_ev hA hw ((h k).homog j) h2)
    have hPs : ∀ j ∈ Finset.range (J + 1), Summable fun k => a k * (P k j).ev ζ := fun j hj =>
      Summable.of_norm_bounded (g := fun k => pairNorm A (a k) * b k) hbs fun k => by
        have hb' := (h k).ev_norm_le hA hw (by simpa [Nat.lt_succ_iff] using hj) hs h2
        calc ‖a k * (P k j).ev ζ‖ ≤ ‖a k‖ * ‖(P k j).ev ζ‖ := norm_mul_le _ _
          _ ≤ ‖a k‖ * b k := mul_le_mul_of_nonneg_left (hb'.trans
              (mul_le_of_le_one_right (h k).nonneg (pow_le_one₀ hs hs1))) (norm_nonneg _)
          _ ≤ _ := hab k
    rw [Finset.sum_congr rfl hev, ← Summable.tsum_finsetSum hPs,
      ← hF.tsum_sub (summable_sum hPs)]
    have hle : ∀ k, ‖a k * F k ζ - ∑ j ∈ Finset.range (J + 1), a k * (P k j).ev ζ‖ ≤
        (pairNorm A (a k) * b k) * s ^ (J + 1) := fun k => by
      rw [← Finset.mul_sum, ← mul_sub]
      calc _ ≤ ‖a k‖ * ‖F k ζ - ∑ j ∈ Finset.range (J + 1), (P k j).ev ζ‖ := norm_mul_le _ _
        _ ≤ ‖a k‖ * (b k * s ^ (J + 1)) :=
            mul_le_mul_of_nonneg_left ((h k).rem ζ s hs hs1 h1 h2) (norm_nonneg _)
        _ = (‖a k‖ * b k) * s ^ (J + 1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hab k) (pow_nonneg hs _)
    have hsum := hbs.mul_right (s ^ (J + 1))
    refine (tsum_of_norm_bounded hsum.hasSum hle).trans ?_
    rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (Real.tsum_le_of_sum_le
      (fun k => mul_nonneg (pairNorm_nonneg hA _) (h k).nonneg) hb) (pow_nonneg hs _)

/-- Finite sums. -/
lemma fsum {κ : Type} [Fintype κ] (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hr : r ≤ 1)
    {F : κ → (Λ → ℝ) → RPair} {P : κ → ℕ → Fam Λ} {b : κ → ℝ}
    (h : ∀ k, TayAt A w J r (b k) (F k) (P k)) :
    TayAt A w J r (∑ k, b k) (fun ζ => ∑ k, F k ζ)
      fun j => Fam.sigma fun k => (P k j).smul 1 := by
  have h1 := ksum (a := fun _ : κ => (1 : RPair)) (B := ∑ k, b k) hA hw1 hr h fun S => by
    simp only [pairNorm_one, one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ => (h k).nonneg
  simpa [tsum_fintype] using h1

lemma smul (hA : 0 ≤ A) (hw : ∀ x, 0 ≤ w x) {c : RPair} {b : ℝ} (hc : pairNorm A c ≤ b)
    (h : TayAt A w J r B F P) : TayAt A w J r (b * B) (fun ζ => c * F ζ) fun j => (P j).smul c where
  homog j := Fam.smul_homog (h.homog j)
  norm j hj := Fam.smul_normLe hA hw hc (h.norm j hj)
  rem ζ s hs hs1 h1 h2 := by
    rw [Finset.sum_congr rfl fun j hj => Fam.smul_ev c (P j) ζ
      ((h.norm j (by simpa [Nat.lt_succ_iff] using hj)).summable_ev hA hw (h.homog j) h2),
      ← Finset.mul_sum, ← mul_sub]
    calc _ ≤ ‖c‖ * ‖F ζ - ∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ := norm_mul_le _ _
      _ ≤ b * (B * s ^ (J + 1)) := mul_le_mul ((norm_le_pairNorm hA c).trans hc)
          (h.rem ζ s hs hs1 h1 h2) (norm_nonneg _) ((pairNorm_nonneg hA c).trans hc)
      _ = _ := by ring

/-! ### Products -/

/-- Constant in the product rule. -/
def mulConst (J : ℕ) : ℝ := 3 * (J + 2) ^ 2

/-- Product of two expansions. -/
lemma mul (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hF : TayAt A w J r B F P) (hG : TayAt A w J r B' G Q) :
    TayAt A w J r (mulConst J * (B * B')) (fun ζ => F ζ * G ζ)
      fun k => Fam.sigma fun p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k} =>
        (P p.1.1).mul (Q p.1.2) where
  homog k := Fam.sigma_homog fun p => by
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
    exact fun i => (Fam.mul_homog (hF.homog _) (hG.homog _) i).trans h
  norm k hk := by
    have hw : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
    have hBB := mul_nonneg hF.nonneg hG.nonneg
    refine Fam.sigma_normLe hA hw (b := fun _ => B * B') (fun p => ?_) fun S => ?_
    · have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      exact Fam.mul_normLe hA hw (hF.norm _ (by omega)) (hG.norm _ (by omega))
    · have hc : (S.card : ℝ) ≤ J + 1 := by
        have h1 : S.card ≤ (Finset.HasAntidiagonal.antidiagonal k).card := by
          simpa using Finset.card_le_univ S
        rw [Finset.Nat.card_antidiagonal] at h1
        exact_mod_cast h1.trans (by omega)
      rw [Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (hc.trans ?_) hBB
      unfold mulConst
      have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
      nlinarith
  rem ζ s hs hs1 h1 h2 := by
    have hw : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
    have hB := hF.nonneg
    have hB' := hG.nonneg
    have hsJ : 0 ≤ s ^ (J + 1) := pow_nonneg hs _
    have hev : ∀ k ∈ Finset.range (J + 1),
        (Fam.sigma fun p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k} =>
          (P p.1.1).mul (Q p.1.2)).ev ζ =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, (P p.1).ev ζ * (Q p.2).ev ζ := fun k hk => by
      have hk' : k ≤ J := by simpa [Nat.lt_succ_iff] using hk
      have hnorm : ∀ p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k},
          ((P p.1.1).mul (Q p.1.2)).NormLe A w (B * B') := fun p => by
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
        exact Fam.mul_normLe hA hw (hF.norm _ (by omega)) (hG.norm _ (by omega))
      have hs' : Summable ((Fam.sigma fun p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k} =>
          (P p.1.1).mul (Q p.1.2)).term ζ) := by
        refine Fam.NormLe.summable_ev (n := k) hA hw (Fam.sigma_normLe hA hw hnorm
          (B := ∑ _p : {p : ℕ × ℕ // p ∈ Finset.HasAntidiagonal.antidiagonal k}, B * B') fun S =>
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
              mul_nonneg hB hB') (Fam.sigma_homog fun p => ?_) h2
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
        exact fun i => (Fam.mul_homog (hF.homog _) (hG.homog _) i).trans h
      rw [Fam.sigma_ev _ _ hs', tsum_fintype, ← Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k)]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp p.2
      exact Fam.mul_ev
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_le_pairNorm hA _)
          ((hF.norm _ (by omega)).summable_term hA hw (hF.homog _) h2))
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_le_pairNorm hA _)
          ((hG.norm _ (by omega)).summable_term hA hw (hG.homog _) h2))
    rw [Finset.sum_congr rfl hev]
    set p : RPair := ∑ j ∈ Finset.range (J + 1), (P j).ev ζ with hp
    set q : RPair := ∑ j ∈ Finset.range (J + 1), (Q j).ev ζ with hq
    set t : RPair := ∑ k ∈ Finset.range (J + 1),
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (P x.1).ev ζ * (Q x.2).ev ζ with ht
    have h3 : ‖p * q - t‖ ≤ (J + 1) ^ 2 * (B * B') * s ^ (J + 1) := by
      have hpq : p * q - t = ∑ x ∈ (Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter
          (fun x => ¬ x.1 + x.2 ≤ J), (P x.1).ev ζ * (Q x.2).ev ζ := by
        have ht' : t = ∑ x ∈ (Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter
            (fun x => x.1 + x.2 ≤ J), (P x.1).ev ζ * (Q x.2).ev ζ := by
          rw [ht, Finset.sum_sigma']
          refine Finset.sum_bij' (fun x _ => x.2) (fun x _ => ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_ ?_
          · rintro ⟨k, a, b⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            omega
          · rintro ⟨a, b⟩ h
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal]
            exact ⟨by omega, trivial⟩
          · rintro ⟨k, a, b⟩ h
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at h
            obtain ⟨_, rfl⟩ := h
            rfl
          · rintro ⟨a, b⟩ _; rfl
          · rintro ⟨k, a, b⟩ _; rfl
        rw [ht', hp, hq, Finset.sum_mul_sum, ← Finset.sum_product',
          ← Finset.sum_filter_add_sum_filter_not (Finset.range (J + 1) ×ˢ Finset.range (J + 1))
            (fun x => x.1 + x.2 ≤ J)]
        ring
      rw [hpq]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ x ∈ (Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter (fun x => ¬ x.1 + x.2 ≤ J),
            ‖(P x.1).ev ζ * (Q x.2).ev ζ‖
          ≤ ∑ _x ∈ (Finset.range (J + 1) ×ˢ Finset.range (J + 1)).filter
              (fun x => ¬ x.1 + x.2 ≤ J), B * B' * s ^ (J + 1) := Finset.sum_le_sum fun x hx => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
            have e1 := hF.ev_norm_le hA hw (j := x.1) (by omega) hs h2
            have e2 := hG.ev_norm_le hA hw (j := x.2) (by omega) hs h2
            calc _ ≤ ‖(P x.1).ev ζ‖ * ‖(Q x.2).ev ζ‖ := norm_mul_le _ _
              _ ≤ (B * s ^ x.1) * (B' * s ^ x.2) :=
                  mul_le_mul e1 e2 (norm_nonneg _) (mul_nonneg hB (pow_nonneg hs _))
              _ = B * B' * s ^ (x.1 + x.2) := by rw [pow_add]; ring
              _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs hs1 (by omega))
                  (mul_nonneg hB hB')
        _ ≤ ∑ _x ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1), B * B' * s ^ (J + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              mul_nonneg (mul_nonneg hB hB') hsJ
        _ = _ := by simp; ring
    have h4 : ‖(F ζ - p) * G ζ‖ ≤ (B * s ^ (J + 1)) * ((J + 2) * B') :=
      (norm_mul_le _ _).trans (mul_le_mul (hF.rem ζ s hs hs1 h1 h2)
        (hG.norm_le hA hw hs hs1 h1 h2) (norm_nonneg _) (mul_nonneg hB hsJ))
    have h5 : ‖p * (G ζ - q)‖ ≤ ((J + 1) * B) * (B' * s ^ (J + 1)) :=
      (norm_mul_le _ _).trans (mul_le_mul (hF.poly_norm_le hA hw hs hs1 h2)
        (hG.rem ζ s hs hs1 h1 h2) (norm_nonneg _) (by positivity))
    calc ‖F ζ * G ζ - t‖ = ‖(F ζ - p) * G ζ + p * (G ζ - q) + (p * q - t)‖ := by congr 1; ring
      _ ≤ ‖(F ζ - p) * G ζ‖ + ‖p * (G ζ - q)‖ + ‖p * q - t‖ := norm_add₃_le
      _ ≤ (B * s ^ (J + 1)) * ((J + 2) * B') + ((J + 1) * B) * (B' * s ^ (J + 1)) +
          (J + 1) ^ 2 * (B * B') * s ^ (J + 1) := add_le_add (add_le_add h4 h5) h3
      _ = ((J + 2) + (J + 1) + (J + 1) ^ 2) * ((B * B') * s ^ (J + 1)) := by ring
      _ ≤ mulConst J * ((B * B') * s ^ (J + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hB hB') hsJ)
          unfold mulConst
          have : (0 : ℝ) ≤ J := Nat.cast_nonneg J
          nlinarith
      _ = _ := by ring

/-! ### Change of the anchor -/

/-- Change to a weight `w' ≤ c w`. In degree at most `J + 1` the change costs `c ^ (J + 1)`. -/
lemma reweight (hA : 0 ≤ A) (hw1 : ∀ x, 1 ≤ w x) (hw1' : ∀ x, 1 ≤ w' x) (hr : r ≤ 1) {c : ℝ}
    (hc : 1 ≤ c) (h1 : ∀ x, w' x ≤ c * w x)
    (h : TayAt A w J r B F P) : TayAt A w' J r ((2 * J + 3) * c ^ (J + 1) * B) F P where
  homog := h.homog
  norm j hj := by
    refine ((h.norm j hj).reweight hA (fun x => zero_le_one.trans (hw1' x)) (zero_le_one.trans hc) h1
      (h.homog j)).mono (mul_le_mul_of_nonneg_right ?_ h.nonneg)
    have h3 : c ^ j ≤ c ^ (J + 1) := pow_le_pow_right₀ hc (by omega)
    have h4 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h5 : 0 ≤ c ^ (J + 1) := by positivity
    nlinarith
  rem ζ s hs hs1 hr' hs' := by
    have hw : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (hw1 x)
    have hc0 : 0 ≤ c := zero_le_one.trans hc
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hsc : ∀ x, |ζ x| ≤ (s * c) * w x := fun x => by
      calc |ζ x| ≤ s * w' x := hs' x
        _ ≤ s * (c * w x) := mul_le_mul_of_nonneg_left (h1 x) hs
        _ = _ := by ring
    have hpos : 0 ≤ B * (s * c) ^ (J + 1) := mul_nonneg h.nonneg (by positivity)
    have hgoal : (2 * J + 3) * c ^ (J + 1) * B * s ^ (J + 1) =
        (2 * J + 3) * (B * (s * c) ^ (J + 1)) := by rw [mul_pow]; ring
    rw [hgoal]
    rcases le_total (s * c) 1 with hle | hge
    · refine (h.rem ζ (s * c) (mul_nonneg hs hc0) hle hr' hsc).trans ?_
      nlinarith
    · have h1w : ∀ x, |ζ x| ≤ 1 * w x := fun x =>
        ((hr' x).trans hr).trans (by simpa using hw1 x)
      have e1 := h.norm_le hA hw zero_le_one le_rfl hr' h1w
      have e2 := h.poly_norm_le hA hw zero_le_one le_rfl h1w
      calc _ ≤ ‖F ζ‖ + ‖∑ j ∈ Finset.range (J + 1), (P j).ev ζ‖ := norm_sub_le _ _
        _ ≤ (2 * J + 3) * B := by linarith
        _ ≤ (2 * J + 3) * (B * (s * c) ^ (J + 1)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h.nonneg (one_le_pow₀ hge))
              (by positivity)

end TayAt

end PCMMassGap
