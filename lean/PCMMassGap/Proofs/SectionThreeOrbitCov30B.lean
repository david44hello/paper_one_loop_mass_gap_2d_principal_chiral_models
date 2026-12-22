-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitFront30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeOrbitTorus30B
import Mathlib

/-!
# Section 3, the canonical orbit: decay of the covariance in coarse units

`[SharpO4, (4.4)]` states the decay of `C_h` with constants that may depend on `L`. The rate of the lists is
fixed before `L`, so the rate in coarse units must not depend on `L`. The precision satisfies
`C_h⁻¹ ≥ c L⁻²`. Conjugation with `exp(ε |x| / L)` changes its symmetric part by order `ε² L⁻²` only
(`decay_of_conjugation`), and this gives the rate `ε / L` with `ε` independent of `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

lemma cosh_sub_one_le {t : ℝ} (ht : 0 ≤ t) : Real.cosh t - 1 ≤ t ^ 2 * Real.exp t := by
  have h1 : Real.cosh t - 1 = Real.exp (-t) * (Real.exp t - 1) ^ 2 / 2 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have := (Real.exp_pos t).ne'
    field_simp; ring
  have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
    have h3 := Real.add_one_le_exp (-t)
    have h4 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos t]
  have h3 : 0 ≤ Real.exp t - 1 := by have := Real.add_one_le_exp t; linarith
  have h4 : (Real.exp t - 1) ^ 2 ≤ (t * Real.exp t) ^ 2 := pow_le_pow_left₀ h3 h2 2
  have h5 : Real.exp (-t) * (t * Real.exp t) ^ 2 = t ^ 2 * Real.exp t := by
    have h6 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    calc _ = (Real.exp (-t) * Real.exp t) * (t ^ 2 * Real.exp t) := by ring
      _ = _ := by rw [h6, one_mul]
  have h6 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (-t)).le
  rw [h5] at h6
  rw [h1]
  have h7 : 0 ≤ t ^ 2 * Real.exp t := by positivity
  linarith

/-- **Decay of an inverse by conjugation.** Only the second order of the conjugated weight enters. -/
theorem decay_of_conjugation {V : Type} [Fintype V] [DecidableEq V] {A C : Matrix V V ℝ}
    (hsym : ∀ x y, A x y = A y x) {lam : ℝ} (hlam : 0 < lam)
    (hlo : ∀ v : V → ℝ, lam * ∑ x, v x ^ 2 ≤ dotProduct v (A *ᵥ v)) (d : V → V → ℝ)
    (hd0 : ∀ x, d x x = 0) (hds : ∀ x y, d x y = d y x) (hdt : ∀ x y z, d x z ≤ d x y + d y z)
    {α : ℝ} (hα : 0 ≤ α) (hκ : ∀ x, ∑ y, |A x y| * (Real.cosh (α * d x y) - 1) ≤ lam / 2)
    (hAC : A * C = 1) (x y : V) : |C x y| ≤ 2 / lam * Real.exp (-α * d x y) := by
  let φ : V → ℝ := fun x => α * d x y
  let w : V → ℝ := fun x => Real.exp (φ x) * C x y
  have hφy : φ y = 0 := by simp only [φ, hd0, mul_zero]
  have hdiff : ∀ a b, |φ a - φ b| ≤ α * d a b := fun a b => by
    have h1 := hdt a b y
    have h2 := hdt b a y
    rw [hds b a] at h2
    rw [abs_le]
    simp only [φ]
    constructor <;> nlinarith
  -- the conjugated form at `w`
  have hS : ∑ a, ∑ b, w a * (A a b * Real.exp (φ a - φ b)) * w b = w y := by
    have h1 : ∀ a, ∑ b, w a * (A a b * Real.exp (φ a - φ b)) * w b =
        w a * Real.exp (φ a) * (if a = y then 1 else 0) := fun a => by
      have h2 : (A * C) a y = if a = y then 1 else 0 := by rw [hAC, Matrix.one_apply]
      rw [← h2, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [w]
      have h3 : Real.exp (φ a - φ b) * Real.exp (φ b) = Real.exp (φ a) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = Real.exp (φ a) * C a y * A a b * (Real.exp (φ a - φ b) * Real.exp (φ b)) * C b y := by ring
        _ = _ := by rw [h3]; ring
    simp only [h1]
    rw [Finset.sum_eq_single y (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_univ y) h)]
    simp [hφy]
  have hsymm : ∑ a, ∑ b, w a * (A a b * Real.exp (φ a - φ b)) * w b =
      ∑ a, ∑ b, w a * (A a b * Real.cosh (φ a - φ b)) * w b := by
    have h1 : ∑ a, ∑ b, w a * (A a b * Real.exp (φ a - φ b)) * w b =
        ∑ a, ∑ b, w a * (A a b * Real.exp (φ b - φ a)) * w b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [hsym b a]; ring
    have h2 : ∑ a, ∑ b, w a * (A a b * Real.cosh (φ a - φ b)) * w b =
        (∑ a, ∑ b, w a * (A a b * Real.exp (φ a - φ b)) * w b +
          ∑ a, ∑ b, w a * (A a b * Real.exp (φ b - φ a)) * w b) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Real.cosh_eq, neg_sub]; ring
    rw [h2, ← h1]; ring
  -- lower bound of the symmetrized form
  have hlow : lam / 2 * ∑ a, w a ^ 2 ≤ w y := by
    have h1 := hlo w
    have h2 : dotProduct w (A *ᵥ w) = ∑ a, ∑ b, w a * A a b * w b := by
      unfold dotProduct Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have h3 : ∑ a, ∑ b, w a * A a b * w b - ∑ a, ∑ b, w a * (A a b * Real.cosh (φ a - φ b)) * w b ≤
        lam / 2 * ∑ a, w a ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      have h4 : ∀ a b, w a * A a b * w b - w a * (A a b * Real.cosh (φ a - φ b)) * w b ≤
          (|A a b| * (Real.cosh (α * d a b) - 1)) * ((w a ^ 2 + w b ^ 2) / 2) := fun a b => by
        have h5 : 1 ≤ Real.cosh (φ a - φ b) := Real.one_le_cosh _
        have h6 : Real.cosh (φ a - φ b) ≤ Real.cosh (α * d a b) := by
          rw [Real.cosh_le_cosh]
          exact (hdiff a b).trans (le_abs_self _)
        have h7 : |w a * w b| ≤ (w a ^ 2 + w b ^ 2) / 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|w a| - |w b|), sq_abs (w a), sq_abs (w b)]
        calc _ = (A a b * (1 - Real.cosh (φ a - φ b))) * (w a * w b) := by ring
          _ ≤ |A a b * (1 - Real.cosh (φ a - φ b))| * |w a * w b| := by
              rw [← abs_mul]; exact le_abs_self _
          _ ≤ _ := by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ Real.cosh (φ a - φ b) - 1)]
              exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)) h7
                (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith))
      have h8 : ∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * ((w a ^ 2 + w b ^ 2) / 2) =
          ∑ a, w a ^ 2 * ∑ b, |A a b| * (Real.cosh (α * d a b) - 1) := by
        have h9 : ∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * w b ^ 2 =
            ∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * w a ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hsym b a, hds b a]
        have h10 : ∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * ((w a ^ 2 + w b ^ 2) / 2) =
            (∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * w a ^ 2 +
              ∑ a, ∑ b, (|A a b| * (Real.cosh (α * d a b) - 1)) * w b ^ 2) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun b _ => by ring
        rw [h10, h9, add_self_div_two]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
      calc _ = ∑ a, ∑ b, (w a * A a b * w b - w a * (A a b * Real.cosh (φ a - φ b)) * w b) :=
            Finset.sum_congr rfl fun a _ => (Finset.sum_sub_distrib _ _).symm
        _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h4 a b
        _ = _ := h8
        _ ≤ ∑ a, w a ^ 2 * (lam / 2) :=
            Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hκ a) (sq_nonneg _)
        _ = _ := by rw [← Finset.sum_mul]; ring
    rw [h2] at h1
    rw [← hS, hsymm]
    linarith
  have hsing : ∀ a, w a ^ 2 ≤ ∑ a, w a ^ 2 := fun a =>
    Finset.single_le_sum (f := fun a => w a ^ 2) (fun a _ => sq_nonneg _) (Finset.mem_univ a)
  have hwy0 : 0 ≤ w y := le_trans (mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => sq_nonneg _)) hlow
  have hwy : w y ≤ 2 / lam := by
    by_contra hcon
    push Not at hcon
    have h1 : 0 < w y := lt_trans (by positivity) hcon
    have h2 := mul_le_mul_of_nonneg_left (hsing y) (by linarith : 0 ≤ lam / 2)
    have h3 : lam / 2 * w y ≤ 1 := by
      have h4 : lam / 2 * w y ^ 2 ≤ w y := h2.trans hlow
      by_contra h5
      push Not at h5
      nlinarith
    rw [div_lt_iff₀ hlam] at hcon
    linarith
  have hwx : |w x| ≤ 2 / lam := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h1 : lam / 2 * w x ^ 2 ≤ 2 / lam :=
      ((mul_le_mul_of_nonneg_left (hsing x) (by linarith)).trans hlow).trans hwy
    have h2 : w x ^ 2 ≤ (2 / lam) / (lam / 2) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc _ ≤ _ := h2
      _ = _ := by field_simp
  have hC : C x y = Real.exp (-φ x) * w x := by
    simp only [w]; rw [← mul_assoc, ← Real.exp_add]; simp
  rw [hC, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  refine mul_le_mul hwx (le_of_eq ?_) (Real.exp_pos _).le (by positivity)
  congr 1; simp only [φ]; ring

end PCMMassGap
