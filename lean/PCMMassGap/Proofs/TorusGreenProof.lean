-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mean-zero Green function of the square lattice torus

For every `n ≥ 4` the torus `(ℤ / nℤ)²` has a mean-zero symmetric Green function `𝒢_n`, and
`𝒢_n(0) = (2π)⁻¹ log n + O(1)` uniformly in `n`.

1. `𝒢_n` is the Fourier sum `n⁻² ∑_{k ≠ 0} Re ψ(k·x) / σ(k)` with the standard character `ψ` of
   `ℤ / nℤ` and the symbol `σ(k) = 4 - 2 cos(2πk₁/n) - 2 cos(2πk₂/n)`. The equation and the mean
   follow from the orthogonality of characters.
2. The sum over one momentum is exact. For `0 < q < 1`,
   `∑_k (q + q⁻¹ - 2 cos(2πk/n))⁻¹ = n (1 + qⁿ) / ((1 - qⁿ) (q⁻¹ - q))`.
   With `q + q⁻¹ = 2 + 4s²` the row sum divided by `n` is `1/(4s) + O(1 + 1/(n s²))`.
3. The remaining sum `n⁻¹ ∑_{0 < j < n} 1 / (4 sin(πj/n))` is compared with the harmonic sum.
-/

public section

namespace PCMMassGap.Proofs

open Finset

section Fourier

variable {n : ℕ} [NeZero n]

/-! ### Characters of `ℤ / nℤ` and the symbol of the Laplacian -/

/-- The real part `cos(2πk/n)` of the standard character. -/
private noncomputable def tgC (k : ZMod n) : ℝ := (ZMod.stdAddChar k).re

/-- The symbol `σ(k) = 4 - 2 cos(2πk₁/n) - 2 cos(2πk₂/n)` of the torus Laplacian. -/
private noncomputable def tgSym (k : TorusSite n) : ℝ := 4 - 2 * tgC k.1 - 2 * tgC k.2

/-- The plane wave `cos(2π k·x/n)`. -/
private noncomputable def tgW (k x : TorusSite n) : ℝ :=
  (ZMod.stdAddChar (x.1 * k.1 + x.2 * k.2)).re

/-- The Fourier sum that defines the Green function. -/
private noncomputable def tgG (x : TorusSite n) : ℝ :=
  (∑ k : TorusSite n, if k = 0 then 0 else tgW k x / tgSym k) / (n : ℝ) ^ 2

private lemma tg_norm (k : ZMod n) : ‖(ZMod.stdAddChar k : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

private lemma tg_sq (k : ZMod n) :
    (ZMod.stdAddChar k : ℂ).re ^ 2 + (ZMod.stdAddChar k : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (ZMod.stdAddChar k : ℂ)
  rw [tg_norm, Complex.normSq_apply] at h
  nlinarith

private lemma tgC_zero : tgC (0 : ZMod n) = 1 := by
  simp [tgC]

private lemma tgC_le_one (k : ZMod n) : tgC k ≤ 1 := by
  have h := tg_sq k
  unfold tgC
  nlinarith [sq_nonneg (ZMod.stdAddChar k : ℂ).im]

private lemma tgC_lt_one {k : ZMod n} (hk : k ≠ 0) : tgC k < 1 := by
  refine lt_of_le_of_ne (tgC_le_one k) fun h => hk ?_
  have h2 := tg_sq k
  have hre : (ZMod.stdAddChar k : ℂ).re = 1 := h
  have him : (ZMod.stdAddChar k : ℂ).im = 0 := by
    rw [hre] at h2
    have : (ZMod.stdAddChar k : ℂ).im ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  apply ZMod.injective_stdAddChar (N := n)
  rw [AddChar.map_zero_eq_one]
  exact Complex.ext hre him

private lemma tgSym_pos {k : TorusSite n} (hk : k ≠ 0) : 0 < tgSym k := by
  unfold tgSym
  by_cases h1 : k.1 = 0
  · have h2 : k.2 ≠ 0 := fun h2 => hk (Prod.ext h1 h2)
    linarith [tgC_le_one k.1, tgC_lt_one h2]
  · linarith [tgC_le_one k.2, tgC_lt_one h1]

private lemma tg_neg_re (a : ZMod n) :
    (ZMod.stdAddChar (-a) : ℂ).re = (ZMod.stdAddChar a : ℂ).re := by
  rw [AddChar.map_neg_eq_conj, Complex.conj_re]

private lemma tg_add_sub (a b : ZMod n) :
    (ZMod.stdAddChar (a + b) : ℂ).re + (ZMod.stdAddChar (a - b) : ℂ).re =
      2 * (ZMod.stdAddChar a : ℂ).re * tgC b := by
  unfold tgC
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The plane waves are eigenfunctions of the torus Laplacian. -/
private lemma tgW_laplacian (k x : TorusSite n) :
    discreteLaplacian (tgW k) x = tgSym k * tgW k x := by
  have h1 := tg_add_sub (x.1 * k.1 + x.2 * k.2) k.1
  have h2 := tg_add_sub (x.1 * k.1 + x.2 * k.2) k.2
  have e1 : (x + stepX n).1 * k.1 + (x + stepX n).2 * k.2 = x.1 * k.1 + x.2 * k.2 + k.1 := by
    simp only [stepX, Prod.fst_add, Prod.snd_add]; ring
  have e2 : (x - stepX n).1 * k.1 + (x - stepX n).2 * k.2 = x.1 * k.1 + x.2 * k.2 - k.1 := by
    simp only [stepX, Prod.fst_sub, Prod.snd_sub]; ring
  have e3 : (x + stepY n).1 * k.1 + (x + stepY n).2 * k.2 = x.1 * k.1 + x.2 * k.2 + k.2 := by
    simp only [stepY, Prod.fst_add, Prod.snd_add]; ring
  have e4 : (x - stepY n).1 * k.1 + (x - stepY n).2 * k.2 = x.1 * k.1 + x.2 * k.2 - k.2 := by
    simp only [stepY, Prod.fst_sub, Prod.snd_sub]; ring
  unfold discreteLaplacian tgW tgSym
  rw [e1, e2, e3, e4]
  linear_combination -h1 - h2

/-- Orthogonality of the plane waves. -/
private lemma tgW_sum (k : TorusSite n) :
    ∑ x : TorusSite n, tgW k x = if k = 0 then (n : ℝ) ^ 2 else 0 := by
  have hψ := ZMod.isPrimitive_stdAddChar n
  have h : ∑ x : TorusSite n, (ZMod.stdAddChar (x.1 * k.1 + x.2 * k.2) : ℂ) =
      (if k.1 = 0 then (n : ℂ) else 0) * (if k.2 = 0 then (n : ℂ) else 0) := by
    have h1 := AddChar.sum_mulShift k.1 hψ
    have h2 := AddChar.sum_mulShift k.2 hψ
    rw [ZMod.card] at h1 h2
    rw [Fintype.sum_prod_type]
    simp_rw [AddChar.map_add_eq_mul]
    rw [← Finset.sum_mul_sum, h1, h2]
    push_cast
    rfl
  unfold tgW
  rw [← Complex.re_sum, h]
  by_cases h1 : k.1 = 0
  · by_cases h2 : k.2 = 0
    · have hk : k = 0 := Prod.ext h1 h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left hk, ← Nat.cast_mul, Complex.natCast_re]
      push_cast; ring
    · have hk : k ≠ 0 := fun hk => h2 (by rw [hk]; rfl)
      rw [ite_eq_right h2, ite_eq_right hk]; simp
  · have hk : k ≠ 0 := fun hk => h1 (by rw [hk]; rfl)
    rw [ite_eq_right h1, ite_eq_right hk]; simp

private lemma tgW_comm (k x : TorusSite n) : tgW k x = tgW x k := by
  unfold tgW; rw [mul_comm x.1, mul_comm x.2]

private lemma tgG_even (x : TorusSite n) : tgG (-x) = tgG x := by
  have h : ∀ k : TorusSite n, tgW k (-x) = tgW k x := by
    intro k
    unfold tgW
    rw [← tg_neg_re (x.1 * k.1 + x.2 * k.2)]
    congr 2
    simp only [Prod.fst_neg, Prod.snd_neg]; ring
  unfold tgG
  simp_rw [h]

private lemma tgG_mean : ∑ x : TorusSite n, tgG x = 0 := by
  unfold tgG
  rw [← Finset.sum_div, Finset.sum_comm]
  rw [Finset.sum_eq_zero, zero_div]
  intro k _
  by_cases hk : k = 0
  · simp [hk]
  · simp_rw [ite_eq_right hk]
    rw [← Finset.sum_div, tgW_sum, ite_eq_right hk, zero_div]

private lemma tgG_poisson (x : TorusSite n) :
    discreteLaplacian tgG x = (if x = 0 then (1 : ℝ) else 0) - 1 / ((n : ℝ) ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : discreteLaplacian tgG x =
      (∑ k : TorusSite n, if k = 0 then 0 else tgW k x) / (n : ℝ) ^ 2 := by
    unfold discreteLaplacian tgG
    rw [mul_div_assoc', ← sub_div, ← sub_div, ← sub_div, ← sub_div, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = 0
    · simp [hk]
    · have hs := (tgSym_pos hk).ne'
      have hl := tgW_laplacian k x
      unfold discreteLaplacian at hl
      simp only [ite_eq_right hk]
      field_simp
      linear_combination hl
  have h2 : (∑ k : TorusSite n, if k = 0 then 0 else tgW k x) =
      (∑ k : TorusSite n, tgW k x) - 1 := by
    have h3 : ∀ k : TorusSite n, (if k = 0 then 0 else tgW k x) =
        tgW k x - if k = 0 then 1 else 0 := by
      intro k
      by_cases hk : k = 0
      · simp [hk, tgW]
      · simp [hk]
    simp_rw [h3]
    rw [Finset.sum_sub_distrib]
    simp
  rw [h1, h2]
  simp_rw [tgW_comm _ x]
  rw [tgW_sum]
  by_cases hx : x = 0
  · simp only [ite_eq_left hx]; field_simp
  · simp only [ite_eq_right hx]; ring

private lemma tgG_axis : tgG (stepX n) = tgG (stepY n) := by
  unfold tgG
  congr 1
  refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun k => ?_
  have h0 : (Equiv.prodComm (ZMod n) (ZMod n)) k = 0 ↔ k = 0 := by
    constructor
    · intro h
      have h' : (k.2, k.1) = ((0, 0) : ZMod n × ZMod n) := h
      exact Prod.ext (Prod.ext_iff.1 h').2 (Prod.ext_iff.1 h').1
    · intro h; rw [h]; rfl
  simp only [h0]
  by_cases hk : k = 0
  · simp [hk]
  · simp only [ite_eq_right hk]
    congr 1
    · simp [tgW, stepX, stepY]
    · simp only [tgSym, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring

/-- The Green function of the torus, as a Fourier sum. -/
private noncomputable def tgData (hn : 4 ≤ n) : TorusGreenData n where
  hn := hn
  G := tgG
  even := tgG_even
  mean_zero := tgG_mean
  poisson := tgG_poisson
  axis_symm := tgG_axis

/-! ### The exact sum over one momentum -/

/-- `∑_k 1/(1 - q ψ(k)) = n/(1 - qⁿ)`, by the finite geometric sum. -/
private lemma tg_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ k : ZMod n, 1 / (1 - (q : ℂ) * ZMod.stdAddChar k) = (n : ℂ) / (1 - (q : ℂ) ^ n) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hqn : (1 - (q : ℂ) ^ n) ≠ 0 := by
    have h : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 hn
    have : ((1 - q ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    simpa using this
  have hterm : ∀ k : ZMod n, 1 / (1 - (q : ℂ) * ZMod.stdAddChar k) =
      (∑ j ∈ range n, (q : ℂ) ^ j * ZMod.stdAddChar (k * (j : ZMod n))) / (1 - (q : ℂ) ^ n) := by
    intro k
    have hp : ∀ j : ℕ, (ZMod.stdAddChar (k * (j : ZMod n)) : ℂ) = ZMod.stdAddChar k ^ j := by
      intro j
      rw [mul_comm, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
    have hzn : (ZMod.stdAddChar k : ℂ) ^ n = 1 := by
      rw [← hp n]; simp
    have hz : (1 - (q : ℂ) * ZMod.stdAddChar k) ≠ 0 := by
      intro h
      have h1 : (q : ℂ) * ZMod.stdAddChar k = 1 := by linear_combination -h
      have h2 := congrArg norm h1
      rw [norm_mul, tg_norm, mul_one, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hq0] at h2
      linarith
    have hg := mul_neg_geom_sum ((q : ℂ) * ZMod.stdAddChar k) n
    rw [mul_pow, hzn, mul_one] at hg
    rw [div_eq_div_iff hz hqn, one_mul, ← hg]
    simp_rw [hp, ← mul_pow]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  have hψ := ZMod.isPrimitive_stdAddChar n
  have hj : ∀ j ∈ range n, ∑ k : ZMod n, (q : ℂ) ^ j * ZMod.stdAddChar (k * (j : ZMod n)) =
      if j = 0 then (n : ℂ) else 0 := by
    intro j hj
    rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ, ZMod.card]
    have h0 : ((j : ZMod n) = 0) ↔ j = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt h (Finset.mem_range.1 hj), fun h => h ▸ dvd_zero n⟩
    by_cases h : j = 0
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (h0.1 h')), ite_eq_right h]; simp
  rw [Finset.sum_congr rfl hj]
  simp [hn]

/-- The row sum `∑_k 1/(q + q⁻¹ - 2 cos(2πk/n))` in closed form. -/
private lemma tg_poisson_sum {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ k : ZMod n, 1 / (q + 1 / q - 2 * tgC k) =
      (n : ℝ) * ((1 + q ^ n) / (1 - q ^ n)) / (1 / q - q) := by
  have hn : n ≠ 0 := NeZero.ne n
  have hqn : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 hn
  have hqn' : 1 - q ^ n ≠ 0 := by linarith
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have hre : ∑ k : ZMod n, (1 / (1 - (q : ℂ) * ZMod.stdAddChar k)).re = n / (1 - q ^ n) := by
    rw [← Complex.re_sum, tg_geom hq0 hq1]
    have : (n : ℂ) / (1 - (q : ℂ) ^ n) = ((n / (1 - q ^ n) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  have hterm : ∀ k : ZMod n, 1 / (q + 1 / q - 2 * tgC k) =
      q / (1 - q ^ 2) * (2 * (1 / (1 - (q : ℂ) * ZMod.stdAddChar k)).re - 1) := by
    intro k
    have hs := tg_sq k
    have hc := tgC_le_one k
    have hD : 0 < 1 - 2 * q * tgC k + q ^ 2 := by nlinarith [sq_nonneg (1 - q)]
    have h1 : (1 / (1 - (q : ℂ) * ZMod.stdAddChar k)).re =
        (1 - q * tgC k) / (1 - 2 * q * tgC k + q ^ 2) := by
      rw [one_div, Complex.inv_re, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.sub_im,
        Complex.one_im, Complex.im_ofReal_mul]
      unfold tgC
      congr 1
      linear_combination q ^ 2 * hs
    have h2 : q + 1 / q - 2 * tgC k = (1 - 2 * q * tgC k + q ^ 2) / q := by
      field_simp; ring
    rw [h1, h2]
    have hD' := hD.ne'
    have hq2' := hq2.ne'
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hre]
  have h3 : 1 / q - q = (1 - q ^ 2) / q := by field_simp
  rw [h3]
  have hq2' := hq2.ne'
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- The row sum with mass `4s²` is `n/(4s)` up to `n/8 + 1/(4s²)`. -/
private lemma tg_row {s : ℝ} (hs : 0 < s) :
    |(∑ k : ZMod n, 1 / (4 * s ^ 2 + (2 - 2 * tgC k))) - (n : ℝ) / (4 * s)| ≤
      (n : ℝ) / 8 + 1 / (4 * s ^ 2) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 1 + s ^ 2 :=
    ⟨Real.sqrt (1 + s ^ 2), Real.sqrt_pos.2 (by positivity), Real.sq_sqrt (by positivity)⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hrs : s < r := by nlinarith
  have hmul : (r - s) ^ 2 * (r + s) ^ 2 = 1 := by
    have : (r - s) * (r + s) = 1 := by nlinarith
    rw [← mul_pow, this, one_pow]
  set q : ℝ := (r - s) ^ 2 with hq
  have hq0 : 0 < q := by have : 0 < r - s := by linarith
                         positivity
  have hinv : 1 / q = (r + s) ^ 2 := by
    rw [div_eq_iff hq0.ne', mul_comm]; exact hmul.symm
  have hq1 : q < 1 := by
    have h1 : 1 < (r + s) ^ 2 := by nlinarith
    nlinarith
  have hsum : ∀ k : ZMod n, 4 * s ^ 2 + (2 - 2 * tgC k) = q + 1 / q - 2 * tgC k := by
    intro k; rw [hinv, hq]; linear_combination -2 * hr
  have hdiff : 1 / q - q = 4 * r * s := by rw [hinv, hq]; ring
  simp_rw [hsum]
  rw [tg_poisson_sum hq0 hq1, hdiff]
  have hqn : q ^ n < 1 := pow_lt_one₀ hq0.le hq1 (NeZero.ne n)
  have hqn0 : 0 < q ^ n := pow_pos hq0 n
  -- the factor `(1 + qⁿ)/(1 - qⁿ)` lies between `1` and `1 + 1/(n s)`
  have hlow : 1 ≤ (1 + q ^ n) / (1 - q ^ n) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hbern : q ^ n * (1 + n * (2 * s)) ≤ 1 := by
    have h1 : 1 + (n : ℝ) * (1 / q - 1) ≤ (1 + (1 / q - 1)) ^ n := by
      apply one_add_mul_le_pow
      have : 0 < 1 / q := by positivity
      linarith
    have h2 : (1 + (1 / q - 1)) ^ n = 1 / q ^ n := by rw [add_sub_cancel, one_div_pow]
    have h3 : 2 * s ≤ 1 / q - 1 := by rw [hinv]; nlinarith
    rw [h2, le_div_iff₀ hqn0] at h1
    have h4 : (n : ℝ) * (2 * s) ≤ n * (1 / q - 1) := mul_le_mul_of_nonneg_left h3 hn.le
    nlinarith
  have hup : (1 + q ^ n) / (1 - q ^ n) ≤ 1 + 1 / (n * s) := by
    have hns : 0 < (n : ℝ) * s := by positivity
    rw [div_le_iff₀ (by linarith)]
    have h5 : (1 + 1 / ((n : ℝ) * s)) * (1 - q ^ n) =
        1 + q ^ n + (1 - q ^ n * (1 + n * (2 * s))) / (n * s) := by
      field_simp; ring
    rw [h5]
    have : 0 ≤ (1 - q ^ n * (1 + n * (2 * s))) / (n * s) :=
      div_nonneg (by linarith) hns.le
    linarith
  set F : ℝ := (1 + q ^ n) / (1 - q ^ n)
  have hrs' : 0 < 4 * r * s := by positivity
  have hA : (n : ℝ) / (4 * s) - n / 8 ≤ n / (4 * r * s) := by
    have h6 : (n : ℝ) / (4 * r * s) - ((n : ℝ) / (4 * s) - n / 8) =
        n * (r * s - 2 * (r - 1)) / (8 * r * s) := by
      field_simp; ring
    have h7 : 0 ≤ r * s - 2 * (r - 1) := by
      by_contra hneg
      push Not at hneg
      nlinarith [sq_nonneg (s - 1), sq_nonneg (r - 1)]
    have h8 : 0 ≤ n * (r * s - 2 * (r - 1)) / (8 * r * s) := by positivity
    linarith
  have hB : (n : ℝ) / (4 * r * s) ≤ n / (4 * s) := by
    apply div_le_div_of_nonneg_left hn.le (by positivity)
    nlinarith
  rw [abs_le]
  constructor
  · have h9 : (n : ℝ) / (4 * r * s) ≤ n * F / (4 * r * s) := by
      apply div_le_div_of_nonneg_right _ hrs'.le
      nlinarith
    have h10 : 0 < 1 / (4 * s ^ 2) := by positivity
    linarith
  · have h9 : (n : ℝ) * F / (4 * r * s) ≤ n / (4 * r * s) + 1 / (4 * r * s ^ 2) := by
      have h11 : (n : ℝ) / (4 * r * s) + 1 / (4 * r * s ^ 2) =
          n * (1 + 1 / (n * s)) / (4 * r * s) := by field_simp
      rw [h11]
      apply div_le_div_of_nonneg_right _ hrs'.le
      exact mul_le_mul_of_nonneg_left hup hn.le
    have h10 : 1 / (4 * r * s ^ 2) ≤ 1 / (4 * s ^ 2) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [sq_nonneg s]
    have h12 : 0 < (n : ℝ) / 8 := by positivity
    linarith

end Fourier

/-! ### One-dimensional sums of powers of `1/sin(πj/n)` -/

/-- `|1/sin x - 1/x| ≤ 5/4` on `(0, π/2]`. -/
private lemma tg_inv_sin_near {x : ℝ} (hx : 0 < x) (hx2 : x ≤ Real.pi / 2) :
    0 ≤ 1 / Real.sin x - 1 / x ∧ 1 / Real.sin x - 1 / x ≤ 5 / 4 := by
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hlt : Real.sin x < x := Real.sin_lt hx
  have hle : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx.le hx2
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have htan : x * Real.cos x ≤ Real.sin x := by
    rcases lt_or_eq_of_le hx2 with h | h
    · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have ht := (Real.lt_tan hx h).le
      rwa [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    · rw [h, Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two]; norm_num
  have hcub : x - Real.sin x ≤ x ^ 3 / 2 := by nlinarith
  have heq : 1 / Real.sin x - 1 / x = (x - Real.sin x) / (x * Real.sin x) := by
    field_simp
  rw [heq]
  refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have hb : x * (2 / Real.pi * x) ≤ x * Real.sin x := mul_le_mul_of_nonneg_left hle hx.le
  have h1 : x ^ 3 / 2 ≤ 5 / 4 * (x * (2 / Real.pi * x)) := by
    have h2 : 5 / 4 * (x * (2 / Real.pi * x)) = x ^ 2 * (5 / (2 * Real.pi)) := by
      field_simp; ring
    have h3 : x / 2 ≤ 5 / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    rw [h2]
    have := mul_le_mul_of_nonneg_left h3 (sq_nonneg x)
    nlinarith
  linarith

/-- `|1/sin x - 1/x - 1/(π - x)| ≤ 5/4` on `(0, π)`. -/
private lemma tg_inv_sin {x : ℝ} (hx : 0 < x) (hx2 : x < Real.pi) :
    |1 / Real.sin x - (1 / x + 1 / (Real.pi - x))| ≤ 5 / 4 := by
  have hpi := Real.pi_gt_three
  have key : ∀ y : ℝ, 0 < y → y ≤ Real.pi / 2 →
      |1 / Real.sin y - (1 / y + 1 / (Real.pi - y))| ≤ 5 / 4 := by
    intro y hy hy2
    obtain ⟨h1, h2⟩ := tg_inv_sin_near hy hy2
    have h3 : 0 < 1 / (Real.pi - y) := by
      have : 0 < Real.pi - y := by linarith
      positivity
    have h4 : 1 / (Real.pi - y) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    rw [abs_le]; constructor <;> linarith
  rcases le_or_gt x (Real.pi / 2) with h | h
  · exact key x hx h
  · have h1 := key (Real.pi - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, sub_sub_cancel, add_comm] at h1
    exact h1

private lemma tg_reflect (n : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 n, f (n - j) = ∑ j ∈ Ico 1 n, f j := by
  have h := Finset.sum_Ico_reflect f 1 (Nat.le_succ n)
  simpa using h

/-- `∑_{0<j<n} 1/sin²(πj/n) ≤ n²`. -/
private lemma tg_sum_sq {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Ico 1 n, 1 / Real.sin (Real.pi * j / n) ^ 2 ≤ (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpi := Real.pi_pos
  have hbase : ∑ j ∈ Ico 1 n, 1 / (j : ℝ) ^ 2 ≤ 2 := by
    have h := sum_Ioo_inv_sq_le (α := ℝ) 0 n
    have he : Ioo 0 n = Ico 1 n := by ext j; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
    rw [he] at h
    simpa [one_div] using h
  have hhalf : ∀ i : ℕ, 1 ≤ i → 2 * i ≤ n →
      1 / Real.sin (Real.pi * i / n) ^ 2 ≤ (n : ℝ) ^ 2 / 4 * (1 / (i : ℝ) ^ 2) := by
    intro i hi hin
    have hi' : (0 : ℝ) < i := Nat.cast_pos.2 hi
    have hin' : 2 * (i : ℝ) ≤ n := by exact_mod_cast hin
    have h1 : Real.pi * i / n ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hn' (by norm_num)]; nlinarith
    have h2 := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * i / n) h1
    have h3 : 2 / Real.pi * (Real.pi * i / n) = 2 * i / n := by field_simp
    rw [h3] at h2
    have h4 : (n : ℝ) ^ 2 / 4 * (1 / (i : ℝ) ^ 2) = 1 / (2 * i / n) ^ 2 := by field_simp; ring
    rw [h4]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_left₀ (by positivity) h2 2
  have hpt : ∀ j ∈ Ico 1 n, 1 / Real.sin (Real.pi * j / n) ^ 2 ≤
      (n : ℝ) ^ 2 / 4 * (1 / (j : ℝ) ^ 2) + (n : ℝ) ^ 2 / 4 * (1 / ((n - j : ℕ) : ℝ) ^ 2) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have p1 : 0 ≤ (n : ℝ) ^ 2 / 4 * (1 / (j : ℝ) ^ 2) := by positivity
    have p2 : 0 ≤ (n : ℝ) ^ 2 / 4 * (1 / ((n - j : ℕ) : ℝ) ^ 2) := by positivity
    rcases le_or_gt (2 * j) n with h | h
    · linarith [hhalf j hj1 h]
    · have h1 := hhalf (n - j) (by omega) (by omega)
      have h2 : Real.pi * ((n - j : ℕ) : ℝ) / n = Real.pi - Real.pi * j / n := by
        rw [Nat.cast_sub hj2.le]; field_simp
      rw [h2, Real.sin_pi_sub] at h1
      linarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    tg_reflect n (fun j => 1 / (j : ℝ) ^ 2)]
  have : 0 < (n : ℝ) ^ 2 := by positivity
  nlinarith

/-- `n⁻¹ ∑_{0<j<n} 1/(4 sin(πj/n))` is `(2π)⁻¹ log n` up to `1`. -/
private lemma tg_sum_one {n : ℕ} (hn : 2 ≤ n) :
    |(∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) / n -
      Real.log n / (2 * Real.pi)| ≤ 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi := Real.pi_gt_three
  set H : ℝ := ∑ j ∈ Ico 1 n, 1 / (j : ℝ) with hH
  have hHlow : Real.log n ≤ H := by
    have h := log_add_one_le_harmonic (n - 1)
    rw [Nat.sub_add_cancel (by omega)] at h
    refine h.trans (le_of_eq ?_)
    rw [harmonic_eq_sum_Icc, hH]
    have he : Icc 1 (n - 1) = Ico 1 n := by ext j; simp; omega
    rw [he]; push_cast; simp [one_div]
  have hHup : H ≤ 1 + Real.log n := by
    have h := harmonic_le_one_add_log (n - 1)
    have hl : Real.log ((n - 1 : ℕ) : ℝ) ≤ Real.log n := by
      apply Real.log_le_log (Nat.cast_pos.2 (by omega))
      exact_mod_cast Nat.sub_le n 1
    refine le_trans (le_of_eq ?_) (h.trans (by linarith))
    rw [harmonic_eq_sum_Icc, hH]
    have he : Icc 1 (n - 1) = Ico 1 n := by ext j; simp; omega
    rw [he]; push_cast; simp [one_div]
  have hpt : ∀ j ∈ Ico 1 n, |1 / (4 * Real.sin (Real.pi * j / n)) -
      (n / (4 * Real.pi) * (1 / (j : ℝ)) + n / (4 * Real.pi) * (1 / ((n - j : ℕ) : ℝ)))| ≤
        5 / 16 := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    have hj' : (0 : ℝ) < j := Nat.cast_pos.2 hj1
    have hjn : (j : ℝ) < n := Nat.cast_lt.2 hj2
    have hnj : (n : ℝ) - j ≠ 0 := by linarith
    have hx : Real.pi * j / n < Real.pi := by
      rw [div_lt_iff₀ hn']; nlinarith
    have h := tg_inv_sin (by positivity : 0 < Real.pi * j / n) hx
    have he : 1 / (4 * Real.sin (Real.pi * j / n)) -
        (n / (4 * Real.pi) * (1 / (j : ℝ)) + n / (4 * Real.pi) * (1 / ((n - j : ℕ) : ℝ))) =
        1 / 4 * (1 / Real.sin (Real.pi * j / n) -
          (1 / (Real.pi * j / n) + 1 / (Real.pi - Real.pi * j / n))) := by
      have h1 : Real.pi - Real.pi * j / n = Real.pi * (n - j) / n := by field_simp
      rw [Nat.cast_sub hj2.le, h1]
      have h2 : 1 / (4 * Real.sin (Real.pi * j / n)) = 1 / 4 * (1 / Real.sin (Real.pi * j / n)) := by
        rw [one_div_mul_one_div]
      rw [h2]
      have h3 : 1 / (Real.pi * j / n) = n / Real.pi * (1 / j) := by field_simp
      have h4 : 1 / (Real.pi * (n - j) / n) = n / Real.pi * (1 / (n - j)) := by field_simp
      rw [h3, h4]
      ring
    rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have hsum : |(∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) -
      n / (2 * Real.pi) * H| ≤ 5 / 16 * n := by
    have h1 : n / (2 * Real.pi) * H = ∑ j ∈ Ico 1 n,
        (n / (4 * Real.pi) * (1 / (j : ℝ)) + n / (4 * Real.pi) * (1 / ((n - j : ℕ) : ℝ))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        tg_reflect n (fun j => 1 / (j : ℝ)), ← hH]
      field_simp; ring
    rw [h1, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast Nat.sub_le n 1
  have hfin : (∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) / n -
      Real.log n / (2 * Real.pi) =
      ((∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) - n / (2 * Real.pi) * H) / n +
        (H - Real.log n) / (2 * Real.pi) := by
    field_simp; ring
  rw [hfin]
  refine (abs_add_le _ _).trans ?_
  have e1 : |((∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) -
      n / (2 * Real.pi) * H) / n| ≤ 5 / 16 := by
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']; exact hsum
  have e2 : |(H - Real.log n) / (2 * Real.pi)| ≤ 1 / 6 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ (by positivity),
      abs_le]
    constructor <;> linarith
  linarith

/-! ### The value at the origin -/

section Value

variable {n : ℕ} [NeZero n]

private lemma tg_sum_zmod (f : ℕ → ℝ) :
    ∑ k : ZMod n, (if k = 0 then 0 else f k.val) = ∑ j ∈ Ico 1 n, f j := by
  have h0 : ∀ k : ZMod n, (if k = 0 then 0 else f k.val) = if k ≠ 0 then f k.val else 0 := by
    intro k; by_cases hk : k = 0 <;> simp [hk]
  simp_rw [h0]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun k => k.val) (fun j => (j : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have hk' : k ≠ 0 := (Finset.mem_filter.1 hk).2
    exact Finset.mem_Ico.2
      ⟨Nat.one_le_iff_ne_zero.2 (fun h => hk' ((ZMod.val_eq_zero k).1 h)), ZMod.val_lt k⟩
  · intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.eq_zero_of_dvd_of_lt h hj2
    omega
  · intro k _; exact ZMod.natCast_zmod_val k
  · intro j hj; exact ZMod.val_cast_of_lt (Finset.mem_Ico.1 hj).2
  · intro k _; rfl

/-- `2 - 2 cos(2πk/n) = 4 sin²(πk/n)`. -/
private lemma tgC_sin (k : ZMod n) :
    2 - 2 * tgC k = 4 * Real.sin (Real.pi * k.val / n) ^ 2 := by
  have h : tgC k = Real.cos (2 * (Real.pi * k.val / n)) := by
    unfold tgC
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
    have he : (2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (n : ℂ)) =
        ((2 * (Real.pi * k.val / n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.exp_ofReal_mul_I_re]
  rw [h, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq (Real.pi * k.val / n)
  linear_combination -4 * this

private lemma tg_sin_pos {k : ZMod n} (hk : k ≠ 0) : 0 < Real.sin (Real.pi * k.val / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hv : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).1 h))
  have hv' : (0 : ℝ) < k.val := Nat.cast_pos.2 hv
  have hlt : (k.val : ℝ) < n := Nat.cast_lt.2 (ZMod.val_lt k)
  apply Real.sin_pos_of_pos_of_lt_pi
  · have := Real.pi_pos; positivity
  · rw [div_lt_iff₀ hn]; exact mul_lt_mul_of_pos_left hlt Real.pi_pos

/-- `𝒢_n(0)` is `n⁻¹ ∑_{0<j<n} 1/(4 sin(πj/n))` up to `1`. -/
private lemma tgG_zero :
    |tgG (0 : TorusSite n) - (∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) / n| ≤ 1 := by
  have hnn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 hnn
  set S : ZMod n → ℝ := fun k => Real.sin (Real.pi * k.val / n) with hS
  set Q : ℝ := ∑ j ∈ Ico 1 n, 1 / Real.sin (Real.pi * j / n) ^ 2 with hQ
  have hQle : Q ≤ (n : ℝ) ^ 2 := tg_sum_sq hnn
  have hQ' : ∑ k : ZMod n, (if k = 0 then 0 else 1 / S k ^ 2) = Q :=
    tg_sum_zmod (fun j => 1 / Real.sin (Real.pi * j / n) ^ 2)
  -- the row `k₁ = 0`
  have hrow0 : ∑ k₂ : ZMod n, (if ((0 : ZMod n), k₂) = (0 : TorusSite n) then 0
      else tgW ((0 : ZMod n), k₂) 0 / tgSym ((0 : ZMod n), k₂)) = Q / 4 := by
    rw [← hQ', Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h0 : ((0 : ZMod n), k) = (0 : TorusSite n) ↔ k = 0 :=
      ⟨fun h => (Prod.ext_iff.1 h).2, fun h => by rw [h]; rfl⟩
    simp only [h0]
    by_cases hk : k = 0
    · simp [hk]
    · simp only [ite_eq_right hk]
      have h1 : tgW ((0 : ZMod n), k) 0 = 1 := by simp [tgW]
      have h2 : tgSym ((0 : ZMod n), k) = 4 * S k ^ 2 := by
        have := tgC_sin k
        simp only [tgSym, tgC_zero]; linear_combination this
      rw [h1, h2, div_div, mul_comm]
  -- the rows `k₁ ≠ 0`
  have hrow : ∀ k₁ : ZMod n, k₁ ≠ 0 →
      |(∑ k₂ : ZMod n, (if (k₁, k₂) = (0 : TorusSite n) then 0
        else tgW (k₁, k₂) 0 / tgSym (k₁, k₂))) - n / (4 * S k₁)| ≤
        n / 8 + 1 / (4 * S k₁ ^ 2) := by
    intro k₁ hk
    have h := tg_row (n := n) (tg_sin_pos hk)
    refine le_trans (le_of_eq ?_) h
    congr 2
    refine Finset.sum_congr rfl fun k₂ _ => ?_
    have h0 : (k₁, k₂) ≠ (0 : TorusSite n) := fun h => hk (Prod.ext_iff.1 h).1
    have h1 : tgW (k₁, k₂) 0 = 1 := by simp [tgW]
    have h2 : tgSym (k₁, k₂) = 4 * Real.sin (Real.pi * k₁.val / n) ^ 2 + (2 - 2 * tgC k₂) := by
      rw [← tgC_sin]; simp only [tgSym]; ring
    rw [ite_eq_right h0, h1, h2]
  -- sum over the rows
  set R : ZMod n → ℝ := fun k₁ => ∑ k₂ : ZMod n, (if (k₁, k₂) = (0 : TorusSite n) then 0
        else tgW (k₁, k₂) 0 / tgSym (k₁, k₂)) with hR
  have hP : ∑ k : ZMod n, (if k = 0 then 0 else 1 / (4 * S k)) =
      ∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n)) :=
    tg_sum_zmod (fun j => 1 / (4 * Real.sin (Real.pi * j / n)))
  have hdiff : ∀ k : ZMod n, |R k - n * (if k = 0 then 0 else 1 / (4 * S k))| ≤
      (if k = 0 then Q / 4 else 0) + (n / 8 + 1 / 4 * (if k = 0 then 0 else 1 / S k ^ 2)) := by
    intro k
    by_cases hk : k = 0
    · subst hk
      have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => by positivity
      have hR0 : R 0 = Q / 4 := hrow0
      simp only [ite_true, mul_zero, sub_zero, add_zero]
      rw [hR0, abs_of_nonneg (by positivity)]
      linarith
    · have h := hrow k hk
      simp only [ite_eq_right hk]
      have h1 : (n : ℝ) * (1 / (4 * S k)) = n / (4 * S k) := by ring
      have h2 : 1 / 4 * (1 / S k ^ 2) = 1 / (4 * S k ^ 2) := by rw [one_div_mul_one_div]
      rw [h1, h2, zero_add]
      exact h
  have htot : |(∑ k : ZMod n, R k) -
      n * ∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))| ≤ (n : ℝ) ^ 2 := by
    rw [← hP, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun k _ => hdiff k).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hQ']
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul]
    nlinarith
  have hG : tgG (0 : TorusSite n) = (∑ k : ZMod n, R k) / (n : ℝ) ^ 2 := by
    unfold tgG
    rw [Fintype.sum_prod_type]
  have hfin : tgG (0 : TorusSite n) -
      (∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) / n =
      ((∑ k : ZMod n, R k) - n * ∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) /
        (n : ℝ) ^ 2 := by
    rw [hG]; field_simp
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  rw [hfin, abs_div, abs_of_pos hn2, div_le_one hn2]
  exact htot

end Value

/-- Existence of the mean-zero symmetric Green function `𝒢_n` of the square lattice torus and its
value at the origin, `𝒢_n(0) = (2π)⁻¹ log n + O(1)` uniformly in `n ≥ 4`. -/
theorem torus_green_existence_and_asymp_proof :
    ∃ CG ≥ 0,
      ∀ (n : ℕ) [NeZero n], 4 ≤ n →
        ∃ T : TorusGreenData n, |T.G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG := by
  refine ⟨2, by norm_num, fun n _ hn => ⟨tgData hn, ?_⟩⟩
  have h1 := tgG_zero (n := n)
  have h2 := tg_sum_one (n := n) (by omega)
  have h3 := abs_sub_le (tgG (0 : TorusSite n))
    ((∑ j ∈ Ico 1 n, 1 / (4 * Real.sin (Real.pi * j / n))) / n) (Real.log n / (2 * Real.pi))
  change |tgG (0 : TorusSite n) - Real.log (n : ℝ) / (2 * Real.pi)| ≤ 2
  linarith

end PCMMassGap.Proofs
