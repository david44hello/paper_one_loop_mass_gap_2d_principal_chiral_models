-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStrip

/-!
# Block operators, step 1, part 0: the symbol of the bump and elementary bounds

The centered one dimensional symbol `bZ` of the block average at complex momentum, the size `rr z = |d₁|² + |d₂|²`, and the aliases.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-- The sum of the one dimensional weights. -/
noncomputable def bsum (prof : SmoothL5Profile1D) (L : ℕ) : ℝ := ∑ r ∈ Finset.range L, blockWeight1D prof L r

/-- The one dimensional centered symbol `∑ b_r cos (z (r - c_L))`. -/
noncomputable def bZ (prof : SmoothL5Profile1D) (L : ℕ) (z : ℂ) : ℂ :=
  ∑ r ∈ Finset.range L, ((blockWeight1D prof L r / bsum prof L : ℝ) : ℂ) * Complex.cos (z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ))

/-- The continuation of `|b(k)|²`. -/
noncomputable def betaZ (prof : SmoothL5Profile1D) (L : ℕ) (z : ℂ × ℂ) : ℂ := bZ prof L z.1 ^ 2 * bZ prof L z.2 ^ 2

/-- `|exp (i z) - 1|`. -/
noncomputable def dZ (z : ℂ) : ℝ := ‖Complex.exp (Complex.I * z) - 1‖

/-- `|d₁|² + |d₂|²` at a complex momentum. -/
noncomputable def rr (z : ℂ × ℂ) : ℝ := dZ z.1 ^ 2 + dZ z.2 ^ 2

/-- The continuation of the symbol of `-Δ`. -/
noncomputable def lapZ (z : ℂ × ℂ) : ℂ := (2 - 2 * Complex.cos z.1) + (2 - 2 * Complex.cos z.2)

/-- The indices of the aliases. -/
def box (L : ℕ) : Finset (ℕ × ℕ) := Finset.range L ×ˢ Finset.range L

/-- The alias `(z + 2 π l) / L`. -/
noncomputable def ali (L : ℕ) (z : ℂ × ℂ) (l : ℕ × ℕ) : ℂ × ℂ := ((z.1 + 2 * Real.pi * l.1) / L, (z.2 + 2 * Real.pi * l.2) / L)

variable {prof : SmoothL5Profile1D} {L : ℕ}

/-! ### Elementary bounds of `|exp (i z) - 1|` -/

lemma dZ_nonneg (z : ℂ) : 0 ≤ dZ z := norm_nonneg _
lemma rr_nonneg (z : ℂ × ℂ) : 0 ≤ rr z := by unfold rr; positivity

lemma dZ_sq (z : ℂ) : dZ z ^ 2 = (1 - Real.exp (-z.im)) ^ 2 + 2 * Real.exp (-z.im) * (1 - Real.cos z.re) := by
  have h1 : Complex.exp (Complex.I * z) = ((Real.exp (-z.im) * Real.cos z.re : ℝ) : ℂ) + ((Real.exp (-z.im) * Real.sin z.re : ℝ) : ℂ) * Complex.I := by
    rw [show Complex.I * z = ((-z.im : ℝ) : ℂ) + (z.re : ℂ) * Complex.I by
      apply Complex.ext <;> simp, Complex.exp_add, Complex.exp_mul_I]
    push_cast; ring
  rw [dZ, ← Complex.normSq_eq_norm_sq, h1, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
    sub_self, add_zero, Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im, sub_zero]
  have h2 := Real.sin_sq_add_cos_sq z.re
  linear_combination Real.exp (-z.im) ^ 2 * h2

lemma dZ_ofReal (t : ℝ) : dZ (t : ℂ) ^ 2 = 2 - 2 * Real.cos t := by
  rw [dZ_sq]; simp; ring

lemma rr_ofReal (p : ℝ × ℝ) : rr ((p.1 : ℂ), (p.2 : ℂ)) = lapR p := by
  rw [rr, dZ_ofReal, dZ_ofReal, lapR]

lemma lapZ_ofReal (p : ℝ × ℝ) : lapZ ((p.1 : ℂ), (p.2 : ℂ)) = lapR p := by
  simp only [lapZ, lapR]; push_cast; ring

lemma two_sub_cos (z : ℂ) : 2 - 2 * Complex.cos z = -Complex.exp (-(Complex.I * z)) * (Complex.exp (Complex.I * z) - 1) ^ 2 := by
  have h1 : Complex.exp (-(Complex.I * z)) * Complex.exp (Complex.I * z) = 1 := by rw [← Complex.exp_add]; simp
  have h2 : 2 * Complex.cos z = Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z)) := by
    rw [Complex.cos]; ring_nf
  rw [h2]
  linear_combination (Complex.exp (Complex.I * z) - 2) * h1

lemma norm_two_sub_cos (z : ℂ) : ‖2 - 2 * Complex.cos z‖ = Real.exp z.im * dZ z ^ 2 := by
  rw [two_sub_cos, norm_mul, norm_neg, norm_pow, Complex.norm_exp]
  congr 2; simp

lemma exp_le_three {t : ℝ} (ht : t ≤ 1) : Real.exp t ≤ 3 :=
  (Real.exp_le_exp.2 ht).trans (by linarith [Real.exp_one_lt_d9])

lemma norm_lapZ_le {z : ℂ × ℂ} (h1 : z.1.im ≤ 1) (h2 : z.2.im ≤ 1) : ‖lapZ z‖ ≤ 3 * rr z := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_two_sub_cos, norm_two_sub_cos, rr, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_three h1) (by positivity))
    (mul_le_mul_of_nonneg_right (exp_le_three h2) (by positivity))

/-- Upper bound by the modulus. -/
lemma dZ_le (z : ℂ) (h : |z.im| ≤ 1) : dZ z ≤ 4 * ‖z‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · have h1 : ‖Complex.I * z‖ ≤ 1 := by simpa using hz
    have h2 := Complex.norm_exp_sub_one_le h1
    rw [norm_mul, Complex.norm_I, one_mul] at h2
    unfold dZ; linarith [norm_nonneg z]
  · have h1 : dZ z ≤ Real.exp (-z.im) + 1 := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_exp, norm_one]; simp
    have h2 := exp_le_three (t := -z.im) (by linarith [neg_abs_le z.im])
    push Not at hz; linarith

lemma dZ_le_four (z : ℂ) (h : |z.im| ≤ 1) : dZ z ≤ 4 := by
  have h1 : dZ z ≤ Real.exp (-z.im) + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]; simp
  linarith [exp_le_three (t := -z.im) (by linarith [neg_abs_le z.im])]

lemma rr_le (z : ℂ × ℂ) (h1 : |z.1.im| ≤ 1) (h2 : |z.2.im| ≤ 1) : rr z ≤ 32 := by
  have h3 := dZ_le_four z.1 h1
  have h4 := dZ_le_four z.2 h2
  have := dZ_nonneg z.1
  have := dZ_nonneg z.2
  unfold rr; nlinarith

/-- The square of the modulus of both coordinates. -/
noncomputable def ns (z : ℂ × ℂ) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

lemma ns_nonneg (z : ℂ × ℂ) : 0 ≤ ns z := by unfold ns; positivity

lemma rr_le_ns (z : ℂ × ℂ) (h1 : |z.1.im| ≤ 1) (h2 : |z.2.im| ≤ 1) : rr z ≤ 16 * ns z := by
  have h3 := pow_le_pow_left₀ (dZ_nonneg _) (dZ_le z.1 h1) 2
  have h4 := pow_le_pow_left₀ (dZ_nonneg _) (dZ_le z.2 h2) 2
  unfold rr ns; nlinarith

lemma one_sub_exp_sq {y : ℝ} (h : |y| ≤ 1) : y ^ 2 / 9 ≤ (1 - Real.exp (-y)) ^ 2 := by
  have h1 : |y| / 3 ≤ |1 - Real.exp (-y)| := by
    rcases abs_cases y with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at h ⊢
      have h4 : y * Real.exp (-y) ≤ 1 - Real.exp (-y) := by
        have h5 := Real.add_one_le_exp y
        have h6 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (-y)]
      have h7 : 1 / 3 ≤ Real.exp (-y) := by
        have h8 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
        have h9 := exp_le_three h
        nlinarith [Real.exp_pos (-y)]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    · rw [h2] at h ⊢
      have h4 := Real.add_one_le_exp (-y)
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [sq_abs, div_pow, sq_abs] at h2
  linarith

/-- Lower bound on a neighborhood of the fundamental cell. -/
lemma norm_sq_le_dZ (z : ℂ) (h : |z.im| ≤ 1) (h' : |z.re| ≤ Real.pi + 1 / 2) : ‖z‖ ^ 2 ≤ 25 * dZ z ^ 2 := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have h1 : z.re ^ 2 ≤ 14 * (1 - Real.cos z.re) := by
    by_cases h2 : |z.re| ≤ Real.pi
    · have h3 := Real.cos_le_one_sub_mul_cos_sq h2
      have h4 : 1 / 14 ≤ 2 / Real.pi ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      nlinarith [sq_nonneg z.re]
    · push Not at h2
      have h3 : Real.cos z.re = Real.cos (2 * Real.pi - |z.re|) := by rw [Real.cos_two_pi_sub, Real.cos_abs]
      have h5 : 0 ≤ 2 * Real.pi - |z.re| := by linarith
      have h4 := Real.cos_le_one_sub_mul_cos_sq (x := 2 * Real.pi - |z.re|) (by rw [abs_of_nonneg h5]; linarith)
      have h6 : (5 / 2) ^ 2 ≤ (2 * Real.pi - |z.re|) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      have h7 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
      have h8 : z.re ^ 2 ≤ 14 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
      rw [h3]
      nlinarith
  have h2 := one_sub_exp_sq h
  have h3 : 1 / 3 ≤ Real.exp (-z.im) := by
    have h8 : Real.exp z.im * Real.exp (-z.im) = 1 := by rw [← Real.exp_add]; simp
    have h9 := exp_le_three (t := z.im) ((le_abs_self _).trans h)
    nlinarith [Real.exp_pos (-z.im)]
  have h4 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h5 : 0 ≤ 1 - Real.cos z.re := by linarith [Real.cos_le_one z.re]
  rw [h4, dZ_sq]
  nlinarith [mul_le_mul_of_nonneg_right h3 h5]

lemma ns_le_rr (z : ℂ × ℂ) (h1 : |z.1.im| ≤ 1) (h2 : |z.2.im| ≤ 1) (h3 : |z.1.re| ≤ Real.pi + 1 / 2) (h4 : |z.2.re| ≤ Real.pi + 1 / 2) :
    ns z ≤ 25 * rr z := by
  have := norm_sq_le_dZ z.1 h1 h3
  have := norm_sq_le_dZ z.2 h2 h4
  unfold ns rr; linarith

/-- A nonzero alias stays away from the zero of the symbol. -/
lemma dZ_alias (hL : 1 ≤ L) {z : ℂ} (h : |z.im| ≤ 1) (h' : |z.re| ≤ Real.pi + 1 / 2) {j : ℕ} (hj : 1 ≤ j) (hjL : j < L) :
    1 / (2 * (L : ℝ) ^ 2) ≤ dZ ((z + 2 * Real.pi * j) / L) ^ 2 := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hre : ((z + 2 * Real.pi * j) / L).re = (z.re + 2 * Real.pi * j) / L := by
    rw [show (z + 2 * Real.pi * j) / L = (z + ((2 * Real.pi * j : ℝ) : ℂ)) / ((L : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    simp
  have him : ((z + 2 * Real.pi * j) / L).im = z.im / L := by
    rw [show (z + 2 * Real.pi * j) / L = (z + ((2 * Real.pi * j : ℝ) : ℂ)) / ((L : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
    simp
  rw [dZ_sq, hre, him]
  set x : ℝ := (z.re + 2 * Real.pi * j) / L
  set a : ℝ := (5 / 2) / L
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj2 : (j : ℝ) + 1 ≤ L := by exact_mod_cast hjL
  obtain ⟨h3, h4⟩ := abs_le.1 h'
  have hx1 : a ≤ x := div_le_div_of_nonneg_right (by nlinarith) hL0.le
  have hx2 : x ≤ 2 * Real.pi - a := by
    rw [show 2 * Real.pi - a = (2 * Real.pi * L - 5 / 2) / L by simp only [a]; field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) hL0.le
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ Real.pi := by
    have : a ≤ 5 / 2 := div_le_self (by norm_num) hL1
    linarith
  have h5 : Real.cos x ≤ Real.cos a := by
    by_cases hx : x ≤ Real.pi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi ha0.le hx hx1
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi ha0.le (by linarith) (by linarith)
  have h6 := Real.cos_le_one_sub_mul_cos_sq (x := a) (by rwa [abs_of_pos ha0])
  have h7 : 1 / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have h8 : a ^ 2 = (25 / 4) * (1 / (L : ℝ) ^ 2) := by simp only [a]; field_simp; norm_num
  have h9 : (5 / 4) * (1 / (L : ℝ) ^ 2) ≤ 1 - Real.cos x := by nlinarith [sq_nonneg a]
  have h10 : 1 / 3 ≤ Real.exp (-(z.im / L)) := by
    have h11 : Real.exp (z.im / L) * Real.exp (-(z.im / L)) = 1 := by rw [← Real.exp_add]; simp
    have h12 : z.im / L ≤ 1 := by
      rw [div_le_one hL0]; exact ((le_abs_self _).trans h).trans hL1
    have h13 := exp_le_three h12
    nlinarith [Real.exp_pos (-(z.im / L))]
  have h11 : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  have h12 : 1 / (2 * (L : ℝ) ^ 2) = 1 / 2 * (1 / (L : ℝ) ^ 2) := by field_simp
  rw [h12]
  nlinarith [sq_nonneg (1 - Real.exp (-(z.im / L))), mul_le_mul h10 h9 (by positivity) (Real.exp_pos _).le]

lemma rr_alias (hL : 1 ≤ L) {z : ℂ × ℂ} (h1 : |z.1.im| ≤ 1) (h2 : |z.2.im| ≤ 1) (h3 : |z.1.re| ≤ Real.pi + 1 / 2)
    (h4 : |z.2.re| ≤ Real.pi + 1 / 2) {l : ℕ × ℕ} (hl : l ∈ box L) (hl0 : l ≠ (0, 0)) : 1 / (2 * (L : ℝ) ^ 2) ≤ rr (ali L z l) := by
  simp only [box, Finset.mem_product, Finset.mem_range] at hl
  by_cases h5 : l.1 = 0
  · have h6 : l.2 ≠ 0 := fun h => hl0 (Prod.ext h5 h)
    have := dZ_alias hL h2 h4 (Nat.one_le_iff_ne_zero.2 h6) hl.2
    have := sq_nonneg (dZ (ali L z l).1)
    unfold rr; simp only [ali] at *; linarith
  · have := dZ_alias hL h1 h3 (Nat.one_le_iff_ne_zero.2 h5) hl.1
    have := sq_nonneg (dZ (ali L z l).2)
    unfold rr; simp only [ali] at *; linarith

/-! ### The weights -/

lemma wt_nonneg (r : ℕ) : 0 ≤ blockWeight1D prof L r := prof.nonneg _

lemma wt_support {r : ℕ} (hL : 1 ≤ L) (h : blockWeight1D prof L r ≠ 0) : |(r : ℝ) - blockCenterOffset L| ≤ L / 5 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  by_contra h1
  push Not at h1
  refine h (prof.vanish_outside _ ?_)
  rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]; linarith

/-- The sum of the weights is of order `L`. -/
lemma bsum_lower (prof : SmoothL5Profile1D) : ∃ c > 0, ∀ L : ℕ, 10 ≤ L → c * L ≤ bsum prof L := by
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (s := Set.Icc (-(1 / 10 : ℝ)) (1 / 10)) ⟨0, by norm_num, by norm_num⟩
    prof.smooth.continuous.continuousOn
  have hpos : 0 < prof.φ t0 := prof.pos_inside t0 (abs_le.2 ht0)
  refine ⟨prof.φ t0 / 20, by positivity, fun L hL => ?_⟩
  have hL0 : (10 : ℝ) ≤ L := by exact_mod_cast hL
  set k : ℕ := L / 10 with hk
  have hk1 : (k : ℝ) ≤ L / 10 := Nat.cast_div_le
  have hk2 : (L : ℝ) / 20 ≤ k := by
    have h1 : L < 10 * (k + 1) := by omega
    have h2 : (L : ℝ) < 10 * (k + 1) := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    linarith
  set a : ℝ := blockCenterOffset L - L / 10 with ha
  have ha0 : 0 ≤ a := by rw [ha, blockCenterOffset]; linarith
  have hmem : ∀ j < k, |((⌈a⌉₊ + j : ℕ) : ℝ) - blockCenterOffset L| ≤ L / 10 := fun j hj => by
    have h1 := Nat.le_ceil a
    have h2 := Nat.ceil_lt_add_one ha0
    have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    push_cast
    rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hinj : Set.InjOn (fun j => ⌈a⌉₊ + j) (Finset.range k : Set ℕ) := fun x _ y _ h => by simpa using h
  have hsub : (Finset.range k).image (fun j => ⌈a⌉₊ + j) ⊆ Finset.range L := fun r hr => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    have h1 := (abs_le.1 (hmem j (Finset.mem_range.1 hj))).2
    rw [Finset.mem_range]
    have h2 : ((⌈a⌉₊ + j : ℕ) : ℝ) < L := by
      have h3 : blockCenterOffset L = ((L : ℝ) - 1) / 2 := rfl
      linarith
    exact_mod_cast h2
  calc prof.φ t0 / 20 * L = L / 20 * prof.φ t0 := by ring
    _ ≤ k * prof.φ t0 := mul_le_mul_of_nonneg_right hk2 hpos.le
    _ = ∑ _j ∈ Finset.range k, prof.φ t0 := by simp
    _ ≤ ∑ j ∈ Finset.range k, blockWeight1D prof L (⌈a⌉₊ + j) := Finset.sum_le_sum fun j hj => by
        refine hmin ?_
        have h1 := hmem j (Finset.mem_range.1 hj)
        have hL' : (0 : ℝ) < L := by linarith
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hL', div_le_iff₀ hL']; linarith
    _ = ∑ r ∈ (Finset.range k).image (fun j => ⌈a⌉₊ + j), blockWeight1D prof L r := (Finset.sum_image hinj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => wt_nonneg _

lemma bsum_pos (hL : 10 ≤ L) : 0 < bsum prof L := by
  obtain ⟨c, hc, h⟩ := bsum_lower prof
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  exact (mul_pos hc hL0).trans_le (h L hL)

/-- The normalized weights. -/
noncomputable def nw (prof : SmoothL5Profile1D) (L r : ℕ) : ℝ := blockWeight1D prof L r / bsum prof L

lemma nw_nonneg (hL : 10 ≤ L) (r : ℕ) : 0 ≤ nw prof L r := div_nonneg (wt_nonneg r) (bsum_pos hL).le

lemma nw_sum (hL : 10 ≤ L) : ∑ r ∈ Finset.range L, nw prof L r = 1 := by
  simp only [nw]; rw [← Finset.sum_div]; exact div_self (bsum_pos hL).ne'

/-- The normalized weights are of order `1 / L`. -/
lemma nw_le (prof : SmoothL5Profile1D) : ∃ C ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ r, nw prof L r ≤ C / L := by
  obtain ⟨c, hc, h⟩ := bsum_lower prof
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, prof.φ t ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (-1 : ℝ) 1) prof.smooth.continuous.continuousOn
    refine ⟨M, fun t => ?_⟩
    by_cases ht : |t| ≤ 1
    · exact (le_abs_self _).trans (hM t (abs_le.1 ht))
    · push Not at ht
      rw [prof.vanish_outside t (by linarith)]
      exact (norm_nonneg _).trans (hM 0 ⟨by norm_num, by norm_num⟩)
  have hM0 : 0 ≤ M := (prof.nonneg 0).trans (hM 0)
  refine ⟨M / c, by positivity, fun L hL r => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [nw, div_div]
  exact div_le_div₀ hM0 (hM _) (by positivity) (h L hL)

lemma nw_support {r : ℕ} (hL : 1 ≤ L) (h : nw prof L r ≠ 0) : |(r : ℝ) - blockCenterOffset L| ≤ L / 5 :=
  wt_support hL fun h1 => h (by rw [nw, h1, zero_div])

lemma nw_reflect {r : ℕ} (hr : r < L) : nw prof L (L - 1 - r) = nw prof L r := by
  rw [nw, nw]; congr 1
  rw [blockWeight1D, blockWeight1D, ← prof.even]; congr 1
  have : ((L - 1 - r : ℕ) : ℝ) = L - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this, blockCenterOffset]; ring

/-! ### The symbol of the bump -/

lemma bZ_eq (z : ℂ) : bZ prof L z = ∑ r ∈ Finset.range L, (nw prof L r : ℂ) * Complex.cos (z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ)) := rfl

lemma bZ_eq_exp (z : ℂ) : bZ prof L z =
    ∑ r ∈ Finset.range L, (nw prof L r : ℂ) * Complex.exp (Complex.I * z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ)) := by
  set E : ℂ := ∑ r ∈ Finset.range L, (nw prof L r : ℂ) * Complex.exp (Complex.I * z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ)) with hE
  have h1 : E = ∑ r ∈ Finset.range L, (nw prof L r : ℂ) * Complex.exp (-(Complex.I * z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ))) := by
    rw [hE, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := Finset.mem_range.1 hr
    rw [nw_reflect hr']; congr 2
    have : ((L - 1 - r : ℕ) : ℝ) = L - 1 - r := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
    rw [this, blockCenterOffset]; push_cast; ring
  have h2 : bZ prof L z = (E + E) / 2 := by
    nth_rewrite 2 [h1]
    rw [hE, bZ_eq, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.cos, ← mul_add, mul_div_assoc]; congr 3 <;> congr 1 <;> ring
  rw [h2]; ring

lemma bZ_neg (z : ℂ) : bZ prof L (-z) = bZ prof L z := by
  simp only [bZ_eq, neg_mul, Complex.cos_neg]

lemma bZ_conj (z : ℂ) : bZ prof L ((starRingEnd ℂ) z) = (starRingEnd ℂ) (bZ prof L z) := by
  simp only [bZ_eq, map_sum, map_mul, Complex.conj_ofReal, ← Complex.cos_conj]

lemma bZ_differentiable : Differentiable ℂ (bZ prof L) := by
  unfold bZ; fun_prop

lemma bZ_periodic_sq (z : ℂ) : bZ prof L (z + 2 * Real.pi) ^ 2 = bZ prof L z ^ 2 := by
  have h1 : bZ prof L (z + 2 * Real.pi) = Complex.exp (-(Complex.I * (2 * Real.pi) * blockCenterOffset L)) * bZ prof L z := by
    rw [bZ_eq_exp, bZ_eq_exp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2 : Complex.exp (Complex.I * (2 * Real.pi) * r) = 1 := by
      rw [Complex.exp_eq_one_iff]; exact ⟨r, by push_cast; ring⟩
    rw [show Complex.I * (z + 2 * Real.pi) * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ) =
      Complex.I * z * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ) + Complex.I * (2 * Real.pi) * r + -(Complex.I * (2 * Real.pi) * blockCenterOffset L) by
        push_cast; ring, Complex.exp_add, Complex.exp_add, h2]
    ring
  have h3 : Complex.exp (-(Complex.I * (2 * Real.pi) * blockCenterOffset L)) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨-(L - 1), ?_⟩
    rw [blockCenterOffset]; push_cast; ring
  rw [h1, mul_pow, h3, one_mul]

lemma bZ_zero (hL : 10 ≤ L) : bZ prof L 0 = 1 := by
  rw [bZ_eq]
  simp only [zero_mul, Complex.cos_zero, mul_one]
  rw [← Complex.ofReal_sum, nw_sum hL, Complex.ofReal_one]

/-- The symbol is close to one near zero. -/
lemma bZ_near (hL : 10 ≤ L) {z : ℂ} (hz : ‖z‖ ≤ 5) : ‖bZ prof L (z / L) - 1‖ ≤ ‖z‖ ^ 2 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have h1 : bZ prof L (z / L) - 1 = ∑ r ∈ Finset.range L, (nw prof L r : ℂ) *
      (Complex.cos (z / L * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ)) - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [← Complex.ofReal_sum, nw_sum hL, Complex.ofReal_one]; rfl
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ r ∈ Finset.range L, nw prof L r * ‖z‖ ^ 2 := Finset.sum_le_sum fun r _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nw_nonneg hL r)]
        by_cases h0 : nw prof L r = 0
        · rw [h0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (nw_nonneg hL r)
        have h2 := nw_support (by omega) h0
        set u : ℂ := z / L * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ) with hu
        have h3 : ‖u‖ ≤ ‖z‖ / 5 := by
          rw [hu, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, div_mul_eq_mul_div, div_le_iff₀ hL0]
          nlinarith [norm_nonneg z]
        have h4 : ‖u‖ ≤ 1 := by linarith
        have h5 : Complex.cos u - 1 = ((Complex.exp (u * Complex.I) - 1 - u * Complex.I) + (Complex.exp (-u * Complex.I) - 1 - -u * Complex.I)) / 2 := by
          rw [Complex.cos]; ring
        have h6 := Complex.norm_exp_sub_one_sub_id_le (x := u * Complex.I) (by simpa using h4)
        have h7 := Complex.norm_exp_sub_one_sub_id_le (x := -u * Complex.I) (by simpa using h4)
        simp only [norm_mul, Complex.norm_I, mul_one, norm_neg] at h6 h7
        rw [h5, norm_div]
        have h8 := norm_add_le (Complex.exp (u * Complex.I) - 1 - u * Complex.I) (Complex.exp (-u * Complex.I) - 1 - -u * Complex.I)
        have h9 : ‖u‖ ^ 2 ≤ (‖z‖ / 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        have h10 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h10, div_le_iff₀ (by norm_num)]
        nlinarith [sq_nonneg ‖z‖]
    _ = ‖z‖ ^ 2 := by rw [← Finset.sum_mul, nw_sum hL, one_mul]

/-- Real momenta of the fundamental cell: the symbol is real and at least one half. -/
lemma bZ_real_lower (hL : 10 ≤ L) {t : ℝ} (ht : |t| ≤ Real.pi + 1 / 2) : ∃ v : ℝ, bZ prof L ((t : ℂ) / L) = v ∧ 1 / 2 ≤ v ∧ v ≤ 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  refine ⟨∑ r ∈ Finset.range L, nw prof L r * Real.cos (t / L * ((r : ℝ) - blockCenterOffset L)), ?_, ?_, ?_⟩
  · rw [bZ_eq]; push_cast; rfl
  · calc (1 : ℝ) / 2 = ∑ r ∈ Finset.range L, nw prof L r * (1 / 2) := by rw [← Finset.sum_mul, nw_sum hL, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun r _ => by
        by_cases h0 : nw prof L r = 0
        · rw [h0, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (nw_nonneg hL r)
        have h2 := nw_support (by omega) h0
        have h3 : |t / L * ((r : ℝ) - blockCenterOffset L)| ≤ 1 := by
          rw [abs_mul, abs_div, abs_of_pos hL0, div_mul_eq_mul_div, div_le_one hL0]
          have hpi := Real.pi_lt_d2
          nlinarith [abs_nonneg t, abs_nonneg ((r : ℝ) - blockCenterOffset L)]
        have h4 := Real.one_sub_sq_div_two_le_cos (x := t / L * ((r : ℝ) - blockCenterOffset L))
        have h5 := (sq_le_one_iff_abs_le_one _).2 h3
        linarith
  · calc _ ≤ ∑ r ∈ Finset.range L, nw prof L r * 1 := Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (Real.cos_le_one _) (nw_nonneg hL r)
      _ = 1 := by rw [← Finset.sum_mul, nw_sum hL, one_mul]

/-- Parseval for a finite cyclic group. -/
lemma parseval_range (hL : L ≠ 0) (v : ℕ → ℂ) :
    ∑ j ∈ Finset.range L, ‖∑ r ∈ Finset.range L, v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ))‖ ^ 2 =
      L * ∑ r ∈ Finset.range L, ‖v r‖ ^ 2 := by
  have h1 : ∀ a : ℂ, ((‖a‖ ^ 2 : ℝ) : ℂ) = a * (starRingEnd ℂ) a := fun a => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ((∑ j ∈ Finset.range L, ‖∑ r ∈ Finset.range L, v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ((L * ∑ r ∈ Finset.range L, ‖v r‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [h1, map_sum, Finset.sum_mul_sum]
    have h3 : ∀ (j r s : ℕ), v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ)) *
        (starRingEnd ℂ) (v s * Complex.exp (Complex.I * ((2 * Real.pi * j / L * s : ℝ) : ℂ))) =
        v r * (starRingEnd ℂ) (v s) * Complex.exp (Complex.I * ((2 * Real.pi * j / L * ((r : ℤ) - (s : ℤ) : ℤ) : ℝ) : ℂ)) := fun j r s => by
      rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [show v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ)) * ((starRingEnd ℂ) (v s) *
        Complex.exp (-Complex.I * ((2 * Real.pi * j / L * s : ℝ) : ℂ))) = v r * (starRingEnd ℂ) (v s) *
        (Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ)) * Complex.exp (-Complex.I * ((2 * Real.pi * j / L * s : ℝ) : ℂ))) by ring,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    simp only [h3]
    rw [Finset.sum_comm]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.sum_comm]
    have h4 : ∀ s ∈ Finset.range L, ∑ j ∈ Finset.range L, v r * (starRingEnd ℂ) (v s) *
        Complex.exp (Complex.I * ((2 * Real.pi * j / L * ((r : ℤ) - (s : ℤ) : ℤ) : ℝ) : ℂ)) = if s = r then (L : ℂ) * (v r * (starRingEnd ℂ) (v r)) else 0 :=
      fun s hs => by
        rw [← Finset.mul_sum, sum_root hL]
        by_cases hrs : s = r
        · subst hrs; simp; ring
        · rw [ite_eq_right hrs, ite_eq_right, mul_zero]
          intro hd
          have hr' := Finset.mem_range.1 hr
          have hs' := Finset.mem_range.1 hs
          have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
          omega
    have h5 := Finset.sum_congr rfl h4
    push_cast at h5
    rw [h5, Finset.sum_ite_eq' (Finset.range L) r, ite_eq_left hr, ← h1]
    push_cast; ring
  exact_mod_cast h2

/-- The sum of `|b|²` over the aliases is bounded, also at complex momentum. -/
lemma sum_bZ_alias (prof : SmoothL5Profile1D) : ∃ A ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ z : ℂ, |z.im| ≤ 1 →
    ∑ j ∈ Finset.range L, ‖bZ prof L ((z + 2 * Real.pi * j) / L)‖ ^ 2 ≤ A := by
  obtain ⟨C, hC, hw⟩ := nw_le prof
  refine ⟨(3 * C) ^ 2, by positivity, fun L hL z hz => ?_⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL1 : (L : ℂ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  let v : ℕ → ℂ := fun r => (nw prof L r : ℂ) * Complex.exp (Complex.I * (z / L) * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ))
  have h1 : ∀ j : ℕ, ‖bZ prof L ((z + 2 * Real.pi * j) / L)‖ =
      ‖∑ r ∈ Finset.range L, v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ))‖ := fun j => by
    have h2 : bZ prof L ((z + 2 * Real.pi * j) / L) = Complex.exp (Complex.I * ((-(2 * Real.pi * j / L * blockCenterOffset L) : ℝ) : ℂ)) *
        ∑ r ∈ Finset.range L, v r * Complex.exp (Complex.I * ((2 * Real.pi * j / L * r : ℝ) : ℂ)) := by
      rw [bZ_eq_exp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [v]
      rw [mul_assoc (nw prof L r : ℂ), mul_left_comm, ← Complex.exp_add, ← Complex.exp_add]
      congr 2; push_cast; field_simp; ring
    rw [h2, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp only [h1]
  rw [parseval_range (by omega) v]
  have h3 : ∀ r ∈ Finset.range L, ‖v r‖ ^ 2 ≤ (3 * C / L) ^ 2 := fun r _ => by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    by_cases h0 : nw prof L r = 0
    · simp only [v, h0]; simp; positivity
    simp only [v]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (nw_nonneg hL r), Complex.norm_exp]
    have h4 : (Complex.I * (z / L) * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ)).re = -(z.im / L * ((r : ℝ) - blockCenterOffset L)) := by
      rw [show Complex.I * (z / L) * (((r : ℝ) - blockCenterOffset L : ℝ) : ℂ) =
        Complex.I * z * ((((r : ℝ) - blockCenterOffset L) / L : ℝ) : ℂ) by push_cast; ring, Complex.re_mul_ofReal]
      simp; ring
    have h5 : -(z.im / L * ((r : ℝ) - blockCenterOffset L)) ≤ 1 := by
      have h6 := nw_support (by omega) h0
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, abs_div, abs_of_pos hL0, div_mul_eq_mul_div, div_le_one hL0]
      nlinarith [abs_nonneg z.im, abs_nonneg ((r : ℝ) - blockCenterOffset L)]
    rw [h4]
    calc nw prof L r * Real.exp _ ≤ C / L * 3 := mul_le_mul (hw L hL r) (exp_le_three h5) (Real.exp_pos _).le (by positivity)
      _ = _ := by ring
  calc _ ≤ (L : ℝ) * ∑ _r ∈ Finset.range L, (3 * C / (L : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum h3) hL0.le
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp

lemma sum_betaZ_alias (prof : SmoothL5Profile1D) : ∃ A ≥ 0, ∀ L : ℕ, 10 ≤ L → ∀ z : ℂ × ℂ, |z.1.im| ≤ 1 → |z.2.im| ≤ 1 →
    ∑ l ∈ box L, ‖betaZ prof L (ali L z l)‖ ≤ A := by
  obtain ⟨A, hA, h⟩ := sum_bZ_alias prof
  refine ⟨A * A, by positivity, fun L hL z h1 h2 => ?_⟩
  have h3 : ∑ l ∈ box L, ‖betaZ prof L (ali L z l)‖ = (∑ j ∈ Finset.range L, ‖bZ prof L ((z.1 + 2 * Real.pi * j) / L)‖ ^ 2) *
      ∑ j ∈ Finset.range L, ‖bZ prof L ((z.2 + 2 * Real.pi * j) / L)‖ ^ 2 := by
    rw [box, Finset.sum_product, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [betaZ, ali, norm_mul, norm_pow]
  rw [h3]
  exact mul_le_mul (h L hL _ h1) (h L hL _ h2) (Finset.sum_nonneg fun _ _ => by positivity) hA

end BKer

end PCMMassGap
