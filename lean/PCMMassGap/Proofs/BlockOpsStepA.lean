-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.BlockOpsStepDef

/-!
# Block operators, step 1b: estimates of one step on the fundamental cell

For `|Re z_i| ≤ π + 1/2` and `|Im z_i| ≤ 1/10`: the nonprincipal aliases are bounded, the denominator `F` is bounded by an absolute constant, and it
is at least `1/16` at real momenta. The Cauchy estimate then gives `|F| ≥ 1/32` on a strip whose width is an absolute constant.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Filter

namespace BKer

/-! ### Lipschitz bounds in the imaginary direction -/

lemma lip_im {g : ℂ → ℂ} {B R : ℝ} (hR : 0 < R) (x y : ℝ) (hy : |y| ≤ R)
    (hd : ∀ t : ℂ, |t.re - x| ≤ R → |t.im| ≤ 2 * R → DifferentiableAt ℂ g t)
    (hB : ∀ t : ℂ, |t.re - x| ≤ R → |t.im| ≤ 2 * R → ‖g t‖ ≤ B) : ‖g (x + y * Complex.I) - g x‖ ≤ B / R * |y| := by
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, |((x : ℂ) + t * (y * Complex.I)).re - x| ≤ 0 ∧ |((x : ℂ) + t * (y * Complex.I)).im| ≤ R := fun t ht => by
    constructor
    · simp
    · have : ((x : ℂ) + t * (y * Complex.I)).im = t * y := by simp
      rw [this, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hy
  have hder : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => g ((x : ℂ) + t * (y * Complex.I)))
      (deriv g ((x : ℂ) + t * (y * Complex.I)) * (y * Complex.I)) (Set.Icc (0 : ℝ) 1) t := fun t ht => by
    have h1 := (hd _ ((key t ht).1.trans hR.le) ((key t ht).2.trans (by linarith))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℂ => (x : ℂ) + s * (y * Complex.I)) (y * Complex.I) (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const (y * Complex.I)).const_add (x : ℂ)
    exact (h1.comp (t : ℂ) h2).comp_ofReal.hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖deriv g ((x : ℂ) + t * (y * Complex.I)) * (y * Complex.I)‖ ≤ B / R * |y| := fun t ht => by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    set c : ℂ := (x : ℂ) + t * (y * Complex.I) with hc
    have hin : ∀ s ∈ Metric.closedBall c R, |s.re - x| ≤ R ∧ |s.im| ≤ 2 * R := fun s hs => by
      have h1 : ‖s - c‖ ≤ R := by simpa [dist_eq_norm] using hs
      have h2 := (Complex.abs_re_le_norm (s - c)).trans h1
      have h3 := (Complex.abs_im_le_norm (s - c)).trans h1
      rw [Complex.sub_re] at h2
      rw [Complex.sub_im] at h3
      have h4 : c.re = x := by simp [hc]
      rw [h4] at h2
      refine ⟨h2, ?_⟩
      have h5 := (key t ht').2
      calc |s.im| = |s.im - c.im + c.im| := by ring_nf
        _ ≤ |s.im - c.im| + |c.im| := abs_add_le _ _
        _ ≤ 2 * R := by linarith
    have hdc : DiffContOnCl ℂ g (Metric.ball c R) := by
      refine DifferentiableOn.diffContOnCl fun s hs => ?_
      have := hin s (Metric.closure_ball_subset_closedBall hs)
      exact (hd s this.1 this.2).differentiableWithinAt
    have h6 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc fun s hs =>
      hB s (hin s (Metric.sphere_subset_closedBall hs)).1 (hin s (Metric.sphere_subset_closedBall hs)).2
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h6 (abs_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hder hbd
  simpa using h

lemma lip_im2 {G : ℂ × ℂ → ℂ} {B R : ℝ} (hR : 0 < R) (z : ℂ × ℂ) (h1 : |z.1.im| ≤ R) (h2 : |z.2.im| ≤ R)
    (h : ∀ t : ℂ × ℂ, |t.1.re - z.1.re| ≤ R → |t.2.re - z.2.re| ≤ R → |t.1.im| ≤ 2 * R → |t.2.im| ≤ 2 * R →
      DifferentiableAt ℂ G t ∧ ‖G t‖ ≤ B) :
    ‖G z - G ((z.1.re : ℂ), (z.2.re : ℂ))‖ ≤ B / R * (|z.1.im| + |z.2.im|) := by
  have e1 : z = ((z.1.re : ℂ) + z.1.im * Complex.I, z.2) := Prod.ext (Complex.re_add_im z.1).symm rfl
  have a1 := lip_im (g := fun t => G (t, z.2)) hR z.1.re z.1.im h1
    (fun t ht1 ht2 => by
      have := (h (t, z.2) ht1 (by simpa using hR.le) ht2 (h2.trans (by linarith))).1
      exact this.comp t (by fun_prop))
    (fun t ht1 ht2 => (h (t, z.2) ht1 (by simpa using hR.le) ht2 (h2.trans (by linarith))).2)
  have a2 := lip_im (g := fun t => G ((z.1.re : ℂ), t)) hR z.2.re z.2.im h2
    (fun t ht1 ht2 => by
      have := (h ((z.1.re : ℂ), t) (by simpa using hR.le) ht1 (by simpa using hR.le) ht2).1
      exact this.comp t (by fun_prop))
    (fun t ht1 ht2 => (h ((z.1.re : ℂ), t) (by simpa using hR.le) ht1 (by simpa using hR.le) ht2).2)
  simp only [Complex.re_add_im] at a1 a2
  calc ‖G z - G ((z.1.re : ℂ), (z.2.re : ℂ))‖ = ‖(G (z.1, z.2) - G ((z.1.re : ℂ), z.2)) + (G ((z.1.re : ℂ), z.2) - G ((z.1.re : ℂ), (z.2.re : ℂ)))‖ := by
        rw [sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (by rw [mul_add]; exact add_le_add a1 a2)

/-! ### The symbol of `-Δ` near real momenta -/

lemma cos_re (w : ℂ) : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
  conv_lhs => rw [← Complex.re_add_im w, Complex.cos_add_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_re]

/-- Quotients of functions of two complex variables. -/
lemma diffAt_div {f g : ℂ × ℂ → ℂ} {z : ℂ × ℂ} (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (h0 : g z ≠ 0) :
    DifferentiableAt ℂ (fun z => f z / g z) z := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

lemma coord_bounds {w : ℂ} {y : ℝ} (h : |w.im| ≤ y) (hy : y ≤ 1 / 10) :
    dZ w ^ 2 ≤ 4 * y ^ 2 + 6 / 5 * (2 - 2 * Real.cos w.re) ∧ (2 - 2 * Real.cos w.re) - 2 * y ^ 2 ≤ (2 - 2 * Complex.cos w).re := by
  have hy0 : 0 ≤ y := (abs_nonneg _).trans h
  have h0 : 0 ≤ 1 - Real.cos w.re := by linarith [Real.cos_le_one w.re]
  have hsq : w.im ^ 2 ≤ y ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  constructor
  · have h1 := Real.abs_exp_sub_one_le (x := -w.im) (by rw [abs_neg]; linarith)
    rw [abs_neg] at h1
    have h2 : (1 - Real.exp (-w.im)) ^ 2 ≤ 4 * y ^ 2 := by
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h3
      nlinarith [sq_abs w.im]
    have h3 : Real.exp (-w.im) ≤ 6 / 5 := by linarith [(le_abs_self _).trans h1]
    rw [dZ_sq]
    nlinarith
  · have h1 := Real.cosh_le_exp_half_sq w.im
    have h2 := Real.abs_exp_sub_one_le (x := w.im ^ 2 / 2) (by rw [abs_of_nonneg (by positivity)]; nlinarith)
    rw [abs_of_nonneg (by positivity : 0 ≤ w.im ^ 2 / 2)] at h2
    have h3 : Real.cosh w.im - 1 ≤ y ^ 2 := by linarith [(le_abs_self _).trans h2]
    have h4 : 1 ≤ Real.cosh w.im := Real.one_le_cosh _
    have h5 : (2 - 2 * Complex.cos w).re = 2 - 2 * (Real.cos w.re * Real.cosh w.im) := by
      rw [← cos_re]; simp
    rw [h5]
    have h6 := Real.cos_le_one w.re
    have h7 := Real.neg_one_le_cos w.re
    nlinarith

lemma lapZ_lower {w : ℂ × ℂ} {y : ℝ} (h1 : |w.1.im| ≤ y) (h2 : |w.2.im| ≤ y) (hy : y ≤ 1 / 10) (h3 : 50 * y ^ 2 ≤ rr w) :
    rr w / 2 ≤ ‖lapZ w‖ ∧ 7 / 10 * rr w ≤ lapR (w.1.re, w.2.re) := by
  obtain ⟨a1, a2⟩ := coord_bounds h1 hy
  obtain ⟨b1, b2⟩ := coord_bounds h2 hy
  have h4 : 7 / 10 * rr w ≤ lapR (w.1.re, w.2.re) := by
    unfold rr at *; simp only [lapR]; linarith
  refine ⟨?_, h4⟩
  have h5 : (lapZ w).re = (2 - 2 * Complex.cos w.1).re + (2 - 2 * Complex.cos w.2).re := rfl
  have h6 := (le_abs_self _).trans (Complex.abs_re_le_norm (lapZ w))
  simp only [lapR] at h4
  linarith [sq_nonneg y]

lemma lapR_nonneg (p : ℝ × ℝ) : 0 ≤ lapR p := by
  unfold lapR; linarith [Real.cos_le_one p.1, Real.cos_le_one p.2]

lemma isOpen_strip (δ : ℝ) : IsOpen (strip δ) := by
  have h : strip δ = {z : ℂ × ℂ | |z.1.im| < δ} ∩ {z : ℂ × ℂ | |z.2.im| < δ} := rfl
  rw [h]
  exact (isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop))

/-! ### One step: the context -/

/-- One precision of the class at a large block size, with a bound `A` of the sum of the weights over the aliases. -/
structure Ctx (prof : SmoothL5Profile1D) (δ CZ c A : ℝ) (L : ℕ) (K : ℂ × ℂ → ℂ) : Prop where
  hK : KClass δ CZ c K
  hL : Large δ CZ c L
  hδ : 0 < δ
  hδ1 : δ ≤ 1 / 20
  hCZ : 0 < CZ
  hc : 0 < c
  hc1 : c ≤ 1
  hA : 0 ≤ A
  sum : ∀ z : ℂ × ℂ, |z.1.im| ≤ 1 → |z.2.im| ≤ 1 → ∑ l ∈ box L, ‖betaZ prof L (ali L z l)‖ ≤ A

namespace Ctx

variable {prof : SmoothL5Profile1D} {δ CZ c A : ℝ} {L : ℕ} {K : ℂ × ℂ → ℂ} (X : Ctx prof δ CZ c A L K)

include X

lemma L0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L from lt_of_lt_of_le (by norm_num) X.hL.ten)
lemma Lne : L ≠ 0 := by have := X.hL.ten; omega
lemma Lten : (10 : ℝ) ≤ L := by exact_mod_cast X.hL.ten

lemma K_bound {z : ℂ × ℂ} (hz : z ∈ strip δ) : ‖K z‖ ≤ 3 * rr z + CZ * rr z ^ 2 := by
  have h1 : |z.1.im| ≤ 1 := by linarith [hz.1, X.hδ1]
  have h2 : |z.2.im| ≤ 1 := by linarith [hz.2, X.hδ1]
  have h3 := norm_lapZ_le ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)
  have h4 := norm_add_le (K z - lapZ z) (lapZ z)
  rw [sub_add_cancel] at h4
  linarith [X.hK.near z hz]

lemma K_bound' {z : ℂ × ℂ} (hz : z ∈ strip δ) : ‖K z‖ ≤ 96 + 1024 * CZ := by
  have h1 : |z.1.im| ≤ 1 := by linarith [hz.1, X.hδ1]
  have h2 : |z.2.im| ≤ 1 := by linarith [hz.2, X.hδ1]
  have h3 := rr_le z h1 h2
  have h4 := rr_nonneg z
  have h5 : rr z ^ 2 ≤ 1024 := by nlinarith
  have := X.K_bound hz
  nlinarith [X.hCZ]

lemma mem_strip {w : ℂ × ℂ} (h1 : |w.1.im| ≤ 1 / (10 * L)) (h2 : |w.2.im| ≤ 1 / (10 * L)) : w ∈ strip δ := by
  have := X.hL.width
  have := X.hδ
  exact ⟨by linarith, by linarith⟩

/-- Away from zero momentum the precision is bounded below. -/
lemma off {w : ℂ × ℂ} (h1 : |w.1.im| ≤ 1 / (10 * L)) (h2 : |w.2.im| ≤ 1 / (10 * L)) (h3 : 1 / (2 * (L : ℝ) ^ 2) ≤ rr w) :
    c / 4 * rr w ≤ ‖K w‖ ∧ (rr w ≤ 1 / (4 * CZ) → rr w / 4 ≤ ‖K w‖) := by
  have hL0 := X.L0
  have hL10 := X.Lten
  have hCZ := X.hCZ
  have hc := X.hc
  have hr := rr_nonneg w
  have hy : 1 / (10 * (L : ℝ)) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hy2 : 50 * (1 / (10 * (L : ℝ))) ^ 2 ≤ rr w := by
    refine le_trans (le_of_eq ?_) h3
    field_simp; norm_num
  obtain ⟨a1, a2⟩ := lapZ_lower h1 h2 hy hy2
  have hw := X.mem_strip h1 h2
  have near : rr w ≤ 1 / (4 * CZ) → rr w / 4 ≤ ‖K w‖ := fun h => by
    have h4 := X.hK.near w hw
    have h5 : CZ * rr w ^ 2 ≤ rr w / 4 := by
      rw [le_div_iff₀ (by positivity)] at h
      nlinarith
    have h6 := norm_sub_norm_le (lapZ w) (lapZ w - K w)
    rw [sub_sub_cancel, norm_sub_rev] at h6
    linarith
  refine ⟨?_, near⟩
  by_cases h : rr w ≤ 1 / (4 * CZ)
  · have := near h
    have := X.hc1
    nlinarith
  · push Not at h
    have hδ4 : 0 < δ / 4 := by linarith [X.hδ]
    have hle : 1 / (10 * (L : ℝ)) ≤ δ / 4 := by linarith [X.hL.width, X.hδ]
    have h4 := lip_im2 (G := K) (B := 96 + 1024 * CZ) hδ4 w (h1.trans hle) (h2.trans hle) fun t _ _ ht1 ht2 => by
      have ht : t ∈ strip δ := ⟨by linarith [X.hδ], by linarith [X.hδ]⟩
      exact ⟨(X.hK.diff t ht).differentiableAt ((isOpen_strip δ).mem_nhds ht), X.K_bound' ht⟩
    have h5 : ‖K w - K ((w.1.re : ℂ), (w.2.re : ℂ))‖ ≤ c * (7 / 20) * (1 / (4 * CZ)) := by
      refine h4.trans (le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) X.hL.lip)
      have : 1 / (5 * (L : ℝ)) = 1 / (10 * L) + 1 / (10 * L) := by field_simp; norm_num
      linarith
    have h6 := X.hK.lower (w.1.re, w.2.re)
    have h7 := (le_abs_self _).trans (Complex.abs_re_le_norm (K ((w.1.re : ℂ), (w.2.re : ℂ))))
    have h8 := norm_sub_norm_le (K ((w.1.re : ℂ), (w.2.re : ℂ))) (K ((w.1.re : ℂ), (w.2.re : ℂ)) - K w)
    rw [sub_sub_cancel, norm_sub_rev] at h8
    have h9 : c * (7 / 10 * rr w) ≤ c * lapR (w.1.re, w.2.re) := mul_le_mul_of_nonneg_left a2 hc.le
    have h10 : c * (7 / 20) * (1 / (4 * CZ)) ≤ c * (7 / 20) * rr w := mul_le_mul_of_nonneg_left h.le (by positivity)
    simp only at h6
    nlinarith

lemma ali_small {z : ℂ × ℂ} (h1 : |z.1.im| ≤ 1 / 10) (h2 : |z.2.im| ≤ 1 / 10) (l : ℕ × ℕ) :
    |(ali L z l).1.im| ≤ 1 / (10 * L) ∧ |(ali L z l).2.im| ≤ 1 / (10 * L) := by
  have hL0 := X.L0
  rw [(ali_im z l).1, (ali_im z l).2, abs_div, abs_div, abs_of_pos hL0]
  have : 1 / (10 * (L : ℝ)) = 1 / 10 / L := by rw [div_div]
  rw [this]
  exact ⟨div_le_div_of_nonneg_right h1 hL0.le, div_le_div_of_nonneg_right h2 hL0.le⟩

lemma dv_small {z : ℂ × ℂ} (h1 : |z.1.im| ≤ 1 / 10) (h2 : |z.2.im| ≤ 1 / 10) :
    |(dv L z).1.im| ≤ 1 / (10 * L) ∧ |(dv L z).2.im| ≤ 1 / (10 * L) := by
  rw [← ali_zero]; exact X.ali_small h1 h2 _

/-- The nonprincipal aliases. -/
lemma alias_bounds {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) {l : ℕ × ℕ} (hl : l ∈ box L) (hl0 : l ≠ (0, 0)) :
    ali L z l ∈ strip δ ∧ 0 < rr (ali L z l) ∧ c / 4 * rr (ali L z l) ≤ ‖K (ali L z l)‖ ∧ K (ali L z l) ≠ 0 ∧
      1 / ‖K (ali L z l)‖ ≤ 8 * (L : ℝ) ^ 2 + 16 * CZ / c := by
  have hL0 := X.L0
  have hc := X.hc
  have hCZ := X.hCZ
  obtain ⟨h1, h2⟩ := X.ali_small hz.2.1 hz.2.2 l
  have h3 := rr_alias (by have := X.hL.ten; omega) (hz.2.1.trans (by norm_num)) (hz.2.2.trans (by norm_num)) hz.1.1 hz.1.2 hl hl0
  have h4 : 0 < rr (ali L z l) := lt_of_lt_of_le (by positivity) h3
  obtain ⟨h5, h6⟩ := X.off h1 h2 h3
  have h7 : 0 < ‖K (ali L z l)‖ := lt_of_lt_of_le (by positivity) h5
  refine ⟨X.mem_strip h1 h2, h4, h5, norm_pos_iff.1 h7, ?_⟩
  by_cases h : rr (ali L z l) ≤ 1 / (4 * CZ)
  · have h8 := h6 h
    have h9 : 1 / (8 * (L : ℝ) ^ 2) ≤ ‖K (ali L z l)‖ := by
      refine le_trans ?_ h8
      calc 1 / (8 * (L : ℝ) ^ 2) = 1 / (2 * (L : ℝ) ^ 2) / 4 := by field_simp; norm_num
        _ ≤ _ := div_le_div_of_nonneg_right h3 (by norm_num)
    have h10 := one_div_le_one_div_of_le (by positivity) h9
    rw [one_div_one_div] at h10
    have : 0 ≤ 16 * CZ / c := by positivity
    linarith
  · push Not at h
    have h9 : c / (16 * CZ) ≤ ‖K (ali L z l)‖ := by
      refine le_trans ?_ h5
      calc c / (16 * CZ) = c / 4 * (1 / (4 * CZ)) := by field_simp; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by positivity)
    have h10 := one_div_le_one_div_of_le (by positivity) h9
    rw [one_div_div] at h10
    have : 0 ≤ 8 * (L : ℝ) ^ 2 := by positivity
    linarith

lemma Sig_bound {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) : ‖SigZ prof L K z‖ ≤ 9 * A := by
  have hL0 := X.L0
  have hA := X.hA
  have h1 : ∀ l ∈ (box L).erase (0, 0), ‖betaZ prof L (ali L z l) / K (ali L z l)‖ ≤ ‖betaZ prof L (ali L z l)‖ * (9 * (L : ℝ) ^ 2) := fun l hl => by
    obtain ⟨hl0, hl⟩ := Finset.mem_erase.1 hl
    have h2 := (X.alias_bounds hz hl hl0).2.2.2.2
    rw [norm_div, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (h2.trans (by linarith [X.hL.sum])) (norm_nonneg _)
  have h2 : ∑ l ∈ (box L).erase (0, 0), ‖betaZ prof L (ali L z l)‖ ≤ A :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _).trans
      (X.sum z (hz.2.1.trans (by norm_num)) (hz.2.2.trans (by norm_num)))
  have h3 := (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
  rw [← Finset.sum_mul] at h3
  rw [SigZ, norm_mul]
  have h4 : ‖(1 / (L : ℂ) ^ 2)‖ = 1 / (L : ℝ) ^ 2 := by simp
  rw [h4]
  calc _ ≤ 1 / (L : ℝ) ^ 2 * (A * (9 * (L : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left
        (h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))) (by positivity)
    _ = 9 * A := by field_simp

omit X in
lemma cell_norm {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) : ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 4 ∧ ns z ≤ 29 := by
  have hpi := Real.pi_lt_d2
  have key : ∀ w : ℂ, |w.re| ≤ Real.pi + 1 / 2 → |w.im| ≤ 1 / 10 → ‖w‖ ^ 2 ≤ 29 / 2 := fun w h1 h2 => by
    have h4 : ‖w‖ ^ 2 = |w.re| ^ 2 + |w.im| ^ 2 := by rw [sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h4]
    nlinarith [abs_nonneg w.re, abs_nonneg w.im]
  have h1 := key z.1 hz.1.1 hz.2.1
  have h2 := key z.2 hz.1.2 hz.2.2
  refine ⟨?_, ?_, by unfold ns; linarith⟩
  · nlinarith [norm_nonneg z.1]
  · nlinarith [norm_nonneg z.2]

/-- The principal alias of the precision, in coarse units. -/
lemma K_dv {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) : (L : ℝ) ^ 2 * ‖K (dv L z)‖ ≤ 49 * ns z ∧ rr (dv L z) ≤ 16 * ns z / (L : ℝ) ^ 2 := by
  have hL0 := X.L0
  have hCZ := X.hCZ
  obtain ⟨h1, h2⟩ := X.dv_small hz.2.1 hz.2.2
  have hw := X.mem_strip h1 h2
  have hle : 1 / (10 * (L : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [X.Lten]
  have h3 := rr_le_ns (dv L z) (h1.trans hle) (h2.trans hle)
  rw [ns_dv, ← mul_div_assoc] at h3
  refine ⟨?_, h3⟩
  have h4 := X.K_bound hw
  have hn := ns_nonneg z
  have h5 := (cell_norm hz).2.2
  have h6 : rr (dv L z) ^ 2 ≤ (16 * ns z / (L : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (rr_nonneg _) h3 2
  have h7 : ‖K (dv L z)‖ ≤ 3 * (16 * ns z / (L : ℝ) ^ 2) + CZ * (16 * ns z / (L : ℝ) ^ 2) ^ 2 :=
    h4.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num)) (mul_le_mul_of_nonneg_left h6 hCZ.le))
  have h8 : (L : ℝ) ^ 2 * (3 * (16 * ns z / (L : ℝ) ^ 2) + CZ * (16 * ns z / (L : ℝ) ^ 2) ^ 2) =
      48 * ns z + (256 * CZ * ns z / (L : ℝ) ^ 2) * ns z := by field_simp; ring
  have h9 : 256 * CZ * ns z / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine le_trans ?_ X.hL.near
    nlinarith
  calc _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = _ := h8
    _ ≤ 48 * ns z + 1 * ns z := by gcongr
    _ = _ := by ring

lemma b_near {z : ℂ} (hz : ‖z‖ ≤ 4) : ‖bZ prof L (z / L) - 1‖ ≤ ‖z‖ ^ 2 ∧ ‖bZ prof L (z / L)‖ ≤ 17 := by
  have h1 := bZ_near (prof := prof) X.hL.ten (z := z) (by linarith)
  refine ⟨h1, ?_⟩
  have h2 := norm_add_le (bZ prof L (z / L) - 1) 1
  rw [sub_add_cancel, norm_one] at h2
  nlinarith [norm_nonneg z]

lemma beta_near {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) :
    ‖betaZ prof L (dv L z)‖ ≤ 83521 ∧ ‖betaZ prof L (dv L z) - 1‖ ≤ 5202 * ns z := by
  obtain ⟨h1, h2, _⟩ := cell_norm hz
  obtain ⟨a1, a2⟩ := X.b_near h1
  obtain ⟨b1, b2⟩ := X.b_near h2
  set u := bZ prof L (z.1 / L)
  set v := bZ prof L (z.2 / L)
  have e : betaZ prof L (dv L z) = u ^ 2 * v ^ 2 := rfl
  have hu : ‖u ^ 2‖ ≤ 289 := by rw [norm_pow]; nlinarith [norm_nonneg u]
  have hv : ‖v ^ 2‖ ≤ 289 := by rw [norm_pow]; nlinarith [norm_nonneg v]
  have hu1 : ‖u + 1‖ ≤ 18 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hv1 : ‖v + 1‖ ≤ 18 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  constructor
  · rw [e, norm_mul]
    calc ‖u ^ 2‖ * ‖v ^ 2‖ ≤ 289 * 289 := mul_le_mul hu hv (norm_nonneg _) (by norm_num)
      _ = _ := by norm_num
  · have h3 : u ^ 2 * v ^ 2 - 1 = (u - 1) * (u + 1) * v ^ 2 + (v - 1) * (v + 1) := by ring
    rw [e, h3]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_mul]
    have h4 : ‖u - 1‖ * ‖u + 1‖ * ‖v ^ 2‖ ≤ ‖z.1‖ ^ 2 * 18 * 289 :=
      mul_le_mul (mul_le_mul a1 hu1 (norm_nonneg _) (by positivity)) hv (norm_nonneg _) (by positivity)
    have h5 : ‖v - 1‖ * ‖v + 1‖ ≤ ‖z.2‖ ^ 2 * 18 := mul_le_mul b1 hv1 (norm_nonneg _) (by positivity)
    unfold ns
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

/-- The denominator is bounded by an absolute constant. -/
lemma F_bound {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) : ‖FZ prof L K z‖ ≤ 83521 + 1421 * (1 + 9 * A) := by
  have hA := X.hA
  have h1 := (X.beta_near hz).1
  have h2 := (X.K_dv hz).1
  have h3 := X.Sig_bound hz
  have h4 := (cell_norm hz).2.2
  have h5 : ‖(1 : ℂ) + SigZ prof L K z‖ ≤ 1 + 9 * A := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h6 : ‖(L : ℂ) ^ 2 * K (dv L z)‖ ≤ 1421 := by
    rw [norm_mul, norm_pow, Complex.norm_natCast]; linarith
  rw [FZ]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul]
  exact mul_le_mul h6 h5 (norm_nonneg _) (by norm_num)

lemma K_diffAt {w : ℂ × ℂ} (hw : w ∈ strip δ) : DifferentiableAt ℂ K w :=
  (X.hK.diff w hw).differentiableAt ((isOpen_strip δ).mem_nhds hw)

omit X in
lemma betaZ_diff : Differentiable ℂ (betaZ prof L) := by
  have h := bZ_differentiable (prof := prof) (L := L)
  unfold betaZ
  exact ((h.comp differentiable_fst).pow 2).mul ((h.comp differentiable_snd).pow 2)

lemma F_diffAt {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 2) (1 / 10) z) : DifferentiableAt ℂ (FZ prof L K) z := by
  have hdv : DifferentiableAt ℂ (dv L) z := by unfold dv; fun_prop
  have h1 : DifferentiableAt ℂ (fun z => K (dv L z)) z :=
    (X.K_diffAt (X.mem_strip (X.dv_small hz.2.1 hz.2.2).1 (X.dv_small hz.2.1 hz.2.2).2)).comp z hdv
  have h2 : DifferentiableAt ℂ (fun z => betaZ prof L (dv L z)) z := (betaZ_diff _).comp z hdv
  have h3 : DifferentiableAt ℂ (SigZ prof L K) z := by
    unfold SigZ
    refine (DifferentiableAt.fun_sum fun l hl => ?_).const_mul _
    obtain ⟨hl0, hl⟩ := Finset.mem_erase.1 hl
    obtain ⟨a1, _, _, a4, _⟩ := X.alias_bounds hz hl hl0
    have hal : DifferentiableAt ℂ (fun z => ali L z l) z := by unfold ali; fun_prop
    exact diffAt_div ((betaZ_diff _).comp z hal) ((X.K_diffAt a1).comp z hal) a4
  unfold FZ
  exact h2.add ((h1.const_mul _).mul (h3.const_add 1))

/-- Real momenta: the precision is real and nonnegative. -/
lemma K_real (p : ℝ × ℝ) : ∃ k : ℝ, K ((p.1 : ℂ), (p.2 : ℂ)) = k ∧ c * lapR p ≤ k ∧ 0 ≤ k := by
  have h1 := X.hK.conj ((p.1 : ℂ), (p.2 : ℂ))
  simp only [Complex.conj_ofReal] at h1
  have h2 := Complex.conj_eq_iff_im.1 h1.symm
  refine ⟨(K ((p.1 : ℂ), (p.2 : ℂ))).re, Complex.ext (by simp) (by simp [h2]), X.hK.lower p, ?_⟩
  exact (mul_nonneg X.hc.le (lapR_nonneg p)).trans (X.hK.lower p)

omit X in
lemma beta_real (p : ℝ × ℝ) : ∃ v : ℝ, betaZ prof L ((p.1 : ℂ), (p.2 : ℂ)) = v ∧ 0 ≤ v := by
  have h : ∀ t : ℝ, ∃ v : ℝ, bZ prof L (t : ℂ) = v := fun t => by
    have h1 := bZ_conj (prof := prof) (L := L) (t : ℂ)
    rw [Complex.conj_ofReal] at h1
    have h2 := Complex.conj_eq_iff_im.1 h1.symm
    exact ⟨_, Complex.ext (by rw [Complex.ofReal_re]) (by simp [h2])⟩
  obtain ⟨u, hu⟩ := h p.1
  obtain ⟨v, hv⟩ := h p.2
  exact ⟨u ^ 2 * v ^ 2, by rw [betaZ, hu, hv]; push_cast; rfl, by positivity⟩

/-- Real momenta: the denominator is real and at least `1/16`. -/
lemma F_real {p : ℝ × ℝ} (h1 : |p.1| ≤ Real.pi + 1 / 2) (h2 : |p.2| ≤ Real.pi + 1 / 2) :
    ∃ f : ℝ, FZ prof L K ((p.1 : ℂ), (p.2 : ℂ)) = f ∧ 1 / 16 ≤ f := by
  have hL10 := X.hL.ten
  obtain ⟨u, hu, hu1, _⟩ := bZ_real_lower (prof := prof) hL10 h1
  obtain ⟨v, hv, hv1, _⟩ := bZ_real_lower (prof := prof) hL10 h2
  have e1 : dv L ((p.1 : ℂ), (p.2 : ℂ)) = (((p.1 / L : ℝ) : ℂ), ((p.2 / L : ℝ) : ℂ)) := by simp [dv]
  obtain ⟨k, hk, _, hk0⟩ := X.K_real (p.1 / L, p.2 / L)
  have h3 : ∀ l : ℕ × ℕ, ∃ t : ℝ, betaZ prof L (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) / K (ali L ((p.1 : ℂ), (p.2 : ℂ)) l) = t ∧ 0 ≤ t := fun l => by
    have e2 : ali L ((p.1 : ℂ), (p.2 : ℂ)) l = ((((p.1 + 2 * Real.pi * l.1) / L : ℝ) : ℂ), (((p.2 + 2 * Real.pi * l.2) / L : ℝ) : ℂ)) := by
      simp [ali]
    obtain ⟨a, ha, ha0⟩ := beta_real (prof := prof) (L := L) ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L)
    obtain ⟨b, hb, _, hb0⟩ := X.K_real ((p.1 + 2 * Real.pi * l.1) / L, (p.2 + 2 * Real.pi * l.2) / L)
    exact ⟨a / b, by rw [e2, ha, hb]; push_cast; rfl, by positivity⟩
  choose t ht ht0 using h3
  refine ⟨u ^ 2 * v ^ 2 + (L : ℝ) ^ 2 * k * (1 + 1 / (L : ℝ) ^ 2 * ∑ l ∈ (box L).erase (0, 0), t l), ?_, ?_⟩
  · rw [FZ, SigZ]
    simp only [ht]
    rw [show betaZ prof L (dv L ((p.1 : ℂ), (p.2 : ℂ))) = (u : ℂ) ^ 2 * (v : ℂ) ^ 2 by simp only [betaZ, dv]; rw [hu, hv], e1, hk]
    push_cast; rfl
  · have h4 : 0 ≤ ∑ l ∈ (box L).erase (0, 0), t l := Finset.sum_nonneg fun l _ => ht0 l
    have h5 : 0 ≤ (L : ℝ) ^ 2 * k * (1 + 1 / (L : ℝ) ^ 2 * ∑ l ∈ (box L).erase (0, 0), t l) := by positivity
    have h6 : 1 / 4 ≤ u ^ 2 := by nlinarith
    have h7 : 1 / 4 ≤ v ^ 2 := by nlinarith
    nlinarith

/-- The denominator does not vanish on a strip of fixed width. -/
lemma F_lower (hδA : δ * (83521 + 1421 * (1 + 9 * A)) ≤ 1 / 1280) {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 4) δ z) :
    1 / 32 ≤ ‖FZ prof L K z‖ := by
  have hA := X.hA
  have hδ1 := X.hδ1
  have h1 := lip_im2 (G := FZ prof L K) (B := 83521 + 1421 * (1 + 9 * A)) (R := 1 / 20) (by norm_num) z (hz.2.1.trans hδ1) (hz.2.2.trans hδ1)
    fun t a1 a2 a3 a4 => by
      have hre : ∀ x y : ℝ, |x - y| ≤ 1 / 20 → |y| ≤ Real.pi + 1 / 4 → |x| ≤ Real.pi + 1 / 2 := fun x y h h' => by
        have := abs_add_le (x - y) y
        rw [sub_add_cancel] at this; linarith
      have ht : Cell (Real.pi + 1 / 2) (1 / 10) t :=
        ⟨⟨hre _ _ a1 hz.1.1, hre _ _ a2 hz.1.2⟩, a3.trans (by norm_num), a4.trans (by norm_num)⟩
      exact ⟨X.F_diffAt ht, X.F_bound ht⟩
  obtain ⟨f, hf, hf1⟩ := X.F_real (p := (z.1.re, z.2.re)) (hz.1.1.trans (by linarith)) (hz.1.2.trans (by linarith))
  simp only at hf
  have h2 : ‖FZ prof L K z - FZ prof L K ((z.1.re : ℂ), (z.2.re : ℂ))‖ ≤ 1 / 32 := by
    refine h1.trans ?_
    have h3 : |z.1.im| + |z.2.im| ≤ 2 * δ := by linarith [hz.2.1, hz.2.2]
    calc _ ≤ (83521 + 1421 * (1 + 9 * A)) / (1 / 20) * (2 * δ) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 40 * (δ * (83521 + 1421 * (1 + 9 * A))) := by ring
      _ ≤ _ := by linarith
  have h4 := norm_sub_norm_le (FZ prof L K ((z.1.re : ℂ), (z.2.re : ℂ))) (FZ prof L K ((z.1.re : ℂ), (z.2.re : ℂ)) - FZ prof L K z)
  rw [sub_sub_cancel, norm_sub_rev, hf, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ f)] at h4
  rw [hf] at h2
  linarith

/-- One step on the fundamental cell. -/
lemma step_eq {z : ℂ × ℂ} (hz : Cell (Real.pi + 1 / 4) δ z) : stepZ prof L K z = (L : ℂ) ^ 2 * K (dv L z) / FZ prof L K z :=
  stepZ_eq X.Lne fun _ hl hl0 =>
    (X.alias_bounds (hz.mono (by linarith) (X.hδ1.trans (by norm_num))) hl hl0).2.2.2.1

end Ctx

end BKer

end PCMMassGap
