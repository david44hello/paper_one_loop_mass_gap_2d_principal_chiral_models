-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import PCMMassGap.Proofs.AnnulusShellBounds
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff

/-!
# Section 2.2 Discrete Trig Identities, Half-Annulus Parseval Synthesis & Bracket Carrier Weights

Proves directly in Lean, with ZERO external assumptions, the remaining discrete Fourier,
Parseval, and bracket-combinatorics ingredients of Section 2.2 (`v1.tex:645–765`):
1. **`phase_avg_identity` & `phase_centered_diff_identity`** (`v1.tex:645–653`):
   exact phase-removal identities for endpoint averages and centered differences.
2. **`abs_centered_sinc_le` & `abs_centered_sinc_sub_le`** (`v1.tex:580, 650, 718`):
   `|2 S sin(h / (2 S))| ≤ |h|` and `|2 S sin(h / (2 S)) - h| ≤ |h|³ / (24 S²)`.
3. **`discrete_grid_real_mode_orthonormal` & `discrete_cutoff_parseval_synthesis`** (`v1.tex:740–765`):
   exact orthonormality on the `S × S` grid of the real paired modes `√2 cos(2π k·x/S)`,
   `√2 sin(2π k·x/S)` over the canonical half-annulus `halfAnnulusInt M_cut K_cut` (when
   `K_cut < π S`), yielding the exact Parseval synthesis bound `‖∑ z_i (χ φ_i)‖₂² ≤ ∑ z_i²`
   for any cutoff `|χ| ≤ 1`.
4. **`bracket_carrier_weight_sum`** (`v1.tex:699–704`, key for `eq:bracketpair`):
   for every carrier `n : ℤ × ℤ` and `2π ≤ M`,
   `∑_{k, l ∈ 𝒜, |l| ≤ |k|, k + l = n} (|2π k|³ |2π l|)⁻¹ ≤ (4248 / (2π)²) / (M + |2π n|)²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Complex

/-! ### 1. Exact Centered-Difference & Endpoint-Average Phase Identities (`v1.tex:645–653`) -/

/-- Exact endpoint-average phase-removal identity (`v1.tex:647`):
`((e^{i t} ξ_+ + e^{-i t} ξ_-) / 2) = cos(t) (ξ_+ + ξ_-)/2 + i sin(t) (ξ_+ - ξ_-)/2`. -/
public theorem phase_avg_identity (t : ℝ) (ξp ξm : ℂ) :
    (Complex.exp ((t : ℂ) * Complex.I) * ξp +
      Complex.exp (-((t : ℂ) * Complex.I)) * ξm) / 2 =
    Complex.cos (t : ℂ) * ((ξp + ξm) / 2) +
      Complex.I * Complex.sin (t : ℂ) * ((ξp - ξm) / 2) := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) = Complex.cos t + Complex.sin t * Complex.I :=
    Complex.exp_mul_I t
  have h2 : Complex.exp (-((t : ℂ) * Complex.I)) = Complex.cos t - Complex.sin t * Complex.I := by
    have := Complex.exp_mul_I (-(t : ℂ))
    simp only [neg_mul, Complex.cos_neg, Complex.sin_neg, neg_mul] at this
    simpa [sub_eq_add_neg] using this
  rw [h1, h2]
  ring

/-- Exact centered-difference phase-removal identity (`v1.tex:648`):
`S (e^{i t} ξ_+ - e^{-i t} ξ_-) = (2 i S sin t) (ξ_+ + ξ_-)/2 + (S cos t) (ξ_+ - ξ_-)`. -/
public theorem phase_centered_diff_identity (S t : ℝ) (ξp ξm : ℂ) :
    (S : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) * ξp -
      Complex.exp (-((t : ℂ) * Complex.I)) * ξm) =
    (2 * Complex.I * (S : ℂ) * Complex.sin (t : ℂ)) * ((ξp + ξm) / 2) +
      ((S : ℂ) * Complex.cos (t : ℂ)) * (ξp - ξm) := by
  have h1 : Complex.exp ((t : ℂ) * Complex.I) = Complex.cos t + Complex.sin t * Complex.I :=
    Complex.exp_mul_I t
  have h2 : Complex.exp (-((t : ℂ) * Complex.I)) = Complex.cos t - Complex.sin t * Complex.I := by
    have := Complex.exp_mul_I (-(t : ℂ))
    simp only [neg_mul, Complex.cos_neg, Complex.sin_neg, neg_mul] at this
    simpa [sub_eq_add_neg] using this
  rw [h1, h2]
  ring

/-! ### 2. Bounded Sinc Multiplier & Cubic Leading-Symbol Error (`v1.tex:580, 650`) -/

/-- Bounded centered-difference sinc multiplier: `|2 S sin(h / (2 S))| ≤ |h|` (`v1.tex:650`). -/
public lemma abs_centered_sinc_le {S : ℝ} (hS : 0 < S) (h : ℝ) :
    |2 * S * Real.sin (h / (2 * S))| ≤ |h| := by
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * S)]
  have h1 : |Real.sin (h / (2 * S))| ≤ |h / (2 * S)| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * S)] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * S)
  have hcancel : 2 * S * (|h| / (2 * S)) = |h| := by field_simp [hS.ne']
  linarith only [h2, hcancel]

private lemma sin_sub_self_nonneg_bound {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 3 / 6 := by
  have h1 : 0 ≤ x - Real.sin x := by linarith [Real.sin_le hx]
  refine ⟨h1, ?_⟩
  -- f(t) = t^3 / 6 - (t - sin t) has f(0) = 0, f'(t) = t^2 / 2 - 1 + cos t ≥ 0
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - 1 + Real.cos t
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_pow 2).div_const 2 |>.sub continuous_const |>.add Real.continuous_cos).continuousOn
    · exact fun t _ => (((differentiableAt_pow 2).div_const 2).sub (differentiableAt_const 1)).add
        (Real.differentiableAt_cos) |>.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt g (t - Real.sin t) t := by
        have h1' : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
          have := (hasDerivAt_pow 2 t).div_const 2
          convert this using 1; ring
        have h2' := (h1'.sub (hasDerivAt_const t (1 : ℝ))).add (Real.hasDerivAt_cos t)
        convert h2' using 1; ring
      rw [hd.deriv]
      linarith [Real.sin_le ht0]
  have hg_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t := by
    intro t ht
    have h0 : g 0 = 0 := by simp [g]
    have := hg_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
    linarith
  let f : ℝ → ℝ := fun t => t ^ 3 / 6 - (t - Real.sin t)
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (((continuous_pow 3).div_const 6).sub (continuous_id.sub Real.continuous_sin)).continuousOn
    · exact fun t _ => (((differentiableAt_pow 3).div_const 6).sub
        (differentiableAt_id.sub Real.differentiableAt_sin)).differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      have hd : HasDerivAt f (g t) t := by
        have h1' : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
          have := (hasDerivAt_pow 3 t).div_const 6
          convert this using 1; ring
        have h2' := h1'.sub ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
        convert h2' using 1
        · ext s; simp [f]
        · simp [g]; ring
      rw [hd.deriv]
      exact hg_nn t ht0
  have hf0 : f 0 = 0 := by simp [f]
  have hfx := hf_mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  dsimp only [f] at hfx hf0
  linarith

/-- Cubic leading-symbol error for centered differences (`v1.tex:580`):
`|2 S sin(h / (2 S)) - h| ≤ |h|³ / (24 S²)`. -/
public lemma abs_centered_sinc_sub_le {S : ℝ} (hS : 0 < S) (h : ℝ) :
    |2 * S * Real.sin (h / (2 * S)) - h| ≤ |h| ^ 3 / (24 * S ^ 2) := by
  have hsin_err : ∀ x : ℝ, |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
    intro x
    rcases le_total 0 x with hx | hx
    · obtain ⟨hlo, hhi⟩ := sin_sub_self_nonneg_bound hx
      rw [abs_of_nonpos (by linarith), abs_of_nonneg hx]
      linarith
    · obtain ⟨hlo, hhi⟩ := sin_sub_self_nonneg_bound (neg_nonneg.mpr hx)
      rw [Real.sin_neg] at hlo hhi
      have h1 : Real.sin x - x = (-x) - (-Real.sin x) := by ring
      rw [abs_of_nonneg (by linarith), abs_of_nonpos hx]
      linarith
  have hx := hsin_err (h / (2 * S))
  have hrew : 2 * S * Real.sin (h / (2 * S)) - h = 2 * S * (Real.sin (h / (2 * S)) - h / (2 * S)) := by
    field_simp [hS.ne']
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * S)]
  have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * S)
  have hrhs : 2 * S * (|h / (2 * S)| ^ 3 / 6) = |h| ^ 3 / (24 * S ^ 2) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * S), div_pow]
    field_simp [hS.ne']
    ring
  linarith only [hmul, hrhs]

/-! ### 3. Discrete `S × S` Grid Half-Annulus Orthonormality & Parseval Synthesis (`v1.tex:740–765`) -/

/-- Exact 1D discrete Fourier orthogonality sum on `Fin S`:
`∑ j : Fin S, exp(2π i m j / S) = if (S : ℤ) ∣ m then S else 0`. -/
public lemma geom_sum_exp_two_pi_I {S : ℕ} (hS : 0 < S) (m : ℤ) :
    (∑ j : Fin S, Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℕ) / (S : ℂ))) =
      if (S : ℤ) ∣ m then (S : ℂ) else 0 := by
  have hS_ne : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (S : ℂ))
  have hpow : ∀ j : Fin S,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (j : ℕ) / (S : ℂ)) = z ^ (j : ℕ) := by
    intro j
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hpow]
  rw [Fin.sum_univ_eq_sum_range (fun n => z ^ n) S]
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hz1 : z = 1 := by
      dsimp only [z]
      have harg : 2 * Real.pi * Complex.I * ((S : ℤ) * q : ℤ) / (S : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hS_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hz1]
  · have hz_ne : z ≠ 1 := by
      intro hz1
      rw [Complex.exp_eq_one_iff] at hz1
      rcases hz1 with ⟨q, hq⟩
      have hpiI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
      have hm_eq : (m : ℂ) = (S : ℂ) * (q : ℂ) := by
        have hmul := congrArg (· * (S : ℂ)) hq
        have h1 : 2 * ↑Real.pi * Complex.I * ↑m / ↑S * ↑S =
            (2 * ↑Real.pi * Complex.I) * ↑m := by field_simp [hS_ne]
        have h2 : ↑q * (2 * ↑Real.pi * Complex.I) * ↑S =
            (2 * ↑Real.pi * Complex.I) * (↑S * ↑q) := by ring
        rw [h1, h2] at hmul
        exact mul_left_cancel₀ hpiI hmul
      have hm_int : m = (S : ℤ) * q := by exact_mod_cast hm_eq
      exact hdvd ⟨q, hm_int⟩
    have hzS : z ^ S = 1 := by
      dsimp only [z]
      rw [← Complex.exp_nat_mul]
      have harg : (S : ℂ) * (2 * Real.pi * Complex.I * (m : ℂ) / (S : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hS_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    have hgeom_all : ∀ N : ℕ, (∑ n ∈ Finset.range N, z ^ n) * (z - 1) = z ^ N - 1 := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    have hgeom := hgeom_all S
    rw [hzS, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- Exact 2D discrete Fourier orthogonality on `Fin S × Fin S`. -/
public lemma sum_grid_exp_two_pi_I {S : ℕ} (hS : 0 < S) (m : ℤ × ℤ) :
    (∑ x : Fin S × Fin S,
      Complex.exp (2 * Real.pi * Complex.I *
        ((m.1 : ℂ) * (x.1 : ℕ) + (m.2 : ℂ) * (x.2 : ℕ)) / (S : ℂ))) =
      if (S : ℤ) ∣ m.1 ∧ (S : ℤ) ∣ m.2 then ((S : ℂ) ^ 2) else 0 := by
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ x₁ : Fin S,
      (∑ x₂ : Fin S,
        Complex.exp (2 * Real.pi * Complex.I *
          ((m.1 : ℂ) * (x₁ : ℕ) + (m.2 : ℂ) * (x₂ : ℕ)) / (S : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I * (m.1 : ℂ) * (x₁ : ℕ) / (S : ℂ)) *
        (∑ x₂ : Fin S,
          Complex.exp (2 * Real.pi * Complex.I * (m.2 : ℂ) * (x₂ : ℕ) / (S : ℂ))) := by
    intro x₁
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Complex.exp_add]
    congr 1
    ring
  simp_rw [hsplit, ← Finset.sum_mul, geom_sum_exp_two_pi_I hS m.1, geom_sum_exp_two_pi_I hS m.2]
  by_cases h1 : (S : ℤ) ∣ m.1 <;> by_cases h2 : (S : ℤ) ∣ m.2 <;> simp [h1, h2, sq]

/-- Real paired Fourier mode on the `S × S` grid:
`σ = false` is `√2 cos(2π k·x / S)`, `σ = true` is `√2 sin(2π k·x / S)`. -/
noncomputable def discreteRealMode (S : ℕ) (k : ℤ × ℤ) (σ : Bool) (x : Fin S × Fin S) : ℝ :=
  let θ := 2 * Real.pi * ((k.1 : ℝ) * (x.1 : ℕ) + (k.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
  match σ with
  | false => Real.sqrt 2 * Real.cos θ
  | true => Real.sqrt 2 * Real.sin θ

private lemma halfAnnulus_no_alias {S : ℕ} {M_cut K_cut : ℝ}
    (halias : K_cut < Real.pi * (S : ℝ))
    {k l : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) (hl : l ∈ halfAnnulusInt M_cut K_cut) :
    (¬ ((S : ℤ) ∣ (k.1 + l.1) ∧ (S : ℤ) ∣ (k.2 + l.2))) ∧
    (((S : ℤ) ∣ (k.1 - l.1) ∧ (S : ℤ) ∣ (k.2 - l.2)) ↔ k = l) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcoord : ∀ p ∈ halfAnnulusInt M_cut K_cut,
      |(p.1 : ℝ)| < (S : ℝ) / 2 ∧ |(p.2 : ℝ)| < (S : ℝ) / 2 := by
    intro p hp
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hK_nn : 0 ≤ K_cut := by
      have hsq : 0 ≤ freqNormSq p := by unfold freqNormSq; positivity
      have := hmem.2.2
      by_contra hlt
      push Not at hlt
      have hne0 : p ≠ 0 := hmem.1
      have hpos : 0 < freqNormSq p := by
        unfold freqNormSq
        by_contra h0
        push Not at h0
        have hp1 : (p.1 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
        have hp2 : (p.2 : ℝ) = 0 := by nlinarith [sq_nonneg (p.1 : ℝ), sq_nonneg (p.2 : ℝ)]
        have hp1' : p.1 = 0 := by exact_mod_cast hp1
        have hp2' : p.2 = 0 := by exact_mod_cast hp2
        exact hne0 (Prod.ext hp1' hp2')
      have hK_neg : K_cut / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hlt (by positivity)
      have hN0 : Nat.ceil (K_cut / (2 * Real.pi)) = 0 := Nat.ceil_eq_zero.mpr hK_neg.le
      have hbox := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [hN0] at hbox
      simp only [Finset.mem_product, Finset.mem_Icc, Nat.cast_zero, neg_zero] at hbox
      have hp1 : p.1 = 0 := by omega
      have hp2 : p.2 = 0 := by omega
      exact hne0 (Prod.ext hp1 hp2)
    have hhi : (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ (K_cut / (2 * Real.pi)) ^ 2 := hmem.2.2
    have hK_half : K_cut / (2 * Real.pi) < (S : ℝ) / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hp1 : |(p.1 : ℝ)| ≤ K_cut / (2 * Real.pi) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((p.1 : ℝ) ^ 2) ≤ Real.sqrt ((K_cut / (2 * Real.pi)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.2 : ℝ)])
        _ = K_cut / (2 * Real.pi) := Real.sqrt_sq (by positivity)
    have hp2 : |(p.2 : ℝ)| ≤ K_cut / (2 * Real.pi) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((p.2 : ℝ) ^ 2) ≤ Real.sqrt ((K_cut / (2 * Real.pi)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (p.1 : ℝ)])
        _ = K_cut / (2 * Real.pi) := Real.sqrt_sq (by positivity)
    exact ⟨lt_of_le_of_lt hp1 hK_half, lt_of_le_of_lt hp2 hK_half⟩
  have hk_c := hcoord k hk
  have hl_c := hcoord l hl
  have hdiv_zero : ∀ a : ℤ, |(a : ℝ)| < (S : ℝ) → ((S : ℤ) ∣ a ↔ a = 0) := by
    intro a ha
    constructor
    · rintro ⟨q, rfl⟩
      by_contra hne
      have hq : q ≠ 0 := fun hq0 => hne (by simp [hq0])
      have hq1 : (1 : ℝ) ≤ |(q : ℝ)| := by
        have : (1 : ℤ) ≤ |q| := Int.one_le_abs hq
        exact_mod_cast this
      have hSnn : (0 : ℝ) ≤ (S : ℝ) := by positivity
      have hmul : |(S : ℝ) * (q : ℝ)| = (S : ℝ) * |(q : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hSnn]
      push_cast at ha
      rw [hmul] at ha
      nlinarith
    · rintro rfl; exact dvd_zero _
  have hsum1 : |((k.1 + l.1 : ℤ) : ℝ)| < (S : ℝ) := by
    push_cast; linarith [abs_add_le (k.1 : ℝ) (l.1 : ℝ), hk_c.1, hl_c.1]
  have hsum2 : |((k.2 + l.2 : ℤ) : ℝ)| < (S : ℝ) := by
    push_cast; linarith [abs_add_le (k.2 : ℝ) (l.2 : ℝ), hk_c.2, hl_c.2]
  have hsub1 : |((k.1 - l.1 : ℤ) : ℝ)| < (S : ℝ) := by
    push_cast; linarith [abs_sub (k.1 : ℝ) (l.1 : ℝ), hk_c.1, hl_c.1]
  have hsub2 : |((k.2 - l.2 : ℤ) : ℝ)| < (S : ℝ) := by
    push_cast; linarith [abs_sub (k.2 : ℝ) (l.2 : ℝ), hk_c.2, hl_c.2]
  constructor
  · rintro ⟨h1, h2⟩
    have hz1 : k.1 + l.1 = 0 := (hdiv_zero _ hsum1).mp h1
    have hz2 : k.2 + l.2 = 0 := (hdiv_zero _ hsum2).mp h2
    have hneg : k = (-l.1, -l.2) := Prod.ext (by omega) (by omega)
    have hdisj := Finset.disjoint_left.mp (halfAnnulusInt_disjoint_neg M_cut K_cut) hk
    apply hdisj
    rw [Finset.mem_image]
    exact ⟨l, hl, hneg.symm⟩
  · constructor
    · rintro ⟨h1, h2⟩
      have hz1 : k.1 - l.1 = 0 := (hdiv_zero _ hsub1).mp h1
      have hz2 : k.2 - l.2 = 0 := (hdiv_zero _ hsub2).mp h2
      exact Prod.ext (by omega) (by omega)
    · rintro rfl; simp

/-- Exact discrete `S × S` grid orthonormality of real paired modes on `halfAnnulusInt M_cut K_cut`
when `K_cut < π S` (`v1.tex:740–750`). -/
public theorem discrete_grid_real_mode_orthonormal {S : ℕ} (hS : 0 < S)
    {M_cut K_cut : ℝ} (halias : K_cut < Real.pi * (S : ℝ))
    {k l : ℤ × ℤ} (hk : k ∈ halfAnnulusInt M_cut K_cut) (hl : l ∈ halfAnnulusInt M_cut K_cut)
    (σ τ : Bool) :
    ((S : ℝ) ^ 2)⁻¹ *
      (∑ x : Fin S × Fin S, discreteRealMode S k σ x * discreteRealMode S l τ x) =
      if k = l ∧ σ = τ then 1 else 0 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  obtain ⟨hno_sum, hsub_iff⟩ := halfAnnulus_no_alias halias hk hl
  have hcos_sum : ∀ m : ℤ × ℤ,
      (∑ x : Fin S × Fin S,
        Real.cos (2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ))) =
      if (S : ℤ) ∣ m.1 ∧ (S : ℤ) ∣ m.2 then (S : ℝ) ^ 2 else 0 := by
    intro m
    have hre := congrArg Complex.re (sum_grid_exp_two_pi_I hS m)
    rw [Complex.re_sum] at hre
    have hterm : ∀ x : Fin S × Fin S,
        (Complex.exp (2 * Real.pi * Complex.I *
          ((m.1 : ℂ) * (x.1 : ℕ) + (m.2 : ℂ) * (x.2 : ℕ)) / (S : ℂ))).re =
        Real.cos (2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      have harg : 2 * Real.pi * Complex.I *
            ((m.1 : ℂ) * (x.1 : ℕ) + (m.2 : ℂ) * (x.2 : ℕ)) / (S : ℂ) =
          (((2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)) : ℝ) : ℂ) *
            Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    simp_rw [hterm] at hre
    rw [hre]
    split_ifs
    · have : ((S : ℂ) ^ 2) = (((S : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    · simp
  have hsin_sum : ∀ m : ℤ × ℤ,
      (∑ x : Fin S × Fin S,
        Real.sin (2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ))) = 0 := by
    intro m
    have him := congrArg Complex.im (sum_grid_exp_two_pi_I hS m)
    rw [Complex.im_sum] at him
    have hterm : ∀ x : Fin S × Fin S,
        (Complex.exp (2 * Real.pi * Complex.I *
          ((m.1 : ℂ) * (x.1 : ℕ) + (m.2 : ℂ) * (x.2 : ℕ)) / (S : ℂ))).im =
        Real.sin (2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      have harg : 2 * Real.pi * Complex.I *
            ((m.1 : ℂ) * (x.1 : ℕ) + (m.2 : ℂ) * (x.2 : ℕ)) / (S : ℂ) =
          (((2 * Real.pi * ((m.1 : ℝ) * (x.1 : ℕ) + (m.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)) : ℝ) : ℂ) *
            Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_ofReal_mul_I_im]
    simp_rw [hterm] at him
    rw [him]
    split_ifs
    · have : ((S : ℂ) ^ 2) = (((S : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    · simp
  have hsum_zero : (∑ x : Fin S × Fin S,
      Real.cos (2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
        ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ))) = 0 := by
    simpa [hno_sum] using hcos_sum (k.1 + l.1, k.2 + l.2)
  have hdiff_val : (∑ x : Fin S × Fin S,
      Real.cos (2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
        ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ))) =
      if k = l then (S : ℝ) ^ 2 else 0 := by
    simpa [hsub_iff] using hcos_sum (k.1 - l.1, k.2 - l.2)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  cases σ <;> cases τ
  · -- cos * cos
    have hpt : ∀ x : Fin S × Fin S,
        discreteRealMode S k false x * discreteRealMode S l false x =
        Real.cos (2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) +
        Real.cos (2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      unfold discreteRealMode
      set α := 2 * Real.pi * ((k.1 : ℝ) * (x.1 : ℕ) + (k.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      set β := 2 * Real.pi * ((l.1 : ℝ) * (x.1 : ℕ) + (l.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      have h1 : Real.sqrt 2 * Real.cos α * (Real.sqrt 2 * Real.cos β) =
          2 * Real.cos α * Real.cos β := by
        calc Real.sqrt 2 * Real.cos α * (Real.sqrt 2 * Real.cos β)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos α * Real.cos β) := by ring
          _ = 2 * Real.cos α * Real.cos β := by rw [hsq2]; ring
      have h2 : 2 * Real.cos α * Real.cos β = Real.cos (α - β) + Real.cos (α + β) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hsub : α - β = 2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      have hadd : α + β = 2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      rw [h1, h2, hsub, hadd]
    simp_rw [hpt, Finset.sum_add_distrib, hdiff_val, hsum_zero, add_zero]
    by_cases hkl : k = l <;> simp [hkl, hS_pos.ne']
  · -- cos * sin
    have hpt : ∀ x : Fin S × Fin S,
        discreteRealMode S k false x * discreteRealMode S l true x =
        Real.sin (2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) -
        Real.sin (2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      unfold discreteRealMode
      set α := 2 * Real.pi * ((k.1 : ℝ) * (x.1 : ℕ) + (k.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      set β := 2 * Real.pi * ((l.1 : ℝ) * (x.1 : ℕ) + (l.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      have h1 : Real.sqrt 2 * Real.cos α * (Real.sqrt 2 * Real.sin β) =
          2 * Real.cos α * Real.sin β := by
        calc Real.sqrt 2 * Real.cos α * (Real.sqrt 2 * Real.sin β)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.cos α * Real.sin β) := by ring
          _ = 2 * Real.cos α * Real.sin β := by rw [hsq2]; ring
      have h2 : 2 * Real.cos α * Real.sin β = Real.sin (α + β) - Real.sin (α - β) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hsub : α - β = 2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      have hadd : α + β = 2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      rw [h1, h2, hsub, hadd]
    simp_rw [hpt, Finset.sum_sub_distrib]
    rw [hsin_sum (k.1 + l.1, k.2 + l.2), hsin_sum (k.1 - l.1, k.2 - l.2)]
    simp
  · -- sin * cos
    have hpt : ∀ x : Fin S × Fin S,
        discreteRealMode S k true x * discreteRealMode S l false x =
        Real.sin (2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) +
        Real.sin (2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      unfold discreteRealMode
      set α := 2 * Real.pi * ((k.1 : ℝ) * (x.1 : ℕ) + (k.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      set β := 2 * Real.pi * ((l.1 : ℝ) * (x.1 : ℕ) + (l.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      have h1 : Real.sqrt 2 * Real.sin α * (Real.sqrt 2 * Real.cos β) =
          2 * Real.sin α * Real.cos β := by
        calc Real.sqrt 2 * Real.sin α * (Real.sqrt 2 * Real.cos β)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin α * Real.cos β) := by ring
          _ = 2 * Real.sin α * Real.cos β := by rw [hsq2]; ring
      have h2 : 2 * Real.sin α * Real.cos β = Real.sin (α + β) + Real.sin (α - β) := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hsub : α - β = 2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      have hadd : α + β = 2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      rw [h1, h2, hsub, hadd]
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsin_sum (k.1 + l.1, k.2 + l.2), hsin_sum (k.1 - l.1, k.2 - l.2)]
    simp
  · -- sin * sin
    have hpt : ∀ x : Fin S × Fin S,
        discreteRealMode S k true x * discreteRealMode S l true x =
        Real.cos (2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) -
        Real.cos (2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ)) := by
      intro x
      unfold discreteRealMode
      set α := 2 * Real.pi * ((k.1 : ℝ) * (x.1 : ℕ) + (k.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      set β := 2 * Real.pi * ((l.1 : ℝ) * (x.1 : ℕ) + (l.2 : ℝ) * (x.2 : ℕ)) / (S : ℝ)
      have h1 : Real.sqrt 2 * Real.sin α * (Real.sqrt 2 * Real.sin β) =
          2 * Real.sin α * Real.sin β := by
        calc Real.sqrt 2 * Real.sin α * (Real.sqrt 2 * Real.sin β)
            = (Real.sqrt 2 * Real.sqrt 2) * (Real.sin α * Real.sin β) := by ring
          _ = 2 * Real.sin α * Real.sin β := by rw [hsq2]; ring
      have h2 : 2 * Real.sin α * Real.sin β = Real.cos (α - β) - Real.cos (α + β) := by
        rw [Real.cos_sub, Real.cos_add]; ring
      have hsub : α - β = 2 * Real.pi * (((k.1 - l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 - l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      have hadd : α + β = 2 * Real.pi * (((k.1 + l.1 : ℤ) : ℝ) * (x.1 : ℕ) +
          ((k.2 + l.2 : ℤ) : ℝ) * (x.2 : ℕ)) / (S : ℝ) := by
        dsimp only [α, β]; push_cast; ring
      rw [h1, h2, hsub, hadd]
    simp_rw [hpt, Finset.sum_sub_distrib, hdiff_val, hsum_zero, sub_zero]
    by_cases hkl : k = l <;> simp [hkl, hS_pos.ne']

/-- Exact discrete cutoff Parseval synthesis bound (`v1.tex:742`):
for ANY cutoff `|χ x| ≤ 1` on the `S × S` grid and any scalar coefficients
`z : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ` (when `K_cut < π S`),
`(1 / S²) ∑_x (∑_i z_i χ(x) φ_i(x))² ≤ ∑_i z_i²`. -/
public theorem discrete_cutoff_parseval_synthesis {S : ℕ} (hS : 0 < S)
    {M_cut K_cut : ℝ} (halias : K_cut < Real.pi * (S : ℝ))
    (χ : Fin S × Fin S → ℝ) (hχ : ∀ x, |χ x| ≤ 1)
    (z : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut} → ℝ) :
    ((S : ℝ) ^ 2)⁻¹ *
      (∑ x : Fin S × Fin S,
        (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * (χ x * discreteRealMode S i.2.1 i.1 x)) ^ 2) ≤
      ∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, (z i) ^ 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hfactor : ∀ x : Fin S × Fin S,
      (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        z i * (χ x * discreteRealMode S i.2.1 i.1 x)) ^ 2 ≤
      (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        z i * discreteRealMode S i.2.1 i.1 x) ^ 2 := by
    intro x
    have hpull : (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * (χ x * discreteRealMode S i.2.1 i.1 x)) =
        χ x * ∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * discreteRealMode S i.2.1 i.1 x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull, mul_pow]
    have hχ2 : (χ x) ^ 2 ≤ 1 := by
      have habs := abs_le.mp (hχ x)
      nlinarith [habs.1, habs.2]
    nlinarith [sq_nonneg (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
      z i * discreteRealMode S i.2.1 i.1 x)]
  have hle : ((S : ℝ) ^ 2)⁻¹ *
      (∑ x : Fin S × Fin S,
        (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * (χ x * discreteRealMode S i.2.1 i.1 x)) ^ 2) ≤
      ((S : ℝ) ^ 2)⁻¹ *
      (∑ x : Fin S × Fin S,
        (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * discreteRealMode S i.2.1 i.1 x) ^ 2) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hfactor x) (by positivity)
  have hexact : ((S : ℝ) ^ 2)⁻¹ *
      (∑ x : Fin S × Fin S,
        (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          z i * discreteRealMode S i.2.1 i.1 x) ^ 2) =
      ∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, (z i) ^ 2 := by
    have hexp_sq :
        (∑ x : Fin S × Fin S,
          (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
            z i * discreteRealMode S i.2.1 i.1 x) ^ 2) =
        ∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          ∑ j : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
          ∑ x : Fin S × Fin S,
            z i * discreteRealMode S i.2.1 i.1 x * (z j * discreteRealMode S j.2.1 j.1 x) := by
      have h1 : ∀ x : Fin S × Fin S,
          (∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
            z i * discreteRealMode S i.2.1 i.1 x) ^ 2 =
          ∑ i : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
            ∑ j : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
              z i * discreteRealMode S i.2.1 i.1 x * (z j * discreteRealMode S j.2.1 j.1 x) := by
        intro x; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      simp_rw [h1]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hexp_sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have hinner : ∀ j : Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
        ((S : ℝ) ^ 2)⁻¹ *
          (∑ x : Fin S × Fin S,
            z i * discreteRealMode S i.2.1 i.1 x * (z j * discreteRealMode S j.2.1 j.1 x)) =
        if j = i then (z i) ^ 2 else 0 := by
      intro j
      have hpull : (∑ x : Fin S × Fin S,
            z i * discreteRealMode S i.2.1 i.1 x * (z j * discreteRealMode S j.2.1 j.1 x)) =
          (z i * z j) * ∑ x : Fin S × Fin S,
            discreteRealMode S i.2.1 i.1 x * discreteRealMode S j.2.1 j.1 x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      have hcomm : ((S : ℝ) ^ 2)⁻¹ * ((z i * z j) *
            ∑ x : Fin S × Fin S, discreteRealMode S i.2.1 i.1 x * discreteRealMode S j.2.1 j.1 x) =
          (z i * z j) * (((S : ℝ) ^ 2)⁻¹ *
            ∑ x : Fin S × Fin S, discreteRealMode S i.2.1 i.1 x * discreteRealMode S j.2.1 j.1 x) := by
        ring
      rw [hcomm, discrete_grid_real_mode_orthonormal hS halias i.2.2 j.2.2 i.1 j.1]
      have heq_iff : (i.2.1 = j.2.1 ∧ i.1 = j.1) ↔ j = i := by
        constructor
        · rintro ⟨h1, h2⟩
          exact Prod.ext h2.symm (Subtype.ext h1.symm)
        · rintro rfl; exact ⟨rfl, rfl⟩
      by_cases hji : j = i
      · subst hji; simp [sq]
      · have hne : ¬ (i.2.1 = j.2.1 ∧ i.1 = j.1) := fun h => hji (heq_iff.mp h)
        rw [ite_eq_right hne, ite_eq_right hji]
        ring
    simp_rw [hinner]
    simp
  linarith only [hle, hexact]

/-! ### 4. Exact Bracket Carrier-Weight Sum Bound (`v1.tex:699–704`, key for `eq:bracketpair`) -/

/-- Exact 2D Euclidean triangle inequality on `ℤ × ℤ` via `Real.sqrt (freqNormSq _)`. -/
private lemma sqrt_freqNormSq_add_le (a b : ℤ × ℤ) :
    Real.sqrt (freqNormSq (a.1 + b.1, a.2 + b.2)) ≤
      Real.sqrt (freqNormSq a) + Real.sqrt (freqNormSq b) := by
  have h1 : 0 ≤ freqNormSq a := by unfold freqNormSq; positivity
  have h2 : 0 ≤ freqNormSq b := by unfold freqNormSq; positivity
  have hcs : ((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) ^ 2 ≤
      freqNormSq a * freqNormSq b := by
    unfold freqNormSq
    nlinarith [sq_nonneg ((a.1 : ℝ) * (b.2 : ℝ) - (a.2 : ℝ) * (b.1 : ℝ))]
  have hdot : (a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ) ≤
      Real.sqrt (freqNormSq a) * Real.sqrt (freqNormSq b) := by
    rw [← Real.sqrt_mul h1]
    calc (a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)
        ≤ |(a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)| := le_abs_self _
      _ = Real.sqrt (((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (freqNormSq a * freqNormSq b) := Real.sqrt_le_sqrt hcs
  have hsq : freqNormSq (a.1 + b.1, a.2 + b.2) ≤
      (Real.sqrt (freqNormSq a) + Real.sqrt (freqNormSq b)) ^ 2 := by
    have hA : (Real.sqrt (freqNormSq a)) ^ 2 = freqNormSq a := Real.sq_sqrt h1
    have hB : (Real.sqrt (freqNormSq b)) ^ 2 = freqNormSq b := Real.sq_sqrt h2
    have hexp : freqNormSq (a.1 + b.1, a.2 + b.2) =
        freqNormSq a + freqNormSq b + 2 * ((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) := by
      unfold freqNormSq; push_cast; ring
    nlinarith only [hexp, hA, hB, hdot]
  calc Real.sqrt (freqNormSq (a.1 + b.1, a.2 + b.2))
      ≤ Real.sqrt ((Real.sqrt (freqNormSq a) + Real.sqrt (freqNormSq b)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (freqNormSq a) + Real.sqrt (freqNormSq b) :=
        Real.sqrt_sq (by positivity)

private lemma freq2PiNorm_eq_two_pi_mul_sqrt (k : ℤ × ℤ) :
    freq2PiNorm k = (2 * Real.pi) * Real.sqrt (freqNormSq k) := by
  unfold freq2PiNorm freq2PiNormSq
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Exact bracket carrier-weight sum bound (`v1.tex:699–704`, key for `eq:bracketpair`):
for any carrier `n : ℤ × ℤ` and `2 * Real.pi ≤ M`,
`∑_{k, l ∈ 𝒜} (if |l| ≤ |k| ∧ k + l = n then |2π k|⁻³ |2π l|⁻¹ else 0) ≤ (4248 / (2π)²) / (M + |2π n|)²`. -/
public theorem bracket_carrier_weight_sum {M K : ℝ} (hM : 2 * Real.pi ≤ M) (n : ℤ × ℤ) :
    (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
      if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
        (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
      else 0) ≤
    (4248 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hMpos : 0 < M := lt_of_lt_of_le h2pi hM
  have hn_nn : 0 ≤ freq2PiNorm n := by unfold freq2PiNorm; positivity
  have hMn_pos : 0 < M + freq2PiNorm n := by linarith
  -- Collapse the `k` sum since `k + l = n` uniquely determines `k = (n.1 - l.1, n.2 - l.2)`
  have hcollapse :
      (∑ k ∈ annulusInt M K, ∑ l ∈ annulusInt M K,
        if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0) ≤
      ∑ l ∈ annulusInt M K,
        if (n.1 - l.1, n.2 - l.2) ∈ annulusInt M K ∧
           freqNormSq l ≤ freqNormSq (n.1 - l.1, n.2 - l.2) then
          (freq2PiNorm (n.1 - l.1, n.2 - l.2))⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun l _ => ?_
    let k0 : ℤ × ℤ := (n.1 - l.1, n.2 - l.2)
    have hsingle : ∀ k ∈ annulusInt M K,
        (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
        else 0) =
        if k = k0 then
          (if freqNormSq l ≤ freqNormSq k0 then
            (freq2PiNorm k0)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ else 0)
        else 0 := by
      intro k _
      by_cases hk0 : k = k0
      · subst hk0
        have hadd : (k0.1 + l.1, k0.2 + l.2) = n := Prod.ext (by dsimp [k0]; omega) (by dsimp [k0]; omega)
        simp [hadd]
      · have hne : (k.1 + l.1, k.2 + l.2) ≠ n := by
          intro heq
          apply hk0
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          exact Prod.ext (by dsimp [k0]; omega) (by dsimp [k0]; omega)
        simp [hk0, hne]
    rw [Finset.sum_congr rfl hsingle]
    simp only [Finset.sum_ite_eq']
    by_cases h1 : k0 ∈ annulusInt M K <;> by_cases h2 : freqNormSq l ≤ freqNormSq k0 <;>
      simp [k0, h1, h2]
  -- Threshold `R0 := max (M / (2π)) (2 * √(freqNormSq n))`
  set R0 : ℝ := max (M / (2 * Real.pi)) (2 * Real.sqrt (freqNormSq n))
  have hR0_ge1 : 1 ≤ R0 := by
    have : 1 ≤ M / (2 * Real.pi) := (one_le_div h2pi).mpr hM
    exact le_trans this (le_max_left _ _)
  have hR0_pos : 0 < R0 := by linarith
  have h2piR0_ge : (M + freq2PiNorm n) / 2 ≤ (2 * Real.pi) * R0 := by
    have h1 : M ≤ (2 * Real.pi) * R0 := by
      have := le_max_left (M / (2 * Real.pi)) (2 * Real.sqrt (freqNormSq n))
      have hmul := mul_le_mul_of_nonneg_left this h2pi.le
      have hcancel : (2 * Real.pi) * (M / (2 * Real.pi)) = M := by field_simp [h2pi.ne']
      linarith
    have h2 : 2 * freq2PiNorm n ≤ (2 * Real.pi) * R0 := by
      rw [freq2PiNorm_eq_two_pi_mul_sqrt]
      have := le_max_right (M / (2 * Real.pi)) (2 * Real.sqrt (freqNormSq n))
      nlinarith [h2pi]
    linarith
  have h2piR0_le : (2 * Real.pi) * R0 ≤ 2 * (M + freq2PiNorm n) := by
    dsimp only [R0]
    rw [mul_max_of_nonneg _ _ h2pi.le]
    have h1 : (2 * Real.pi) * (M / (2 * Real.pi)) = M := by field_simp [h2pi.ne']
    have h2 : (2 * Real.pi) * (2 * Real.sqrt (freqNormSq n)) = 2 * freq2PiNorm n := by
      rw [freq2PiNorm_eq_two_pi_mul_sqrt]; ring
    rw [h1, h2]
    exact max_le (by linarith) (by linarith)
  -- Split `annulusInt M K` into `S1` (`|l| ≤ R0`) and `S2` (`|l| > R0`)
  let f : ℤ × ℤ → ℝ := fun l =>
    if (n.1 - l.1, n.2 - l.2) ∈ annulusInt M K ∧
       freqNormSq l ≤ freqNormSq (n.1 - l.1, n.2 - l.2) then
      (freq2PiNorm (n.1 - l.1, n.2 - l.2))⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
    else 0
  have hf_nn : ∀ l, 0 ≤ f l := fun l => by
    dsimp only [f]; split_ifs
    · unfold freq2PiNorm; positivity
    · exact le_rfl
  let S1 := (annulusInt M K).filter fun l => Real.sqrt (freqNormSq l) ≤ R0
  let S2 := (annulusInt M K).filter fun l => ¬ (Real.sqrt (freqNormSq l) ≤ R0)
  have hsplit : (∑ l ∈ annulusInt M K, f l) = (∑ l ∈ S1, f l) + (∑ l ∈ S2, f l) :=
    (Finset.sum_filter_add_sum_filter_not (annulusInt M K) _ f).symm
  -- Bound S1 using `|2π k| ≥ (M + |2π n|) / 3` and `disk_inv_norm_sum_le`
  have hS1_bound : (∑ l ∈ S1, f l) ≤ (1944 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by
    have hS1_sub : S1 ⊆ (latticeDisk R0).erase 0 := by
      intro l hl
      have hmem := (Finset.mem_filter.mp hl).1
      have hle := (Finset.mem_filter.mp hl).2
      have hne0 : l ≠ 0 := (Finset.mem_filter.mp hmem).2.1
      rw [Finset.mem_erase]
      refine ⟨hne0, (mem_latticeDisk_iff hR0_pos.le).mpr ?_⟩
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rwa [Real.sq_sqrt (by unfold freqNormSq; positivity)] at hsq
    have hterm : ∀ l ∈ S1,
        f l ≤ (27 / (M + freq2PiNorm n) ^ 3) * ((2 * Real.pi)⁻¹ * (Real.sqrt (freqNormSq l))⁻¹) := by
      intro l _
      dsimp only [f]
      split_ifs with hcond
      · rcases hcond with ⟨hk_mem, hlk⟩
        set k0 : ℤ × ℤ := (n.1 - l.1, n.2 - l.2)
        have hk_ge_M : M ≤ freq2PiNorm k0 := by
          have hlo := (Finset.mem_filter.mp hk_mem).2.2.1
          rw [freq2PiNorm_eq_two_pi_mul_sqrt]
          have hsq := Real.sqrt_le_sqrt hlo
          rw [Real.sqrt_sq (by positivity)] at hsq
          have hmul := mul_le_mul_of_nonneg_left hsq h2pi.le
          have hcancel : (2 * Real.pi) * (M / (2 * Real.pi)) = M := by field_simp [h2pi.ne']
          linarith
        have htri : freq2PiNorm n ≤ 2 * freq2PiNorm k0 := by
          rw [freq2PiNorm_eq_two_pi_mul_sqrt, freq2PiNorm_eq_two_pi_mul_sqrt]
          have hkl : (k0.1 + l.1, k0.2 + l.2) = n := Prod.ext (by dsimp [k0]; omega) (by dsimp [k0]; omega)
          have ht := sqrt_freqNormSq_add_le k0 l
          rw [hkl] at ht
          have hle_sqrt : Real.sqrt (freqNormSq l) ≤ Real.sqrt (freqNormSq k0) := Real.sqrt_le_sqrt hlk
          nlinarith [h2pi]
        have hk_lower : (M + freq2PiNorm n) / 3 ≤ freq2PiNorm k0 := by linarith
        have hk_inv : (freq2PiNorm k0)⁻¹ ≤ 3 / (M + freq2PiNorm n) := by
          rw [← one_div]
          calc 1 / freq2PiNorm k0 ≤ 1 / ((M + freq2PiNorm n) / 3) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_lower
            _ = 3 / (M + freq2PiNorm n) := by field_simp [hMn_pos.ne']
        have hk_cube : (freq2PiNorm k0)⁻¹ ^ 3 ≤ 27 / (M + freq2PiNorm n) ^ 3 := by
          have h3 := pow_le_pow_left₀ (by unfold freq2PiNorm; positivity) hk_inv 3
          have hr : (3 / (M + freq2PiNorm n)) ^ 3 = 27 / (M + freq2PiNorm n) ^ 3 := by
            rw [div_pow]; norm_num
          linarith only [h3, hr]
        rw [freq2PiNorm_eq_two_pi_mul_sqrt l, mul_inv]
        exact mul_le_mul_of_nonneg_right hk_cube (by positivity)
      · positivity
    calc (∑ l ∈ S1, f l)
        ≤ ∑ l ∈ S1, (27 / (M + freq2PiNorm n) ^ 3) * ((2 * Real.pi)⁻¹ * (Real.sqrt (freqNormSq l))⁻¹) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ l ∈ (latticeDisk R0).erase 0,
            (27 / (M + freq2PiNorm n) ^ 3) * ((2 * Real.pi)⁻¹ * (Real.sqrt (freqNormSq l))⁻¹) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ => by positivity)
      _ = (27 / (M + freq2PiNorm n) ^ 3) * ((2 * Real.pi)⁻¹ *
            ∑ l ∈ (latticeDisk R0).erase 0, (Real.sqrt (freqNormSq l))⁻¹) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (27 / (M + freq2PiNorm n) ^ 3) * ((2 * Real.pi)⁻¹ * (36 * R0)) := by
          gcongr; exact disk_inv_norm_sum_le hR0_ge1
      _ = (972 / (2 * Real.pi) ^ 2) * (((2 * Real.pi) * R0) / (M + freq2PiNorm n) ^ 3) := by
          field_simp [h2pi.ne', hMn_pos.ne']; ring
      _ ≤ (972 / (2 * Real.pi) ^ 2) * ((2 * (M + freq2PiNorm n)) / (M + freq2PiNorm n) ^ 3) := by
          gcongr
      _ = (1944 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by
          field_simp [h2pi.ne', hMn_pos.ne']; ring
  -- Bound S2 using `|l| > R0 ≥ 2 |n|` → `|k| ≥ |l| / 2`, so `|2π k|⁻³ |2π l|⁻¹ ≤ 8 / (2π R0) * |2π l|⁻³`
  have hS2_bound : (∑ l ∈ S2, f l) ≤ (2304 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by
    have hM2 : 2 * Real.pi ≤ (2 * Real.pi) * R0 := by nlinarith [hR0_ge1, h2pi]
    have hS2_sub : S2 ⊆ annulusInt ((2 * Real.pi) * R0) K := by
      intro l hl
      have hmem := (Finset.mem_filter.mp hl).1
      have hgt : R0 < Real.sqrt (freqNormSq l) := lt_of_not_ge (Finset.mem_filter.mp hl).2
      have hmem' := Finset.mem_filter.mp hmem
      rw [annulusInt, Finset.mem_filter]
      refine ⟨hmem'.1, hmem'.2.1, ?_, hmem'.2.2.2⟩
      have hR0_eq : ((2 * Real.pi) * R0) / (2 * Real.pi) = R0 := by field_simp [h2pi.ne']
      rw [hR0_eq]
      have hsq := pow_le_pow_left₀ hR0_pos.le hgt.le 2
      rwa [Real.sq_sqrt (by unfold freqNormSq; positivity)] at hsq
    have hterm : ∀ l ∈ S2,
        f l ≤ (8 / ((2 * Real.pi) * R0)) * (freq2PiNorm l)⁻¹ ^ 3 := by
      intro l hl
      have hgt : R0 < Real.sqrt (freqNormSq l) := lt_of_not_ge (Finset.mem_filter.mp hl).2
      dsimp only [f]
      split_ifs with hcond
      · set k0 : ℤ × ℤ := (n.1 - l.1, n.2 - l.2)
        have h2n_lt : 2 * Real.sqrt (freqNormSq n) < Real.sqrt (freqNormSq l) :=
          lt_of_le_of_lt (le_max_right _ _) hgt
        -- `|l| = |n - k0| ≤ |n| + |k0|` (using `(-k0.1, -k0.2)`)
        have htri : Real.sqrt (freqNormSq l) ≤
            Real.sqrt (freqNormSq n) + Real.sqrt (freqNormSq k0) := by
          have h1 : (n.1 + (-k0.1), n.2 + (-k0.2)) = l := Prod.ext (by dsimp [k0]; omega) (by dsimp [k0]; omega)
          have ht := sqrt_freqNormSq_add_le n (-k0.1, -k0.2)
          rw [h1] at ht
          have hneg : freqNormSq (-k0.1, -k0.2) = freqNormSq k0 := by
            unfold freqNormSq; push_cast; ring
          rwa [hneg] at ht
        have hk_ge_half : freq2PiNorm l / 2 ≤ freq2PiNorm k0 := by
          rw [freq2PiNorm_eq_two_pi_mul_sqrt, freq2PiNorm_eq_two_pi_mul_sqrt]
          nlinarith [h2pi, htri, h2n_lt]
        have hl_pos : 0 < freq2PiNorm l := by
          rw [freq2PiNorm_eq_two_pi_mul_sqrt]; nlinarith [h2pi, hgt, hR0_pos]
        have hk_inv : (freq2PiNorm k0)⁻¹ ≤ 2 * (freq2PiNorm l)⁻¹ := by
          rw [← one_div, ← one_div]
          calc 1 / freq2PiNorm k0 ≤ 1 / (freq2PiNorm l / 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_ge_half
            _ = 2 * (1 / freq2PiNorm l) := by ring
        have hk_cube : (freq2PiNorm k0)⁻¹ ^ 3 ≤ 8 * (freq2PiNorm l)⁻¹ ^ 3 := by
          have h3 := pow_le_pow_left₀ (by unfold freq2PiNorm; positivity) hk_inv 3
          have hr : (2 * (freq2PiNorm l)⁻¹) ^ 3 = 8 * (freq2PiNorm l)⁻¹ ^ 3 := by ring
          linarith only [h3, hr]
        have hl_inv : (freq2PiNorm l)⁻¹ ≤ ((2 * Real.pi) * R0)⁻¹ := by
          have hle : (2 * Real.pi) * R0 ≤ freq2PiNorm l := by
            rw [freq2PiNorm_eq_two_pi_mul_sqrt]; nlinarith [h2pi, hgt]
          exact inv_anti₀ (by positivity) hle
        have hstep1 := mul_le_mul_of_nonneg_right hk_cube (by positivity : 0 ≤ (freq2PiNorm l)⁻¹)
        have hstep2 := mul_le_mul_of_nonneg_left hl_inv (by positivity : 0 ≤ 8 * (freq2PiNorm l)⁻¹ ^ 3)
        have hrhs : 8 * (freq2PiNorm l)⁻¹ ^ 3 * ((2 * Real.pi) * R0)⁻¹ =
            (8 / ((2 * Real.pi) * R0)) * (freq2PiNorm l)⁻¹ ^ 3 := by ring
        linarith only [hstep1, hstep2, hrhs]
      · unfold freq2PiNorm; positivity
    calc (∑ l ∈ S2, f l)
        ≤ ∑ l ∈ S2, (8 / ((2 * Real.pi) * R0)) * (freq2PiNorm l)⁻¹ ^ 3 :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ l ∈ annulusInt ((2 * Real.pi) * R0) K,
            (8 / ((2 * Real.pi) * R0)) * (freq2PiNorm l)⁻¹ ^ 3 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by unfold freq2PiNorm; positivity)
      _ = (8 / ((2 * Real.pi) * R0)) *
            ∑ l ∈ annulusInt ((2 * Real.pi) * R0) K, (freq2PiNorm l)⁻¹ ^ 3 := by
          rw [← Finset.mul_sum]
      _ ≤ (8 / ((2 * Real.pi) * R0)) * ((72 / (2 * Real.pi) ^ 2) / ((2 * Real.pi) * R0)) := by
          gcongr; exact annulus_inv_cube_sum hM2
      _ = (576 / (2 * Real.pi) ^ 2) / ((2 * Real.pi) * R0) ^ 2 := by ring
      _ ≤ (576 / (2 * Real.pi) ^ 2) / ((M + freq2PiNorm n) / 2) ^ 2 := by
          gcongr
      _ = (2304 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by
          field_simp [h2pi.ne', hMn_pos.ne']; ring
  have hadd_const : (1944 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 +
      (2304 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 =
      (4248 / (2 * Real.pi) ^ 2) / (M + freq2PiNorm n) ^ 2 := by ring
  linarith only [hcollapse, hsplit, hS1_bound, hS2_bound, hadd_const]

end PCMMassGap
