-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, slowly varying fields on a torus

The fields `sin(θ x) / θ` and `cos(θ x) / θ` with `θ = 2 π / n`, where `x` is one of the two coordinates. The sum of the products of
their increments is the same at every site and tends to the product of the displacements.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators
open Filter Topology

/-- One of the two coordinates of a displacement. -/
def alpCo (i : Bool) (u : LatticeSite) : ℤ := if i then u.2 else u.1

/-- The momentum `2 π / n`. -/
noncomputable def alpTh (n : ℕ) : ℝ := 2 * Real.pi / n

/-- The two slowly varying fields in the direction `i`. -/
noncomputable def alpWave (n : ℕ) (i j : Bool) (x : TorusSite n) : ℝ :=
  (alpTh n)⁻¹ * (if j then Real.sin (alpTh n * ((if i then x.2 else x.1).val : ℝ))
    else Real.cos (alpTh n * ((if i then x.2 else x.1).val : ℝ)))

/-- Sum of the products of the increments of the two fields. -/
noncomputable def alpKap (n : ℕ) (a b : ℝ) : ℝ :=
  (alpTh n)⁻¹ ^ 2 * (1 - Real.cos (alpTh n * a) - Real.cos (alpTh n * b) + Real.cos (alpTh n * (a - b)))

lemma alpTh_pos (n : ℕ) [NeZero n] : 0 < alpTh n := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  unfold alpTh; positivity

/-- The phase of a shifted site, up to a multiple of `2 π`. -/
lemma alp_phase (n : ℕ) [NeZero n] (u : ZMod n) (k : ℤ) :
    ∃ q : ℤ, alpTh n * ((u + (k : ZMod n)).val : ℝ) = alpTh n * (u.val : ℝ) + alpTh n * k + q * (2 * Real.pi) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have h1 : (((u + (k : ZMod n)).val : ℤ) : ZMod n) = ((u.val + k : ℤ) : ZMod n) := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1
  refine ⟨-q, ?_⟩
  have h2 : ((u + (k : ZMod n)).val : ℝ) = u.val + k - n * q := by
    have h3 : (((u + (k : ZMod n)).val : ℤ) : ℝ) = ((u.val + k - n * q : ℤ) : ℝ) := by
      congr 1; linarith
    push_cast at h3; exact h3
  rw [h2]; unfold alpTh; push_cast; field_simp; ring

/-- The increments of the two fields. -/
lemma alp_wave_pair (n : ℕ) [NeZero n] (i : Bool) (O : TorusSite n) (u v : LatticeSite) :
    ∑ j : Bool, (alpWave n i j (O + projTorus n u) - alpWave n i j O) * (alpWave n i j (O + projTorus n v) - alpWave n i j O) =
      alpKap n (alpCo i u) (alpCo i v) := by
  set o : ZMod n := if i then O.2 else O.1 with ho
  have hc : ∀ w : LatticeSite, (if i then (O + projTorus n w).2 else (O + projTorus n w).1) = o + ((alpCo i w : ℤ) : ZMod n) := by
    intro w; rw [ho]; unfold alpCo projTorus; cases i <;> simp
  obtain ⟨p, hp⟩ := alp_phase n o (alpCo i u)
  obtain ⟨q, hq⟩ := alp_phase n o (alpCo i v)
  have s1 : ∀ (x : ℝ) (m : ℤ), Real.sin (x + m * (2 * Real.pi)) = Real.sin x := Real.sin_add_int_mul_two_pi
  have s2 : ∀ (x : ℝ) (m : ℤ), Real.cos (x + m * (2 * Real.pi)) = Real.cos x := Real.cos_add_int_mul_two_pi
  unfold alpWave
  rw [Fintype.sum_bool]
  simp only [hc, ite_true, Bool.false_eq_true, ite_false, ← ho, hp, hq, s1, s2]
  unfold alpKap
  rw [mul_sub (alpTh n)]
  set x := alpTh n * (o.val : ℝ)
  set a := alpTh n * (alpCo i u : ℝ)
  set b := alpTh n * (alpCo i v : ℝ)
  rw [Real.sin_add, Real.sin_add, Real.cos_add, Real.cos_add, Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq x
  linear_combination ((alpTh n)⁻¹ ^ 2) * (Real.cos a * Real.cos b + Real.sin a * Real.sin b - Real.cos a - Real.cos b + 1) * h1

lemma alpKap_eq (n : ℕ) (a b : ℝ) : alpKap n a b =
    ((alpTh n)⁻¹ * Real.sin (alpTh n * a)) * ((alpTh n)⁻¹ * Real.sin (alpTh n * b)) +
      ((alpTh n)⁻¹ * (1 - Real.cos (alpTh n * a))) * ((alpTh n)⁻¹ * (1 - Real.cos (alpTh n * b))) := by
  unfold alpKap; rw [mul_sub (alpTh n), Real.cos_sub]; ring

lemma alp_sin_le (n : ℕ) [NeZero n] (a : ℝ) : |(alpTh n)⁻¹ * Real.sin (alpTh n * a)| ≤ |a| := by
  have hθ := alpTh_pos n
  rw [abs_mul, abs_of_pos (inv_pos.mpr hθ), inv_mul_le_iff₀ hθ]
  calc _ ≤ |alpTh n * a| := Real.abs_sin_le_abs
    _ = _ := by rw [abs_mul, abs_of_pos hθ]

lemma alp_cos_le (n : ℕ) [NeZero n] (a : ℝ) : |(alpTh n)⁻¹ * (1 - Real.cos (alpTh n * a))| ≤ |a| := by
  have hθ := alpTh_pos n
  rw [abs_mul, abs_of_pos (inv_pos.mpr hθ), inv_mul_le_iff₀ hθ]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := alpTh n * a)
  have h2 := Real.cos_le_one (alpTh n * a)
  have h3 := Real.neg_one_le_cos (alpTh n * a)
  have e : alpTh n * |a| = |alpTh n * a| := by rw [abs_mul, abs_of_pos hθ]
  rw [abs_of_nonneg (by linarith), e]
  rcases le_total |alpTh n * a| 2 with h | h
  · have h4 := sq_abs (alpTh n * a)
    nlinarith [abs_nonneg (alpTh n * a)]
  · linarith

/-- Bound by the displacements. -/
lemma alpKap_le (n : ℕ) [NeZero n] (a b : ℝ) : |alpKap n a b| ≤ 2 * (|a| * |b|) := by
  rw [alpKap_eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul ((alpTh n)⁻¹ * Real.sin (alpTh n * a)), abs_mul ((alpTh n)⁻¹ * (1 - Real.cos (alpTh n * a)))]
  have h1 := mul_le_mul (alp_sin_le n a) (alp_sin_le n b) (abs_nonneg _) (abs_nonneg a)
  have h2 := mul_le_mul (alp_cos_le n a) (alp_cos_le n b) (abs_nonneg _) (abs_nonneg a)
  linarith

lemma alpTh_tendsto : Tendsto (fun n : ℕ => alpTh (n + 1)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (alpTh_pos (n + 1)).ne'⟩
  unfold alpTh
  exact (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)

/-- The limit is the product of the displacements. -/
lemma alpKap_tendsto (a b : ℝ) : Tendsto (fun n : ℕ => alpKap (n + 1) a b) atTop (𝓝 (a * b)) := by
  have hs : ∀ a : ℝ, Tendsto (fun n : ℕ => (alpTh (n + 1))⁻¹ * Real.sin (alpTh (n + 1) * a)) atTop (𝓝 a) := fun a => by
    have h1 : HasDerivAt (fun t : ℝ => Real.sin (t * a)) (Real.cos (0 * a) * (1 * a)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const a).sin
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp h1).comp alpTh_tendsto
    simpa [Function.comp_def, smul_eq_mul] using h2
  have hc : ∀ a : ℝ, Tendsto (fun n : ℕ => (alpTh (n + 1))⁻¹ * (1 - Real.cos (alpTh (n + 1) * a))) atTop (𝓝 0) := fun a => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - Real.cos (t * a)) (-(-Real.sin (0 * a) * (1 * a))) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const a).cos).const_sub 1
      exact this
    have h2 := (hasDerivAt_iff_tendsto_slope_zero.mp h1).comp alpTh_tendsto
    simpa [Function.comp_def, smul_eq_mul] using h2
  have h := ((hs a).mul (hs b)).add ((hc a).mul (hc b))
  rw [mul_zero, add_zero] at h
  exact h.congr fun n => (alpKap_eq (n + 1) a b).symm

/-- Size of the fields. -/
lemma alpWave_le (n : ℕ) [NeZero n] (i j : Bool) (x : TorusSite n) : |alpWave n i j x| ≤ n := by
  have hθ := alpTh_pos n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have h1 : (alpTh n)⁻¹ ≤ n := by
    unfold alpTh
    rw [inv_div, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  unfold alpWave
  rw [abs_mul, abs_of_pos (inv_pos.mpr hθ)]
  calc _ ≤ (alpTh n)⁻¹ * 1 := mul_le_mul_of_nonneg_left
        (by split_ifs <;> first | exact Real.abs_sin_le_one _ | exact Real.abs_cos_le_one _) (inv_pos.mpr hθ).le
    _ ≤ _ := by rw [mul_one]; exact h1

end PCMMassGap
