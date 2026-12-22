-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Finite-Dimensional Gaussian Isserlis–Wick Moments, Multi-Layer Schur Covariance
Factorization, Exact Doubled Layer-Kinetic Telescoping & Torus Winding Error Bounds

Pure Lean proofs advancing both Section 3 (bulk canonical Gaussian contractions) and Section 4
(multi-layer Gaussian Schur-complement covariance, exact doubled kinetic telescoping, and
finite-vs-infinite exponential winding bounds) with ZERO extra axioms:

1. **Pure-Lean Isserlis–Wick 1st, 2nd & 4th Moment Identities for `centeredGaussProb Q`:**
   - `centeredGaussProb_wick_moments`: `∫ z, z i ∂γ_Q = 0`,
     `∫ z, z i * z j ∂γ_Q = Cov i j` (`Q * Cov = 1`), and
     `∫ z, z i * z j * z k * z l ∂γ_Q = Cov i j * Cov k l + Cov i k * Cov j l + Cov i l * Cov j k`.
   - `centeredGaussProb_quad_expect`: `∫ z, dotProduct z (A *ᵥ z) ∂γ_Q = (A * Cov).trace`.
2. **Exact Multi-Layer Schur-Complement Covariance & Exact Doubled Kinetic Telescoping (`-3 d`):**
   - `multiLayerSchurEquiv`: explicit invertible linear map decoupling `multiLayerScalarMatrix`
     into the pinned top-layer precision `torusK fam s m|_{≠0}` and the `s` conditional layer
     precisions `torusK fam (s - 1 - r) + Q^* Q`.
   - exact covariance identities under
     `centeredGaussProb (multiLayerFullMatrix spec m s eIdx)`:
     - `E[Z_{r, x, a} * Z_{r, y, b}] = δ_{ab} * torusC fam (s - 1 - r) _ x y`,
     - `E[X_{0, x, a} * Z_{r, y, b}] = 0` and `E[Z_{r₁, x, a} * Z_{r₂, y, b}] = 0` (`r₁ ≠ r₂`),
     - `E[⟨X_0, K_s X_0⟩] = M.dim * (m^2 - 1)` and `E[⟨Z_r, (K_{s-1-r} + Q^* Q) Z_r⟩] = M.dim * n_{r+1}^2`,
     - uniform-in-`s` top-layer variance bound `E[(X_{0, x, a})^2] ≤ 5400 * m^4`!
   - `exact_doubled_layer_kinetic_expect`: for EVERY layer `r : Fin (s + 1)`,
     `4 * E_{Q_m}[⟨X_r, K_{s - r} X_r⟩] - E_{Q_{2m}}[⟨X_r, K_{s - r} X_r⟩] = -3 * M.dim` identically!
3. **Finite-vs-Infinite Exponential Winding Error Bounds (`torusK`, `torusC`, `torusP`):**
   - `torusK_sub_inf_le`, `torusC_sub_inf_le`, `torusP_sub_inf_le`: explicit exponential decay
     `O(exp(-c * n / 2))` of the nonzero winding terms `k ≠ (0, 0)` on `TorusSite n`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Exact 1D Gaussian Moments (`k = 0, 1, 2, 3, 4`) -/

private lemma integrable_pow_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hdom : Integrable (fun t : ℝ => Real.exp (-(a / 2) * t ^ 2)) :=
    integrable_exp_neg_mul_sq ha2
  -- Bound `|t|^k * exp(-(a/2) t^2) ≤ C` via `exp((a/2) t^2) ≥ ((a/2) t^2)^k / k!`
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  let C : ℝ := 1 + (Nat.factorial k : ℝ) / (a / 2) ^ k
  have hcont : Continuous (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) :=
    (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
  refine (hdom.const_mul C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  have hsplit : Real.exp (-a * t ^ 2) = Real.exp (-(a / 2) * t ^ 2) * Real.exp (-(a / 2) * t ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  by_cases ht1 : |t| ≤ 1
  · calc |t| ^ k * Real.exp (-(a / 2) * t ^ 2)
        ≤ 1 ^ k * 1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht1 k)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_pos _).le (by positivity)
      _ = 1 := by simp
      _ ≤ C := by dsimp only [C]; linarith [div_nonneg hfac_pos.le (pow_nonneg ha2.le k)]
  · push Not at ht1
    have hpow : |t| ^ k ≤ (t ^ 2) ^ k := by
      have h1 : |t| ≤ t ^ 2 := by nlinarith [sq_abs t]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 k
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg ha2.le (sq_nonneg t)) (k + 1)
    have hterm : ((a / 2) * t ^ 2) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp ((a / 2) * t ^ 2) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hexp
    have hinv : Real.exp (-(a / 2) * t ^ 2) ≤ (Nat.factorial k : ℝ) / ((a / 2) * t ^ 2) ^ k := by
      have hpos_d : 0 < ((a / 2) * t ^ 2) ^ k := pow_pos (mul_pos ha2 (by nlinarith [sq_abs t])) k
      rw [show -(a / 2) * t ^ 2 = -((a / 2) * t ^ 2) by ring, Real.exp_neg, le_div_iff₀ hpos_d]
      have hmul : ((a / 2) * t ^ 2) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp ((a / 2) * t ^ 2) := by
        rw [mul_comm (Nat.factorial k : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hterm
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.exp_pos ((a / 2) * t ^ 2)).le)
      have hcan : (Real.exp ((a / 2) * t ^ 2))⁻¹ * ((Nat.factorial k : ℝ) * Real.exp ((a / 2) * t ^ 2)) =
          (Nat.factorial k : ℝ) := by field_simp [(Real.exp_pos _).ne']
      linarith
    have ht2_pos : 0 < (t ^ 2) ^ k := pow_pos (by nlinarith [sq_abs t]) k
    calc |t| ^ k * Real.exp (-(a / 2) * t ^ 2)
        ≤ (t ^ 2) ^ k * ((Nat.factorial k : ℝ) / ((a / 2) * t ^ 2) ^ k) :=
          mul_le_mul hpow hinv (Real.exp_pos _).le (by positivity)
      _ = (Nat.factorial k : ℝ) / (a / 2) ^ k := by
          rw [mul_pow]; field_simp [ht2_pos.ne', (pow_pos ha2 k).ne']
      _ ≤ C := by dsimp only [C]; linarith

private lemma tendsto_pow_mul_exp_neg_sq_atTop {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) atTop (nhds 0) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  refine squeeze_zero_norm' (a := fun t => ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) * t⁻¹) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by linarith : 0 < t),
      abs_of_pos (Real.exp_pos _)]
    have hexp := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le (sq_nonneg t)) (k + 2)
    have hterm : (a * t ^ 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ≤ Real.exp (a * t ^ 2) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self (k + 1)))).trans hexp
    have hinv : Real.exp (-a * t ^ 2) ≤ (Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1) := by
      have hd : 0 < (a * t ^ 2) ^ (k + 1) := pow_pos (by positivity) _
      rw [show -a * t ^ 2 = -(a * t ^ 2) by ring, Real.exp_neg, le_div_iff₀ hd]
      have hmul : (a * t ^ 2) ^ (k + 1) ≤ (Nat.factorial (k + 1) : ℝ) * Real.exp (a * t ^ 2) := by
        rw [mul_comm (Nat.factorial (k + 1) : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hterm
      have h2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (Real.exp_pos (a * t ^ 2)).le)
      have hcan : (Real.exp (a * t ^ 2))⁻¹ * ((Nat.factorial (k + 1) : ℝ) * Real.exp (a * t ^ 2)) =
          (Nat.factorial (k + 1) : ℝ) := by field_simp [(Real.exp_pos _).ne']
      linarith
    have hpow : t ^ (k + 1) ≤ (t ^ 2) ^ (k + 1) := by
      have : t ≤ t ^ 2 := by nlinarith
      exact pow_le_pow_left₀ (by linarith) this (k + 1)
    have ht_pos : 0 < t := by linarith
    calc t ^ k * Real.exp (-a * t ^ 2)
        ≤ t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a * t ^ 2) ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ t ^ k * ((Nat.factorial (k + 1) : ℝ) / (a ^ (k + 1) * t ^ (k + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [mul_pow]
          exact div_le_div_of_nonneg_left hfac_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hpow (pow_nonneg ha.le _))
      _ = ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)) * t⁻¹ := by
          rw [pow_succ t k]; field_simp [ht_pos.ne', (pow_pos ha (k + 1)).ne']
  · simpa using (tendsto_inv_atTop_zero.const_mul ((Nat.factorial (k + 1) : ℝ) / a ^ (k + 1)))

private lemma integral_gauss_odd {a : ℝ} (k : ℕ) (hk : Odd k) :
    ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) = 0 := by
  have hneg : ∫ t : ℝ, (-t) ^ k * Real.exp (-a * (-t) ^ 2) =
      ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) :=
    integral_neg_eq_self (fun t : ℝ => t ^ k * Real.exp (-a * t ^ 2)) volume
  have hpt : (fun t : ℝ => (-t) ^ k * Real.exp (-a * (-t) ^ 2)) =
      fun t => -(t ^ k * Real.exp (-a * t ^ 2)) := by
    ext t; rw [hk.neg_pow, neg_sq]; ring
  rw [hpt, integral_neg] at hneg
  linarith

private lemma integral_gauss_pow_step {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∫ t : ℝ, t ^ (k + 2) * Real.exp (-a * t ^ 2) =
      ((k + 1 : ℝ) / (2 * a)) * ∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2) := by
  let F : ℝ → ℝ := fun t => -(1 / (2 * a)) * (t ^ (k + 1) * Real.exp (-a * t ^ 2))
  let f : ℝ → ℝ := fun t => t ^ (k + 2) * Real.exp (-a * t ^ 2) -
    ((k + 1 : ℝ) / (2 * a)) * (t ^ k * Real.exp (-a * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t :=
      hasDerivAt_pow (k + 1) t
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-a * s ^ 2))
        (Real.exp (-a * t ^ 2) * (-2 * a * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => -a * s ^ 2) (-2 * a * t) t := by
        have := (hasDerivAt_pow 2 t).const_mul (-a)
        convert this using 1; ring
      exact hsq.exp
    have h3 := (h1.mul h2).const_mul (-(1 / (2 * a)))
    convert h3 using 1
    dsimp only [f]
    push_cast
    have ha_ne : a ≠ 0 := ha.ne'
    have hpow1 : t ^ (k + 2) = t ^ (k + 1) * t := by rw [pow_succ]
    rw [hpow1]
    field_simp [ha_ne]
    ring
  have hf_int : Integrable f :=
    (integrable_pow_mul_exp_neg_sq ha (k + 2)).sub
      ((integrable_pow_mul_exp_neg_sq ha k).const_mul _)
  have hF_top : Tendsto F atTop (nhds 0) := by
    simpa [F] using (tendsto_pow_mul_exp_neg_sq_atTop ha (k + 1)).const_mul (-(1 / (2 * a)))
  have hF_bot : Tendsto F atBot (nhds 0) := by
    have hcomp : Tendsto (fun t : ℝ => F (-t)) atTop (nhds 0) := by
      have hrew : (fun t : ℝ => F (-t)) =
          fun t => (-(1 / (2 * a)) * (-1 : ℝ) ^ (k + 1)) * (t ^ (k + 1) * Real.exp (-a * t ^ 2)) := by
        ext t; dsimp only [F]; rw [neg_sq, show (-t) ^ (k + 1) = (-1 : ℝ) ^ (k + 1) * t ^ (k + 1) by
          rw [← mul_pow]; simp]; ring
      rw [hrew]
      simpa using (tendsto_pow_mul_exp_neg_sq_atTop ha (k + 1)).const_mul (-(1 / (2 * a)) * (-1 : ℝ) ^ (k + 1))
    have hneg : Tendsto (fun t : ℝ => -t) atBot atTop := tendsto_neg_atBot_atTop
    simpa only [Function.comp_def, neg_neg] using hcomp.comp hneg
  have hzero : ∫ t : ℝ, f t = 0 := by
    have h := integral_of_hasDerivAt_of_tendsto hderiv hf_int hF_bot hF_top
    simpa using h
  have hsub : ∫ t : ℝ, f t =
      (∫ t : ℝ, t ^ (k + 2) * Real.exp (-a * t ^ 2)) -
      ((k + 1 : ℝ) / (2 * a)) * (∫ t : ℝ, t ^ k * Real.exp (-a * t ^ 2)) := by
    dsimp only [f]
    rw [integral_sub (integrable_pow_mul_exp_neg_sq ha (k + 2))
      ((integrable_pow_mul_exp_neg_sq ha k).const_mul _), integral_const_mul]
  linarith

private lemma integral_gauss_sq {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, t ^ 2 * Real.exp (-(lam / 2) * t ^ 2)) /
      (∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2)) = lam⁻¹ := by
  have ha : 0 < lam / 2 := half_pos hlam
  have hZ : ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2) = Real.sqrt (Real.pi / (lam / 2)) := by
    simpa [neg_mul] using integral_gaussian (lam / 2)
  have hZ_pos : 0 < ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2) := by
    rw [hZ]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hstep := integral_gauss_pow_step ha 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at hstep
  rw [hstep, mul_div_cancel_right₀ _ hZ_pos.ne']
  field_simp [hlam.ne']

private lemma integral_gauss_fourth {lam : ℝ} (hlam : 0 < lam) :
    (∫ t : ℝ, t ^ 4 * Real.exp (-(lam / 2) * t ^ 2)) /
      (∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2)) = 3 * (lam⁻¹) ^ 2 := by
  have ha : 0 < lam / 2 := half_pos hlam
  have hZ : ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2) = Real.sqrt (Real.pi / (lam / 2)) := by
    simpa [neg_mul] using integral_gaussian (lam / 2)
  have hZ_pos : 0 < ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2) := by
    rw [hZ]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos ha)
  have hstep4 := integral_gauss_pow_step ha 2
  have hstep2 := integral_gauss_pow_step ha 0
  simp only [Nat.cast_zero, zero_add, pow_zero, one_mul] at hstep2
  have h4 : ∫ t : ℝ, t ^ 4 * Real.exp (-(lam / 2) * t ^ 2) =
      (((2 : ℝ) + 1) / (2 * (lam / 2))) * ((1 / (2 * (lam / 2))) *
        ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2)) := by
    push_cast at hstep4
    have h4' : ∫ t : ℝ, t ^ 4 * Real.exp (-(lam / 2) * t ^ 2) =
        (((2 : ℝ) + 1) / (2 * (lam / 2))) * ∫ t : ℝ, t ^ 2 * Real.exp (-(lam / 2) * t ^ 2) := by
      simpa only [show (2 : ℕ) + 2 = 4 by rfl, neg_mul] using hstep4
    have h2' : ∫ t : ℝ, t ^ 2 * Real.exp (-(lam / 2) * t ^ 2) =
        (1 / (2 * (lam / 2))) * ∫ t : ℝ, Real.exp (-(lam / 2) * t ^ 2) := by
      simpa only [neg_mul] using hstep2
    rw [h4', h2']
  rw [h4, ← mul_assoc, mul_div_cancel_right₀ _ hZ_pos.ne']
  field_simp [hlam.ne']
  ring

/-! ### 2. Pure-Lean Isserlis–Wick 1st, 2nd & 4th Moments for `centeredGaussProb Q` -/

private lemma integrable_fin_prod_gw {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    exact integrable_const 1
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl)

private lemma integral_pi_prod_gw {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    (∫ x : Fin N → ℝ, ∏ i : Fin N, f i (x i)) = ∏ i : Fin N, ∫ t : ℝ, f i t := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    simp [MeasureTheory.integral_const, measureReal_def, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have heq : ∀ x : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), f i (x i)) =
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (e x) := fun x => by
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl
    simp_rw [heq]
    rw [hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)),
      MeasureTheory.integral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)),
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Exact factorized moment for a diagonal Gaussian `∏ a, exp(-(lam a / 2) y a ^ 2)` divided by
its partition function `∏ a, Z_a`: for any polynomial weight `∏ a, (y a)^(m a)` (`m : Fin N → ℕ`),
the ratio equals `∏ a, (∫ t, t^(m a) exp(-(lam a / 2) t^2)) / (∫ t, exp(-(lam a / 2) t^2))`! -/
private lemma diag_gauss_monomial_ratio {N : ℕ} (lam : Fin N → ℝ) (hlam : ∀ a, 0 < lam a)
    (deg : Fin N → ℕ) :
    (∫ y : Fin N → ℝ, (∏ a : Fin N, y a ^ deg a) * (∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2))) /
      (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2)) =
    ∏ a : Fin N,
      (∫ t : ℝ, t ^ deg a * Real.exp (-(lam a / 2) * t ^ 2)) /
        (∫ t : ℝ, Real.exp (-(lam a / 2) * t ^ 2)) := by
  have hnum_eq : (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
        (∏ a : Fin N, Real.exp (-(lam a / 2) * y a ^ 2))) =
      fun y => ∏ a : Fin N, (y a ^ deg a * Real.exp (-(lam a / 2) * y a ^ 2)) := by
    ext y; rw [← Finset.prod_mul_distrib]
  rw [hnum_eq]
  have hint_num : ∀ a : Fin N, Integrable (fun t : ℝ => t ^ deg a * Real.exp (-(lam a / 2) * t ^ 2)) :=
    fun a => integrable_pow_mul_exp_neg_sq (half_pos (hlam a)) (deg a)
  have hint_den : ∀ a : Fin N, Integrable (fun t : ℝ => Real.exp (-(lam a / 2) * t ^ 2)) :=
    fun a => integrable_exp_neg_mul_sq (half_pos (hlam a))
  rw [integral_pi_prod_gw _ hint_num, integral_pi_prod_gw _ hint_den, Finset.prod_div_distrib]

/-- Exact 1st, 2nd & 4th Isserlis–Wick moments under `centeredGaussProb Q` for ANY symmetric
positive-definite `Q : Matrix (Fin N) (Fin N) ℝ` with inverse `Cov` (`Q * Cov = 1`),
proved purely in Lean via orthogonal diagonalization (no Laplace input)! -/
public theorem centeredGaussProb_wick_moments {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) :
    (∀ i : Fin N, Integrable (fun z : Fin N → ℝ => z i) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i ∂(centeredGaussProb Q) = 0) ∧
    (∀ i j : Fin N, Integrable (fun z : Fin N → ℝ => z i * z j) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i * z j ∂(centeredGaussProb Q) = Cov i j) ∧
    (∀ i j k l : Fin N,
      Integrable (fun z : Fin N → ℝ => z i * z j * z k * z l) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i * z j * z k * z l ∂(centeredGaussProb Q) =
        Cov i j * Cov k l + Cov i k * Cov j l + Cov i l * Cov j k) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lamQ : Fin N → ℝ := hQ.eigenvalues
  have hstarU : star U = Uᵀ := rfl
  have hspec : Q = U * Matrix.diagonal lamQ * Uᵀ := by
    rw [← hstarU]
    simpa [U, lamQ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hQ.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
    simpa [U, hstarU] using this
  have hUT_mul : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
    simpa [U, hstarU] using this
  have heig_pos : ∀ a : Fin N, 0 < lamQ a := by
    intro a
    let v : Fin N → ℝ := hQ.eigenvectorBasis a
    have hv_norm : ∑ x : Fin N, v x ^ 2 = 1 := by
      have h1 := hQ.eigenvectorBasis.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin N, ‖v x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have heq : lamQ a = dotProduct v (Q *ᵥ v) := by
      simpa [lamQ, RCLike.re_to_real, star_trivial] using hQ.eigenvalues_eq a
    have := hlo v; rw [hv_norm, mul_one] at this; linarith
  have hCov_eq : Cov = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by
    have hQinv : Q * (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ) = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal lamQ * Uᵀ * (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ)
          = U * Matrix.diagonal lamQ * (Uᵀ * U) * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal lamQ * Matrix.diagonal (fun a => (lamQ a)⁻¹)) * Uᵀ := by
            rw [hUT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [(heig_pos a).ne']
            · simp [hab]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    have hinv_left : (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ) * Q = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (U * Matrix.diagonal lamQ * Uᵀ)
          = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * (Uᵀ * U) * Matrix.diagonal lamQ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun a => (lamQ a)⁻¹) * Matrix.diagonal lamQ) * Uᵀ := by
            rw [hUT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [(heig_pos a).ne']
            · simp [hab]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    calc Cov = 1 * Cov := (Matrix.one_mul Cov).symm
      _ = (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * Q) * Cov := by rw [hinv_left]
      _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (Q * Cov) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by rw [hCov, Matrix.mul_one]
  have hCov_entry : ∀ i j : Fin N, Cov i j = ∑ a : Fin N, U i a * U j a * (lamQ a)⁻¹ := by
    intro i j
    rw [hCov_eq, Matrix.mul_apply]
    have h1 : ∀ a : Fin N, (U * Matrix.diagonal (fun b => (lamQ b)⁻¹)) i a = U i a * (lamQ a)⁻¹ := by
      intro a; rw [Matrix.mul_diagonal]
    simp_rw [h1, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun a _ => by ring
  -- Measure-preserving orthogonal change of variables `x = U *ᵥ y`
  let L : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      left_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hUT_mul, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] }
  let eL : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_L : MeasurePreserving eL volume volume := by
    have hdet_U_abs : |LinearMap.det L.symm.toLinearMap| = 1 := by
      have hdetL : LinearMap.det L.symm.toLinearMap = Uᵀ.det := LinearMap.det_toLin' Uᵀ
      rw [hdetL, Matrix.det_transpose]
      have hsq : U.det ^ 2 = 1 := by
        have h1 : U.det * U.det = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
        rw [sq, h1, ← Matrix.det_mul, hU_mul, Matrix.det_one]
      have habs_sq : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
      nlinarith [abs_nonneg U.det]
    refine ⟨eL.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply eL.measurable hs]
    have hpre : (eL ⁻¹' s : Set (Fin N → ℝ)) = (L ⁻¹' s : Set (Fin N → ℝ)) := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume L s, hdet_U_abs, ENNReal.ofReal_one, one_mul]
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).2.1
  have hquad_L : ∀ y : Fin N → ℝ,
      gaussDensity Q (eL y) = ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2) := by
    intro y
    unfold gaussDensity
    have heLy : eL y = U *ᵥ y := rfl
    have hdot : dotProduct (eL y) (Q *ᵥ eL y) = ∑ a : Fin N, lamQ a * y a ^ 2 := by
      rw [heLy, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec y Uᵀ U, hUT_mul, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUT_mul, Matrix.one_mulVec]
      unfold dotProduct
      refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_diagonal]; ring
    rw [hdot, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => by congr 1; ring
  have hZ_diag : gaussZ Q = ∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2) := by
    unfold gaussZ
    rw [← hmp_L.integral_comp' (g := gaussDensity Q)]
    simp_rw [hquad_L]
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  -- Helper: reducing any continuous `g` with `Integrable (fun y => g (eL y) * ∏ exp)` to diagonal integral ratio
  have hred : ∀ g : (Fin N → ℝ) → ℝ, Continuous g →
      Integrable (fun y : Fin N → ℝ => g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) →
      Integrable g (centeredGaussProb Q) ∧
      (∫ z : Fin N → ℝ, g z ∂(centeredGaussProb Q)) =
        (∫ y : Fin N → ℝ, g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) /
          (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    intro g hg_cont hg_diag_int
    have hg_vol_int : Integrable (fun z : Fin N → ℝ => g z * (gaussDensity Q z / gaussZ Q)) := by
      have h1 : Integrable (fun y : Fin N → ℝ =>
          (g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) / gaussZ Q) :=
        hg_diag_int.div_const _
      have h1' : Integrable ((fun z : Fin N → ℝ => g z * (gaussDensity Q z / gaussZ Q)) ∘ eL) :=
        h1.congr (Filter.Eventually.of_forall fun y => by
          dsimp only [Function.comp_apply]
          rw [hquad_L y, mul_div_assoc])
      exact (hmp_L.integrable_comp_emb eL.measurableEmbedding).mp h1'
    have hgd_nn : ∀ z : Fin N → ℝ, 0 ≤ gaussDensity Q z := fun _ => (Real.exp_pos _).le
    have hg_int : Integrable g (centeredGaussProb Q) := by
      rw [centeredGaussProb, integrable_withDensity_iff hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine hg_vol_int.congr (Filter.Eventually.of_forall fun z => ?_)
      dsimp only []
      rw [ENNReal.toReal_ofReal (div_nonneg (hgd_nn z) hZ_pos.le), mul_comm]
    have hval : (∫ z : Fin N → ℝ, g z ∂(centeredGaussProb Q)) =
        (∫ y : Fin N → ℝ, g (eL y) * ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) /
          (∫ y : Fin N → ℝ, ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      have hcongr : (∫ z : Fin N → ℝ,
            (ENNReal.ofReal (gaussDensity Q z / gaussZ Q)).toReal • g z) =
          (∫ z : Fin N → ℝ, g z * gaussDensity Q z) / gaussZ Q := by
        rw [← integral_div]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        dsimp only []
        rw [ENNReal.toReal_ofReal (div_nonneg (hgd_nn z) hZ_pos.le), smul_eq_mul]
        ring
      rw [hcongr, ← hZ_diag, ← hmp_L.integral_comp' (g := fun z => g z * gaussDensity Q z)]
      simp_rw [hquad_L]
    exact ⟨hg_int, hval⟩
  -- Helper: integrability of any monomial `∏ a, y a ^ deg a * ∏ exp`
  have hint_mono : ∀ deg : Fin N → ℕ,
      Integrable (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
        ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
    intro deg
    have heq : (fun y : Fin N → ℝ => (∏ a : Fin N, y a ^ deg a) *
          ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2)) =
        fun y => ∏ a : Fin N, (y a ^ deg a * Real.exp (-(lamQ a / 2) * y a ^ 2)) := by
      ext y; rw [← Finset.prod_mul_distrib]
    rw [heq]
    exact integrable_fin_prod_gw _ fun a => integrable_pow_mul_exp_neg_sq (half_pos (heig_pos a)) (deg a)
  -- Coordinate evaluation `eL y i = ∑ a, U i a * y a`
  have heL_apply : ∀ (y : Fin N → ℝ) (i : Fin N), eL y i = ∑ a : Fin N, U i a * y a :=
    fun y i => rfl
  -- (1) First moment `E[z i] = 0`
  have hm1 : ∀ i : Fin N, Integrable (fun z : Fin N → ℝ => z i) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i ∂(centeredGaussProb Q) = 0 := by
    intro i
    have hterm_int : ∀ a : Fin N, Integrable (fun y : Fin N → ℝ =>
        (U i a * y a) * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) := by
      intro a
      have hm := (hint_mono (Pi.single a 1)).const_mul (U i a)
      refine hm.congr (Filter.Eventually.of_forall fun y => ?_)
      dsimp only []
      have hprod : ∏ b : Fin N, y b ^ (Pi.single a (1 : ℕ) b) = y a := by
        rw [Finset.prod_eq_single a]
        · simp
        · intro b _ hba; simp [Pi.single_eq_of_ne hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hprod]; ring
    have hsum_int : Integrable (fun y : Fin N → ℝ =>
        eL y i * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) := by
      have heq : (fun y : Fin N → ℝ => eL y i * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) =
          fun y => ∑ a : Fin N, (U i a * y a) * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2) := by
        ext y; rw [heL_apply, Finset.sum_mul]
      rw [heq]; exact integrable_finsetSum _ fun a _ => hterm_int a
    obtain ⟨hint, hval⟩ := hred (fun z => z i) (continuous_apply i) hsum_int
    refine ⟨hint, ?_⟩
    rw [hval]
    have hnum0 : (∫ y : Fin N → ℝ, eL y i * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) = 0 := by
      have heq : (fun y : Fin N → ℝ => eL y i * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) =
          fun y => ∑ a : Fin N, (U i a * y a) * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2) := by
        ext y; rw [heL_apply, Finset.sum_mul]
      rw [heq, integral_finsetSum _ fun a _ => hterm_int a]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hpull : (∫ y : Fin N → ℝ, (U i a * y a) * ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) =
          U i a * ∫ y : Fin N → ℝ, (∏ b : Fin N, y b ^ (Pi.single a 1 b)) *
            ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only []
        have hprod : ∏ b : Fin N, y b ^ (Pi.single a (1 : ℕ) b) = y a := by
          rw [Finset.prod_eq_single a]
          · simp
          · intro b _ hba; simp [Pi.single_eq_of_ne hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hprod]; ring
      rw [hpull]
      have hrat := diag_gauss_monomial_ratio lamQ heig_pos (Pi.single a 1)
      have hprod0 : (∏ b : Fin N, (∫ t : ℝ, t ^ (Pi.single (M := fun _ => ℕ) a 1 b) * Real.exp (-(lamQ b / 2) * t ^ 2)) /
          (∫ t : ℝ, Real.exp (-(lamQ b / 2) * t ^ 2))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
        simp only [Pi.single_eq_same, integral_gauss_odd 1 odd_one, zero_div]
      rw [hprod0] at hrat
      have hZ_ne : (∫ y : Fin N → ℝ, ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) ≠ 0 := by
        rw [← hZ_diag]; exact hZ_pos.ne'
      have h0 : (∫ y : Fin N → ℝ, (∏ b : Fin N, y b ^ (Pi.single a 1 b)) *
          ∏ b : Fin N, Real.exp (-(lamQ b / 2) * y b ^ 2)) = 0 := (div_eq_zero_iff.mp hrat).resolve_right hZ_ne
      rw [h0, mul_zero]
    rw [hnum0, zero_div]
  -- (2) Second moment `E[z i * z j] = Cov i j`
  have hm2_y : ∀ a b : Fin N,
      Integrable (fun y : Fin N → ℝ => (y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) ∧
      (∫ y : Fin N → ℝ, (y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) /
        (∫ y : Fin N → ℝ, ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) =
        if a = b then (lamQ a)⁻¹ else 0 := by
    intro a b
    let deg : Fin N → ℕ := fun c => (if c = a then 1 else 0) + (if c = b then 1 else 0)
    have hprod_y : ∀ y : Fin N → ℝ, (∏ c : Fin N, y c ^ deg c) = y a * y b := by
      intro y
      have h1 : ∀ c : Fin N, y c ^ deg c = (y c ^ (if c = a then 1 else 0)) * (y c ^ (if c = b then 1 else 0)) :=
        fun c => pow_add (y c) _ _
      simp_rw [h1, Finset.prod_mul_distrib]
      have ha' : (∏ c : Fin N, y c ^ (if c = a then 1 else 0)) = y a := by
        rw [Finset.prod_eq_single a]
        · simp
        · intro c _ hca; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      have hb' : (∏ c : Fin N, y c ^ (if c = b then 1 else 0)) = y b := by
        rw [Finset.prod_eq_single b]
        · simp
        · intro c _ hcb; simp [hcb]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [ha', hb']
    have hint : Integrable (fun y : Fin N → ℝ =>
        (y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) :=
      (hint_mono deg).congr (Filter.Eventually.of_forall fun y => by dsimp only []; rw [hprod_y y])
    refine ⟨hint, ?_⟩
    have hrat := diag_gauss_monomial_ratio lamQ heig_pos deg
    simp_rw [hprod_y] at hrat
    rw [hrat]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [Finset.prod_eq_single a]
      · have hdeg : deg a = 2 := by simp [deg]
        rw [hdeg]; exact integral_gauss_sq (heig_pos a)
      · intro c _ hca
        have hdeg : deg c = 0 := by simp [deg, hca]
        rw [hdeg]; simp only [pow_zero, one_mul]
        have hZp : 0 < ∫ t : ℝ, Real.exp (-(lamQ c / 2) * t ^ 2) := by
          have : ∫ t : ℝ, Real.exp (-(lamQ c / 2) * t ^ 2) = Real.sqrt (Real.pi / (lamQ c / 2)) := by
            simpa [neg_mul] using integral_gaussian (lamQ c / 2)
          rw [this]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos (heig_pos c)))
        exact div_self hZp.ne'
      · intro h; exact absurd (Finset.mem_univ a) h
    · simp only [hab, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
      have hdeg : deg a = 1 := by simp [deg, hab]
      rw [hdeg, integral_gauss_odd 1 odd_one, zero_div]
  have hm2 : ∀ i j : Fin N, Integrable (fun z : Fin N → ℝ => z i * z j) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i * z j ∂(centeredGaussProb Q) = Cov i j := by
    intro i j
    have hexp : ∀ y : Fin N → ℝ, eL y i * eL y j * (∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) =
        ∑ a : Fin N, ∑ b : Fin N, (U i a * U j b) * ((y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) := by
      intro y
      rw [heL_apply y i, heL_apply y j, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring
    have hdiag_int : Integrable (fun y : Fin N → ℝ =>
        eL y i * eL y j * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) := by
      simp_rw [hexp]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hm2_y a b).1.const_mul _
    obtain ⟨hint, hval⟩ := hred (fun z => z i * z j) ((continuous_apply i).mul (continuous_apply j)) hdiag_int
    refine ⟨hint, ?_⟩
    rw [hval]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hm2_y a b).1.const_mul _,
      Finset.sum_div]
    have hinner : ∀ a : Fin N,
        (∫ y : Fin N → ℝ, ∑ b : Fin N, (U i a * U j b) * ((y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2))) /
          (∫ y : Fin N → ℝ, ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) =
        U i a * U j a * (lamQ a)⁻¹ := by
      intro a
      rw [integral_finsetSum _ fun b _ => (hm2_y a b).1.const_mul _, Finset.sum_div]
      have hterm : ∀ b : Fin N,
          (∫ y : Fin N → ℝ, (U i a * U j b) * ((y a * y b) * ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2))) /
            (∫ y : Fin N → ℝ, ∏ c : Fin N, Real.exp (-(lamQ c / 2) * y c ^ 2)) =
          (U i a * U j b) * (if a = b then (lamQ a)⁻¹ else 0) := by
        intro b; rw [integral_const_mul, mul_div_assoc, (hm2_y a b).2]
      simp_rw [hterm]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hinner]
    exact (hCov_entry i j).symm
  -- (3) Fourth moment `E[z i * z j * z k * z l] = Cov i j Cov k l + Cov i k Cov j l + Cov i l Cov j k`
  have hm4_y : ∀ a b c d : Fin N,
      Integrable (fun y : Fin N → ℝ => (y a * y b * y c * y d) * ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) ∧
      (∫ y : Fin N → ℝ, (y a * y b * y c * y d) * ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) /
        (∫ y : Fin N → ℝ, ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) =
      (if a = b then (lamQ a)⁻¹ else 0) * (if c = d then (lamQ c)⁻¹ else 0) +
      (if a = c then (lamQ a)⁻¹ else 0) * (if b = d then (lamQ b)⁻¹ else 0) +
      (if a = d then (lamQ a)⁻¹ else 0) * (if b = c then (lamQ b)⁻¹ else 0) := by
    intro a b c d
    let deg : Fin N → ℕ := fun e =>
      (if e = a then 1 else 0) + (if e = b then 1 else 0) +
      (if e = c then 1 else 0) + (if e = d then 1 else 0)
    have hprod_y : ∀ y : Fin N → ℝ, (∏ e : Fin N, y e ^ deg e) = y a * y b * y c * y d := by
      intro y
      have h1 : ∀ e : Fin N, y e ^ deg e =
          ((y e ^ (if e = a then 1 else 0) * y e ^ (if e = b then 1 else 0)) *
            y e ^ (if e = c then 1 else 0)) * y e ^ (if e = d then 1 else 0) := fun e => by
        dsimp only [deg]; rw [pow_add, pow_add, pow_add]
      simp_rw [h1, Finset.prod_mul_distrib]
      have hsing : ∀ p : Fin N, (∏ e : Fin N, y e ^ (if e = p then 1 else 0)) = y p := fun p => by
        rw [Finset.prod_eq_single p]
        · simp
        · intro e _ hep; simp [hep]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hsing a, hsing b, hsing c, hsing d]
    have hint : Integrable (fun y : Fin N → ℝ =>
        (y a * y b * y c * y d) * ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) :=
      (hint_mono deg).congr (Filter.Eventually.of_forall fun y => by dsimp only []; rw [hprod_y y])
    refine ⟨hint, ?_⟩
    have hrat := diag_gauss_monomial_ratio lamQ heig_pos deg
    simp_rw [hprod_y] at hrat
    rw [hrat]
    have h0_one : ∀ e : Fin N, deg e = 0 →
        (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
          (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2)) = 1 := by
      intro e he; rw [he]; simp only [pow_zero, one_mul]
      have hZp : 0 < ∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2) := by
        have : ∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2) = Real.sqrt (Real.pi / (lamQ e / 2)) := by
          simpa [neg_mul] using integral_gaussian (lamQ e / 2)
        rw [this]; exact Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos (heig_pos e)))
      exact div_self hZp.ne'
    have hodd_zero : ∀ e : Fin N, Odd (deg e) →
        (∏ e' : Fin N, (∫ t : ℝ, t ^ deg e' * Real.exp (-(lamQ e' / 2) * t ^ 2)) /
          (∫ t : ℝ, Real.exp (-(lamQ e' / 2) * t ^ 2))) = 0 := by
      intro e he
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      rw [integral_gauss_odd (deg e) he, zero_div]
    -- Complete case split on equalities among `(a, b, c, d)`!
    by_cases hab : a = b <;> by_cases hcd : c = d
    · subst hab; subst hcd
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte]
        rw [Finset.prod_eq_single a]
        · have hdeg : deg a = 4 := by simp [deg]
          rw [hdeg, integral_gauss_fourth (heig_pos a)]; ring
        · intro e _ hea; exact h0_one e (by simp [deg, hea])
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp only [↓reduceIte, hac, mul_zero, add_zero]
        have hpair : (∏ e : Fin N, (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2))) =
          ((∫ t : ℝ, t ^ deg a * Real.exp (-(lamQ a / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ a / 2) * t ^ 2))) *
          ((∫ t : ℝ, t ^ deg c * Real.exp (-(lamQ c / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ c / 2) * t ^ 2))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hc_mem : c ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hac, Finset.mem_univ c⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hc_mem, ← mul_assoc]
          have hrest : ∏ e ∈ (Finset.univ.erase a).erase c,
              (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
                (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2)) = 1 :=
            Finset.prod_eq_one fun e he => h0_one e (by
              have h1 : e ≠ c := (Finset.mem_erase.mp he).1
              have h2 : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
              simp [deg, h1, h2])
          rw [hrest, mul_one]
        rw [hpair, show deg a = 2 by simp [deg, hac], show deg c = 2 by simp [deg, Ne.symm hac],
          integral_gauss_sq (heig_pos a), integral_gauss_sq (heig_pos c)]
    · subst hab
      have hodd : Odd (deg c) := by
        by_cases hca : c = a
        · subst hca; exact ⟨1, by simp [deg, hcd]⟩
        · exact ⟨0, by simp [deg, hca, hcd]⟩
      rw [hodd_zero c hodd]
      by_cases hac : a = c
      · subst hac; simp [hcd]
      · by_cases had : a = d
        · subst had; simp [hcd, hac]
        · simp [hcd, hac, had]
    · subst hcd
      have hodd : Odd (deg a) := by
        by_cases hac : a = c
        · subst hac; exact ⟨1, by simp [deg, hab]⟩
        · exact ⟨0, by simp [deg, hab, hac]⟩
      rw [hodd_zero a hodd]
      by_cases hac : a = c
      · subst hac; simp [hab, Ne.symm hab]
      · by_cases hbc : b = c
        · subst hbc; simp [hab]
        · simp [hab, hac, hbc]
    · by_cases hac : a = c <;> by_cases hbd : b = d
      · subst hac; subst hbd
        simp only [hab, ↓reduceIte, zero_mul, zero_add, add_zero]
        have hpair : (∏ e : Fin N, (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2))) =
          ((∫ t : ℝ, t ^ deg a * Real.exp (-(lamQ a / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ a / 2) * t ^ 2))) *
          ((∫ t : ℝ, t ^ deg b * Real.exp (-(lamQ b / 2) * t ^ 2)) /
            (∫ t : ℝ, Real.exp (-(lamQ b / 2) * t ^ 2))) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
          rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem, ← mul_assoc]
          have hrest : ∏ e ∈ (Finset.univ.erase a).erase b,
              (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
                (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2)) = 1 :=
            Finset.prod_eq_one fun e he => h0_one e (by
              have h1 : e ≠ b := (Finset.mem_erase.mp he).1
              have h2 : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
              simp [deg, h1, h2])
          rw [hrest, mul_one]
        rw [hpair, show deg a = 2 by simp [deg, hab], show deg b = 2 by simp [deg, Ne.symm hab],
          integral_gauss_sq (heig_pos a), integral_gauss_sq (heig_pos b)]
      · subst hac
        have hodd : Odd (deg b) := ⟨0, by simp [deg, Ne.symm hab, hbd]⟩
        rw [hodd_zero b hodd]
        simp [hab, hbd, hcd]
      · subst hbd
        have hodd : Odd (deg a) := ⟨0, by simp [deg, hab, hac]⟩
        rw [hodd_zero a hodd]
        simp [hab, hac, hcd]
      · by_cases had : a = d <;> by_cases hbc : b = c
        · subst had; subst hbc
          simp only [hab, ↓reduceIte, zero_mul, zero_add]
          have hpair : (∏ e : Fin N, (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
              (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2))) =
            ((∫ t : ℝ, t ^ deg a * Real.exp (-(lamQ a / 2) * t ^ 2)) /
              (∫ t : ℝ, Real.exp (-(lamQ a / 2) * t ^ 2))) *
            ((∫ t : ℝ, t ^ deg b * Real.exp (-(lamQ b / 2) * t ^ 2)) /
              (∫ t : ℝ, Real.exp (-(lamQ b / 2) * t ^ 2))) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
            have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
            rw [← Finset.mul_prod_erase (Finset.univ.erase a) _ hb_mem, ← mul_assoc]
            have hrest : ∏ e ∈ (Finset.univ.erase a).erase b,
                (∫ t : ℝ, t ^ deg e * Real.exp (-(lamQ e / 2) * t ^ 2)) /
                  (∫ t : ℝ, Real.exp (-(lamQ e / 2) * t ^ 2)) = 1 :=
              Finset.prod_eq_one fun e he => h0_one e (by
                have h1 : e ≠ b := (Finset.mem_erase.mp he).1
                have h2 : e ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
                simp [deg, h1, h2])
            rw [hrest, mul_one]
          rw [hpair, show deg a = 2 by simp [deg, hab], show deg b = 2 by simp [deg, Ne.symm hab],
            integral_gauss_sq (heig_pos a), integral_gauss_sq (heig_pos b)]
        · subst had
          have hodd : Odd (deg b) := ⟨0, by simp [deg, Ne.symm hab, hbc]⟩
          rw [hodd_zero b hodd]
          simp [hab, hac, hbc, hbd]
        · subst hbc
          have hodd : Odd (deg a) := ⟨0, by simp [deg, hab, had]⟩
          rw [hodd_zero a hodd]
          simp [hab, had]
        · have hodd : Odd (deg a) := ⟨0, by simp [deg, hab, hac, had]⟩
          rw [hodd_zero a hodd]
          simp [hab, hac, had]
  have hm4 : ∀ i j k l : Fin N,
      Integrable (fun z : Fin N → ℝ => z i * z j * z k * z l) (centeredGaussProb Q) ∧
      ∫ z : Fin N → ℝ, z i * z j * z k * z l ∂(centeredGaussProb Q) =
        Cov i j * Cov k l + Cov i k * Cov j l + Cov i l * Cov j k := by
    intro i j k l
    have hexp : ∀ y : Fin N → ℝ,
        eL y i * eL y j * eL y k * eL y l * (∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) =
        ∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          (U i a * U j b * U k c * U l d) *
            ((y a * y b * y c * y d) * ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) := by
      intro y
      rw [heL_apply y i, heL_apply y j, heL_apply y k, heL_apply y l]
      calc (∑ a, U i a * y a) * (∑ b, U j b * y b) * (∑ c, U k c * y c) * (∑ d, U l d * y d) *
              (∏ e, Real.exp (-(lamQ e / 2) * y e ^ 2))
          = ∑ a, (U i a * y a) * ((∑ b, U j b * y b) * ((∑ c, U k c * y c) *
              ((∑ d, U l d * y d) * (∏ e, Real.exp (-(lamQ e / 2) * y e ^ 2))))) := by
            rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a, ∑ b, ∑ c, ∑ d, (U i a * U j b * U k c * U l d) *
              ((y a * y b * y c * y d) * ∏ e, Real.exp (-(lamQ e / 2) * y e ^ 2)) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by ring
    have hdiag_int : Integrable (fun y : Fin N → ℝ =>
        eL y i * eL y j * eL y k * eL y l * ∏ e : Fin N, Real.exp (-(lamQ e / 2) * y e ^ 2)) := by
      simp_rw [hexp]
      exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hm4_y a b c d).1.const_mul _
    obtain ⟨hint, hval⟩ := hred (fun z => z i * z j * z k * z l)
      ((((continuous_apply i).mul (continuous_apply j)).mul (continuous_apply k)).mul (continuous_apply l))
      hdiag_int
    refine ⟨hint, ?_⟩
    rw [hval]
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (hm4_y a b c d).1.const_mul _,
      Finset.sum_div]
    have hstep1 : ∀ a : Fin N,
        (∫ y : Fin N → ℝ, ∑ b, ∑ c, ∑ d, (U i a * U j b * U k c * U l d) *
          ((y a * y b * y c * y d) * ∏ e, Real.exp (-(lamQ e / 2) * y e ^ 2))) /
          (∫ y : Fin N → ℝ, ∏ e, Real.exp (-(lamQ e / 2) * y e ^ 2)) =
        ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N, (U i a * U j b * U k c * U l d) *
          ((if a = b then (lamQ a)⁻¹ else 0) * (if c = d then (lamQ c)⁻¹ else 0) +
           (if a = c then (lamQ a)⁻¹ else 0) * (if b = d then (lamQ b)⁻¹ else 0) +
           (if a = d then (lamQ a)⁻¹ else 0) * (if b = c then (lamQ b)⁻¹ else 0)) := by
      intro a
      rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hm4_y a b c d).1.const_mul _, Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hm4_y a b c d).1.const_mul _, Finset.sum_div]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [integral_finsetSum _ fun d _ => (hm4_y a b c d).1.const_mul _, Finset.sum_div]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_const_mul, mul_div_assoc, (hm4_y a b c d).2]
    simp_rw [hstep1]
    -- Split into the 3 Wick pairings and match `hCov_entry`!
    have hsplit : ∀ a b c d : Fin N,
        (U i a * U j b * U k c * U l d) *
          ((if a = b then (lamQ a)⁻¹ else 0) * (if c = d then (lamQ c)⁻¹ else 0) +
           (if a = c then (lamQ a)⁻¹ else 0) * (if b = d then (lamQ b)⁻¹ else 0) +
           (if a = d then (lamQ a)⁻¹ else 0) * (if b = c then (lamQ b)⁻¹ else 0)) =
        (U i a * U j b * (if a = b then (lamQ a)⁻¹ else 0)) * (U k c * U l d * (if c = d then (lamQ c)⁻¹ else 0)) +
        (U i a * U k c * (if a = c then (lamQ a)⁻¹ else 0)) * (U j b * U l d * (if b = d then (lamQ b)⁻¹ else 0)) +
        (U i a * U l d * (if a = d then (lamQ a)⁻¹ else 0)) * (U j b * U k c * (if b = c then (lamQ b)⁻¹ else 0)) :=
      fun _ _ _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpair_eval : ∀ (p q : Fin N),
        (∑ a : Fin N, ∑ b : Fin N, U p a * U q b * (if a = b then (lamQ a)⁻¹ else 0)) = Cov p q := by
      intro p q; rw [hCov_entry p q]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    have h1 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          (U i a * U j b * (if a = b then (lamQ a)⁻¹ else 0)) *
            (U k c * U l d * (if c = d then (lamQ c)⁻¹ else 0))) = Cov i j * Cov k l := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hpair_eval]
    have h2 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          (U i a * U k c * (if a = c then (lamQ a)⁻¹ else 0)) *
            (U j b * U l d * (if b = d then (lamQ b)⁻¹ else 0))) = Cov i k * Cov j l := by
      have hcomm : ∀ a b : Fin N,
          (∑ c : Fin N, ∑ d : Fin N,
            (U i a * U k c * (if a = c then (lamQ a)⁻¹ else 0)) *
              (U j b * U l d * (if b = d then (lamQ b)⁻¹ else 0))) =
          (∑ c : Fin N, U i a * U k c * (if a = c then (lamQ a)⁻¹ else 0)) *
          (∑ d : Fin N, U j b * U l d * (if b = d then (lamQ b)⁻¹ else 0)) := fun a b => by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hcomm, ← Finset.mul_sum, ← Finset.sum_mul, hpair_eval]
    have h3 : (∑ a : Fin N, ∑ b : Fin N, ∑ c : Fin N, ∑ d : Fin N,
          (U i a * U l d * (if a = d then (lamQ a)⁻¹ else 0)) *
            (U j b * U k c * (if b = c then (lamQ b)⁻¹ else 0))) = Cov i l * Cov j k := by
      have hcomm : ∀ a b : Fin N,
          (∑ c : Fin N, ∑ d : Fin N,
            (U i a * U l d * (if a = d then (lamQ a)⁻¹ else 0)) *
              (U j b * U k c * (if b = c then (lamQ b)⁻¹ else 0))) =
          (∑ d : Fin N, U i a * U l d * (if a = d then (lamQ a)⁻¹ else 0)) *
          (∑ c : Fin N, U j b * U k c * (if b = c then (lamQ b)⁻¹ else 0)) := fun a b => by
        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [hcomm, ← Finset.mul_sum, ← Finset.sum_mul, hpair_eval]
    rw [h1, h2, h3]
  exact ⟨hm1, hm2, hm4⟩

/-- Exact quadratic-form expectation `∫ z, ⟨z, A z⟩ ∂γ_Q = Tr(A * Cov)` for ANY `A`! -/
public theorem centeredGaussProb_quad_expect {N : ℕ} (Q Cov A : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) :
    ∫ z : Fin N → ℝ, dotProduct z (A *ᵥ z) ∂(centeredGaussProb Q) = (A * Cov).trace := by
  have hm2 := (centeredGaussProb_wick_moments Q Cov hQ c_min hc_pos hlo hCov).2.1
  have hfun : (fun z : Fin N → ℝ => dotProduct z (A *ᵥ z)) =
      fun z => ∑ i : Fin N, ∑ j : Fin N, A i j * (z i * z j) := by
    ext z; simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hfun]
  rw [integral_finsetSum (s := Finset.univ)
    (f := fun (i : Fin N) (z : Fin N → ℝ) => ∑ j : Fin N, A i j * (z i * z j))
    (fun i _ => integrable_finsetSum (s := Finset.univ)
      (f := fun (j : Fin N) (z : Fin N → ℝ) => A i j * (z i * z j))
      (fun j _ => (hm2 i j).1.const_mul _))]
  have hinner : ∀ i : Fin N,
      (∫ z : Fin N → ℝ, ∑ j : Fin N, A i j * (z i * z j) ∂(centeredGaussProb Q)) =
      ∑ j : Fin N, A i j * Cov j i := by
    intro i
    rw [integral_finsetSum (s := Finset.univ)
      (f := fun (j : Fin N) (z : Fin N → ℝ) => A i j * (z i * z j))
      (fun j _ => (hm2 i j).1.const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, (hm2 i j).2]
    have hCov_symm : Cov i j = Cov j i := by
      have h1 : Covᵀ * Qᵀ = 1 := by rw [← Matrix.transpose_mul, hCov, Matrix.transpose_one]
      have hQt : Qᵀ = Q := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hQ
      rw [hQt] at h1
      have h2 : Covᵀ = Cov := by
        calc Covᵀ = Covᵀ * (Q * Cov) := by rw [hCov, Matrix.mul_one]
          _ = (Covᵀ * Q) * Cov := by rw [Matrix.mul_assoc]
          _ = Cov := by rw [h1, Matrix.one_mul]
      exact (congrFun (congrFun h2 i) j).symm
    rw [hCov_symm]
  simp_rw [hinner]
  rfl

/-! ### 3. Multi-Layer Schur Decoupling, Exact Layer Covariances & Exact `-3 d` Doubled Kinetic Telescoping -/

/-- Unpinned top-layer sites `{Y : TorusSite m // Y ≠ 0}`. -/
abbrev TopUnpinnedSite (m : ℕ) [NeZero m] : Type := { Y : TorusSite m // Y ≠ 0 }

/-- Schur-complement target index space: unpinned top layer `r = 0` PLUS all `s` fine residual layers. -/
abbrev MultiLayerSchurIdx (m L s : ℕ) [NeZero m] [NeZero L] : Type :=
  TopUnpinnedSite m ⊕ (Σ r : Fin s, TorusSite (torusDim m L r.succ.val))

/-- Exact linear Schur-complement transform `S : (MultiLayerUnpinnedSite m L s → ℝ) → (MultiLayerSchurIdx m L s → ℝ)`
mapping `v ↦ (v_0|_{≠0}, fun r => v_{r+1} - torusP fam (s - 1 - r) v_r)`. -/
noncomputable def multiLayerSchurForward {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (v : MultiLayerUnpinnedSite m L s → ℝ) : MultiLayerSchurIdx m L s → ℝ
  | Sum.inl Y => extendPinnedScalar v 0 Y.1
  | Sum.inr ⟨r, x⟩ =>
      extendPinnedScalar v r.succ x -
        ∑ Y : TorusSite (torusDim m L r.castSucc.val),
          torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y *
            extendPinnedScalar v r.castSucc Y

/-- Recursive inverse of `multiLayerSchurForward` reconstructing layer `r` from `(v₀, res)`. -/
noncomputable def multiLayerSchurRecon {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (w : MultiLayerSchurIdx m L s → ℝ) :
    ∀ k : ℕ, (hk : k ≤ s) → TorusSite (torusDim m L k) → ℝ
  | 0, _, Y => if h : Y = 0 then 0 else w (Sum.inl ⟨Y, h⟩)
  | k + 1, hk, x =>
      let r : Fin s := ⟨k, by omega⟩
      w (Sum.inr ⟨r, x⟩) +
        ∑ Y : TorusSite (torusDim m L k),
          torusP fam (s - 1 - k) (torusDim m L k) x Y *
            multiLayerSchurRecon fam m s w k (by omega) Y

/-- Helper: `extendPinnedScalar v 0 0 = 0` at `TorusSite m`. -/
private lemma extendPinnedScalar_zero_zero {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) :
    extendPinnedScalar v 0 (0 : TorusSite m) = 0 := by
  unfold extendPinnedScalar
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, rfl⟩ h

/-- Helper: `extendPinnedScalar v 0 Y.1 = v ⟨⟨0, Y.1⟩, ...⟩` for `Y : TopUnpinnedSite m`. -/
private lemma extendPinnedScalar_zero_unpinned {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) (Y : TopUnpinnedSite m) :
    extendPinnedScalar v 0 Y.1 = v ⟨⟨0, Y.1⟩, fun hc => Y.2 hc.2⟩ := by
  unfold extendPinnedScalar
  split_ifs with h
  · exact absurd h.2 Y.2
  · rfl

/-- Exact `ℝ`-linear equivalence `multiLayerSchurEquiv` decoupling `multiLayerScalarMatrix` into
the pinned top-layer precision `torusK fam s m|_{≠0}` and the `s` conditional layer precisions! -/
public noncomputable def multiLayerSchurEquiv {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) :
    (MultiLayerUnpinnedSite m L s → ℝ) ≃ₗ[ℝ] (MultiLayerSchurIdx m L s → ℝ) where
  toFun := multiLayerSchurForward fam m s
  invFun := fun w p => multiLayerSchurRecon fam m s w p.1.1.val (Nat.lt_succ_iff.mp p.1.1.isLt) p.1.2
  map_add' := fun u v => by
    ext idx
    cases idx with
    | inl Y =>
      change extendPinnedScalar (u + v) 0 Y.1 = extendPinnedScalar u 0 Y.1 + extendPinnedScalar v 0 Y.1
      rw [extendPinnedScalar_zero_unpinned, extendPinnedScalar_zero_unpinned,
        extendPinnedScalar_zero_unpinned]; rfl
    | inr rx =>
      rcases rx with ⟨r, x⟩
      change extendPinnedScalar (u + v) r.succ x - _ =
        (extendPinnedScalar u r.succ x - _) + (extendPinnedScalar v r.succ x - _)
      have hadd : ∀ (r' : Fin (s + 1)) (z : TorusSite (torusDim m L r'.val)),
          extendPinnedScalar (u + v) r' z = extendPinnedScalar u r' z + extendPinnedScalar v r' z := by
        intro r' z; unfold extendPinnedScalar; split_ifs <;> simp
      rw [hadd r.succ x]
      simp_rw [hadd r.castSucc, mul_add, Finset.sum_add_distrib]
      ring
  map_smul' := fun c v => by
    ext idx
    cases idx with
    | inl Y =>
      change extendPinnedScalar (c • v) 0 Y.1 = c * extendPinnedScalar v 0 Y.1
      rw [extendPinnedScalar_zero_unpinned, extendPinnedScalar_zero_unpinned]; rfl
    | inr rx =>
      rcases rx with ⟨r, x⟩
      change extendPinnedScalar (c • v) r.succ x - _ = c * (extendPinnedScalar v r.succ x - _)
      have hsm : ∀ (r' : Fin (s + 1)) (z : TorusSite (torusDim m L r'.val)),
          extendPinnedScalar (c • v) r' z = c * extendPinnedScalar v r' z := by
        intro r' z; unfold extendPinnedScalar; split_ifs <;> simp
      rw [hsm r.succ x]
      simp_rw [hsm r.castSucc]
      have hpull : (∑ Y : TorusSite (torusDim m L r.castSucc.val),
          torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y * (c * extendPinnedScalar v r.castSucc Y)) =
          c * ∑ Y : TorusSite (torusDim m L r.castSucc.val),
            torusP fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x Y * extendPinnedScalar v r.castSucc Y := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by ring
      rw [hpull]; ring
  left_inv := fun v => by
    have hrec : ∀ (k : ℕ) (hk : k ≤ s) (x : TorusSite (torusDim m L k)),
        multiLayerSchurRecon fam m s (multiLayerSchurForward fam m s v) k hk x =
          extendPinnedScalar v ⟨k, Nat.lt_succ_of_le hk⟩ x := by
      intro k
      induction k with
      | zero =>
        intro hk x
        by_cases hx : x = 0
        · subst hx
          change (if h : (0 : TorusSite m) = 0 then 0 else _) = extendPinnedScalar v 0 (0 : TorusSite m)
          rw [dite_eq_left_iff.mpr (fun h => absurd rfl h), extendPinnedScalar_zero_zero]
        · change (if h : (x : TorusSite m) = 0 then 0 else extendPinnedScalar v 0 x) = extendPinnedScalar v 0 x
          exact dite_eq_right_iff.mpr (fun h => absurd h hx)
      | succ k ih =>
        intro hk x
        unfold multiLayerSchurRecon
        simp_rw [ih (by omega)]
        unfold multiLayerSchurForward
        change (extendPinnedScalar v ⟨k + 1, Nat.lt_succ_of_le hk⟩ x -
            ∑ Y : TorusSite (torusDim m L k), torusP fam (s - 1 - k) (torusDim m L k) x Y *
              extendPinnedScalar v ⟨k, Nat.lt_succ_of_le (by omega)⟩ Y) +
          ∑ Y : TorusSite (torusDim m L k), torusP fam (s - 1 - k) (torusDim m L k) x Y *
            extendPinnedScalar v ⟨k, Nat.lt_succ_of_le (by omega)⟩ Y = _
        ring
    ext ⟨⟨r, x⟩, hr⟩
    dsimp only []
    rw [hrec r.val (Nat.lt_succ_iff.mp r.isLt) x]
    unfold extendPinnedScalar
    simp [hr]
  right_inv := fun w => by
    have hext : ∀ (k : ℕ) (hk : k ≤ s) (x : TorusSite (torusDim m L k)),
        extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s =>
          multiLayerSchurRecon fam m s w p.1.1.val (Nat.lt_succ_iff.mp p.1.1.isLt) p.1.2)
          ⟨k, Nat.lt_succ_of_le hk⟩ x =
        multiLayerSchurRecon fam m s w k hk x := by
      intro k hk x
      unfold extendPinnedScalar
      split_ifs with h
      · rcases h with ⟨hk0, hx0⟩
        have hk' : k = 0 := congrArg Fin.val hk0
        subst hk'; subst hx0
        simp [multiLayerSchurRecon]
      · rfl
    ext idx
    cases idx with
    | inl Y =>
      dsimp only [multiLayerSchurForward]
      have h0 : extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s =>
          multiLayerSchurRecon fam m s w p.1.1.val (Nat.lt_succ_iff.mp p.1.1.isLt) p.1.2) 0 Y.1 =
          multiLayerSchurRecon fam m s w 0 (Nat.zero_le s) Y.1 := hext 0 (Nat.zero_le s) Y.1
      rw [h0]
      change (if h : Y.1 = 0 then 0 else w (Sum.inl ⟨Y.1, h⟩)) = w (Sum.inl Y)
      split_ifs with h
      · exact absurd h Y.2
      · rfl
    | inr rx =>
      rcases rx with ⟨r, x⟩
      dsimp only [multiLayerSchurForward]
      have h1 : extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s =>
            multiLayerSchurRecon fam m s w p.1.1.val (Nat.lt_succ_iff.mp p.1.1.isLt) p.1.2)
          r.succ x = multiLayerSchurRecon fam m s w (r.val + 1) (by omega) x :=
        hext (r.val + 1) (by omega) x
      have h2 : ∀ Y, extendPinnedScalar (fun p : MultiLayerUnpinnedSite m L s =>
            multiLayerSchurRecon fam m s w p.1.1.val (Nat.lt_succ_iff.mp p.1.1.isLt) p.1.2)
          r.castSucc Y = multiLayerSchurRecon fam m s w r.val (by omega) Y :=
        fun Y => hext r.val (by omega) Y
      rw [h1]
      simp_rw [h2]
      change (w (Sum.inr ⟨r, x⟩) +
          ∑ Y : TorusSite (torusDim m L r.val),
            torusP fam (s - 1 - r.val) (torusDim m L r.val) x Y *
              multiLayerSchurRecon fam m s w r.val (by omega) Y) -
        ∑ Y : TorusSite (torusDim m L r.val),
          torusP fam (s - 1 - r.val) (torusDim m L r.val) x Y *
            multiLayerSchurRecon fam m s w r.val (by omega) Y = w (Sum.inr ⟨r, x⟩)
      ring

/-- Block-diagonal Schur-complement precision matrix on `MultiLayerSchurIdx m L s`:
`torusK fam s m|_{≠0}` on `Sum.inl` and `torusK fam (s - 1 - r) + Q^* Q` on each `Sum.inr r`. -/
noncomputable def multiLayerSchurBlockDiag {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ) :
    Matrix (MultiLayerSchurIdx m L s) (MultiLayerSchurIdx m L s) ℝ :=
  fun i j =>
    match i, j with
    | Sum.inl Y, Sum.inl Z => torusK fam s m Y.1 Z.1
    | Sum.inr ⟨r₁, x⟩, Sum.inr ⟨r₂, y⟩ =>
        if h : r₁ = r₂ then
          let m_c := torusDim m L r₁.castSucc.val
          let h_r := s - 1 - r₁.val
          let y' : TorusSite (torusDim m L r₁.succ.val) := h ▸ y
          torusK fam h_r (m_c * L) x y' +
            ∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y'
        else 0
    | _, _ => 0

/-- Exact matrix congruence `S^T * B_diag * S = multiLayerScalarMatrix spec m s`! -/
public theorem multiLayerSchur_matrix_congruence
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) :
    let S : Matrix (MultiLayerSchurIdx m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap
    Sᵀ * multiLayerSchurBlockDiag fam m s * S = multiLayerScalarMatrix spec m s := by
  intro S
  have hB_symm : (multiLayerSchurBlockDiag fam m s).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    cases i with
    | inl Y =>
      cases j with
      | inl Z => exact torusK_symm hL fam s m Z.1 Y.1
      | inr _ => rfl
    | inr rx =>
      rcases rx with ⟨r₁, x⟩
      cases j with
      | inl _ => rfl
      | inr ry =>
        rcases ry with ⟨r₂, y⟩
        dsimp only [multiLayerSchurBlockDiag]
        by_cases h : r₁ = r₂
        · subst h; simp only [↓reduceDIte]
          have hk := torusK_symm hL fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val * L) y x
          rw [hk]
          congr 1; refine Finset.sum_congr rfl fun Y _ => mul_comm _ _
        · have h' : r₂ ≠ r₁ := fun hc => h hc.symm
          simp [h, h']
  have hLHS_symm : (Sᵀ * multiLayerSchurBlockDiag fam m s * S).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have h1 : (Sᵀ * multiLayerSchurBlockDiag fam m s * S)ᵀ =
        Sᵀ * (multiLayerSchurBlockDiag fam m s)ᵀ * S := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hBt : (multiLayerSchurBlockDiag fam m s)ᵀ = multiLayerSchurBlockDiag fam m s := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB_symm
    rw [hBt] at h1
    exact congrFun (congrFun h1 p) q
  have hRHS_symm : (multiLayerScalarMatrix spec m s).IsHermitian :=
    multiLayerScalarMatrix_isHermitian spec m s
  have hquad : ∀ v : MultiLayerUnpinnedSite m L s → ℝ,
      dotProduct v ((Sᵀ * multiLayerSchurBlockDiag fam m s * S) *ᵥ v) =
      dotProduct v ((multiLayerScalarMatrix spec m s) *ᵥ v) := by
    intro v
    rw [multiLayerScalarMatrix_quad_eq spec m s v,
      multiLayerScalarQuadForm_schur_decomp M hL fam spec hbwt s m (extendPinnedScalar v)]
    have hSv : S *ᵥ v = multiLayerSchurForward fam m s v :=
      LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m s).toLinearMap v
    have hLHS_w : dotProduct v ((Sᵀ * multiLayerSchurBlockDiag fam m s * S) *ᵥ v) =
        dotProduct (S *ᵥ v) (multiLayerSchurBlockDiag fam m s *ᵥ (S *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
    rw [hLHS_w, hSv]
    let w := multiLayerSchurForward fam m s v
    change ∑ i : MultiLayerSchurIdx m L s, w i * (∑ j : MultiLayerSchurIdx m L s, multiLayerSchurBlockDiag fam m s i j * w j) = _
    rw [Fintype.sum_sum_type]
    congr 1
    · -- Top-layer `Sum.inl` block equals `⟨f 0, torusK fam s m (f 0)⟩` since `f 0 0 = 0`!
      have htop_j : ∀ Y : TopUnpinnedSite m,
          (∑ j : MultiLayerSchurIdx m L s, multiLayerSchurBlockDiag fam m s (Sum.inl Y) j * w j) =
          ∑ Z : TorusSite m, torusK fam s m Y.1 Z * extendPinnedScalar v 0 Z := by
        intro Y
        rw [Fintype.sum_sum_type]
        have hzero : (∑ rx : Σ r : Fin s, TorusSite (torusDim m L r.succ.val),
            multiLayerSchurBlockDiag fam m s (Sum.inl Y) (Sum.inr rx) * w (Sum.inr rx)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
        rw [hzero, add_zero]
        have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m) = 0 := extendPinnedScalar_zero_zero v
        symm
        rw [← Finset.add_sum_erase Finset.univ (fun Z : TorusSite m => torusK fam s m Y.1 Z * extendPinnedScalar v 0 Z)
          (Finset.mem_univ (0 : TorusSite m)), h0_zero, mul_zero, zero_add]
        symm
        refine Finset.sum_bij (fun Z _ => Z.1) ?_ ?_ ?_ ?_
        · intro Z _; exact Finset.mem_erase.mpr ⟨Z.2, Finset.mem_univ _⟩
        · intro Z₁ _ Z₂ _ heq; exact Subtype.ext heq
        · intro Z hZ; exact ⟨⟨Z, (Finset.mem_erase.mp hZ).1⟩, Finset.mem_univ _, rfl⟩
        · intro Z _; rfl
      simp_rw [htop_j]
      have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m) = 0 := extendPinnedScalar_zero_zero v
      change (∑ x : TopUnpinnedSite m, w (Sum.inl x) * ∑ Z : TorusSite m, torusK fam s m x.1 Z * extendPinnedScalar v 0 Z) =
        ∑ x : TorusSite m, ∑ Z : TorusSite m, extendPinnedScalar v 0 x * torusK fam s m x Z * extendPinnedScalar v 0 Z
      symm
      rw [← Finset.add_sum_erase Finset.univ
        (fun x : TorusSite m => ∑ Z : TorusSite m, extendPinnedScalar v 0 x * torusK fam s m x Z * extendPinnedScalar v 0 Z)
        (Finset.mem_univ (0 : TorusSite m))]
      have hzero_row : ∑ Z : TorusSite m, extendPinnedScalar v 0 (0 : TorusSite m) * torusK fam s m 0 Z * extendPinnedScalar v 0 Z = 0 := by
        simp [h0_zero]
      rw [hzero_row, zero_add]
      symm
      refine Finset.sum_bij (fun Y _ => Y.1) ?_ ?_ ?_ ?_
      · intro Y _; exact Finset.mem_erase.mpr ⟨Y.2, Finset.mem_univ _⟩
      · intro Y₁ _ Y₂ _ heq; exact Subtype.ext heq
      · intro Y hY; exact ⟨⟨Y, (Finset.mem_erase.mp hY).1⟩, Finset.mem_univ _, rfl⟩
      · intro Y _
        change extendPinnedScalar v 0 Y.1 * (∑ Z : TorusSite m, torusK fam s m Y.1 Z * extendPinnedScalar v 0 Z) = _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Z _ => by ring
    · -- Residual `Sum.inr` blocks match `∑ r, (⟨res_r, K_{s-1-r} res_r⟩ + ‖Q res_r‖²)`!
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun r _ => ?_
      let m_c := torusDim m L r.castSucc.val
      let h_r := s - 1 - r.val
      let res : TorusSite (torusDim m L r.succ.val) → ℝ := fun x => w (Sum.inr ⟨r, x⟩)
      have hrow_r : ∀ x : TorusSite (torusDim m L r.succ.val),
          (∑ j : MultiLayerSchurIdx m L s, multiLayerSchurBlockDiag fam m s (Sum.inr ⟨r, x⟩) j * w j) =
          (∑ y : TorusSite (torusDim m L r.succ.val), torusK fam h_r (m_c * L) x y * res y) +
          (∑ y : TorusSite (torusDim m L r.succ.val),
            (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * res y) := by
        intro x
        rw [Fintype.sum_sum_type]
        have hzero_l : (∑ Y : TopUnpinnedSite m,
            multiLayerSchurBlockDiag fam m s (Sum.inr ⟨r, x⟩) (Sum.inl Y) * w (Sum.inl Y)) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
        rw [hzero_l, zero_add, Fintype.sum_sigma, Finset.sum_eq_single r]
        · have hdiag_r : ∀ y : TorusSite (torusDim m L r.succ.val),
              multiLayerSchurBlockDiag fam m s (Sum.inr ⟨r, x⟩) (Sum.inr ⟨r, y⟩) * w (Sum.inr ⟨r, y⟩) =
              torusK fam h_r (m_c * L) x y * res y +
                (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * res y := by
            intro y
            dsimp only [multiLayerSchurBlockDiag]
            simp only [↓reduceDIte, add_mul]; rfl
          simp_rw [hdiag_r, Finset.sum_add_distrib]
        · intro r₂ _ hr₂
          exact Finset.sum_eq_zero fun y _ => by
            change (if h : r = r₂ then _ else (0 : ℝ)) * w (Sum.inr ⟨r₂, y⟩) = 0
            rw [dite_eq_right_iff.mpr (fun h => absurd h.symm hr₂), zero_mul]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp_rw [hrow_r, mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
          dsimp only [res, w, multiLayerSchurForward]; ring
      · have hQsq : (∑ x : TorusSite (m_c * L), res x * ∑ y : TorusSite (m_c * L),
              (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * res y) =
            ∑ Y : TorusSite m_c, (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2 := by
          have h1 : ∀ x : TorusSite (m_c * L),
              res x * ∑ y : TorusSite (m_c * L),
                (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * res y =
              ∑ Y : TorusSite m_c, (torusQ smoothL5Profile1D L m_c Y x * res x) *
                (∑ y : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y y * res y) := by
            intro x
            rw [Finset.mul_sum]
            have hsw : (∑ y : TorusSite (m_c * L), res x *
                ((∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * res y)) =
                ∑ y : TorusSite (m_c * L), ∑ Y : TorusSite m_c,
                  (torusQ smoothL5Profile1D L m_c Y x * res x) * (torusQ smoothL5Profile1D L m_c Y y * res y) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun Y _ => by ring
            rw [hsw, Finset.sum_comm]
            refine Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [← Finset.sum_mul, sq]
        exact hQsq
  -- Two symmetric matrices with equal quadratic forms are equal!
  ext p q
  have hpol : ∀ A B : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ,
      A.IsHermitian → B.IsHermitian →
      (∀ v, dotProduct v (A *ᵥ v) = dotProduct v (B *ᵥ v)) → A p q = B p q := by
    intro A B hA hB heq
    have h1 := heq (Pi.single p 1 + Pi.single q 1)
    have h2 := heq (Pi.single p 1)
    have h3 := heq (Pi.single q 1)
    have hquad_e : ∀ M : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ,
        M.IsHermitian →
        dotProduct (Pi.single p 1) (M *ᵥ Pi.single p 1) = M p p ∧
        dotProduct (Pi.single q 1) (M *ᵥ Pi.single q 1) = M q q ∧
        dotProduct (Pi.single p 1 + Pi.single q 1) (M *ᵥ (Pi.single p 1 + Pi.single q 1)) =
          M p p + M q q + 2 * M p q := by
      intro M hM
      have hsym : M q p = M p q := by
        have := congrFun (congrFun hM p) q; simpa [Matrix.conjTranspose_apply] using this
      have hsingle : ∀ a b : MultiLayerUnpinnedSite m L s,
          dotProduct (Pi.single a 1) (M *ᵥ Pi.single b 1) = M a b := fun a b => by
        simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      refine ⟨hsingle p p, hsingle q q, ?_⟩
      rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
        hsingle p p, hsingle p q, hsingle q p, hsingle q q, hsym]; ring
    obtain ⟨hAp, hAq, hApq⟩ := hquad_e A hA
    obtain ⟨hBp, hBq, hBpq⟩ := hquad_e B hB
    linarith
  exact hpol _ _ hLHS_symm hRHS_symm hquad

/-- **Exact Layer-by-Layer Kinetic Expectation & Exact `-3 * M.dim` Doubled Kinetic Telescoping:**
for EVERY `smoothL5` specification (`spec.b_wt p = smoothL5BumpWeight L p`), `hL_hist`,
`m ≥ 1`, `s : ℕ`, and EVERY layer `r : Fin (s + 1)`:
1. The top-layer kinetic expectation equals `M.dim * (m^2 - 1)` EXACTLY;
2. Every layer `r`'s kinetic expectation satisfies the 1-step Schur recurrence
   `E[⟨X_{r+1}, K_{s-1-r} X_{r+1}⟩] + M.dim * n_r^2 = E[⟨X_r, K_{s-r} X_r⟩] + M.dim * n_{r+1}^2`;
3. Consequently, under period doubling `m ↦ 2 * m`, ALL volume terms cancel identically and
   `4 * E_{Q_m}[⟨X_r, K_{s-r}^{(m L^r)} X_r⟩] - E_{Q_{2m}}[⟨X_r, K_{s-r}^{(2 m L^r)} X_r⟩] = -3 * M.dim`
   EXACTLY for EVERY layer `r : Fin (s + 1)`! -/
public theorem exact_doubled_layer_kinetic_expect
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ)
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let kinE : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
        (_e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D')
        (_r : Fin (s + 1)) (_z : Fin D' → ℝ), ℝ :=
      fun m' _ _ e' r z =>
        ∑ a : Fin M.dim,
          let f := extendPinnedScalar (fun p => z (e' (p, a))) r
          ∑ x : TorusSite (torusDim m' L r.val), ∑ y : TorusSite (torusDim m' L r.val),
            f x * torusK fam (s - r.val) (torusDim m' L r.val) x y * f y
    (∀ r : Fin (s + 1),
      4 * (∫ z, kinE m eIdx_m r z ∂(centeredGaussProb Qm)) -
        (∫ z, kinE (2 * m) eIdx_2m r z ∂(centeredGaussProb Q2m)) =
      -3 * (M.dim : ℝ)) := by
  intro Qm Q2m kinE
  -- First prove for general `m'` that:
  -- (a) at `r = 0`: `∫ kinE m' e' 0 = M.dim * (m'^2 - 1)`
  -- (b) for every `r : Fin s`: `∫ kinE m' e' r.succ + M.dim * n_r^2 = ∫ kinE m' e' r.castSucc + M.dim * n_{r+1}^2`
  have hsingle : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
      (e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D'),
      let Q' := multiLayerFullMatrix spec m' s e'
      (∫ z, kinE m' e' 0 z ∂(centeredGaussProb Q')) = (M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) ∧
      (∀ r : Fin s,
        (∫ z, kinE m' e' r.succ z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 =
        (∫ z, kinE m' e' r.castSucc z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2) := by
    intro m' _ D' e' Q'
    obtain ⟨c_min, hc_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m' s e'
    have hQ_herm := multiLayerFullMatrix_isHermitian spec m' s e'
    have hQ_det_pos : 0 < Q'.det := (gaussZ_exact_formula Q' hQ_herm c_min hc_pos hQ_lo).1
    have hQ_inv : Q' * Q'⁻¹ = 1 := Matrix.mul_nonsing_inv Q' (isUnit_iff_ne_zero.mpr hQ_det_pos.ne')
    -- Scalar precision inverse `Q_sc⁻¹`
    obtain ⟨c_sc, hc_sc_pos, hQsc_lo⟩ := multiLayerScalarMatrix_posDef spec m' s
    have hQsc_herm := multiLayerScalarMatrix_isHermitian spec m' s
    let eSc := Fintype.equivFin (MultiLayerUnpinnedSite m' L s)
    let Qsc_fin := Matrix.reindex eSc eSc (multiLayerScalarMatrix spec m' s)
    have hQsc_fin_herm : Qsc_fin.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Qsc_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
      have := congrFun (congrFun hQsc_herm (eSc.symm i)) (eSc.symm j)
      simpa [Matrix.conjTranspose_apply] using this
    have hQsc_fin_lo : ∀ v : Fin _ → ℝ, c_sc * (∑ i, v i ^ 2) ≤ dotProduct v (Qsc_fin *ᵥ v) := by
      intro v
      have h1 := hQsc_lo (fun p => v (eSc p))
      have h2 : ∑ i, v i ^ 2 = ∑ p, v (eSc p) ^ 2 := (Equiv.sum_comp eSc (fun i => v i ^ 2)).symm
      have h3 : dotProduct v (Qsc_fin *ᵥ v) = dotProduct (fun p => v (eSc p)) (multiLayerScalarMatrix spec m' s *ᵥ fun p => v (eSc p)) := by
        simp only [dotProduct, Matrix.mulVec, Qsc_fin]
        rw [← Equiv.sum_comp eSc]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [← Equiv.sum_comp eSc]
        refine Finset.sum_congr rfl fun q _ => by simp [Matrix.reindex_apply]
      rw [h2, h3]; exact h1
    have hQsc_fin_det : 0 < Qsc_fin.det := (gaussZ_exact_formula Qsc_fin hQsc_fin_herm c_sc hc_sc_pos hQsc_fin_lo).1
    let Cov_sc : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
      Matrix.reindex eSc.symm eSc.symm Qsc_fin⁻¹
    have hCov_sc_mul : multiLayerScalarMatrix spec m' s * Cov_sc = 1 := by
      have hinv := Matrix.mul_nonsing_inv Qsc_fin (isUnit_iff_ne_zero.mpr hQsc_fin_det.ne')
      ext p q
      have hij := congrFun (congrFun hinv (eSc p)) (eSc q)
      simp only [Matrix.mul_apply, Matrix.one_apply, Qsc_fin, Cov_sc, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hij ⊢
      rw [← Equiv.sum_comp eSc] at hij
      simpa [eSc.injective.eq_iff] using hij
    -- Identify `Q'⁻¹` with `Cov_sc ⊗ I_d`!
    have hQinv_tensor : Q'⁻¹ = Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by
      have hmul : Q' * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Q', multiLayerFullMatrix, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.one_apply]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        rcases h1 : e'.symm i with ⟨p, a⟩
        rcases h2 : e'.symm j with ⟨q, b⟩
        simp only [tensorIdMat, Equiv.symm_apply_apply]
        have hinner : ∀ x : MultiLayerUnpinnedSite m' L s,
            (∑ c : Fin M.dim, (if a = c then multiLayerScalarMatrix spec m' s p x else 0) *
              (if c = b then Cov_sc x q else 0)) =
            if a = b then multiLayerScalarMatrix spec m' s p x * Cov_sc x q else 0 := by
          intro x
          rw [Finset.sum_eq_single a]
          · by_cases hab : a = b <;> simp [hab]
          · intro c _ hca; simp [Ne.symm hca]
          · intro h; exact absurd (Finset.mem_univ a) h
        simp_rw [hinner]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte]
          have hpq := congrFun (congrFun hCov_sc_mul p) q
          simp only [Matrix.mul_apply, Matrix.one_apply] at hpq
          rw [hpq]
          by_cases hpeq : p = q
          · subst hpeq
            have hij : i = j := e'.symm.injective (by rw [h1, h2])
            simp [hij]
          · have hij : i ≠ j := fun hc => hpeq (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.fst this)
            simp [hpeq, hij]
        · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
          have hij : i ≠ j := fun hc => hab (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.snd this)
          simp [hij]
      calc Q'⁻¹ = Q'⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = Q'⁻¹ * (Q' * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim)) := by rw [hmul]
        _ = (Q'⁻¹ * Q') * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by rw [Matrix.mul_assoc]
        _ = Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by
            rw [Matrix.nonsing_inv_mul Q' (isUnit_iff_ne_zero.mpr hQ_det_pos.ne'), Matrix.one_mul]
    -- Schur matrix `S` and its inverse `Sinv` on `MultiLayerSchurIdx`
    let S : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap
    let Sinv : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap
    have hS_Sinv : S * Sinv = 1 := by
      change LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap *
        LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hSinv_S : Sinv * S = 1 := by
      change LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap *
        LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hcong := multiLayerSchur_matrix_congruence M hL fam spec hbwt m' s
    -- Exact Schur block inverse identity: `B_diag * (S * Cov_sc * S^T) = 1`!
    have hB_inv_eq : multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ) = 1 := by
      have h1 : Sᵀ * multiLayerSchurBlockDiag fam m' s * S * Cov_sc = 1 := by
        rw [hcong]; exact hCov_sc_mul
      calc multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ)
          = (Sinvᵀ * Sᵀ) * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ := by
              rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * (Sᵀ * multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * Sᵀ := by rw [h1, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one]
    -- Helper: for ANY scalar quadratic form `A_sc` on `MultiLayerUnpinnedSite m' L s`,
    -- `∫ z, ∑ a, ⟨z_a, A_sc z_a⟩ ∂γ_{Q'} = M.dim * (A_sc * Cov_sc).trace`!
    have htensor_quad : ∀ A_sc : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ,
        (∫ z : Fin D' → ℝ, ∑ a : Fin M.dim,
          dotProduct (fun p => z (e' (p, a))) (A_sc *ᵥ fun p => z (e' (p, a))) ∂(centeredGaussProb Q')) =
        (M.dim : ℝ) * (A_sc * Cov_sc).trace := by
      intro A_sc
      let A_full : Matrix (Fin D') (Fin D') ℝ := Matrix.reindex e' e' (tensorIdMat A_sc M.dim)
      have hfun : (fun z : Fin D' → ℝ => ∑ a : Fin M.dim,
            dotProduct (fun p => z (e' (p, a))) (A_sc *ᵥ fun p => z (e' (p, a)))) =
          fun z => dotProduct z (A_full *ᵥ z) := by
        ext z
        simp only [dotProduct, Matrix.mulVec, A_full]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, tensorIdMat]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hfun, centeredGaussProb_quad_expect Q' Q'⁻¹ A_full hQ_herm c_min hc_pos hQ_lo hQ_inv,
        hQinv_tensor]
      unfold Matrix.trace Matrix.diag A_full
      rw [← Equiv.sum_comp e', Fintype.sum_prod_type_right]
      have hdiag_a : ∀ (a : Fin M.dim) (p : MultiLayerUnpinnedSite m' L s),
          (Matrix.reindex e' e' (tensorIdMat A_sc M.dim) *
            Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim)) (e' (p, a)) (e' (p, a)) =
          (A_sc * Cov_sc) p p := by
        intro a p
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Equiv.symm_apply_apply, tensorIdMat]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hdiag_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Helper: for ANY diagonal block projection `P_blk` on `MultiLayerSchurIdx`,
    -- `Tr((S^T (P_blk * B_diag) S) * Cov_sc) = Tr(P_blk * (B_diag * S * Cov_sc * S^T)) = Tr(P_blk)`!
    have hblock_trace : ∀ (I_sub : Finset (MultiLayerSchurIdx m' L s)),
        let P_blk : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
          Matrix.diagonal (fun i => if i ∈ I_sub then (1 : ℝ) else 0)
        ((Sᵀ * (P_blk * multiLayerSchurBlockDiag fam m' s) * S) * Cov_sc).trace = (I_sub.card : ℝ) := by
      intro I_sub P_blk
      calc ((Sᵀ * (P_blk * multiLayerSchurBlockDiag fam m' s) * S) * Cov_sc).trace
          = (Sᵀ * (P_blk * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (P_blk * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (P_blk * (multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = P_blk.trace := by rw [hB_inv_eq, Matrix.mul_one]
        _ = (I_sub.card : ℝ) := by
              unfold Matrix.trace Matrix.diag P_blk
              simp
    -- Part (a): Top-layer (`r = 0`) kinetic expectation = `M.dim * (m'^2 - 1)`!
    have htop_exp : (∫ z, kinE m' e' 0 z ∂(centeredGaussProb Q')) = (M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) := by
      let I_top : Finset (MultiLayerSchurIdx m' L s) := Finset.univ.image Sum.inl
      let P_top : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
        Matrix.diagonal (fun i => if i ∈ I_top then (1 : ℝ) else 0)
      let A_top : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
        Sᵀ * (P_top * multiLayerSchurBlockDiag fam m' s) * S
      have hquad_top : ∀ z : Fin D' → ℝ, kinE m' e' 0 z =
          ∑ a : Fin M.dim, dotProduct (fun p => z (e' (p, a))) (A_top *ᵥ fun p => z (e' (p, a))) := by
        intro z
        refine Finset.sum_congr rfl fun a _ => ?_
        let v : MultiLayerUnpinnedSite m' L s → ℝ := fun p => z (e' (p, a))
        have hSv : S *ᵥ v = multiLayerSchurForward fam m' s v :=
          LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m' s).toLinearMap v
        have hdot : dotProduct v (A_top *ᵥ v) =
            dotProduct (S *ᵥ v) ((P_top * multiLayerSchurBlockDiag fam m' s) *ᵥ (S *ᵥ v)) := by
          dsimp only [A_top]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hdot, hSv]
        let w := multiLayerSchurForward fam m' s v
        change _ = ∑ i : MultiLayerSchurIdx m' L s, w i *
          ∑ j : MultiLayerSchurIdx m' L s, (P_top * multiLayerSchurBlockDiag fam m' s) i j * w j
        rw [Fintype.sum_sum_type]
        have hinr0 : (∑ rx : Σ r : Fin s, TorusSite (torusDim m' L r.succ.val),
            w (Sum.inr rx) * ∑ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inr rx) j * w j) = 0 := by
          refine Finset.sum_eq_zero fun rx _ => ?_
          have hnot : (Sum.inr rx : MultiLayerSchurIdx m' L s) ∉ I_top := by simp [I_top]
          have hrow0 : ∀ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inr rx) j = 0 := fun j => by
            dsimp only [P_top]; rw [Matrix.diagonal_mul]; simp [hnot]
          simp [hrow0]
        rw [hinr0, add_zero]
        have hinl_j : ∀ Y : TopUnpinnedSite m',
            (∑ j : MultiLayerSchurIdx m' L s,
              (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j * w j) =
            ∑ Z : TorusSite m', torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z := by
          intro Y
          have hmem : (Sum.inl Y : MultiLayerSchurIdx m' L s) ∈ I_top := Finset.mem_image_of_mem _ (Finset.mem_univ Y)
          have hdiag : ∀ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j =
              multiLayerSchurBlockDiag fam m' s (Sum.inl Y) j := fun j => by
            dsimp only [P_top]; rw [Matrix.diagonal_mul]; simp [hmem]
          simp_rw [hdiag]
          rw [Fintype.sum_sum_type]
          have hz : (∑ rx : Σ r : Fin s, TorusSite (torusDim m' L r.succ.val),
              multiLayerSchurBlockDiag fam m' s (Sum.inl Y) (Sum.inr rx) * w (Sum.inr rx)) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
          rw [hz, add_zero]
          have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m') = 0 := extendPinnedScalar_zero_zero v
          symm
          rw [← Finset.add_sum_erase Finset.univ
            (fun Z : TorusSite m' => torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z)
            (Finset.mem_univ (0 : TorusSite m')), h0_zero, mul_zero, zero_add]
          symm
          refine Finset.sum_bij (fun Z _ => Z.1) ?_ ?_ ?_ ?_
          · intro Z _; exact Finset.mem_erase.mpr ⟨Z.2, Finset.mem_univ _⟩
          · intro Z₁ _ Z₂ _ heq; exact Subtype.ext heq
          · intro Z hZ; exact ⟨⟨Z, (Finset.mem_erase.mp hZ).1⟩, Finset.mem_univ _, rfl⟩
          · intro Z _; rfl
        simp_rw [hinl_j]
        have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m') = 0 := extendPinnedScalar_zero_zero v
        change (∑ x : TorusSite m', ∑ y : TorusSite m',
            extendPinnedScalar v 0 x * torusK fam s m' x y * extendPinnedScalar v 0 y) =
          ∑ x : TopUnpinnedSite m', w (Sum.inl x) * ∑ Z : TorusSite m', torusK fam s m' x.1 Z * extendPinnedScalar v 0 Z
        rw [← Finset.add_sum_erase Finset.univ
          (fun x : TorusSite m' => ∑ Z : TorusSite m', extendPinnedScalar v 0 x * torusK fam s m' x Z * extendPinnedScalar v 0 Z)
          (Finset.mem_univ (0 : TorusSite m'))]
        have hzr : ∑ Z : TorusSite m', extendPinnedScalar v 0 (0 : TorusSite m') * torusK fam s m' 0 Z * extendPinnedScalar v 0 Z = 0 := by
          simp [h0_zero]
        rw [hzr, zero_add]
        symm
        refine Finset.sum_bij (fun Y _ => Y.1) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_erase.mpr ⟨Y.2, Finset.mem_univ _⟩
        · intro Y₁ _ Y₂ _ heq; exact Subtype.ext heq
        · intro Y hY; exact ⟨⟨Y, (Finset.mem_erase.mp hY).1⟩, Finset.mem_univ _, rfl⟩
        · intro Y _
          change extendPinnedScalar v 0 Y.1 * (∑ Z : TorusSite m', torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z) = _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Z _ => by ring
      have hcard_top : (I_top.card : ℝ) = (m' : ℝ) ^ 2 - 1 := by
        have hinj : Function.Injective (Sum.inl : TopUnpinnedSite m' → MultiLayerSchurIdx m' L s) :=
          fun _ _ h => Sum.inl.inj h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        have hc : Fintype.card (TopUnpinnedSite m') + 1 = Fintype.card (TorusSite m') := by
          have hcompl := Fintype.card_subtype_compl (fun Y : TorusSite m' => Y = 0)
          have h1 : Fintype.card { Y : TorusSite m' // Y = 0 } = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨Y, hY⟩ => Subtype.ext hY⟩
          have hle := Fintype.card_subtype_le (fun Y : TorusSite m' => Y = 0)
          rw [h1] at hcompl hle
          change Fintype.card { Y : TorusSite m' // ¬ (Y = 0) } + 1 = _
          omega
        have hall : (Fintype.card (TorusSite m') : ℝ) = (m' : ℝ) ^ 2 := by
          simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
        have hcr : (Fintype.card (TopUnpinnedSite m') : ℝ) + 1 = (m' : ℝ) ^ 2 := by
          rw [← hall]; exact_mod_cast hc
        linarith
      simp_rw [hquad_top]
      rw [htensor_quad A_top, hblock_trace I_top, hcard_top]
    -- Part (b): 1-step Schur expectation recurrence at every `r : Fin s`!
    have hstep_exp : ∀ r : Fin s,
        (∫ z, kinE m' e' r.succ z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 =
        (∫ z, kinE m' e' r.castSucc z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2 := by
      intro r
      let m_c := torusDim m' L r.castSucc.val
      let h_r := s - 1 - r.val
      -- Residual block energy `resE z = ∑ a, ⟨res_r, (K_{h_r} + Q^* Q) res_r⟩` has exact expectation `M.dim * n_{r+1}^2`!
      let I_r : Finset (MultiLayerSchurIdx m' L s) :=
        Finset.univ.image (fun x : TorusSite (torusDim m' L r.succ.val) => Sum.inr ⟨r, x⟩)
      let P_r : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
        Matrix.diagonal (fun i => if i ∈ I_r then (1 : ℝ) else 0)
      let A_r : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
        Sᵀ * (P_r * multiLayerSchurBlockDiag fam m' s) * S
      let resE : (Fin D' → ℝ) → ℝ := fun z =>
        ∑ a : Fin M.dim, dotProduct (fun p => z (e' (p, a))) (A_r *ᵥ fun p => z (e' (p, a)))
      have hresE_val : (∫ z, resE z ∂(centeredGaussProb Q')) =
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2 := by
        rw [htensor_quad A_r, hblock_trace I_r]
        have hinj : Function.Injective (fun x : TorusSite (torusDim m' L r.succ.val) =>
            (Sum.inr ⟨r, x⟩ : MultiLayerSchurIdx m' L s)) := by
          intro x₁ x₂ h
          have hsig := Sum.inr.inj h
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
      -- Observation layer energy `obsE z = ∑ a, ∑ Y, (obsScalarResid)^2` has exact expectation `M.dim * n_r^2`!
      let obsE : (Fin D' → ℝ) → ℝ := fun z =>
        ∑ a : Fin M.dim, ∑ Y : TorusSite m_c,
          (obsScalarResid spec m' (extendPinnedScalar (fun p => z (e' (p, a)))) r Y) ^ 2
      have hobsE_val : (∫ z, obsE z ∂(centeredGaussProb Q')) =
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 := by
        rcases hM.has_orthonormal_lie_basis with ⟨T, _, horth, _, _, _, _⟩
        let X_of : (Fin D' → ℝ) → ∀ r' : Fin (s + 1), TorusSite (torusDim m' L r'.val) →
            Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun z r' x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (e' (p, a))) r' x : ℂ) • T a
        have hparseval : ∀ c : Fin M.dim → ℝ,
            frobNormSq (∑ a : Fin M.dim, (c a : ℂ) • T a) = ∑ a : Fin M.dim, (c a) ^ 2 := by
          intro c
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
            Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
          have hinner : (∑ b : Fin M.dim, ((T a)ᴴ * ((c b : ℂ) • T b)).trace.re) = c a := by
            rw [Finset.sum_eq_single a]
            · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im]
              have h1 := horth a a; unfold frobInner at h1; simp only [↓reduceIte] at h1
              rw [h1]; ring
            · intro b _ hba
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im]
              have h0 := horth a b; unfold frobInner at h0
              simp only [hba.symm, ↓reduceIte] at h0; rw [h0]; ring
            · intro h; exact absurd (Finset.mem_univ a) h
          rw [hinner]; ring
        have hobs_eq_quad : ∀ z : Fin D' → ℝ, obsE z = multiLayerObsLayerQuad M spec m' s r (X_of z) := by
          intro z
          dsimp only [obsE, multiLayerObsLayerQuad]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          have hdiff_eq : X_of z r.castSucc Y -
              ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
                X_of z r.succ (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) =
              ∑ a : Fin M.dim,
                ((obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y : ℝ) : ℂ) • T a := by
            dsimp only [X_of, obsScalarResid]
            have h2 : ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
                (∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                  (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) : ℂ) • T a) =
                ∑ a : Fin M.dim,
                  ((∑ q : Fin L × Fin L, spec.b_wt q * extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                    (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) : ℝ) : ℂ) • T a := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Complex.ofReal_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun q _ => by rw [Complex.ofReal_mul]
            rw [h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
          rw [hdiff_eq, hparseval]
        simp_rw [hobs_eq_quad]
        exact multiLayerGauss_obsLayerQuad_expect M spec T horth m' s e' r
      -- Pointwise `torus_one_step_schur_quad`: `kinE r.succ z + obsE z = kinE r.castSucc z + resE z`!
      have hpt_id : ∀ z : Fin D' → ℝ,
          kinE m' e' r.succ z + obsE z = kinE m' e' r.castSucc z + resE z := by
        intro z
        dsimp only [kinE, obsE, resE]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        let v : MultiLayerUnpinnedSite m' L s → ℝ := fun p => z (e' (p, a))
        have hsch := torus_one_step_schur_quad hL fam h_r m_c
          (extendPinnedScalar v r.succ) (extendPinnedScalar v r.castSucc)
        have hhr1 : h_r + 1 = s - r.castSucc.val := by
          dsimp only [h_r]; have := r.isLt; simp only [Fin.val_castSucc]; omega
        have hhr0 : h_r = s - r.succ.val := by
          dsimp only [h_r]; simp only [Fin.val_succ]; omega
        have hobs_eq : (∑ Y : TorusSite m_c,
            (obsScalarResid spec m' (extendPinnedScalar v) r Y) ^ 2) =
            ∑ Y : TorusSite m_c,
              (extendPinnedScalar v r.castSucc Y -
                ∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * extendPinnedScalar v r.succ x) ^ 2 := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          unfold obsScalarResid
          rw [torusQ_apply_eq hL m_c Y (extendPinnedScalar v r.succ)]
          congr 2; refine Finset.sum_congr rfl fun p _ => by rw [hbwt p]; rfl
        have hres_eq : dotProduct v (A_r *ᵥ v) =
            (let res := fun x => extendPinnedScalar v r.succ x -
              ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * extendPinnedScalar v r.castSucc Y;
             (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
                res x * torusK fam h_r (m_c * L) x y * res y) +
             (∑ Y : TorusSite m_c,
                (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2)) := by
          have hSv : S *ᵥ v = multiLayerSchurForward fam m' s v :=
            LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m' s).toLinearMap v
          have hdot : dotProduct v (A_r *ᵥ v) =
              dotProduct (S *ᵥ v) ((P_r * multiLayerSchurBlockDiag fam m' s) *ᵥ (S *ᵥ v)) := by
            dsimp only [A_r]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [hdot, hSv]
          let w := multiLayerSchurForward fam m' s v
          change ∑ i, w i * ∑ j, (P_r * multiLayerSchurBlockDiag fam m' s) i j * w j = _
          rw [Fintype.sum_sum_type]
          have hl0 : (∑ Y : TopUnpinnedSite m',
              w (Sum.inl Y) * ∑ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j * w j) = 0 := by
            refine Finset.sum_eq_zero fun Y _ => ?_
            have hnot : (Sum.inl Y : MultiLayerSchurIdx m' L s) ∉ I_r := by simp [I_r]
            have hrow0 : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j = 0 := fun j => by
              dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hnot]
            simp [hrow0]
          rw [hl0, zero_add, Fintype.sum_sigma, Finset.sum_eq_single r]
          · have hrow_r : ∀ x : TorusSite (torusDim m' L r.succ.val),
                (∑ j : MultiLayerSchurIdx m' L s,
                  (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r, x⟩) j * w j) =
                (∑ y : TorusSite (torusDim m' L r.succ.val), torusK fam h_r (m_c * L) x y * w (Sum.inr ⟨r, y⟩)) +
                (∑ y : TorusSite (torusDim m' L r.succ.val),
                  (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                    w (Sum.inr ⟨r, y⟩)) := by
              intro x
              have hmem : (Sum.inr ⟨r, x⟩ : MultiLayerSchurIdx m' L s) ∈ I_r :=
                Finset.mem_image_of_mem _ (Finset.mem_univ x)
              have hdiag : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r, x⟩) j =
                  multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) j := fun j => by
                dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hmem]
              simp_rw [hdiag]
              rw [Fintype.sum_sum_type]
              have hz : (∑ Y : TopUnpinnedSite m',
                  multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) (Sum.inl Y) * w (Sum.inl Y)) = 0 :=
                Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
              rw [hz, zero_add, Fintype.sum_sigma, Finset.sum_eq_single r]
              · have hdiag_y : ∀ y : TorusSite (torusDim m' L r.succ.val),
                    multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) (Sum.inr ⟨r, y⟩) * w (Sum.inr ⟨r, y⟩) =
                    torusK fam h_r (m_c * L) x y * w (Sum.inr ⟨r, y⟩) +
                      (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                        w (Sum.inr ⟨r, y⟩) := by
                  intro y
                  dsimp only [multiLayerSchurBlockDiag]
                  simp only [↓reduceDIte, add_mul]; rfl
                simp_rw [hdiag_y, Finset.sum_add_distrib]
              · intro r₂ _ hr₂
                exact Finset.sum_eq_zero fun y _ => by
                  change (if h : r = r₂ then _ else (0 : ℝ)) * w (Sum.inr ⟨r₂, y⟩) = 0
                  rw [dite_eq_right_iff.mpr (fun h => absurd h.symm hr₂), zero_mul]
              · intro h; exact absurd (Finset.mem_univ r) h
            simp_rw [hrow_r, mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
                dsimp only [w, multiLayerSchurForward]; ring
            · have h1 : ∀ x : TorusSite (torusDim m' L r.succ.val),
                  w (Sum.inr ⟨r, x⟩) * ∑ y : TorusSite (torusDim m' L r.succ.val),
                    (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                      w (Sum.inr ⟨r, y⟩) =
                  ∑ Y : TorusSite m_c, (torusQ smoothL5Profile1D L m_c Y x * w (Sum.inr ⟨r, x⟩)) *
                    (∑ y : TorusSite (torusDim m' L r.succ.val), torusQ smoothL5Profile1D L m_c Y y * w (Sum.inr ⟨r, y⟩)) := by
                intro x; rw [Finset.mul_sum]
                have hsw : (∑ y : TorusSite (torusDim m' L r.succ.val), w (Sum.inr ⟨r, x⟩) *
                    ((∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * w (Sum.inr ⟨r, y⟩))) =
                    ∑ y : TorusSite (torusDim m' L r.succ.val), ∑ Y : TorusSite m_c,
                      (torusQ smoothL5Profile1D L m_c Y x * w (Sum.inr ⟨r, x⟩)) *
                      (torusQ smoothL5Profile1D L m_c Y y * w (Sum.inr ⟨r, y⟩)) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by ring
                rw [hsw, Finset.sum_comm]
                refine Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm
              simp_rw [h1]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun Y _ => by rw [← Finset.sum_mul, sq]; rfl
          · intro r₂ _ hr₂
            refine Finset.sum_eq_zero fun x _ => ?_
            have hnot : (Sum.inr ⟨r₂, x⟩ : MultiLayerSchurIdx m' L s) ∉ I_r := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨x', _, heq⟩
              exact hr₂ (congrArg Sigma.fst (Sum.inr.inj heq)).symm
            have hrow0 : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r₂, x⟩) j = 0 := fun j => by
              dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hnot]
            simp [hrow0]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hobs_eq, hres_eq]
        rw [← hhr1, ← hhr0]
        have hsch' := hsch
        dsimp only [v] at hsch' ⊢
        rw [add_assoc] at hsch'
        exact hsch'
      -- Integrate both sides of `hpt_id`!
      have hint_quad : ∀ (r' : Fin (s + 1)),
          Integrable (fun z => kinE m' e' r' z) (centeredGaussProb Q') := by
        intro r'
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        dsimp only [kinE]
        refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ =>
          integrable_finsetSum _ fun y _ => ?_
        unfold extendPinnedScalar
        by_cases hx : r' = 0 ∧ x = 0
        · simp [hx]
        · by_cases hy : r' = 0 ∧ y = 0
          · simp [hy]
          · simp only [hx, hy, ↓reduceDIte]
            have hmul := (hm2 (e' (⟨⟨r', x⟩, hx⟩, a)) (e' (⟨⟨r', y⟩, hy⟩, a))).1.const_mul
              (torusK fam (s - r'.val) (torusDim m' L r'.val) x y)
            refine hmul.congr (Filter.Eventually.of_forall fun z => by dsimp only []; ring)
      have hint_obs : Integrable obsE (centeredGaussProb Q') := by
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        have hlin : ∀ (a : Fin M.dim) (Y : TorusSite m_c),
            Integrable (fun z => (obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y) ^ 2)
              (centeredGaussProb Q') := by
          intro a Y
          have h1 : ∀ (c : Fin D' → ℝ),
              Integrable (fun z => (∑ i : Fin D', c i * z i) ^ 2) (centeredGaussProb Q') := by
            intro c
            have hexp : (fun z : Fin D' → ℝ => (∑ i : Fin D', c i * z i) ^ 2) =
                fun z => ∑ i : Fin D', ∑ j : Fin D', (c i * c j) * (z i * z j) := by
              ext z; rw [sq, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hexp]
            exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hm2 i j).1.const_mul _
          let coeff : Fin D' → ℝ := fun i =>
            if (e'.symm i).2 = a then
              obsScalarResid spec m' (extendPinnedScalar (Pi.single (e'.symm i).1 1)) r Y
            else 0
          refine (h1 coeff).congr (Filter.Eventually.of_forall fun z => ?_)
          dsimp only []
          congr 1
          have hlin_r : obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y =
              ∑ p : MultiLayerUnpinnedSite m' L s,
                z (e' (p, a)) * obsScalarResid spec m' (extendPinnedScalar (Pi.single p 1)) r Y := by
            have hext_lin : ∀ (r' : Fin (s + 1)) (x : TorusSite (torusDim m' L r'.val)),
                extendPinnedScalar (fun p => z (e' (p, a))) r' x =
                  ∑ p : MultiLayerUnpinnedSite m' L s,
                    z (e' (p, a)) * extendPinnedScalar (Pi.single p 1) r' x := by
              intro r' x; unfold extendPinnedScalar; split_ifs with h
              · simp
              · rw [Finset.sum_eq_single ⟨⟨r', x⟩, h⟩]
                · simp
                · intro p _ hp; simp [hp.symm]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            unfold obsScalarResid
            rw [hext_lin r.castSucc Y]
            have h2 : ∑ q : Fin L × Fin L, spec.b_wt q *
                  extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                    (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) =
                ∑ p : MultiLayerUnpinnedSite m' L s, z (e' (p, a)) *
                  ∑ q : Fin L × Fin L, spec.b_wt q *
                    extendPinnedScalar (Pi.single p 1) r.succ (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) := by
              simp_rw [hext_lin r.succ, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => by ring
          symm
          rw [hlin_r, ← Equiv.sum_comp e', Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single a]
          · dsimp only [coeff]; simp [mul_comm]
          · intro b _ hba; dsimp only [coeff]; simp [hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun Y _ => hlin a Y
      have hint_res : Integrable resE (centeredGaussProb Q') := by
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        dsimp only [resE]
        refine integrable_finsetSum _ fun a _ => ?_
        have hexp : (fun z : Fin D' → ℝ => dotProduct (fun p => z (e' (p, a))) (A_r *ᵥ fun p => z (e' (p, a)))) =
            fun z => ∑ p, ∑ q, A_r p q * (z (e' (p, a)) * z (e' (q, a))) := by
          ext z; simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        rw [hexp]
        exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hm2 _ _).1.const_mul _
      have hint_eq := integral_congr_ae (μ := centeredGaussProb Q') (Filter.Eventually.of_forall hpt_id)
      rw [integral_add (hint_quad r.succ) hint_obs, integral_add (hint_quad r.castSucc) hint_res,
        hobsE_val, hresE_val] at hint_eq
      exact hint_eq
    exact ⟨htop_exp, hstep_exp⟩
  obtain ⟨hm_top, hm_step⟩ := hsingle m eIdx_m
  obtain ⟨h2m_top, h2m_step⟩ := hsingle (2 * m) eIdx_2m
  have hdim2 : ∀ k : ℕ, (torusDim (2 * m) L k : ℝ) = 2 * (torusDim m L k : ℝ) := by
    intro k; induction k with
    | zero => simp [torusDim]
    | succ k ih => simp only [torusDim, Nat.cast_mul, ih]; ring
  intro r
  induction r using Fin.induction with
  | zero =>
    dsimp only [Qm, Q2m]; rw [hm_top, h2m_top]; push_cast; ring
  | succ r ih =>
    dsimp only [Qm, Q2m] at ih ⊢
    have h1 := hm_step r
    have h2 := h2m_step r
    have hd1 := hdim2 r.castSucc.val
    have hd2 := hdim2 r.succ.val
    have hsq1 : (torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2 = 4 * (torusDim m L r.castSucc.val : ℝ) ^ 2 := by
      rw [hd1]; ring
    have hsq2 : (torusDim (2 * m) L r.succ.val : ℝ) ^ 2 = 4 * (torusDim m L r.succ.val : ℝ) ^ 2 := by
      rw [hd2]; ring
    rw [hsq1, hsq2] at h2
    linarith

/-! ### 4. Finite-vs-Infinite Exponential Winding Error Bounds (`torusK`, `torusC`) -/

/-- Exact exponential winding error for `torusK fam h n`: for any `x, y : TorusSite n` whose
canonical lifts satisfy `|lift x - lift y|_1 ≤ n / 2` (or more generally, for the `k ≠ (0, 0)`
tail), `|torusK fam h n x y - fam.K h (liftSite x) (liftSite y)| ≤ famKExpConst fam * exp(-fam.m_op * (n / 2))`! -/
public theorem torusK_sub_inf_le {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (x y : TorusSite n) (hdist : latDist (liftSite x) (liftSite y) ≤ (n : ℝ) / 2) :
    |torusK fam h n x y - fam.K h (liftSite x) (liftSite y)| ≤
      famKExpConst fam * Real.exp (-fam.m_op * ((n : ℝ) / 2)) := by
  have hK_abs_summ : Summable (fun z : LatticeSite => |fam.K h (liftSite x) z|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (fam_K_exp_tsum fam h (liftSite x)).1
    have hd : 0 ≤ latDist (liftSite x) z := by unfold latDist; positivity
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))
  have hsumm : Summable (fun k : LatticeSite => fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))) :=
    Summable.of_abs (((torusLatticeEquiv n).summable_iff.mpr hK_abs_summ).prod_factor y)
  have hsplit : torusK fam h n x y - fam.K h (liftSite x) (liftSite y) =
      ∑' k : LatticeSite, if k = (0, 0) then 0 else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
    unfold torusK
    have h0 : fam.K h (liftSite x) (liftSite y) =
        ∑' k : LatticeSite, if k = (0, 0) then fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) else 0 := by
      rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [latAdd, latScale]
      · intro k hk; simp [hk]
    have hs0 : Summable (fun k : LatticeSite =>
        if k = (0, 0) then fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp [by simpa using hk]
    rw [h0, ← hsumm.tsum_sub hs0]
    congr 1; ext k; split_ifs <;> ring
  rw [hsplit]
  have htail_dist : ∀ k : LatticeSite, k ≠ (0, 0) →
      (n : ℝ) / 2 ≤ latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
    intro k hk
    have hknz : 1 ≤ |k.1| + |k.2| := by
      have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hk (Prod.ext hc.1 hc.2)
      rcases abs_cases k.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases k.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases this with hn | hn <;> omega
    have hbig : (n : ℝ) ≤ latDist (liftSite y) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
      unfold latDist latAdd latScale
      have hd1 : (liftSite y).1 - ((liftSite y).1 + (n : ℤ) * k.1) = -((n : ℤ) * k.1) := by ring
      have hd2 : (liftSite y).2 - ((liftSite y).2 + (n : ℤ) * k.2) = -((n : ℤ) * k.2) := by ring
      rw [hd1, hd2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
        ← mul_add]
      have hmul : (n : ℤ) ≤ (n : ℤ) * (|k.1| + |k.2|) :=
        le_mul_of_one_le_right (Nat.cast_nonneg n) hknz
      exact_mod_cast hmul
    have htri : latDist (liftSite y) (latAdd (liftSite y) (latScale (n : ℤ) k)) ≤
        latDist (liftSite x) (liftSite y) + latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
      unfold latDist
      have h1 : |(liftSite y).1 - (latAdd (liftSite y) (latScale (n : ℤ) k)).1| ≤
          |(liftSite x).1 - (liftSite y).1| + |(liftSite x).1 - (latAdd (liftSite y) (latScale (n : ℤ) k)).1| := by
        rw [abs_sub_comm (liftSite x).1 (liftSite y).1]; exact abs_sub_le _ _ _
      have h2 : |(liftSite y).2 - (latAdd (liftSite y) (latScale (n : ℤ) k)).2| ≤
          |(liftSite x).2 - (liftSite y).2| + |(liftSite x).2 - (latAdd (liftSite y) (latScale (n : ℤ) k)).2| := by
        rw [abs_sub_comm (liftSite x).2 (liftSite y).2]; exact abs_sub_le _ _ _
      exact_mod_cast (by omega : _ ≤ _)
    linarith
  have hterm_le : ∀ k : LatticeSite,
      |if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| ≤
      Real.exp (-fam.m_op * ((n : ℝ) / 2)) *
        (|fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
          Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))) := by
    intro k
    split_ifs with hk
    · rw [abs_zero]; positivity
    · have hd := htail_dist k hk
      have h1 : 1 ≤ Real.exp (-fam.m_op * ((n : ℝ) / 2)) *
          Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith [fam.hm_op])
      calc |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))|
          ≤ |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
              (Real.exp (-fam.m_op * ((n : ℝ) / 2)) *
                Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))) :=
            le_mul_of_one_le_right (abs_nonneg _) h1
        _ = _ := by ring
  have hexp_summ : Summable (fun k : LatticeSite =>
      |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
        Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))) :=
    ((torusLatticeEquiv n).summable_iff.mpr (fam_K_exp_tsum fam h (liftSite x)).1).prod_factor y
  have htail_abs : Summable (fun k : LatticeSite =>
      |if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hexp_summ.mul_left _)
  have hnorm_le : |∑' k : LatticeSite,
        if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| ≤
      ∑' k : LatticeSite,
        |if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k : LatticeSite => if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))
      (by simpa only [Real.norm_eq_abs] using htail_abs)
  have hts_le : ∑' k : LatticeSite,
        |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
          Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))) ≤
      famKExpConst fam := by
    let f_inj : LatticeSite → LatticeSite := fun k => latAdd (liftSite y) (latScale (n : ℤ) k)
    have hinj : Function.Injective f_inj := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [f_inj, latAdd, latScale] at h1 h2
      have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
      exact Prod.ext (by nlinarith) (by nlinarith)
    exact (hexp_summ.tsum_le_tsum_of_inj f_inj hinj (fun _ _ => by positivity) (fun _ => le_rfl)
      (fam_K_exp_tsum fam h (liftSite x)).1).trans (fam_K_exp_tsum fam h (liftSite x)).2
  calc |∑' k : LatticeSite,
          if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))|
      ≤ ∑' k : LatticeSite,
          |if k = (0, 0) then (0 : ℝ) else fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| := hnorm_le
    _ ≤ ∑' k : LatticeSite, Real.exp (-fam.m_op * ((n : ℝ) / 2)) *
          (|fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
            Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)))) :=
        htail_abs.tsum_le_tsum hterm_le (hexp_summ.mul_left _)
    _ = Real.exp (-fam.m_op * ((n : ℝ) / 2)) * ∑' k : LatticeSite,
          |fam.K h (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))| *
            Real.exp (fam.m_op * latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k))) := tsum_mul_left
    _ ≤ famKExpConst fam * Real.exp (-fam.m_op * ((n : ℝ) / 2)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hts_le (Real.exp_pos _).le

/-- Elementary 1D exponential lattice sum bound `∑' k : ℤ, exp(-α |k|) ≤ 1 + 2 / α` for `α > 0`. -/
private lemma tsum_int_exp_neg_abs_le {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => Real.exp (-α * ((|k| : ℤ) : ℝ))) ∧
    ∑' k : ℤ, Real.exp (-α * ((|k| : ℤ) : ℝ)) ≤ 1 + 2 / α := by
  have hlt1 : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => Real.exp (-α) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ))) :=
    hgeom.congr fun n => by rw [← Real.exp_nat_mul]; congr 1; ring
  have hsumm : Summable (fun k : ℤ => Real.exp (-α * ((|k| : ℤ) : ℝ))) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨hnat.congr fun n => by simp, hnat.congr fun n => by simp⟩
  have hts_nat : ∑' n : ℕ, Real.exp (-α * (n : ℝ)) = (1 - Real.exp (-α))⁻¹ := by
    have heq : (fun n : ℕ => Real.exp (-α * (n : ℝ))) = fun n => Real.exp (-α) ^ n := by
      ext n; rw [← Real.exp_nat_mul]; congr 1; ring
    rw [heq, tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
  have hts_pos : ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) = Real.exp (-α) * (1 - Real.exp (-α))⁻¹ := by
    have heq : (fun n : ℕ => Real.exp (-α * ((n + 1 : ℕ) : ℝ))) =
        fun n : ℕ => Real.exp (-α) * Real.exp (-α * (n : ℝ)) := by
      ext n; rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [heq, tsum_mul_left, hts_nat]
  have hts_int : ∑' k : ℤ, Real.exp (-α * ((|k| : ℤ) : ℝ)) =
      1 + 2 * (Real.exp (-α) * (1 - Real.exp (-α))⁻¹) := by
    let fZ : ℤ → ℝ := fun k => Real.exp (-α * ((|k| : ℤ) : ℝ))
    let fPos : ℤ → ℝ := fun k => if 0 ≤ k then fZ k else 0
    let fNeg : ℤ → ℝ := fun k => if 0 ≤ k then 0 else fZ k
    have hsPos : Summable fPos :=
      Summable.of_nonneg_of_le (fun k => by dsimp only [fPos, fZ]; split_ifs <;> positivity)
        (fun k => by dsimp only [fPos, fZ]; split_ifs <;> [exact le_rfl; exact (Real.exp_pos _).le]) hsumm
    have hsNeg : Summable fNeg :=
      Summable.of_nonneg_of_le (fun k => by dsimp only [fNeg, fZ]; split_ifs <;> positivity)
        (fun k => by dsimp only [fNeg, fZ]; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]) hsumm
    have hsplitZ : (∑' k : ℤ, fZ k) = (∑' k : ℤ, fPos k) + (∑' k : ℤ, fNeg k) := by
      rw [← hsPos.tsum_add hsNeg]
      congr 1; ext k; dsimp only [fPos, fNeg]; split_ifs <;> ring
    have hpos_eq : (∑' k : ℤ, fPos k) = ∑' n : ℕ, fZ (n : ℤ) := by
      refine tsum_eq_tsum_of_ne_zero_bij (fun p : Function.support (fun n : ℕ => fZ (n : ℤ)) => (p.1 : ℤ)) ?_ ?_ ?_
      · intro a b hab; exact Subtype.ext (Nat.cast_injective hab)
      · intro k hk
        have hkn : (0 : ℤ) ≤ k := by
          by_contra hc
          have h0 : fPos k = 0 := by simp [fPos, hc]
          exact hk h0
        refine ⟨⟨k.toNat, ?_⟩, Int.toNat_of_nonneg hkn⟩
        show fZ (k.toNat : ℤ) ≠ 0
        exact (Real.exp_pos _).ne'
      · intro ⟨n, _⟩; simp [fPos]
    have hneg_eq : (∑' k : ℤ, fNeg k) = ∑' n : ℕ, fZ (-((n + 1 : ℕ) : ℤ)) := by
      refine tsum_eq_tsum_of_ne_zero_bij
        (fun p : Function.support (fun n : ℕ => fZ (-((n + 1 : ℕ) : ℤ))) => -((p.1 + 1 : ℕ) : ℤ)) ?_ ?_ ?_
      · intro a b hab
        have h1 : -((a.1 + 1 : ℕ) : ℤ) = -((b.1 + 1 : ℕ) : ℤ) := hab
        exact Subtype.ext (by omega)
      · intro k hk
        have hkn : ¬ (0 : ℤ) ≤ k := by
          intro hc
          have h0 : fNeg k = 0 := by simp [fNeg, hc]
          exact hk h0
        refine ⟨⟨(-k - 1).toNat, ?_⟩, ?_⟩
        · show fZ (-(((-k - 1).toNat + 1 : ℕ) : ℤ)) ≠ 0
          exact (Real.exp_pos _).ne'
        · dsimp only []; omega
      · intro ⟨n, _⟩
        have hlt : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
        dsimp only [fNeg]
        exact ite_eq_right_iff.mpr (fun h => absurd h hlt)
    have h0 : ∑' n : ℕ, fZ (n : ℤ) = 1 + ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) := by
      have hs1 : Summable (fun n : ℕ => fZ (n : ℤ)) := hnat.congr fun n => by simp [fZ]
      rw [hs1.tsum_eq_zero_add]
      have h00 : fZ ((0 : ℕ) : ℤ) = 1 := by simp [fZ]
      rw [h00]
      exact congrArg (1 + ·) (tsum_congr fun n => by
        dsimp only [fZ]; rw [abs_of_nonneg (Nat.cast_nonneg (n + 1))]; push_cast; rfl)
    have hneg2 : ∑' n : ℕ, fZ (-((n + 1 : ℕ) : ℤ)) = ∑' n : ℕ, Real.exp (-α * ((n + 1 : ℕ) : ℝ)) :=
      tsum_congr fun n => by
        dsimp only [fZ]; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg (n + 1))]; push_cast; rfl
    change ∑' k : ℤ, fZ k = _
    rw [hsplitZ, hpos_eq, hneg_eq, h0, hneg2, hts_pos]; ring
  have hratio_le : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ ≤ 1 / α := by
    have h1 : 1 + α ≤ Real.exp α := by linarith [Real.add_one_le_exp α]
    have hden_pos : 0 < 1 - Real.exp (-α) := by linarith
    have heq : Real.exp (-α) * (1 - Real.exp (-α))⁻¹ = (Real.exp α - 1)⁻¹ := by
      have hne2 : Real.exp α - 1 ≠ 0 := by linarith
      have hmul : Real.exp (-α) * Real.exp α = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [← div_eq_mul_inv, inv_eq_one_div]
      field_simp [hden_pos.ne', hne2]
      nlinarith
    rw [heq, one_div]
    exact inv_anti₀ hα (by linarith)
  refine ⟨hsumm, ?_⟩
  rw [hts_int]
  have h2 : 2 * (1 / α) = 2 / α := by ring
  linarith

/-- Elementary 2D exponential lattice sum bound `∑' z : ℤ², exp(-α latDist x z) ≤ (1 + 2 / α)^2`. -/
private lemma tsum_lattice_exp_neg_le {α : ℝ} (hα : 0 < α) (x : LatticeSite) :
    Summable (fun z : LatticeSite => Real.exp (-α * latDist x z)) ∧
    ∑' z : LatticeSite, Real.exp (-α * latDist x z) ≤ (1 + 2 / α) ^ 2 := by
  let g : ℤ → ℝ := fun a => Real.exp (-α * ((|a| : ℤ) : ℝ))
  have h1D : Summable g ∧ ∑' a : ℤ, g a ≤ 1 + 2 / α := tsum_int_exp_neg_abs_le hα
  have hg_nn : ∀ a : ℤ, 0 ≤ g a := fun _ => (Real.exp_pos _).le
  have hprod : Summable (fun d : ℤ × ℤ => g d.1 * g d.2) :=
    h1D.1.mul_of_nonneg h1D.1 hg_nn hg_nn
  let e : LatticeSite ≃ ℤ × ℤ :=
    { toFun := fun z => (x.1 - z.1, x.2 - z.2)
      invFun := fun d => (x.1 - d.1, x.2 - d.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  have hrew : ∀ z : LatticeSite, Real.exp (-α * latDist x z) = g (e z).1 * g (e z).2 := by
    intro z
    change Real.exp (-α * ((|x.1 - z.1| + |x.2 - z.2| : ℤ) : ℝ)) =
      Real.exp (-α * ((|x.1 - z.1| : ℤ) : ℝ)) * Real.exp (-α * ((|x.2 - z.2| : ℤ) : ℝ))
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have h2D_summ : Summable (fun z : LatticeSite => Real.exp (-α * latDist x z)) :=
    (e.summable_iff.mpr hprod).congr fun z => (hrew z).symm
  have h2D_eq : ∑' z : LatticeSite, Real.exp (-α * latDist x z) = (∑' a : ℤ, g a) ^ 2 := by
    simp_rw [hrew]
    rw [e.tsum_eq (fun d : ℤ × ℤ => g d.1 * g d.2),
      hprod.tsum_prod' (fun a => h1D.1.mul_left (g a))]
    simp_rw [tsum_mul_left]
    rw [tsum_mul_right, sq]
  refine ⟨h2D_summ, ?_⟩
  rw [h2D_eq]
  have hnn : 0 ≤ ∑' a : ℤ, g a := tsum_nonneg hg_nn
  exact sq_le_sq' (by linarith [h1D.2]) h1D.2

/-- Helper: nonzero winding translates stay at distance `≥ n / 2` when `|lift x - lift y|₁ ≤ n / 2`. -/
private lemma torus_winding_tail_dist (n : ℕ) [NeZero n] (x y : TorusSite n)
    (hdist : latDist (liftSite x) (liftSite y) ≤ (n : ℝ) / 2)
    (k : LatticeSite) (hk : k ≠ (0, 0)) :
    (n : ℝ) / 2 ≤ latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
  have hknz : 1 ≤ |k.1| + |k.2| := by
    have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
      by_contra hc; push Not at hc; exact hk (Prod.ext hc.1 hc.2)
    rcases abs_cases k.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases abs_cases k.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases this with hn | hn <;> omega
  have hbig : (n : ℝ) ≤ latDist (liftSite y) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
    unfold latDist latAdd latScale
    have hd1 : (liftSite y).1 - ((liftSite y).1 + (n : ℤ) * k.1) = -((n : ℤ) * k.1) := by ring
    have hd2 : (liftSite y).2 - ((liftSite y).2 + (n : ℤ) * k.2) = -((n : ℤ) * k.2) := by ring
    rw [hd1, hd2, abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n), ← mul_add]
    have hmul : (n : ℤ) ≤ (n : ℤ) * (|k.1| + |k.2|) :=
      le_mul_of_one_le_right (Nat.cast_nonneg n) hknz
    exact_mod_cast hmul
  have htri : latDist (liftSite y) (latAdd (liftSite y) (latScale (n : ℤ) k)) ≤
      latDist (liftSite x) (liftSite y) + latDist (liftSite x) (latAdd (liftSite y) (latScale (n : ℤ) k)) := by
    unfold latDist
    have h1 : |(liftSite y).1 - (latAdd (liftSite y) (latScale (n : ℤ) k)).1| ≤
        |(liftSite x).1 - (liftSite y).1| + |(liftSite x).1 - (latAdd (liftSite y) (latScale (n : ℤ) k)).1| := by
      rw [abs_sub_comm (liftSite x).1 (liftSite y).1]; exact abs_sub_le _ _ _
    have h2 : |(liftSite y).2 - (latAdd (liftSite y) (latScale (n : ℤ) k)).2| ≤
        |(liftSite x).2 - (liftSite y).2| + |(liftSite x).2 - (latAdd (liftSite y) (latScale (n : ℤ) k)).2| := by
      rw [abs_sub_comm (liftSite x).2 (liftSite y).2]; exact abs_sub_le _ _ _
    exact_mod_cast (by omega : _ ≤ _)
  linarith

/-- Exact exponential winding error for `torusC fam h m`: for any `x, y : TorusSite (m * L)` with
`latDist (liftSite x) (liftSite y) ≤ (m * L) / 2`,
`|torusC fam h m x y - fam.C_ker h (liftSite x) (liftSite y)| ≤ fam.C_cov * (1 + 4 / fam.m_C)^2 * exp(-(fam.m_C / 2) * (m * L / 2))`! -/
public theorem torusC_sub_inf_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x y : TorusSite (m * L)) (hdist : latDist (liftSite x) (liftSite y) ≤ ((m * L : ℕ) : ℝ) / 2) :
    |torusC fam h m x y - fam.C_ker h (liftSite x) (liftSite y)| ≤
      fam.C_cov * (1 + 4 / fam.m_C) ^ 2 * Real.exp (-(fam.m_C / 2) * (((m * L : ℕ) : ℝ) / 2)) := by
  let yk : LatticeSite → LatticeSite := fun k => latAdd (liftSite y) (latScale ((m * L : ℕ) : ℤ) k)
  let hfun : LatticeSite → ℝ := fun z => Real.exp (-(fam.m_C / 2) * latDist (liftSite x) z)
  let cpre : ℝ := fam.C_cov * Real.exp (-(fam.m_C / 2) * (((m * L : ℕ) : ℝ) / 2))
  have hcpre_nn : 0 ≤ cpre := mul_nonneg fam.hC_cov (Real.exp_pos _).le
  have hα : 0 < fam.m_C / 2 := half_pos fam.hm_C
  obtain ⟨h2D_summ', h2D_le'⟩ := tsum_lattice_exp_neg_le hα (liftSite x)
  have h2D_summ : Summable hfun := h2D_summ'
  have h2D_le : ∑' z : LatticeSite, hfun z ≤ (1 + 4 / fam.m_C) ^ 2 := by
    have h4 : 1 + 2 / (fam.m_C / 2) = 1 + 4 / fam.m_C := by field_simp [fam.hm_C.ne']; ring
    exact h4 ▸ h2D_le'
  have hC_abs_summ : Summable (fun z : LatticeSite => |fam.C_ker h (liftSite x) z|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (h2D_summ.mul_left fam.C_cov)
    have hd_nn : 0 ≤ latDist (liftSite x) z := by unfold latDist; positivity
    have hdec' : |fam.C_ker h (liftSite x) z| ≤ fam.C_cov * Real.exp (-fam.m_C * latDist (liftSite x) z) :=
      fam.C_decay h (liftSite x) z
    exact hdec'.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [fam.hm_C, hd_nn])) fam.hC_cov)
  have hsumm : Summable (fun k : LatticeSite => fam.C_ker h (liftSite x) (yk k)) :=
    Summable.of_abs (((torusLatticeEquiv (m * L)).summable_iff.mpr hC_abs_summ).prod_factor y)
  have hsplit : torusC fam h m x y - fam.C_ker h (liftSite x) (liftSite y) =
      ∑' k : LatticeSite, if k = (0, 0) then 0 else fam.C_ker h (liftSite x) (yk k) := by
    unfold torusC
    have h0 : fam.C_ker h (liftSite x) (liftSite y) =
        ∑' k : LatticeSite, if k = (0, 0) then fam.C_ker h (liftSite x) (yk k) else 0 := by
      rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [yk, latAdd, latScale]
      · intro k hk; simp [hk]
    have hs0 : Summable (fun k : LatticeSite =>
        if k = (0, 0) then fam.C_ker h (liftSite x) (yk k) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp [by simpa using hk]
    change (∑' k : LatticeSite, fam.C_ker h (liftSite x) (yk k)) - _ = _
    rw [h0, ← hsumm.tsum_sub hs0]; congr 1; ext k; split_ifs <;> ring
  rw [hsplit]
  have hterm_le : ∀ k : LatticeSite,
      |if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k)| ≤ cpre * hfun (yk k) := by
    intro k
    split_ifs with hk
    · rw [abs_zero]; exact mul_nonneg hcpre_nn (Real.exp_pos _).le
    · have hd := torus_winding_tail_dist (m * L) x y hdist k hk
      calc |fam.C_ker h (liftSite x) (yk k)|
          ≤ fam.C_cov * Real.exp (-fam.m_C * latDist (liftSite x) (yk k)) := fam.C_decay h _ _
        _ = fam.C_cov * (Real.exp (-(fam.m_C / 2) * latDist (liftSite x) (yk k)) * hfun (yk k)) := by
            dsimp only [hfun]; rw [← Real.exp_add]; congr 2; ring
        _ ≤ fam.C_cov * (Real.exp (-(fam.m_C / 2) * (((m * L : ℕ) : ℝ) / 2)) * hfun (yk k)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) fam.hC_cov
            exact Real.exp_le_exp.mpr (by nlinarith [hα, hd])
        _ = cpre * hfun (yk k) := by dsimp only [cpre]; ring
  have h2D_k : Summable (fun k : LatticeSite => hfun (yk k)) :=
    ((torusLatticeEquiv (m * L)).summable_iff.mpr h2D_summ).prod_factor y
  have htail_abs : Summable (fun k : LatticeSite =>
      |if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k)|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (h2D_k.mul_left cpre)
  have hnorm_le : |∑' k : LatticeSite, if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k)| ≤
      ∑' k : LatticeSite, |if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k : LatticeSite => if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k))
      (by simpa only [Real.norm_eq_abs] using htail_abs)
  have hts_le : ∑' k : LatticeSite, hfun (yk k) ≤ (1 + 4 / fam.m_C) ^ 2 := by
    have hinj : Function.Injective yk := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [yk, latAdd, latScale] at h1 h2
      have hmL : (0 : ℤ) < ((m * L : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (NeZero.pos m) (NeZero.pos L)
      exact Prod.ext (by nlinarith) (by nlinarith)
    have hsub : ∑' k : LatticeSite, hfun (yk k) ≤ ∑' z : LatticeSite, hfun z :=
      h2D_k.tsum_le_tsum_of_inj yk hinj (fun _ _ => (Real.exp_pos _).le) (fun _ => le_rfl) h2D_summ
    exact hsub.trans h2D_le
  have hstep1 : (∑' k : LatticeSite, |if k = (0, 0) then (0 : ℝ) else fam.C_ker h (liftSite x) (yk k)|) ≤
      cpre * ∑' k : LatticeSite, hfun (yk k) := by
    rw [← tsum_mul_left]
    exact htail_abs.tsum_le_tsum hterm_le (h2D_k.mul_left cpre)
  have hstep2 : cpre * (∑' k : LatticeSite, hfun (yk k)) ≤
      cpre * (1 + 4 / fam.m_C) ^ 2 := mul_le_mul_of_nonneg_left hts_le hcpre_nn
  have hstep3 : cpre * (1 + 4 / fam.m_C) ^ 2 =
      fam.C_cov * (1 + 4 / fam.m_C) ^ 2 * Real.exp (-(fam.m_C / 2) * (((m * L : ℕ) : ℝ) / 2)) := by
    dsimp only [cpre]; ring
  exact (hnorm_le.trans (hstep1.trans hstep2)).trans hstep3.le

/-- Exact exponential winding error for `torusP fam h m`: for any `x : TorusSite (m * L)`, `y : TorusSite m`
with `siteDistToCoarse L (liftSite x) (liftSite y) ≤ m / 2`,
`|torusP fam h m x y - fam.P h (liftSite x) (liftSite y)| ≤ fam.C0 * exp(-fam.m_op * (m / 2))`! -/
public theorem torusP_sub_inf_le {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (x : TorusSite (m * L)) (y : TorusSite m)
    (hdist : siteDistToCoarse L (liftSite x) (liftSite y) ≤ (m : ℝ) / 2) :
    |torusP fam h m x y - fam.P h (liftSite x) (liftSite y)| ≤
      fam.C0 * Real.exp (-fam.m_op * ((m : ℝ) / 2)) := by
  have hP_exp : Summable (fun z : LatticeSite =>
        |fam.P h (liftSite x) z| * Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) z)) ∧
      ∑' z : LatticeSite,
        |fam.P h (liftSite x) z| * Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) z) ≤ fam.C0 :=
    ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 (liftSite x)),
     Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 (liftSite x))⟩
  have hP_abs_summ : Summable (fun z : LatticeSite => |fam.P h (liftSite x) z|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) hP_exp.1
    have hd : 0 ≤ siteDistToCoarse L (liftSite x) z := by unfold siteDistToCoarse; positivity
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le hd))
  have hsumm : Summable (fun k : LatticeSite => fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) :=
    Summable.of_abs (((torusLatticeEquiv m).summable_iff.mpr hP_abs_summ).prod_factor y)
  have hsplit : torusP fam h m x y - fam.P h (liftSite x) (liftSite y) =
      ∑' k : LatticeSite, if k = (0, 0) then 0 else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
    unfold torusP
    have h0 : fam.P h (liftSite x) (liftSite y) =
        ∑' k : LatticeSite, if k = (0, 0) then fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)) else 0 := by
      rw [tsum_eq_single ((0 : ℤ), (0 : ℤ))]
      · simp [latAdd, latScale]
      · intro k hk; simp [hk]
    have hs0 : Summable (fun k : LatticeSite =>
        if k = (0, 0) then fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)) else 0) :=
      summable_of_ne_finset_zero (s := {(0, 0)}) fun k hk => by simp [by simpa using hk]
    rw [h0, ← hsumm.tsum_sub hs0]; congr 1; ext k; split_ifs <;> ring
  rw [hsplit]
  have htail_dist : ∀ k : LatticeSite, k ≠ (0, 0) →
      (m : ℝ) / 2 ≤ siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
    intro k hk
    have hknz : 1 ≤ |k.1| + |k.2| := by
      have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hk (Prod.ext hc.1 hc.2)
      rcases abs_cases k.1 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases k.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
      rcases this with hn | hn <;> omega
    have htri : (m : ℝ) ≤ siteDistToCoarse L (liftSite x) (liftSite y) +
        siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)) := by
      unfold siteDistToCoarse latAdd latScale
      set u1 : ℝ := (((liftSite x).1 : ℝ) - blockCenterOffset L) / (L : ℝ)
      set u2 : ℝ := (((liftSite x).2 : ℝ) - blockCenterOffset L) / (L : ℝ)
      have h1 : (m : ℝ) * (|(k.1 : ℝ)|) ≤ |u1 - ((liftSite y).1 : ℝ)| + |u1 - (((liftSite y).1 + (m : ℤ) * k.1 : ℤ) : ℝ)| := by
        have heq : (m : ℝ) * |(k.1 : ℝ)| = |((liftSite y).1 : ℝ) - (((liftSite y).1 + (m : ℤ) * k.1 : ℤ) : ℝ)| := by
          push_cast
          have : ((liftSite y).1 : ℝ) - (((liftSite y).1 : ℝ) + (m : ℝ) * (k.1 : ℝ)) = -((m : ℝ) * (k.1 : ℝ)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)]
        rw [heq, abs_sub_comm u1 ((liftSite y).1 : ℝ)]
        exact abs_sub_le ((liftSite y).1 : ℝ) u1 _
      have h2 : (m : ℝ) * (|(k.2 : ℝ)|) ≤ |u2 - ((liftSite y).2 : ℝ)| + |u2 - (((liftSite y).2 + (m : ℤ) * k.2 : ℤ) : ℝ)| := by
        have heq : (m : ℝ) * |(k.2 : ℝ)| = |((liftSite y).2 : ℝ) - (((liftSite y).2 + (m : ℤ) * k.2 : ℤ) : ℝ)| := by
          push_cast
          have : ((liftSite y).2 : ℝ) - (((liftSite y).2 : ℝ) + (m : ℝ) * (k.2 : ℝ)) = -((m : ℝ) * (k.2 : ℝ)) := by ring
          rw [this, abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m)]
        rw [heq, abs_sub_comm u2 ((liftSite y).2 : ℝ)]
        exact abs_sub_le ((liftSite y).2 : ℝ) u2 _
      have hknz_r : (1 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by exact_mod_cast hknz
      have hmul : (m : ℝ) ≤ (m : ℝ) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg m) hknz_r
      linarith
    linarith
  have hterm_le : ∀ k : LatticeSite,
      |if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| ≤
      Real.exp (-fam.m_op * ((m : ℝ) / 2)) *
        (|fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
          Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))) := by
    intro k
    split_ifs with hk
    · rw [abs_zero]; positivity
    · have hd := htail_dist k hk
      have h1 : 1 ≤ Real.exp (-fam.m_op * ((m : ℝ) / 2)) *
          Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith [fam.hm_op])
      calc |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|
          ≤ |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
              (Real.exp (-fam.m_op * ((m : ℝ) / 2)) *
                Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))) :=
            le_mul_of_one_le_right (abs_nonneg _) h1
        _ = _ := by ring
  have hexp_summ : Summable (fun k : LatticeSite =>
      |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
        Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))) :=
    ((torusLatticeEquiv m).summable_iff.mpr hP_exp.1).prod_factor y
  have htail_abs : Summable (fun k : LatticeSite =>
      |if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm_le (hexp_summ.mul_left _)
  have hnorm_le : |∑' k : LatticeSite,
        if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| ≤
      ∑' k : LatticeSite,
        |if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k : LatticeSite => if k = (0, 0) then (0 : ℝ) else
        fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))
      (by simpa only [Real.norm_eq_abs] using htail_abs)
  have hts_le : ∑' k : LatticeSite,
        |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
          Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) ≤
      fam.C0 := by
    let f_inj : LatticeSite → LatticeSite := fun k => latAdd (liftSite y) (latScale (m : ℤ) k)
    have hinj : Function.Injective f_inj := by
      intro k1 k2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only [f_inj, latAdd, latScale] at h1 h2
      have hm : (0 : ℤ) < (m : ℤ) := by exact_mod_cast NeZero.pos m
      exact Prod.ext (by nlinarith) (by nlinarith)
    exact (hexp_summ.tsum_le_tsum_of_inj f_inj hinj (fun _ _ => by positivity) (fun _ => le_rfl) hP_exp.1).trans hP_exp.2
  calc |∑' k : LatticeSite,
          if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))|
      ≤ ∑' k : LatticeSite,
          |if k = (0, 0) then (0 : ℝ) else fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| := hnorm_le
    _ ≤ ∑' k : LatticeSite, Real.exp (-fam.m_op * ((m : ℝ) / 2)) *
          (|fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
            Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k)))) :=
        htail_abs.tsum_le_tsum hterm_le (hexp_summ.mul_left _)
    _ = Real.exp (-fam.m_op * ((m : ℝ) / 2)) * ∑' k : LatticeSite,
          |fam.P h (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))| *
            Real.exp (fam.m_op * siteDistToCoarse L (liftSite x) (latAdd (liftSite y) (latScale (m : ℤ) k))) := tsum_mul_left
    _ ≤ fam.C0 * Real.exp (-fam.m_op * ((m : ℝ) / 2)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hts_le (Real.exp_pos _).le

/-- Helper: existence and tensor factorization of the scalar precision inverse `Cov_sc`. -/
private lemma multiLayer_scalar_cov_exists
    (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    ∃ Cov_sc : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ,
      multiLayerScalarMatrix spec m s * Cov_sc = 1 ∧
      Q⁻¹ = Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) ∧
      Q * Q⁻¹ = 1 := by
  intro Q
  obtain ⟨c_min, hc_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det_pos : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm c_min hc_pos hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det_pos.ne')
  obtain ⟨c_sc, hc_sc_pos, hQsc_lo⟩ := multiLayerScalarMatrix_posDef spec m s
  have hQsc_herm := multiLayerScalarMatrix_isHermitian spec m s
  let eSc := Fintype.equivFin (MultiLayerUnpinnedSite m L s)
  let Qsc_fin := Matrix.reindex eSc eSc (multiLayerScalarMatrix spec m s)
  have hQsc_fin_herm : Qsc_fin.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Qsc_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hQsc_herm (eSc.symm i)) (eSc.symm j)
    simpa [Matrix.conjTranspose_apply] using this
  have hQsc_fin_lo : ∀ v : Fin _ → ℝ, c_sc * (∑ i, v i ^ 2) ≤ dotProduct v (Qsc_fin *ᵥ v) := by
    intro v
    have h1 := hQsc_lo (fun p => v (eSc p))
    have h2 : ∑ i, v i ^ 2 = ∑ p, v (eSc p) ^ 2 := (Equiv.sum_comp eSc (fun i => v i ^ 2)).symm
    have h3 : dotProduct v (Qsc_fin *ᵥ v) =
        dotProduct (fun p => v (eSc p)) (multiLayerScalarMatrix spec m s *ᵥ fun p => v (eSc p)) := by
      simp only [dotProduct, Matrix.mulVec, Qsc_fin]
      rw [← Equiv.sum_comp eSc]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1; rw [← Equiv.sum_comp eSc]
      refine Finset.sum_congr rfl fun q _ => by simp [Matrix.reindex_apply]
    rw [h2, h3]; exact h1
  have hQsc_fin_det : 0 < Qsc_fin.det := (gaussZ_exact_formula Qsc_fin hQsc_fin_herm c_sc hc_sc_pos hQsc_fin_lo).1
  let Cov_sc : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
    Matrix.reindex eSc.symm eSc.symm Qsc_fin⁻¹
  have hCov_sc_mul : multiLayerScalarMatrix spec m s * Cov_sc = 1 := by
    have hinv := Matrix.mul_nonsing_inv Qsc_fin (isUnit_iff_ne_zero.mpr hQsc_fin_det.ne')
    ext p q
    have hij := congrFun (congrFun hinv (eSc p)) (eSc q)
    simp only [Matrix.mul_apply, Matrix.one_apply, Qsc_fin, Cov_sc, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hij ⊢
    rw [← Equiv.sum_comp eSc] at hij
    simpa [eSc.injective.eq_iff] using hij
  have hQinv_tensor : Q⁻¹ = Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by
    have hmul : Q * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Q, multiLayerFullMatrix, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply]
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      rcases h1 : eIdx.symm i with ⟨p, a⟩
      rcases h2 : eIdx.symm j with ⟨q, b⟩
      simp only [tensorIdMat, Equiv.symm_apply_apply]
      have hinner : ∀ x : MultiLayerUnpinnedSite m L s,
          (∑ c : Fin M.dim, (if a = c then multiLayerScalarMatrix spec m s p x else 0) *
            (if c = b then Cov_sc x q else 0)) =
          if a = b then multiLayerScalarMatrix spec m s p x * Cov_sc x q else 0 := by
        intro x
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro c _ hca; simp [Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hinner]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hpq := congrFun (congrFun hCov_sc_mul p) q
        simp only [Matrix.mul_apply, Matrix.one_apply] at hpq
        rw [hpq]
        by_cases hpeq : p = q
        · subst hpeq
          have hij : i = j := eIdx.symm.injective (by rw [h1, h2])
          simp [hij]
        · have hij : i ≠ j := fun hc => hpeq (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.fst this)
          simp [hpeq, hij]
      · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
        have hij : i ≠ j := fun hc => hab (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.snd this)
        simp [hij]
    calc Q⁻¹ = Q⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Q⁻¹ * (Q * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim)) := by rw [hmul]
      _ = (Q⁻¹ * Q) * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by rw [Matrix.mul_assoc]
      _ = Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by
          rw [Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ_det_pos.ne'), Matrix.one_mul]
  exact ⟨Cov_sc, hCov_sc_mul, hQinv_tensor, hQ_inv⟩

/-- **Uniform-in-`s` Top-Layer Marginal Covariance Bound (`|E[X_0(Y)_a X_0(Z)_b]| ≤ 5400 * m^4`):**
for EVERY depth `s : ℕ`, EVERY `m ≥ 1`, EVERY `L ≥ 6` satisfying the history coercivity ratio,
and EVERY pair of unpinned top-layer sites `Y, Z : TopUnpinnedSite m` and Lie indices `a, b`:
`|∫ z, z (eIdx (pY, a)) * z (eIdx (pZ, b)) ∂(centeredGaussProb Q)| ≤ 5400 * m^4`! -/
public theorem multiLayerGauss_top_cov_le
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (Y Z : TopUnpinnedSite m) (a b : Fin M.dim) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let pY : MultiLayerUnpinnedSite m L s := ⟨⟨0, Y.1⟩, fun hc => Y.2 hc.2⟩
    let pZ : MultiLayerUnpinnedSite m L s := ⟨⟨0, Z.1⟩, fun hc => Z.2 hc.2⟩
    |∫ z : Fin D → ℝ, z (eIdx (pY, a)) * z (eIdx (pZ, b)) ∂(centeredGaussProb Q)| ≤
      5400 * (m : ℝ) ^ 4 := by
  intro Q pY pZ
  obtain ⟨c_min, hc_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  obtain ⟨Cov_sc, hCov_sc_mul, hQinv_tensor, hQ_inv⟩ := multiLayer_scalar_cov_exists M spec m s eIdx
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
  rw [(hm2 (eIdx (pY, a)) (eIdx (pZ, b))).2, hQinv_tensor, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  unfold tensorIdMat
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    let S : Matrix (MultiLayerSchurIdx m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap
    let Sinv : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerSchurIdx m L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).symm.toLinearMap
    have hS_Sinv : S * Sinv = 1 := by
      change LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap *
        LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).symm.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hcong := multiLayerSchur_matrix_congruence M hL fam spec hbwt m s
    have hB_inv_eq : multiLayerSchurBlockDiag fam m s * (S * Cov_sc * Sᵀ) = 1 := by
      have h1 : Sᵀ * multiLayerSchurBlockDiag fam m s * S * Cov_sc = 1 := by
        rw [hcong]; exact hCov_sc_mul
      calc multiLayerSchurBlockDiag fam m s * (S * Cov_sc * Sᵀ)
          = (Sinvᵀ * Sᵀ) * (multiLayerSchurBlockDiag fam m s * S * Cov_sc) * Sᵀ := by
              rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * (Sᵀ * multiLayerSchurBlockDiag fam m s * S * Cov_sc) * Sᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * Sᵀ := by rw [h1, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one]
    let pOf : TopUnpinnedSite m → MultiLayerUnpinnedSite m L s :=
      fun W => ⟨⟨0, W.1⟩, fun hc => W.2 hc.2⟩
    have hS_top_row : ∀ (W : TopUnpinnedSite m) (q : MultiLayerUnpinnedSite m L s),
        S (Sum.inl W) q = if q = pOf W then 1 else 0 := by
      intro W q
      have hmv := congrFun (LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m s).toLinearMap (Pi.single q 1)) (Sum.inl W)
      have hL_eq : (S *ᵥ Pi.single q 1) (Sum.inl W) = S (Sum.inl W) q := by simp [Matrix.mulVec_single]
      rw [hL_eq] at hmv
      rw [hmv]
      change extendPinnedScalar (Pi.single q 1) 0 W.1 = if q = pOf W then 1 else 0
      rw [extendPinnedScalar_zero_unpinned]
      by_cases h : q = pOf W
      · subst h; simp [pOf]
      · simp [Ne.symm h, h, pOf]
    have hCov_top_eq : ∀ W₁ W₂ : TopUnpinnedSite m,
        (S * Cov_sc * Sᵀ) (Sum.inl W₁) (Sum.inl W₂) = Cov_sc (pOf W₁) (pOf W₂) := by
      intro W₁ W₂
      rw [Matrix.mul_apply]
      have hcol : ∀ q : MultiLayerUnpinnedSite m L s,
          (S * Cov_sc) (Sum.inl W₁) q * Sᵀ q (Sum.inl W₂) =
          if q = pOf W₂ then (S * Cov_sc) (Sum.inl W₁) q else 0 := by
        intro q
        rw [Matrix.transpose_apply, hS_top_row W₂ q]
        split_ifs <;> ring
      simp_rw [hcol]
      rw [Finset.sum_ite_eq' Finset.univ (pOf W₂)]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Matrix.mul_apply]
      have hrow : ∀ q : MultiLayerUnpinnedSite m L s,
          S (Sum.inl W₁) q * Cov_sc q (pOf W₂) =
          if q = pOf W₁ then Cov_sc q (pOf W₂) else 0 := by
        intro q
        rw [hS_top_row W₁ q]
        split_ifs <;> ring
      simp_rw [hrow]
      rw [Finset.sum_ite_eq' Finset.univ (pOf W₁)]
      simp
    let u : TopUnpinnedSite m → ℝ := fun W => Cov_sc (pOf W) (pOf Z)
    have hKu : ∀ W₁ : TopUnpinnedSite m,
        (∑ W : TopUnpinnedSite m, torusK fam s m W₁.1 W.1 * u W) = if W₁ = Z then 1 else 0 := by
      intro W₁
      have h1 := congrFun (congrFun hB_inv_eq (Sum.inl W₁)) (Sum.inl Z)
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] at h1
      have hzero : (∑ rx : Σ r : Fin s, TorusSite (torusDim m L r.succ.val),
          multiLayerSchurBlockDiag fam m s (Sum.inl W₁) (Sum.inr rx) *
            (S * Cov_sc * Sᵀ) (Sum.inr rx) (Sum.inl Z)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
      rw [hzero, add_zero] at h1
      have hrew : (∑ W : TopUnpinnedSite m,
          multiLayerSchurBlockDiag fam m s (Sum.inl W₁) (Sum.inl W) *
            (S * Cov_sc * Sᵀ) (Sum.inl W) (Sum.inl Z)) =
          ∑ W : TopUnpinnedSite m, torusK fam s m W₁.1 W.1 * u W :=
        Finset.sum_congr rfl fun W _ => by dsimp only [multiLayerSchurBlockDiag, u]; rw [hCov_top_eq]
      rw [hrew] at h1
      simpa using h1
    let u_ext : TorusSite m → ℝ := fun X => if hX : X = 0 then 0 else u ⟨X, hX⟩
    have hu0 : u_ext 0 = 0 := by dsimp only [u_ext]; split_ifs with h <;> [rfl; exact absurd rfl h]
    have huW : ∀ W : TopUnpinnedSite m, u_ext W.1 = u W := fun W => by
      dsimp only [u_ext]; split_ifs with h
      · exact absurd h W.2
      · rfl
    have hpoinc := torus_pinned_K_lower hL fam hL_hist s m u_ext hu0
    have hnorm_eq : (∑ X : TorusSite m, (u_ext X) ^ 2) = ∑ W : TopUnpinnedSite m, (u W) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun X : TorusSite m => (u_ext X) ^ 2) (Finset.mem_univ (0 : TorusSite m)),
        hu0, zero_pow (by norm_num : 2 ≠ 0), zero_add]
      symm
      refine Finset.sum_bij (fun W _ => W.1) ?_ ?_ ?_ ?_
      · intro W _; exact Finset.mem_erase.mpr ⟨W.2, Finset.mem_univ _⟩
      · intro W₁ _ W₂ _ heq; exact Subtype.ext heq
      · intro X hX; exact ⟨⟨X, (Finset.mem_erase.mp hX).1⟩, Finset.mem_univ _, rfl⟩
      · intro W _; rw [huW W]
    have hquad_eq : (∑ X : TorusSite m, ∑ X' : TorusSite m, u_ext X * torusK fam s m X X' * u_ext X') = u Z := by
      have hinner : ∀ X : TorusSite m,
          (∑ X' : TorusSite m, u_ext X * torusK fam s m X X' * u_ext X') =
          u_ext X * ∑ W : TopUnpinnedSite m, torusK fam s m X W.1 * u W := by
        intro X
        rw [← Finset.add_sum_erase Finset.univ (fun X' : TorusSite m => u_ext X * torusK fam s m X X' * u_ext X')
          (Finset.mem_univ (0 : TorusSite m)), hu0, mul_zero, zero_add, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun W _ => W.1) ?_ ?_ ?_ ?_
        · intro W _; exact Finset.mem_erase.mpr ⟨W.2, Finset.mem_univ _⟩
        · intro W₁ _ W₂ _ heq; exact Subtype.ext heq
        · intro X' hX'; exact ⟨⟨X', (Finset.mem_erase.mp hX').1⟩, Finset.mem_univ _, rfl⟩
        · intro W _; rw [huW W]; ring
      simp_rw [hinner]
      rw [← Finset.add_sum_erase Finset.univ
        (fun X : TorusSite m => u_ext X * ∑ W : TopUnpinnedSite m, torusK fam s m X W.1 * u W)
        (Finset.mem_univ (0 : TorusSite m)), hu0, zero_mul, zero_add]
      have hbij : (∑ X ∈ Finset.univ.erase (0 : TorusSite m),
            u_ext X * ∑ W : TopUnpinnedSite m, torusK fam s m X W.1 * u W) =
          ∑ W₁ : TopUnpinnedSite m, u W₁ * ∑ W : TopUnpinnedSite m, torusK fam s m W₁.1 W.1 * u W := by
        symm
        refine Finset.sum_bij (fun W _ => W.1) ?_ ?_ ?_ ?_
        · intro W _; exact Finset.mem_erase.mpr ⟨W.2, Finset.mem_univ _⟩
        · intro W₁ _ W₂ _ heq; exact Subtype.ext heq
        · intro X hX; exact ⟨⟨X, (Finset.mem_erase.mp hX).1⟩, Finset.mem_univ _, rfl⟩
        · intro W _; rw [huW W]
      rw [hbij]
      simp_rw [hKu]
      rw [Finset.sum_eq_single Z]
      · simp
      · intro W₁ _ hW; simp [hW]
      · intro h; exact absurd (Finset.mem_univ Z) h
    rw [hnorm_eq, hquad_eq] at hpoinc
    have hZ_sq : (u Z) ^ 2 ≤ 5400 * (m : ℝ) ^ 4 * u Z :=
      (Finset.single_le_sum (fun W _ => sq_nonneg (u W)) (Finset.mem_univ Z)).trans hpoinc
    have hY_sq : (u Y) ^ 2 ≤ 5400 * (m : ℝ) ^ 4 * u Z :=
      (Finset.single_le_sum (fun W _ => sq_nonneg (u W)) (Finset.mem_univ Y)).trans hpoinc
    have huZ_le : u Z ≤ 5400 * (m : ℝ) ^ 4 := by
      by_cases hpos : 0 < u Z
      · nlinarith
      · have : 0 ≤ 5400 * (m : ℝ) ^ 4 := by positivity
        linarith
    have hY_sq_le : (u Y) ^ 2 ≤ (5400 * (m : ℝ) ^ 4) ^ 2 := by
      calc (u Y) ^ 2 ≤ 5400 * (m : ℝ) ^ 4 * u Z := hY_sq
        _ ≤ 5400 * (m : ℝ) ^ 4 * (5400 * (m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left huZ_le (by positivity)
        _ = (5400 * (m : ℝ) ^ 4) ^ 2 := by ring
    have huY_abs : |u Y| ≤ 5400 * (m : ℝ) ^ 4 := by
      rw [← sq_abs] at hY_sq_le
      nlinarith [abs_nonneg (u Y), show (0 : ℝ) ≤ 5400 * (m : ℝ) ^ 4 by positivity]
    exact huY_abs
  · simp only [hab, ↓reduceIte, abs_zero]
    positivity

end PCMMassGap
