-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import PCMMassGap.Proofs.BlockGeometry
import PCMMassGap.Proofs.NonVacuityProof
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2 & Section 3 Proofs

Complete proofs of:
1. `screening_variance_and_telescoping_proof` (§2.3 Cauchy–Schwarz stiffness gain and
   non-overshooting multi-scale long-step telescoping);
2. `prop_2_1_screening_proof` (Proposition 2.1 via integer-scale `R_k` induction,
   `S.score_moment_lower`, `S.hessian_from_variance`, `S.short_step_from_liu`, and `S.percolation_from_hessian`);
3. `cor_2_2_infinite_screening_proof` (Corollary 2.2 directly from Proposition 2.1 and the
   DLR Gibbs specification `IsGibbsState.dlr_eq`);
4. `cor_3_2_terminal_density_proof` (Corollary 3.2: trajectory bands, `|b_term - H|`, `N log L`,
   iterated pushforward of `torusGibbsMeasure` through `B.iteratedBlockKernel`, and upper /
   small-ball-lower bounds on `B.terminalWeight`).
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### Shared elementary inequalities -/

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have hinv : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
  rw [hinv] at h1
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hpos)
    rw [inv_mul_cancel₀ (ne_of_gt hpos)] at hmul
    linarith
  have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [h3]
  nlinarith

private lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma sqrt_div_mul_self_eq {h₀ L : ℝ} (hh₀ : 0 ≤ h₀) (hL : 0 < L) :
    Real.sqrt (h₀ / L) * L = Real.sqrt (h₀ * L) := by
  rw [Real.sqrt_div hh₀ L, Real.sqrt_mul hh₀ L]
  have hsq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (le_of_lt hL)
  have hsL : Real.sqrt L ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hL)
  calc Real.sqrt h₀ / Real.sqrt L * L
      = Real.sqrt h₀ / Real.sqrt L * (Real.sqrt L * Real.sqrt L) := by rw [hsq]
    _ = Real.sqrt h₀ * Real.sqrt L := by field_simp [hsL]

private lemma log_le_sqrt_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log x ≤ Real.sqrt (x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hsq_le : Real.log x ^ 2 ≤ x * Real.log x := by nlinarith
  calc Real.log x = Real.sqrt (Real.log x ^ 2) := (Real.sqrt_sq (le_of_lt hlog)).symm
    _ ≤ Real.sqrt (x * Real.log x) := Real.sqrt_le_sqrt hsq_le

private lemma log_sq_le_eight_sqrt_mul_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log x ^ 2 ≤ 8 * Real.sqrt (x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := le_of_lt (Real.log_pos (by linarith))
  set u := Real.sqrt (Real.sqrt x)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0)
  have hu2 : u ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
  have hu4 : u ^ 4 = x := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt x ^ 2 := by rw [hu2]
      _ = x := Real.sq_sqrt (le_of_lt hx0)
  have hu_ge1 : 1 ≤ u := by
    by_contra hlt
    push Not at hlt
    have hlt2 : u ^ 2 < 1 := by nlinarith
    have hlt4 : u ^ 4 < 1 := by nlinarith [sq_nonneg u]
    linarith
  have hlog_u : Real.log x = 4 * Real.log u := by
    rw [← hu4, Real.log_pow]; norm_num
  have hlog_le : Real.log x ≤ 4 * u := by
    have := Real.log_le_sub_one_of_pos hu_pos
    linarith
  have hcube : Real.log x ^ 3 ≤ 64 * x := by
    have h1 : Real.log x ^ 3 ≤ (4 * u) ^ 3 := pow_le_pow_left₀ hlog_nn hlog_le 3
    have h2 : (4 * u) ^ 3 = 64 * u ^ 3 := by ring
    have h3 : u ^ 3 ≤ u ^ 4 := by
      have : 0 ≤ u ^ 3 * (u - 1) := by positivity
      linarith
    linarith
  have h4 : (Real.log x ^ 2) ^ 2 ≤ (8 * Real.sqrt (x * Real.log x)) ^ 2 := by
    have hsq : (8 * Real.sqrt (x * Real.log x)) ^ 2 = 64 * (x * Real.log x) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hsq]
    have hl4 : (Real.log x ^ 2) ^ 2 = Real.log x ^ 3 * Real.log x := by ring
    rw [hl4]
    nlinarith
  have h8_nn : 0 ≤ 8 * Real.sqrt (x * Real.log x) := by positivity
  rw [← Real.sqrt_sq (sq_nonneg (Real.log x)), ← Real.sqrt_sq h8_nn]
  exact Real.sqrt_le_sqrt h4

/-! ### 1. `screening_variance_and_telescoping_proof` (§2.3) -/

private lemma cauchy_schwarz_variance_bound (v Λ T eps Cvar : ℝ)
    (hv : 0 < v) (hΛ : 0 < Λ) (_heps : 0 ≤ eps) (hCvar : 0 ≤ Cvar) :
    Λ / 2 - eps / v - (Cvar / 4) * (T ^ 2 / v + 1) ≤
      (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) := by
  have hdenom : 0 < 2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2) := by
    have h1 : 0 < 2 * v ^ 2 * Λ := by positivity
    have h2 : 0 ≤ Cvar * (v * T ^ 2 + v ^ 2) := by positivity
    linarith
  rw [le_div_iff₀ hdenom]
  set E : ℝ := Cvar * (v * T ^ 2 + v ^ 2)
  have hE_eq : (Cvar / 4) * (T ^ 2 / v + 1) = E / (4 * v ^ 2) := by
    dsimp [E]; field_simp [ne_of_gt hv]
  rw [hE_eq]
  have hsq : 0 ≤ (eps + E / (2 * v)) ^ 2 := sq_nonneg _
  have hid : (v * Λ - eps) ^ 2 -
      (Λ / 2 - eps / v - E / (4 * v ^ 2)) * (2 * v ^ 2 * Λ + E) =
      (eps + E / (2 * v)) ^ 2 := by
    field_simp [ne_of_gt hv]; ring
  linarith

public theorem screening_variance_and_telescoping_proof :
    (∀ v Λ T eps Cvar : ℝ, 0 < v → 0 < Λ → 0 ≤ eps → 0 ≤ Cvar →
      Λ / 2 - eps / v - (Cvar / 4) * (T ^ 2 / v + 1) ≤
        (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2))) ∧
    (∀ cG B h₀ A₀ Cb : ℝ,
      0 < cG → 16 ≤ B → 0 ≤ h₀ → 0 ≤ Cb →
      ((32 * Real.pi / cG) * (Cb + 1)) ^ 2 ≤ A₀ →
      (cG / (8 * Real.pi)) ^ 2 ≤ A₀ →
      let stepDec : ℝ → ℝ := fun h =>
        (cG / (8 * Real.pi)) * Real.sqrt (h * Real.log B) - Cb * Real.log B
      let hSeq : ℕ → ℝ := Nat.rec h₀ (fun _ h =>
        if A₀ * Real.log B ≤ h then h - stepDec h else h)
      ∃ K : ℕ,
        (K : ℝ) ≤ (32 * Real.pi / cG) * Real.sqrt (h₀ / Real.log B) + 1 ∧
        (∀ k ≤ K, 0 ≤ hSeq k) ∧
        hSeq K ≤ A₀ * Real.log B ∧
        ∑ k ∈ Finset.range K, Real.sqrt (hSeq k * Real.log B) ≤
          (8 * Real.pi / cG) * h₀ +
          (256 * Real.pi ^ 2 / cG ^ 2) * Cb * Real.sqrt (h₀ * Real.log B) +
          (8 * Real.pi / cG) * (Cb + A₀) * Real.log B) := by
  refine ⟨cauchy_schwarz_variance_bound, ?_⟩
  intro cG B h₀ A₀ Cb hcG hB hh₀ hCb hA₀ hA₀_noover
  dsimp only
  set L := Real.log B
  have hB1 : 1 < B := by linarith
  have hL : 0 < L := Real.log_pos hB1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hA₀_pos : 0 < A₀ := by
    have : 0 < (cG / (8 * Real.pi)) ^ 2 := by positivity
    linarith
  set stepDec : ℝ → ℝ := fun h =>
    (cG / (8 * Real.pi)) * Real.sqrt (h * L) - Cb * L
  set hSeq : ℕ → ℝ := Nat.rec h₀ (fun _ h =>
    if A₀ * L ≤ h then h - stepDec h else h)
  have hstep_pos : ∀ h, A₀ * L ≤ h →
      (cG / (16 * Real.pi)) * Real.sqrt (h * L) ≤ stepDec h := by
    intro h hh
    have h1 : (32 * Real.pi / cG) * (Cb + 1) ≤ Real.sqrt A₀ := by
      have hnn : 0 ≤ (32 * Real.pi / cG) * (Cb + 1) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hA₀
    have h2 : Real.sqrt A₀ * L ≤ Real.sqrt (h * L) := by
      have hsq : (Real.sqrt A₀ * L) ^ 2 = A₀ * L * L := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hA₀_pos)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt A₀ * L), hsq]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hh (le_of_lt hL))
    have h3 : (32 * Real.pi / cG) * (Cb + 1) * L ≤ Real.sqrt (h * L) := by nlinarith
    have h4 : 2 * (Cb + 1) * L ≤ (cG / (16 * Real.pi)) * Real.sqrt (h * L) := by
      have hmul : (cG / (16 * Real.pi)) * ((32 * Real.pi / cG) * (Cb + 1) * L) =
          2 * (Cb + 1) * L := by field_simp [ne_of_gt hcG, ne_of_gt hpi]; ring
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ cG / (16 * Real.pi))
      linarith
    have hhalf : (cG / (8 * Real.pi)) * Real.sqrt (h * L) =
        2 * ((cG / (16 * Real.pi)) * Real.sqrt (h * L)) := by ring
    dsimp [stepDec]
    have hCbL : Cb * L ≤ 2 * (Cb + 1) * L := by nlinarith
    linarith
  have hstep_noover : ∀ h, A₀ * L ≤ h → 0 ≤ h - stepDec h := by
    intro h hh
    have hh0 : 0 ≤ h := le_trans (by positivity) hh
    have h1 : cG / (8 * Real.pi) ≤ Real.sqrt A₀ := by
      have hnn : 0 ≤ cG / (8 * Real.pi) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt hA₀_noover
    have h2 : Real.sqrt (h * L) ≤ h / Real.sqrt A₀ := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hA₀_pos)]
      have hsq : (Real.sqrt (h * L) * Real.sqrt A₀) ^ 2 = h * (A₀ * L) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hA₀_pos)]; ring
      have hhh : h * (A₀ * L) ≤ h ^ 2 := by nlinarith
      calc Real.sqrt (h * L) * Real.sqrt A₀
          = Real.sqrt ((Real.sqrt (h * L) * Real.sqrt A₀) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (h * (A₀ * L)) := by rw [hsq]
        _ ≤ Real.sqrt (h ^ 2) := Real.sqrt_le_sqrt hhh
        _ = h := Real.sqrt_sq hh0
    have h3 : (cG / (8 * Real.pi)) * Real.sqrt (h * L) ≤ h := by
      have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsimp : Real.sqrt A₀ * (h / Real.sqrt A₀) = h :=
        mul_div_cancel₀ h (ne_of_gt (Real.sqrt_pos.mpr hA₀_pos))
      linarith
    dsimp [stepDec]
    nlinarith
  have hhSeq_nonneg : ∀ k, 0 ≤ hSeq k := by
    intro k
    induction k with
    | zero => exact hh₀
    | succ k ih =>
      show 0 ≤ (if A₀ * L ≤ hSeq k then hSeq k - stepDec (hSeq k) else hSeq k)
      split_ifs with hge
      · exact hstep_noover (hSeq k) hge
      · exact ih
  have hhSeq_anti : ∀ k, hSeq (k + 1) ≤ hSeq k := by
    intro k
    show (if A₀ * L ≤ hSeq k then hSeq k - stepDec (hSeq k) else hSeq k) ≤ hSeq k
    split_ifs with hge
    · have hpos := hstep_pos (hSeq k) hge
      have : 0 ≤ (cG / (16 * Real.pi)) * Real.sqrt (hSeq k * L) := by positivity
      linarith
    · exact le_rfl
  have hsqrt_dec : ∀ k, A₀ * L ≤ hSeq k →
      (cG / (32 * Real.pi)) * Real.sqrt L ≤ Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1)) := by
    intro k hge
    have hk_pos : 0 < hSeq k := lt_of_lt_of_le (by positivity) hge
    have hnext : hSeq (k + 1) = hSeq k - stepDec (hSeq k) := ite_eq_left hge
    have hnext_nn : 0 ≤ hSeq (k + 1) := hhSeq_nonneg (k + 1)
    have hnext_le : hSeq (k + 1) ≤ hSeq k := hhSeq_anti k
    have hsum_pos : 0 < Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)) := by
      have : 0 < Real.sqrt (hSeq k) := Real.sqrt_pos.mpr hk_pos
      linarith [Real.sqrt_nonneg (hSeq (k + 1))]
    have hsum_le : Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)) ≤ 2 * Real.sqrt (hSeq k) := by
      linarith [Real.sqrt_le_sqrt hnext_le]
    have hdiff_sq : (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) = stepDec (hSeq k) := by
      have h1 : (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
          (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) =
          Real.sqrt (hSeq k) ^ 2 - Real.sqrt (hSeq (k + 1)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt hnext_nn, hnext]
      ring
    have hsp := hstep_pos (hSeq k) hge
    rw [Real.sqrt_mul (le_of_lt hk_pos) L] at hsp
    have hprod :
        ((cG / (32 * Real.pi)) * Real.sqrt L) * (2 * Real.sqrt (hSeq k)) =
        (cG / (16 * Real.pi)) * (Real.sqrt (hSeq k) * Real.sqrt L) := by ring
    have h1 : ((cG / (32 * Real.pi)) * Real.sqrt L) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) ≤
        (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) := by
      rw [hdiff_sq]
      calc ((cG / (32 * Real.pi)) * Real.sqrt L) *
            (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)))
          ≤ ((cG / (32 * Real.pi)) * Real.sqrt L) * (2 * Real.sqrt (hSeq k)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (cG / (16 * Real.pi)) * (Real.sqrt (hSeq k) * Real.sqrt L) := hprod
        _ ≤ stepDec (hSeq k) := hsp
    exact le_of_mul_le_mul_right h1 hsum_pos
  let N : ℕ := Nat.floor ((32 * Real.pi / cG) * Real.sqrt (h₀ / L)) + 1
  have hN_bound : (N : ℝ) ≤ (32 * Real.pi / cG) * Real.sqrt (h₀ / L) + 1 := by
    have hfl : (Nat.floor ((32 * Real.pi / cG) * Real.sqrt (h₀ / L)) : ℝ) ≤
        (32 * Real.pi / cG) * Real.sqrt (h₀ / L) := Nat.floor_le (by positivity)
    push_cast [N]; linarith
  have hN_stop : hSeq N ≤ A₀ * L := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ k < N, A₀ * L ≤ hSeq k := by
      intro k hk
      have hmono : ∀ m n, m ≤ n → hSeq n ≤ hSeq m := by
        intro m n hmn
        induction hmn with
        | refl => exact le_rfl
        | step _ ih => exact le_trans (hhSeq_anti _) ih
      exact le_of_lt (lt_of_lt_of_le hlt (hmono k N (le_of_lt hk)))
    have hsum_dec : (N : ℝ) * ((cG / (32 * Real.pi)) * Real.sqrt L) ≤
        Real.sqrt (hSeq 0) - Real.sqrt (hSeq N) := by
      have htele : ∑ k ∈ Finset.range N, (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) =
          Real.sqrt (hSeq 0) - Real.sqrt (hSeq N) := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [← htele]
      calc (N : ℝ) * ((cG / (32 * Real.pi)) * Real.sqrt L)
          = ∑ _k ∈ Finset.range N, ((cG / (32 * Real.pi)) * Real.sqrt L) := by simp
        _ ≤ ∑ k ∈ Finset.range N, (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) :=
            Finset.sum_le_sum fun k hk => hsqrt_dec k (hall k (Finset.mem_range.mp hk))
    have hN_gt : (32 * Real.pi / cG) * Real.sqrt (h₀ / L) < (N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((32 * Real.pi / cG) * Real.sqrt (h₀ / L))
      push_cast [N]; exact hfl
    have hprod_gt : Real.sqrt h₀ < (N : ℝ) * ((cG / (32 * Real.pi)) * Real.sqrt L) := by
      have h1 := mul_lt_mul_of_pos_right hN_gt (by positivity : 0 < (cG / (32 * Real.pi)) * Real.sqrt L)
      have h2 : ((32 * Real.pi / cG) * Real.sqrt (h₀ / L)) *
          ((cG / (32 * Real.pi)) * Real.sqrt L) = Real.sqrt h₀ := by
        rw [Real.sqrt_div hh₀ L]
        field_simp [ne_of_gt hcG, ne_of_gt hpi, ne_of_gt (Real.sqrt_pos.mpr hL)]
      linarith
    have h0eq : Real.sqrt (hSeq 0) = Real.sqrt h₀ := rfl
    linarith [Real.sqrt_nonneg (hSeq N)]
  have hex : ∃ K : ℕ, hSeq K ≤ A₀ * L := ⟨N, hN_stop⟩
  classical
  let K : ℕ := Nat.find hex
  have hK_le_N : K ≤ N := Nat.find_min' hex hN_stop
  have hK_stop : hSeq K ≤ A₀ * L := Nat.find_spec hex
  have hK_active : ∀ k < K, A₀ * L ≤ hSeq k := fun k hk => le_of_not_ge (Nat.find_min hex hk)
  have hK_bound : (K : ℝ) ≤ (32 * Real.pi / cG) * Real.sqrt (h₀ / L) + 1 := by
    have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK_le_N
    linarith
  refine ⟨K, hK_bound, fun k _ => hhSeq_nonneg k, hK_stop, ?_⟩
  have hterm_eq : ∀ k ∈ Finset.range K,
      Real.sqrt (hSeq k * L) =
      (8 * Real.pi / cG) * (hSeq k - hSeq (k + 1) + Cb * L) := by
    intro k hk
    have hact := hK_active k (Finset.mem_range.mp hk)
    have hnext : hSeq (k + 1) = hSeq k - stepDec (hSeq k) := ite_eq_left hact
    rw [hnext]
    dsimp [stepDec]
    field_simp [ne_of_gt hcG, ne_of_gt hpi]
    ring
  rw [Finset.sum_congr rfl hterm_eq]
  have hsum_split :
      ∑ k ∈ Finset.range K, (8 * Real.pi / cG) * (hSeq k - hSeq (k + 1) + Cb * L) =
      (8 * Real.pi / cG) * ((hSeq 0 - hSeq K) + (K : ℝ) * (Cb * L)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have htele : ∑ k ∈ Finset.range K, (hSeq k - hSeq (k + 1)) = hSeq 0 - hSeq K := by
      induction K with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_split]
  have h0K : hSeq 0 - hSeq K ≤ h₀ := by
    have : hSeq 0 = h₀ := rfl
    linarith [hhSeq_nonneg K]
  have hKL : (K : ℝ) * L ≤ (32 * Real.pi / cG) * Real.sqrt (h₀ * L) + L := by
    have h1 := mul_le_mul_of_nonneg_right hK_bound (le_of_lt hL)
    calc (K : ℝ) * L ≤ ((32 * Real.pi / cG) * Real.sqrt (h₀ / L) + 1) * L := h1
      _ = (32 * Real.pi / cG) * (Real.sqrt (h₀ / L) * L) + L := by ring
      _ = (32 * Real.pi / cG) * Real.sqrt (h₀ * L) + L := by rw [sqrt_div_mul_self_eq hh₀ hL]
  have hfinal_mul :
      (8 * Real.pi / cG) * (h₀ + Cb * ((32 * Real.pi / cG) * Real.sqrt (h₀ * L) + L)) ≤
      (8 * Real.pi / cG) * h₀ +
      (256 * Real.pi ^ 2 / cG ^ 2) * Cb * Real.sqrt (h₀ * L) +
      (8 * Real.pi / cG) * (Cb + A₀) * L := by
    have hA₀_term : 0 ≤ (8 * Real.pi / cG) * A₀ * L := by positivity
    have hid :
        (8 * Real.pi / cG) * (h₀ + Cb * ((32 * Real.pi / cG) * Real.sqrt (h₀ * L) + L)) +
        (8 * Real.pi / cG) * A₀ * L =
        (8 * Real.pi / cG) * h₀ +
        (256 * Real.pi ^ 2 / cG ^ 2) * Cb * Real.sqrt (h₀ * L) +
        (8 * Real.pi / cG) * (Cb + A₀) * L := by
      field_simp [ne_of_gt hcG]; ring
    linarith
  have h1 : (hSeq 0 - hSeq K) + (K : ℝ) * (Cb * L) ≤
      h₀ + Cb * ((32 * Real.pi / cG) * Real.sqrt (h₀ * L) + L) := by
    have : (K : ℝ) * (Cb * L) = Cb * ((K : ℝ) * L) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hKL hCb
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.pi / cG)
  linarith

/-! ### 2. `prop_2_1_screening_proof` (Proposition 2.1 via integer-scale `R_k` induction) -/

private lemma floor_exp_log_bounds {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Nat.floor (Real.exp x) ∧
    x - 1 ≤ Real.log ((Nat.floor (Real.exp x) : ℕ) : ℝ) ∧
    Real.log ((Nat.floor (Real.exp x) : ℕ) : ℝ) ≤ x := by
  have hexp_ge : 3 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hfl_ge : 1 ≤ Nat.floor (Real.exp x) := by
    exact Nat.le_floor (by norm_cast; linarith)
  have hfl_pos : (0 : ℝ) < (Nat.floor (Real.exp x) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hfl_ge)
  have hub : Real.log ((Nat.floor (Real.exp x) : ℕ) : ℝ) ≤ x := by
    have h1 := Real.log_le_log hfl_pos (Nat.floor_le (le_of_lt (Real.exp_pos x)))
    rwa [Real.log_exp] at h1
  have hlb : x - 1 ≤ Real.log ((Nat.floor (Real.exp x) : ℕ) : ℝ) := by
    have hexp_sub : Real.exp (x - 1) ≤ Real.exp x / 2 := by
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_left (le_of_lt (Real.exp_pos x)) (by norm_num) two_le_exp_one
    have hfl_gt : Real.exp x - 1 < (Nat.floor (Real.exp x) : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.exp x)]
    have hle : Real.exp (x - 1) ≤ (Nat.floor (Real.exp x) : ℝ) := by linarith
    have h1 := Real.log_le_log (Real.exp_pos (x - 1)) hle
    rwa [Real.log_exp] at h1
  exact ⟨hfl_ge, hlb, hub⟩

private lemma log_two_add_le {R : ℕ} (hR : 1 ≤ R) :
    Real.log (2 + (R : ℝ)) ≤ Real.log (R : ℝ) + 2 := by
  have hR_ge1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hR_pos : (0 : ℝ) < (R : ℝ) := by linarith
  have h2R_pos : 0 < 2 + (R : ℝ) := by linarith
  have h3le : (3 : ℝ) ≤ Real.exp 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := two_le_exp_one
    have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hle : 2 + (R : ℝ) ≤ (R : ℝ) * Real.exp 2 := by nlinarith
  have hlog := Real.log_le_log h2R_pos hle
  rw [Real.log_mul (ne_of_gt hR_pos) (ne_of_gt (Real.exp_pos 2)), Real.log_exp] at hlog
  exact hlog

private lemma achieve_hessian_scale {M : PCMGroupRep} (S : ScreeningExternalInputs M)
    (β : ℝ) (hβ : 0 < β) :
    ∃ (R_fin : ℕ) (Ltot : ℝ),
      1 ≤ R_fin ∧
      S.pinnedHessianSup β R_fin ≤ (stiffnessB S.stiff β) ^ (-S.stiff.D0) ∧
      Real.log (2 + (R_fin : ℝ)) ≤ Ltot ∧
      Ltot ≤ sizeConstCstar S.stiff * stiffnessB S.stiff β ∧
      Ltot ≤ (8 * Real.pi / M.cG) * β +
        (256 * Real.pi ^ 2 / M.cG ^ 2) * (S.stiff.Cb + S.stiff.Cquad + M.cG / (8 * Real.pi)) *
          Real.sqrt (β * Real.log (stiffnessB S.stiff β)) +
        (8 * Real.pi / M.cG) * (S.stiff.Cb + S.stiff.Cquad + M.cG / (8 * Real.pi) + S.stiff.A0) *
          Real.log (stiffnessB S.stiff β) +
        S.stiff.Cshort * (Real.log (stiffnessB S.stiff β)) ^ 2 + 2 := by
  set P := S.stiff
  set B := stiffnessB P β
  set L := Real.log B
  have hB_ge_B0 : P.B0 ≤ B := le_max_left _ _
  have hB16 : 16 ≤ B := le_trans P.hB0 hB_ge_B0
  have hB1 : 1 < B := by linarith
  have hL : 0 < L := Real.log_pos hB1
  have hL_ge1 : 1 ≤ L := by
    have h1 : Real.exp 1 ≤ B := le_trans exp_one_le_four (by linarith)
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hcG : 0 < M.cG := M.cG_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hβ_le_B : β ≤ B := by
    have h1 : β ≤ 1 + β * P.kappa := by nlinarith [P.hkappa]
    exact le_trans h1 (le_max_right _ _)
  have hB_pos : 0 < B := by linarith
  have hA0_ge121 : 121 ≤ P.A0 := by
    have hb1 : (1 : ℝ) ≤ (P.b : ℝ) := by exact_mod_cast P.hb
    have : 121 ≤ (10 * (P.b : ℝ) + 1) ^ 2 := by nlinarith
    linarith [P.hA0_scale]
  have hA0_pos : 0 < P.A0 := by linarith
  set Cb_eff : ℝ := P.Cb + P.Cquad + M.cG / (8 * Real.pi)
  have hCb_eff_nn : 0 ≤ Cb_eff := by
    dsimp [Cb_eff]; have := P.hCb; have := P.hCquad; positivity
  -- Integer-step sequence `(hSeq k, RSeq k, LtotSeq k)` with `L_k = ⌊exp √(h_k L)⌋`
  set hSeq : ℕ → ℝ := Nat.rec β (fun _ h =>
    if P.A0 * L ≤ h then
      longStepNext P β h (Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ))
    else h)
  set RSeq : ℕ → ℕ := Nat.rec 1 (fun k R =>
    if P.A0 * L ≤ hSeq k then R * Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) else R)
  set LtotSeq : ℕ → ℝ := Nat.rec 0 (fun k tot =>
    tot + if P.A0 * L ≤ hSeq k then Real.sqrt (hSeq k * L) else 0)
  have hx_ge_11L : ∀ h, P.A0 * L ≤ h → 11 * L ≤ Real.sqrt (h * L) := by
    intro h hh
    have hsq : (11 * L) ^ 2 = 121 * L * L := by ring
    have hle : 121 * L * L ≤ h * L := by nlinarith
    calc 11 * L = Real.sqrt ((11 * L) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ = Real.sqrt (121 * L * L) := by rw [hsq]
      _ ≤ Real.sqrt (h * L) := Real.sqrt_le_sqrt hle
  have hfl_bounds : ∀ h, P.A0 * L ≤ h →
      1 ≤ Nat.floor (Real.exp (Real.sqrt (h * L))) ∧
      Real.sqrt (h * L) - 1 ≤ Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ∧
      Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ≤ Real.sqrt (h * L) := by
    intro h hh
    have hx2 : 2 ≤ Real.sqrt (h * L) := by linarith [hx_ge_11L h hh]
    exact floor_exp_log_bounds hx2
  have hstep_dec_lb : ∀ h, P.A0 * L ≤ h →
      (M.cG / (8 * Real.pi)) * Real.sqrt (h * L) - Cb_eff * L ≤
        h - longStepNext P β h (Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ)) := by
    intro h hh
    have hh0 : 0 ≤ h := le_trans (by positivity) hh
    obtain ⟨_, hlb, hub⟩ := hfl_bounds h hh
    have hlog_nn : 0 ≤ Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) := by
      linarith [hx_ge_11L h hh]
    unfold longStepNext
    have hlog_sq : Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ^ 2 ≤ h * L := by
      have h1 := pow_le_pow_left₀ hlog_nn hub 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hquad : P.Cquad * Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ^ 2 / (h + 1) ≤
        P.Cquad * L := by
      have h1 : P.Cquad * Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ^ 2 ≤
          P.Cquad * (h * L) := mul_le_mul_of_nonneg_left hlog_sq P.hCquad
      have h2 : P.Cquad * (h * L) / (h + 1) ≤ P.Cquad * L := by
        rw [div_le_iff₀ (by linarith : 0 < h + 1)]
        have : 0 ≤ P.Cquad * L := mul_nonneg P.hCquad (le_of_lt hL)
        nlinarith
      exact le_trans (div_le_div_of_nonneg_right h1 (by linarith : 0 ≤ h + 1)) h2
    have hlin : (M.cG / (8 * Real.pi)) * (Real.sqrt (h * L) - L) ≤
        (M.cG / (8 * Real.pi)) * Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    dsimp [Cb_eff]
    linarith
  have hstep_pos : ∀ h, P.A0 * L ≤ h →
      (M.cG / (16 * Real.pi)) * Real.sqrt (h * L) ≤
        h - longStepNext P β h (Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ)) := by
    intro h hh
    have h1 : (32 * Real.pi / M.cG) * (Cb_eff + 1) ≤ Real.sqrt P.A0 := by
      have hnn : 0 ≤ (32 * Real.pi / M.cG) * (Cb_eff + 1) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt P.hA0_dec
    have h2 : Real.sqrt P.A0 * L ≤ Real.sqrt (h * L) := by
      have hsq : (Real.sqrt P.A0 * L) ^ 2 = P.A0 * L * L := by
        rw [mul_pow, Real.sq_sqrt (le_of_lt hA0_pos)]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt P.A0 * L), hsq]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hh (le_of_lt hL))
    have h3 : (32 * Real.pi / M.cG) * (Cb_eff + 1) * L ≤ Real.sqrt (h * L) := by nlinarith
    have h4 : 2 * (Cb_eff + 1) * L ≤ (M.cG / (16 * Real.pi)) * Real.sqrt (h * L) := by
      have hmul : (M.cG / (16 * Real.pi)) * ((32 * Real.pi / M.cG) * (Cb_eff + 1) * L) =
          2 * (Cb_eff + 1) * L := by field_simp [ne_of_gt hcG, ne_of_gt hpi]; ring
      have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ M.cG / (16 * Real.pi))
      linarith
    have hlb := hstep_dec_lb h hh
    have hhalf : (M.cG / (8 * Real.pi)) * Real.sqrt (h * L) =
        2 * ((M.cG / (16 * Real.pi)) * Real.sqrt (h * L)) := by ring
    have hCbL : Cb_eff * L ≤ 2 * (Cb_eff + 1) * L := by nlinarith
    linarith
  have hstep_noover : ∀ h, P.A0 * L ≤ h →
      0 ≤ longStepNext P β h (Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ)) := by
    intro h hh
    have hh0 : 0 ≤ h := le_trans (by positivity) hh
    obtain ⟨_, _, hub⟩ := hfl_bounds h hh
    have h1 : M.cG / (8 * Real.pi) ≤ Real.sqrt P.A0 := by
      have hnn : 0 ≤ M.cG / (8 * Real.pi) := by positivity
      rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_le_sqrt P.hA0_no_overshoot
    have h2 : Real.sqrt (h * L) ≤ h / Real.sqrt P.A0 := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hA0_pos)]
      have hsq : (Real.sqrt (h * L) * Real.sqrt P.A0) ^ 2 = h * (P.A0 * L) := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (le_of_lt hA0_pos)]; ring
      have hhh : h * (P.A0 * L) ≤ h ^ 2 := by nlinarith
      calc Real.sqrt (h * L) * Real.sqrt P.A0
          = Real.sqrt ((Real.sqrt (h * L) * Real.sqrt P.A0) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ = Real.sqrt (h * (P.A0 * L)) := by rw [hsq]
        _ ≤ Real.sqrt (h ^ 2) := Real.sqrt_le_sqrt hhh
        _ = h := Real.sqrt_sq hh0
    have h3 : (M.cG / (8 * Real.pi)) * Real.sqrt (h * L) ≤ h := by
      have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsimp : Real.sqrt P.A0 * (h / Real.sqrt P.A0) = h :=
        mul_div_cancel₀ h (ne_of_gt (Real.sqrt_pos.mpr hA0_pos))
      linarith
    have h4 : (M.cG / (8 * Real.pi)) * Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ≤ h := by
      have := mul_le_mul_of_nonneg_left hub (by positivity : 0 ≤ M.cG / (8 * Real.pi))
      linarith
    unfold longStepNext
    have hq_nn : 0 ≤ P.Cquad * Real.log ((Nat.floor (Real.exp (Real.sqrt (h * L))) : ℕ) : ℝ) ^ 2 / (h + 1) := by
      have := P.hCquad; positivity
    have hcb_nn : 0 ≤ P.Cb * L := mul_nonneg P.hCb (le_of_lt hL)
    linarith
  have hhSeq_nonneg : ∀ k, 0 ≤ hSeq k := by
    intro k
    induction k with
    | zero => exact le_of_lt hβ
    | succ k ih =>
      show 0 ≤ (if P.A0 * L ≤ hSeq k then
        longStepNext P β (hSeq k) (Real.log ((Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) : ℕ) : ℝ))
        else hSeq k)
      split_ifs with hge
      · exact hstep_noover (hSeq k) hge
      · exact ih
  have hhSeq_anti : ∀ k, hSeq (k + 1) ≤ hSeq k := by
    intro k
    show (if P.A0 * L ≤ hSeq k then
      longStepNext P β (hSeq k) (Real.log ((Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) : ℕ) : ℝ))
      else hSeq k) ≤ hSeq k
    split_ifs with hge
    · have := hstep_pos (hSeq k) hge
      have : 0 ≤ (M.cG / (16 * Real.pi)) * Real.sqrt (hSeq k * L) := by positivity
      linarith
    · exact le_rfl
  have hsqrt_dec : ∀ k, P.A0 * L ≤ hSeq k →
      (M.cG / (32 * Real.pi)) * Real.sqrt L ≤ Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1)) := by
    intro k hge
    have hk_pos : 0 < hSeq k := lt_of_lt_of_le (by positivity) hge
    have hnext : hSeq (k + 1) =
        longStepNext P β (hSeq k) (Real.log ((Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) : ℕ) : ℝ)) :=
      ite_eq_left hge
    have hnext_nn : 0 ≤ hSeq (k + 1) := hhSeq_nonneg (k + 1)
    have hnext_le : hSeq (k + 1) ≤ hSeq k := hhSeq_anti k
    have hsum_pos : 0 < Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)) := by
      have : 0 < Real.sqrt (hSeq k) := Real.sqrt_pos.mpr hk_pos
      linarith [Real.sqrt_nonneg (hSeq (k + 1))]
    have hsum_le : Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)) ≤ 2 * Real.sqrt (hSeq k) := by
      linarith [Real.sqrt_le_sqrt hnext_le]
    have hdiff_sq : (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) = hSeq k - hSeq (k + 1) := by
      have h1 : (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
          (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) =
          Real.sqrt (hSeq k) ^ 2 - Real.sqrt (hSeq (k + 1)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt (le_of_lt hk_pos), Real.sq_sqrt hnext_nn]
    have hsp := hstep_pos (hSeq k) hge
    rw [← hnext, Real.sqrt_mul (le_of_lt hk_pos) L] at hsp
    have hprod :
        ((M.cG / (32 * Real.pi)) * Real.sqrt L) * (2 * Real.sqrt (hSeq k)) =
        (M.cG / (16 * Real.pi)) * (Real.sqrt (hSeq k) * Real.sqrt L) := by ring
    have h1 : ((M.cG / (32 * Real.pi)) * Real.sqrt L) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) ≤
        (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) *
        (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1))) := by
      rw [hdiff_sq]
      calc ((M.cG / (32 * Real.pi)) * Real.sqrt L) *
            (Real.sqrt (hSeq k) + Real.sqrt (hSeq (k + 1)))
          ≤ ((M.cG / (32 * Real.pi)) * Real.sqrt L) * (2 * Real.sqrt (hSeq k)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (M.cG / (16 * Real.pi)) * (Real.sqrt (hSeq k) * Real.sqrt L) := hprod
        _ ≤ hSeq k - hSeq (k + 1) := hsp
    exact le_of_mul_le_mul_right h1 hsum_pos
  let N : ℕ := Nat.floor ((32 * Real.pi / M.cG) * Real.sqrt (β / L)) + 1
  have hN_bound : (N : ℝ) ≤ (32 * Real.pi / M.cG) * Real.sqrt (β / L) + 1 := by
    have hfl : (Nat.floor ((32 * Real.pi / M.cG) * Real.sqrt (β / L)) : ℝ) ≤
        (32 * Real.pi / M.cG) * Real.sqrt (β / L) := Nat.floor_le (by positivity)
    push_cast [N]; linarith
  have hN_stop : hSeq N ≤ P.A0 * L := by
    by_contra hlt
    push Not at hlt
    have hall : ∀ k < N, P.A0 * L ≤ hSeq k := by
      intro k hk
      have hmono : ∀ m n, m ≤ n → hSeq n ≤ hSeq m := by
        intro m n hmn
        induction hmn with
        | refl => exact le_rfl
        | step _ ih => exact le_trans (hhSeq_anti _) ih
      exact le_of_lt (lt_of_lt_of_le hlt (hmono k N (le_of_lt hk)))
    have hsum_dec : (N : ℝ) * ((M.cG / (32 * Real.pi)) * Real.sqrt L) ≤
        Real.sqrt (hSeq 0) - Real.sqrt (hSeq N) := by
      have htele : ∑ k ∈ Finset.range N, (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) =
          Real.sqrt (hSeq 0) - Real.sqrt (hSeq N) := by
        induction N with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [← htele]
      calc (N : ℝ) * ((M.cG / (32 * Real.pi)) * Real.sqrt L)
          = ∑ _k ∈ Finset.range N, ((M.cG / (32 * Real.pi)) * Real.sqrt L) := by simp
        _ ≤ ∑ k ∈ Finset.range N, (Real.sqrt (hSeq k) - Real.sqrt (hSeq (k + 1))) :=
            Finset.sum_le_sum fun k hk => hsqrt_dec k (hall k (Finset.mem_range.mp hk))
    have hN_gt : (32 * Real.pi / M.cG) * Real.sqrt (β / L) < (N : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((32 * Real.pi / M.cG) * Real.sqrt (β / L))
      push_cast [N]; exact hfl
    have hprod_gt : Real.sqrt β < (N : ℝ) * ((M.cG / (32 * Real.pi)) * Real.sqrt L) := by
      have h1 := mul_lt_mul_of_pos_right hN_gt (by positivity : 0 < (M.cG / (32 * Real.pi)) * Real.sqrt L)
      have h2 : ((32 * Real.pi / M.cG) * Real.sqrt (β / L)) *
          ((M.cG / (32 * Real.pi)) * Real.sqrt L) = Real.sqrt β := by
        rw [Real.sqrt_div (le_of_lt hβ) L]
        field_simp [ne_of_gt hcG, ne_of_gt hpi, ne_of_gt (Real.sqrt_pos.mpr hL)]
      linarith
    have h0eq : Real.sqrt (hSeq 0) = Real.sqrt β := rfl
    linarith [Real.sqrt_nonneg (hSeq N)]
  have hex : ∃ K : ℕ, hSeq K ≤ P.A0 * L := ⟨N, hN_stop⟩
  classical
  let K : ℕ := Nat.find hex
  have hK_le_N : K ≤ N := Nat.find_min' hex hN_stop
  have hK_stop : hSeq K ≤ P.A0 * L := Nat.find_spec hex
  have hK_active : ∀ k < K, P.A0 * L ≤ hSeq k := fun k hk => le_of_not_ge (Nat.find_min hex hk)
  have hK_bound : (K : ℝ) ≤ (32 * Real.pi / M.cG) * Real.sqrt (β / L) + 1 := by
    have : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hK_le_N
    linarith
  have hLtot_eq_sum : ∀ m, LtotSeq m =
      ∑ k ∈ Finset.range m, (if P.A0 * L ≤ hSeq k then Real.sqrt (hSeq k * L) else 0) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      show LtotSeq k + (if P.A0 * L ≤ hSeq k then Real.sqrt (hSeq k * L) else 0) =
        ∑ j ∈ Finset.range (k + 1), (if P.A0 * L ≤ hSeq j then Real.sqrt (hSeq j * L) else 0)
      rw [Finset.sum_range_succ, ih]
  have hLtot_K_le : LtotSeq K ≤
      (8 * Real.pi / M.cG) * β +
      (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff * Real.sqrt (β * L) +
      (8 * Real.pi / M.cG) * (Cb_eff + P.A0) * L := by
    rw [hLtot_eq_sum K]
    have hterm_le : ∀ k ∈ Finset.range K,
        (if P.A0 * L ≤ hSeq k then Real.sqrt (hSeq k * L) else 0) ≤
          (8 * Real.pi / M.cG) * (hSeq k - hSeq (k + 1) + Cb_eff * L) := by
      intro k hk
      have hact := hK_active k (Finset.mem_range.mp hk)
      have hL_eq : (if P.A0 * L ≤ hSeq k then Real.sqrt (hSeq k * L) else 0) =
          Real.sqrt (hSeq k * L) := ite_eq_left hact
      have hnext : hSeq (k + 1) =
          longStepNext P β (hSeq k) (Real.log ((Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) : ℕ) : ℝ)) :=
        ite_eq_left hact
      rw [hL_eq, hnext]
      have hlb := hstep_dec_lb (hSeq k) hact
      have h1 : (M.cG / (8 * Real.pi)) * Real.sqrt (hSeq k * L) ≤
          hSeq k - longStepNext P β (hSeq k) (Real.log ((Nat.floor (Real.exp (Real.sqrt (hSeq k * L))) : ℕ) : ℝ)) +
            Cb_eff * L := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.pi / M.cG)
      have hcancel : (8 * Real.pi / M.cG) * ((M.cG / (8 * Real.pi)) * Real.sqrt (hSeq k * L)) =
          Real.sqrt (hSeq k * L) := by field_simp [ne_of_gt hcG, ne_of_gt hpi]
      linarith
    have hsum1 := Finset.sum_le_sum hterm_le
    have hsum_split :
        ∑ k ∈ Finset.range K, (8 * Real.pi / M.cG) * (hSeq k - hSeq (k + 1) + Cb_eff * L) =
        (8 * Real.pi / M.cG) * ((hSeq 0 - hSeq K) + (K : ℝ) * (Cb_eff * L)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have htele : ∑ k ∈ Finset.range K, (hSeq k - hSeq (k + 1)) = hSeq 0 - hSeq K := by
        induction K with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [htele, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_split] at hsum1
    have h0K : hSeq 0 - hSeq K ≤ β := by
      have : hSeq 0 = β := rfl
      linarith [hhSeq_nonneg K]
    have hKL : (K : ℝ) * L ≤ (32 * Real.pi / M.cG) * Real.sqrt (β * L) + L := by
      have h1 := mul_le_mul_of_nonneg_right hK_bound (le_of_lt hL)
      calc (K : ℝ) * L ≤ ((32 * Real.pi / M.cG) * Real.sqrt (β / L) + 1) * L := h1
        _ = (32 * Real.pi / M.cG) * (Real.sqrt (β / L) * L) + L := by ring
        _ = (32 * Real.pi / M.cG) * Real.sqrt (β * L) + L := by
            rw [sqrt_div_mul_self_eq (le_of_lt hβ) hL]
    have h1 : (hSeq 0 - hSeq K) + (K : ℝ) * (Cb_eff * L) ≤
        β + Cb_eff * ((32 * Real.pi / M.cG) * Real.sqrt (β * L) + L) := by
      have : (K : ℝ) * (Cb_eff * L) = Cb_eff * ((K : ℝ) * L) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hKL hCb_eff_nn
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.pi / M.cG)
    have hA₀_term : 0 ≤ (8 * Real.pi / M.cG) * P.A0 * L := by positivity
    have hid :
        (8 * Real.pi / M.cG) * (β + Cb_eff * ((32 * Real.pi / M.cG) * Real.sqrt (β * L) + L)) +
        (8 * Real.pi / M.cG) * P.A0 * L =
        (8 * Real.pi / M.cG) * β +
        (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff * Real.sqrt (β * L) +
        (8 * Real.pi / M.cG) * (Cb_eff + P.A0) * L := by
      field_simp [ne_of_gt hcG]; ring
    linarith
  have hfinal_size : LtotSeq K + P.Cshort * L ^ 2 + 2 ≤ sizeConstCstar P * B := by
    have hhead := P.hB0_headroom B hB_ge_B0
    have hsqrt_le : Real.sqrt (β * L) ≤ Real.sqrt (B * L) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hβ_le_B (le_of_lt hL))
    have hcbq_nn : 0 ≤ (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff := by positivity
    have hsqrt_term := mul_le_mul_of_nonneg_left hsqrt_le hcbq_nn
    have hinv : 8 * Real.pi / M.cG ≤ 8 * Real.pi / P.gammaG := by
      have hgamma_le : P.gammaG ≤ M.cG := by linarith [P.hgammaG_le, P.hgammaG_pos]
      exact div_le_div_of_nonneg_left (by positivity) P.hgammaG_pos hgamma_le
    have hmain : (8 * Real.pi / M.cG) * β ≤ (8 * Real.pi / P.gammaG) * B :=
      mul_le_mul hinv hβ_le_B (le_of_lt hβ) (by have := P.hgammaG_pos; positivity)
    unfold sizeConstCstar
    dsimp [Cb_eff] at hLtot_K_le hsqrt_term
    linarith
  have hLtot_mono : ∀ m n, m ≤ n → LtotSeq m ≤ LtotSeq n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih =>
      rename_i j _
      have hnn : 0 ≤ (if P.A0 * L ≤ hSeq j then Real.sqrt (hSeq j * L) else 0) := by
        split_ifs
        · exact Real.sqrt_nonneg _
        · exact le_rfl
      show LtotSeq m ≤ LtotSeq j + (if P.A0 * L ≤ hSeq j then Real.sqrt (hSeq j * L) else 0)
      linarith
  -- Inductively prove `1 ≤ RSeq k`, `Real.log (RSeq k) ≤ LtotSeq k`, and `S.pinnedHessianSup β (RSeq k) ≤ hSeq k`
  have hR_inv : ∀ k ≤ K,
      1 ≤ RSeq k ∧ Real.log (RSeq k : ℝ) ≤ LtotSeq k ∧ S.pinnedHessianSup β (RSeq k) ≤ hSeq k := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨le_rfl, by simp [RSeq, LtotSeq], S.pinnedHessian_init β hβ⟩
    | succ m ih =>
      have hm_lt : m < K := Nat.lt_of_succ_le hk
      have hact := hK_active m hm_lt
      obtain ⟨hRm1, hRlog, hRhess⟩ := ih (le_of_lt hm_lt)
      set Lm : ℕ := Nat.floor (Real.exp (Real.sqrt (hSeq m * L)))
      obtain ⟨hLm1, hLm_lb, hLm_ub⟩ := hfl_bounds (hSeq m) hact
      have hR_eq : RSeq (m + 1) = RSeq m * Lm := ite_eq_left hact
      have hH_eq : hSeq (m + 1) = longStepNext P β (hSeq m) (Real.log (Lm : ℝ)) := ite_eq_left hact
      have hL_eq : LtotSeq (m + 1) = LtotSeq m + Real.sqrt (hSeq m * L) := by
        show LtotSeq m + (if P.A0 * L ≤ hSeq m then Real.sqrt (hSeq m * L) else 0) = _
        rw [show (if P.A0 * L ≤ hSeq m then Real.sqrt (hSeq m * L) else 0) =
              Real.sqrt (hSeq m * L) from ite_eq_left hact]
      have hRm_pos : (0 : ℝ) < (RSeq m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hRm1)
      have hLm_pos : (0 : ℝ) < (Lm : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLm1)
      have hlog_mul : Real.log ((RSeq m * Lm : ℕ) : ℝ) =
          Real.log (RSeq m : ℝ) + Real.log (Lm : ℝ) := by
        push_cast
        exact Real.log_mul (ne_of_gt hRm_pos) (ne_of_gt hLm_pos)
      have hlog_next_le : Real.log ((RSeq m * Lm : ℕ) : ℝ) ≤ LtotSeq (m + 1) := by
        rw [hlog_mul, hL_eq]
        linarith
      have hRL1 : 1 ≤ RSeq m * Lm :=
        Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
      have hsize_step : Real.log (2 + ((RSeq m * Lm : ℕ) : ℝ)) ≤ sizeConstCstar P * B := by
        have h0 := log_two_add_le hRL1
        have h1 := hLtot_mono (m + 1) K hk
        have h2 : 0 ≤ P.Cshort * L ^ 2 := by have := P.hCshort; positivity
        linarith only [h0, hlog_next_le, h1, h2, hfinal_size]
      have h10b : 10 * (P.b : ℝ) * L ≤ Real.log (Lm : ℝ) := by
        have h1 : 10 * (P.b : ℝ) + 1 ≤ Real.sqrt P.A0 := by
          have hnn : 0 ≤ 10 * (P.b : ℝ) + 1 := by positivity
          rw [← Real.sqrt_sq hnn]
          exact Real.sqrt_le_sqrt P.hA0_scale
        have h2 : Real.sqrt P.A0 * L ≤ Real.sqrt (hSeq m * L) := by
          have hsq : (Real.sqrt P.A0 * L) ^ 2 = P.A0 * L * L := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hA0_pos)]; ring
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt P.A0 * L), hsq]
          exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hact (le_of_lt hL))
        have h3 : (10 * (P.b : ℝ) + 1) * L ≤ Real.sqrt (hSeq m * L) := by
          nlinarith only [h1, h2, hL]
        linarith only [h3, hLm_lb, hL_ge1]
      have hlog_le_h : Real.log (Lm : ℝ) ≤ hSeq m := by
        have hm_nn : 0 ≤ hSeq m := hhSeq_nonneg m
        have hL_le_hm : L ≤ hSeq m := by nlinarith only [hact, hA0_ge121, hL]
        have hsq : hSeq m * L ≤ hSeq m ^ 2 := by nlinarith only [hm_nn, hL_le_hm]
        have hx_le : Real.sqrt (hSeq m * L) ≤ hSeq m := by
          calc Real.sqrt (hSeq m * L) ≤ Real.sqrt (hSeq m ^ 2) := Real.sqrt_le_sqrt hsq
            _ = hSeq m := Real.sqrt_sq hm_nn
        linarith only [hx_le, hLm_ub]
      rw [hR_eq, hH_eq]
      refine ⟨hRL1, hlog_next_le, ?_⟩
      have hvm_pos : 0 < hSeq m + 1 := by linarith [hhSeq_nonneg m]
      have hhm_le_B : hSeq m ≤ B := by
        have hle_β : ∀ k, hSeq k ≤ β := by
          intro k
          induction k with
          | zero => exact le_rfl
          | succ k ih => exact le_trans (hhSeq_anti k) ih
        exact le_trans (hle_β m) hβ_le_B
      obtain ⟨hΛ, heps, hCvar1⟩ :=
        S.score_moment_pos β hβ (RSeq m) Lm (hSeq m) hRm1 hLm1 hRhess hact hhm_le_B
          h10b hlog_le_h hsize_step
      have hlow :=
        S.score_moment_lower β hβ (RSeq m) Lm (hSeq m) hRm1 hLm1 hRhess hact hhm_le_B
          h10b hlog_le_h hsize_step
      have hhess_step :=
        S.hessian_from_variance β hβ (RSeq m) Lm (hSeq m) hRm1 hLm1 hRhess hact hhm_le_B
          h10b hlog_le_h hsize_step
      have hcs := screening_variance_and_telescoping_proof.1 (hSeq m + 1)
        (S.scoreLambda β (RSeq m) Lm (hSeq m)) (S.scoreCrossT β (RSeq m) Lm (hSeq m))
        (S.scoreEps β (RSeq m) Lm (hSeq m)) (S.scoreCvar β (RSeq m) Lm (hSeq m))
        hvm_pos hΛ heps (by linarith)
      unfold longStepNext
      linarith only [hlow, hhess_step, hcs, hL_ge1]
  obtain ⟨hRK1, hRK_log, hRK_hess⟩ := hR_inv K le_rfl
  have hshort_size : Real.log (2 + (RSeq K : ℝ)) + P.Cshort * L ^ 2 ≤ sizeConstCstar P * B := by
    have h0 := log_two_add_le hRK1
    linarith only [h0, hRK_log, hfinal_size]
  obtain ⟨Ls, hLs1, hLs_log, hfin_hess⟩ :=
    S.short_step_from_liu β hβ (RSeq K) hRK1 (le_trans hRK_hess hK_stop) hshort_size
  have hRK_pos : (0 : ℝ) < (RSeq K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hRK1)
  have hLs_pos : (0 : ℝ) < (Ls : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hLs1)
  have hRfin1 : 1 ≤ RSeq K * Ls :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hlog_fin : Real.log (2 + ((RSeq K * Ls : ℕ) : ℝ)) ≤ LtotSeq K + P.Cshort * L ^ 2 + 2 := by
    have h0 := log_two_add_le hRfin1
    have hmul : Real.log ((RSeq K * Ls : ℕ) : ℝ) = Real.log (RSeq K : ℝ) + Real.log (Ls : ℝ) := by
      push_cast; exact Real.log_mul (ne_of_gt hRK_pos) (ne_of_gt hLs_pos)
    linarith only [h0, hmul, hRK_log, hLs_log]
  refine ⟨RSeq K * Ls, LtotSeq K + P.Cshort * L ^ 2 + 2, hRfin1, hfin_hess, hlog_fin,
          hfinal_size, ?_⟩
  dsimp [Cb_eff] at hLtot_K_le
  linarith only [hLtot_K_le]

/-- The total logarithmic length of the long and short steps satisfies the first bound of
`[Liu, (6.1)]`, `(8π / c_G) β + C √(B log B)` with `C = sizeErrorConst` (TeX 785 to 814). -/
private lemma total_length_le_sizeErrorConst {cG Cb Cquad A0 Cshort β B Ltot : ℝ}
    (hcG : 0 < cG) (hCb : 0 ≤ Cb) (hCquad : 0 ≤ Cquad) (hA0 : 0 ≤ A0) (hCshort : 0 ≤ Cshort)
    (hB16 : 16 ≤ B) (hβB : β ≤ B)
    (hLtot : Ltot ≤ (8 * Real.pi / cG) * β +
      (256 * Real.pi ^ 2 / cG ^ 2) * (Cb + Cquad + cG / (8 * Real.pi)) *
        Real.sqrt (β * Real.log B) +
      (8 * Real.pi / cG) * (Cb + Cquad + cG / (8 * Real.pi) + A0) * Real.log B +
      Cshort * (Real.log B) ^ 2 + 2) :
    Ltot ≤ (8 * Real.pi / cG) * β +
      sizeErrorConst cG Cb Cquad A0 Cshort * Real.sqrt (B * Real.log B) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlogB1 : 1 ≤ Real.log B := by
    have h1 := Real.log_le_log (Real.exp_pos 1) (le_trans exp_one_le_four (by linarith : 4 ≤ B))
    rwa [Real.log_exp] at h1
  set root := Real.sqrt (B * Real.log B)
  have hroot_beta : Real.sqrt (β * Real.log B) ≤ root :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hβB (by linarith))
  have hroot_log : Real.log B ≤ root := log_le_sqrt_mul_log (by linarith)
  have hroot_sq : Real.log B ^ 2 ≤ 8 * root := log_sq_le_eight_sqrt_mul_log (by linarith)
  have hroot_two : 2 ≤ root := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hterm1 := mul_le_mul_of_nonneg_left hroot_beta
    (by positivity : 0 ≤ (256 * Real.pi ^ 2 / cG ^ 2) * (Cb + Cquad + cG / (8 * Real.pi)))
  have hterm2 := mul_le_mul_of_nonneg_left hroot_log
    (by positivity : 0 ≤ (8 * Real.pi / cG) * (Cb + Cquad + cG / (8 * Real.pi) + A0))
  have hterm3 := mul_le_mul_of_nonneg_left hroot_sq hCshort
  have hexpand : sizeErrorConst cG Cb Cquad A0 Cshort * root =
      (256 * Real.pi ^ 2 / cG ^ 2) * (Cb + Cquad + cG / (8 * Real.pi)) * root +
      (8 * Real.pi / cG) * (Cb + Cquad + cG / (8 * Real.pi) + A0) * root +
      Cshort * (8 * root) + root := by
    unfold sizeErrorConst; ring
  linarith only [hLtot, hterm1, hterm2, hterm3, hexpand, hroot_two]

public theorem prop_2_1_screening_proof (M : PCMGroupRep)
    (S : ScreeningExternalInputs M) :
    ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β > 0, ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
        (F : LocalObs M.G) (normF : ℝ),
        A ⊆ G_sub.sites →
        SetsSeparatedBy A G_sub.pins r →
        Measurable F →
        SupportedOn A F →
        BoundedObs normF F →
        0 ≤ normF →
        HasZeroLeftOrRightAvg M F →
        ‖finVolExpect M G_sub F‖ ≤
          S.Cscreen * (A.card : ℝ) * normF * Real.exp (-a β * (r : ℝ))) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) := by
  set P := S.stiff
  set Cb_eff : ℝ := P.Cb + P.Cquad + M.cG / (8 * Real.pi)
  have hex : ∀ β : ℝ, 0 < β →
      ∃ a : ℝ, 0 < a ∧
        -Real.log a ≤
          (8 * Real.pi / M.cG) * β +
          (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff *
            Real.sqrt (β * Real.log (stiffnessB P β)) +
          ((8 * Real.pi / M.cG) * (Cb_eff + P.A0) + S.Cperc) *
            Real.log (stiffnessB P β) +
          P.Cshort * (Real.log (stiffnessB P β)) ^ 2 + 2 ∧
        ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
          (F : LocalObs M.G) (normF : ℝ),
          A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
          Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ‖finVolExpect M G_sub F‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * Real.exp (-a * (r : ℝ)) := by
    intro β hβ
    obtain ⟨R_fin, Ltot, hR1, hhess, hRlog, _, hLtot⟩ := achieve_hessian_scale S β hβ
    have hR_le : Real.log (R_fin : ℝ) ≤ Ltot := by
      have hR_pos : (0 : ℝ) < (R_fin : ℝ) := by exact_mod_cast hR1
      exact (Real.log_le_log hR_pos (by linarith)).trans hRlog
    have hA0_nn : 0 ≤ P.A0 := (sq_nonneg _).trans P.hA0_no_overshoot
    have hβ_le_B : β ≤ stiffnessB P β := by
      have h1 : β ≤ 1 + β * P.kappa := by nlinarith [P.hkappa]
      exact h1.trans (le_max_right _ _)
    have hsize := hR_le.trans (total_length_le_sizeErrorConst M.cG_pos P.hCb P.hCquad hA0_nn
      P.hCshort (P.hB0.trans (le_max_left P.B0 (1 + β * P.kappa))) hβ_le_B hLtot)
    obtain ⟨a, ha_pos, hlog_a, hfin⟩ :=
      S.percolation_from_hessian β hβ R_fin hR1 hhess hsize
    refine ⟨a, ha_pos, ?_, hfin⟩
    dsimp [Cb_eff]; linarith
  classical
  let a : ℝ → ℝ := fun β => if h : 0 < β then Classical.choose (hex β h) else 1
  have ha_spec : ∀ β (hβ : 0 < β),
      0 < a β ∧
      -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β +
        (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff *
          Real.sqrt (β * Real.log (stiffnessB P β)) +
        ((8 * Real.pi / M.cG) * (Cb_eff + P.A0) + S.Cperc) *
          Real.log (stiffnessB P β) +
        P.Cshort * (Real.log (stiffnessB P β)) ^ 2 + 2 ∧
      ∀ (G_sub : FiniteSubgraphData M β) (A : Finset LatticeSite) (r : ℕ)
        (F : LocalObs M.G) (normF : ℝ),
        A ⊆ G_sub.sites → SetsSeparatedBy A G_sub.pins r →
        Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
        HasZeroLeftOrRightAvg M F →
        ‖finVolExpect M G_sub F‖ ≤
          S.Cscreen * (A.card : ℝ) * normF * Real.exp (-a β * (r : ℝ)) := by
    intro β hβ
    have : a β = Classical.choose (hex β hβ) := dite_eq_left hβ
    rw [this]
    exact Classical.choose_spec (hex β hβ)
  let β₀ : ℝ := max 4 (max P.B0 (1 + P.kappa))
  let Casymp : ℝ :=
    2 * ((256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff) +
    2 * ((8 * Real.pi / M.cG) * (Cb_eff + P.A0) + S.Cperc) +
    32 * P.Cshort + 2
  have hβ₀ : 2 ≤ β₀ := le_trans (by norm_num) (le_max_left 4 _)
  have hCb_eff_nn : 0 ≤ Cb_eff := by
    dsimp [Cb_eff]; have := M.cG_pos; have := Real.pi_pos; have := P.hCb; have := P.hCquad; positivity
  have hA0_nn : 0 ≤ P.A0 := by
    have : 0 ≤ (M.cG / (8 * Real.pi)) ^ 2 := sq_nonneg _
    linarith [P.hA0_no_overshoot]
  have hCasymp : 0 < Casymp := by
    dsimp [Casymp]
    have h1 : 0 ≤ (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff := by
      have := M.cG_pos; have := Real.pi_pos; positivity
    have h2 : 0 ≤ (8 * Real.pi / M.cG) * (Cb_eff + P.A0) + S.Cperc := by
      have := M.cG_pos; have := Real.pi_pos; have := S.hCperc; positivity
    have h3 : 0 ≤ P.Cshort := P.hCshort
    linarith
  refine ⟨a, Casymp, β₀, hCasymp, hβ₀, ?_, ?_, ?_⟩
  · intro β hβ; exact (ha_spec β hβ).1
  · intro β hβ; exact (ha_spec β hβ).2.2
  · intro β hβ
    have hβ2 : 2 ≤ β := le_trans hβ₀ hβ
    have hβ_pos : 0 < β := by linarith
    have hspec := (ha_spec β hβ_pos).2.1
    set B := stiffnessB P β
    have hB_le : B ≤ β ^ 2 := by
      have hB0_le : P.B0 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
      have hk_le : 1 + P.kappa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
      apply max_le
      · nlinarith
      · nlinarith [P.hkappa]
    have hB_ge16 : 16 ≤ B := le_trans P.hB0 (le_max_left P.B0 (1 + β * P.kappa))
    have hB_pos : 0 < B := by linarith
    have hlogB_nn : 0 ≤ Real.log B := le_of_lt (Real.log_pos (by linarith))
    have hlog_le : Real.log B ≤ 2 * Real.log β := by
      have h1 : Real.log B ≤ Real.log (β ^ 2) := Real.log_le_log hB_pos hB_le
      rw [Real.log_pow] at h1
      simpa using h1
    have hsqrt_le : Real.sqrt (β * Real.log B) ≤ 2 * Real.sqrt (β * Real.log β) := by
      have h1 : β * Real.log B ≤ 4 * (β * Real.log β) := by
        have hlogβ_nn : 0 ≤ Real.log β := le_of_lt (Real.log_pos (by linarith))
        nlinarith
      have h2 : Real.sqrt (β * Real.log B) ≤ Real.sqrt (4 * (β * Real.log β)) :=
        Real.sqrt_le_sqrt h1
      have h3 : Real.sqrt (4 * (β * Real.log β)) = 2 * Real.sqrt (β * Real.log β) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        have : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [this]
      linarith
    have hlog_sqrt : Real.log B ≤ 2 * Real.sqrt (β * Real.log β) := by
      linarith [log_le_sqrt_mul_log hβ2]
    have hlogsq_sqrt : Real.log B ^ 2 ≤ 32 * Real.sqrt (β * Real.log β) := by
      have h1 : Real.log B ^ 2 ≤ (2 * Real.log β) ^ 2 := pow_le_pow_left₀ hlogB_nn hlog_le 2
      have h2 : (2 * Real.log β) ^ 2 = 4 * Real.log β ^ 2 := by ring
      linarith [log_sq_le_eight_sqrt_mul_log hβ2]
    have hc1_nn : 0 ≤ (256 * Real.pi ^ 2 / M.cG ^ 2) * Cb_eff := by
      have := M.cG_pos; have := Real.pi_pos; positivity
    have hc2_nn : 0 ≤ (8 * Real.pi / M.cG) * (Cb_eff + P.A0) + S.Cperc := by
      have := M.cG_pos; have := Real.pi_pos; have := S.hCperc; positivity
    have ht1 := mul_le_mul_of_nonneg_left hsqrt_le hc1_nn
    have ht2 := mul_le_mul_of_nonneg_left hlog_sqrt hc2_nn
    have ht3 := mul_le_mul_of_nonneg_left hlogsq_sqrt P.hCshort
    have hβ4 : 4 ≤ β := le_trans (le_max_left 4 _) hβ
    have hlogβ1 : 1 ≤ Real.log β := by
      have h1 : Real.exp 1 ≤ β := le_trans exp_one_le_four hβ4
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have h2_le_sqrt : 2 ≤ Real.sqrt (β * Real.log β) := by
      rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    dsimp [Casymp]
    linarith

/-! ### 3. `cor_2_2_infinite_screening_proof` (Corollary 2.2 via DLR conditioning) -/

private def latticeBall (A : Finset LatticeSite) (R : ℕ) : Finset LatticeSite :=
  A.biUnion fun x =>
    Finset.Icc (x.1 - (R : ℤ)) (x.1 + (R : ℤ)) ×ˢ Finset.Icc (x.2 - (R : ℤ)) (x.2 + (R : ℤ))

private lemma mem_latticeBall_iff {A : Finset LatticeSite} {R : ℕ} {z : LatticeSite} :
    z ∈ latticeBall A R ↔ ∃ x ∈ A, latticeDist x z ≤ R := by
  unfold latticeBall latticeDist
  simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨x, hxA, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨x, hxA, max_le ?_ ?_⟩ <;> omega
  · rintro ⟨x, hxA, hle⟩
    have h1 : (x.1 - z.1).natAbs ≤ R := le_trans (le_max_left _ _) hle
    have h2 : (x.2 - z.2).natAbs ≤ R := le_trans (le_max_right _ _) hle
    refine ⟨x, hxA, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

public theorem cor_2_2_infinite_screening_proof (M : PCMGroupRep)
    (S : ScreeningExternalInputs M) :
    ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A D : Finset LatticeSite) (r : ℕ)
          (F H : LocalObs M.G) (normF normH : ℝ),
          1 ≤ r → SetsSeparatedBy A D r →
          Measurable F → Measurable H →
          SupportedOn A F → SupportedOn D H →
          BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
          HasZeroLeftOrRightAvg M F →
          ‖∫ ω, F ω * H ω ∂μ‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ))) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
          Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ∫ ω, F ω ∂μ = 0) := by
  obtain ⟨a, Casymp, β₀, hCasymp, hβ₀, ha_pos, hfin, hasymp⟩ :=
    prop_2_1_screening_proof M S
  have hcorr :
      ∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A D : Finset LatticeSite) (r : ℕ)
          (F H : LocalObs M.G) (normF normH : ℝ),
          1 ≤ r → SetsSeparatedBy A D r →
          Measurable F → Measurable H →
          SupportedOn A F → SupportedOn D H →
          BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
          HasZeroLeftOrRightAvg M F →
          ‖∫ ω, F ω * H ω ∂μ‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ)) := by
    intro β hβ μ hGibbs A D r F H normF normH hr hsep hmeasF hmeasH hsuppF hsuppH hbdF hbdH hF hH hchg
    have : IsProbabilityMeasure μ := hGibbs.isProb
    set Λ : Finset LatticeSite := latticeBall A (r - 1)
    have hA_sub_Λ : A ⊆ Λ := by
      intro x hx
      rw [mem_latticeBall_iff]
      exact ⟨x, hx, by simp [latticeDist]⟩
    have hD_out : ∀ z ∈ D, z ∉ Λ := by
      intro z hzD hzΛ
      rcases mem_latticeBall_iff.mp hzΛ with ⟨x, hxA, hdist⟩
      have hge := hsep x hxA z hzD
      omega
    have hsuppOut : SupportedOutside Λ H := by
      intro ω₁ ω₂ h
      exact hsuppH ω₁ ω₂ fun z hzD => h z (hD_out z hzD)
    have hdlr := hGibbs.dlr_eq Λ F H normF normH hmeasF hmeasH hbdF hbdH hsuppOut
    rw [hdlr]
    have hbound_pt : ∀ ω : LatticeConfig M.G,
        ‖finVolExpect M (dlrSubgraph M (le_of_lt hβ) Λ ω) F * H ω‖ ≤
          S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ)) := by
      intro ω
      have hsub : A ⊆ (dlrSubgraph M (le_of_lt hβ) Λ ω).sites :=
        Finset.Subset.trans hA_sub_Λ Finset.subset_union_left
      have hpins : SetsSeparatedBy A (dlrSubgraph M (le_of_lt hβ) Λ ω).pins r := by
        intro x hxA y hyP
        have hyNotΛ : y ∉ Λ := (Finset.mem_sdiff.mp hyP).2
        by_contra hlt
        push Not at hlt
        exact hyNotΛ (mem_latticeBall_iff.mpr ⟨x, hxA, by omega⟩)
      have h1 := hfin β hβ (dlrSubgraph M (le_of_lt hβ) Λ ω) A r F normF
        hsub hpins hmeasF hsuppF hbdF hF hchg
      have h2 := hbdH ω
      rw [norm_mul]
      calc ‖finVolExpect M (dlrSubgraph M (le_of_lt hβ) Λ ω) F‖ * ‖H ω‖
          ≤ (S.Cscreen * (A.card : ℝ) * normF * Real.exp (-a β * (r : ℝ))) * normH :=
            mul_le_mul h1 h2 (norm_nonneg _) (by have := S.hCscreen; positivity)
        _ = S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ)) := by ring
    have hres := norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall hbound_pt)
    simpa [Measure.real, measure_univ] using hres
  refine ⟨a, Casymp, β₀, hCasymp, hβ₀, ha_pos, hasymp, hcorr, ?_⟩
  intro β hβ μ hGibbs A F normF hmeasF hsuppF hbdF hF hchg
  set C0 : ℝ := S.Cscreen * (A.card : ℝ) * normF
  have hC0_nn : 0 ≤ C0 := by have := S.hCscreen; positivity
  have hbound : ∀ r : ℕ, 1 ≤ r → ‖∫ ω, F ω ∂μ‖ ≤ C0 * Real.exp (-a β * (r : ℝ)) := by
    intro r hr
    have h1 := hcorr β hβ μ hGibbs A ∅ r F (fun _ => 1) normF 1 hr
      (fun _ _ y hy => (Finset.notMem_empty y hy).elim)
      hmeasF measurable_const hsuppF (fun _ _ _ => rfl) hbdF (fun _ => by simp)
      hF zero_le_one hchg
    simpa [C0] using h1
  have hnorm_le : ‖∫ ω, F ω ∂μ‖ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    set x := ‖∫ ω, F ω ∂μ‖
    have hx : 0 < x := hpos
    have ha := ha_pos β hβ
    let r : ℕ := Nat.floor ((C0 / x) / a β) + 1
    have hr1 : 1 ≤ r := by dsimp [r]; omega
    have hr_gt : (C0 / x) / a β < (r : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((C0 / x) / a β)
      push_cast [r]; exact hfl
    have har : C0 / x < a β * (r : ℝ) := by
      have := mul_lt_mul_of_pos_left hr_gt ha
      rwa [mul_div_cancel₀ _ (ne_of_gt ha)] at this
    have hexp : 1 + a β * (r : ℝ) ≤ Real.exp (a β * (r : ℝ)) := by
      linarith [Real.add_one_le_exp (a β * (r : ℝ))]
    have hgt : C0 / x < Real.exp (a β * (r : ℝ)) := by linarith
    have h1 : C0 < x * Real.exp (a β * (r : ℝ)) := by
      have := mul_lt_mul_of_pos_left hgt hx
      rwa [mul_div_cancel₀ _ (ne_of_gt hx)] at this
    have h2 := hbound r hr1
    have hmul := mul_le_mul_of_nonneg_right h2 (le_of_lt (Real.exp_pos (a β * (r : ℝ))))
    have hcancel : Real.exp (-a β * (r : ℝ)) * Real.exp (a β * (r : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have : -a β * (r : ℝ) + a β * (r : ℝ) = 0 := by ring
      rw [this, Real.exp_zero]
    have h3 : x * Real.exp (a β * (r : ℝ)) ≤ C0 := by
      calc x * Real.exp (a β * (r : ℝ))
          ≤ C0 * Real.exp (-a β * (r : ℝ)) * Real.exp (a β * (r : ℝ)) := hmul
        _ = C0 * (Real.exp (-a β * (r : ℝ)) * Real.exp (a β * (r : ℝ))) := by ring
        _ = C0 := by rw [hcancel, mul_one]
    linarith
  exact norm_le_zero_iff.mp hnorm_le

/-! ### 4. `cor_3_2_terminal_density_proof` (Corollary 3.2 with iterated pushforward) -/

private lemma blockGamma_pos (M : PCMGroupRep) (B : BlockClosureExternalInputs M) :
    0 < blockGamma M B.L := by
  unfold blockGamma
  have hL : (1 : ℝ) < (B.L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.one_lt_two B.hL)
  have hlog : 0 < Real.log (B.L : ℝ) := Real.log_pos hL
  have hcG : 0 < M.cG := M.cG_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma div_le_log_div {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (b - a) / b ≤ Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h1 : Real.log (a / b) ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have h2 : Real.log (a / b) = -Real.log (b / a) := by
    rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb), Real.log_div (ne_of_gt hb) (ne_of_gt ha)]
    ring
  have h3 : -(a / b - 1) = (b - a) / b := by field_simp [ne_of_gt hb]; ring
  linarith

private lemma harmonic_block_sum_le {H γ : ℝ} (hH : 0 < H) (hγ : 0 < γ) (N : ℕ) :
    ∑ j ∈ Finset.range N, 1 / (H + γ * ((j + 1 : ℕ) : ℝ)) ≤
      (1 / γ) * Real.log ((H + γ * (N : ℝ)) / H) := by
  induction N with
  | zero => simp [div_self (ne_of_gt hH)]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm_pos : 0 < H + γ * (m : ℝ) := by positivity
    have hm1_pos : 0 < H + γ * ((m + 1 : ℕ) : ℝ) := by positivity
    have hstep : 1 / (H + γ * ((m + 1 : ℕ) : ℝ)) ≤
        (1 / γ) * Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / (H + γ * (m : ℝ))) := by
      have hsub : (H + γ * ((m + 1 : ℕ) : ℝ)) - (H + γ * (m : ℝ)) = γ := by push_cast; ring
      have hle : H + γ * (m : ℝ) ≤ H + γ * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hd := div_le_log_div hm_pos hle
      rw [hsub] at hd
      have hmul := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / γ)
      have hsimp : (1 / γ) * (γ / (H + γ * ((m + 1 : ℕ) : ℝ))) =
          1 / (H + γ * ((m + 1 : ℕ) : ℝ)) := by field_simp [ne_of_gt hγ]
      linarith
    have hlog_add :
        Real.log ((H + γ * (m : ℝ)) / H) +
        Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / (H + γ * (m : ℝ))) =
        Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / H) := by
      rw [← Real.log_mul (ne_of_gt (div_pos hm_pos hH))
          (ne_of_gt (div_pos hm1_pos hm_pos))]
      congr 1
      field_simp [ne_of_gt hH, ne_of_gt hm_pos]
    calc ∑ j ∈ Finset.range m, 1 / (H + γ * ((j + 1 : ℕ) : ℝ)) +
            1 / (H + γ * ((m + 1 : ℕ) : ℝ))
        ≤ (1 / γ) * Real.log ((H + γ * (m : ℝ)) / H) +
          (1 / γ) * Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / (H + γ * (m : ℝ))) := by linarith
      _ = (1 / γ) * (Real.log ((H + γ * (m : ℝ)) / H) +
          Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / (H + γ * (m : ℝ)))) := by ring
      _ = (1 / γ) * Real.log ((H + γ * ((m + 1 : ℕ) : ℝ)) / H) := by rw [hlog_add]

private lemma log_le_sqrt_div_const {C β : ℝ} (hC : 0 < C) (hβ : max 16 ((16 * C) ^ 4) ≤ β) :
    C * Real.log β ≤ Real.sqrt β / 2 := by
  have hβ16 : 16 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := by linarith
  have hβ_big : (16 * C) ^ 4 ≤ β := le_trans (le_max_right _ _) hβ
  set u := Real.sqrt (Real.sqrt β)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hβ_pos)
  have hu2 : u ^ 2 = Real.sqrt β := Real.sq_sqrt (Real.sqrt_nonneg β)
  have hu4 : u ^ 4 = β := by
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = Real.sqrt β ^ 2 := by rw [hu2]
      _ = β := Real.sq_sqrt (le_of_lt hβ_pos)
  have hlog_u : Real.log β = 4 * Real.log u := by rw [← hu4, Real.log_pow]; norm_num
  have hlog_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hu_ge : 16 * C ≤ u := by
    by_contra hlt
    push Not at hlt
    have hlt2 : u ^ 2 < (16 * C) ^ 2 := by nlinarith
    have hlt4 : u ^ 4 < (16 * C) ^ 4 := by nlinarith [sq_nonneg u, sq_nonneg (16 * C)]
    linarith
  have : 4 * C * u ≤ u ^ 2 / 2 := by nlinarith
  rw [hlog_u, ← hu2]
  nlinarith

public lemma terminalWeight_bounds_of_band {M : PCMGroupRep}
    (B : BlockClosureExternalInputs M) (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ)
    (hH : B.H0 ≤ H) (hb1 : H / 2 ≤ b) (hb2 : b ≤ 2 * H) (V : TorusConfig M m) :
    0 ≤ B.terminalWeight m h H b V ∧
    B.terminalWeight m h H b V ≤
      Real.exp (B.CW * (m : ℝ) ^ 2 -
        B.cW * H * torusCappedChordSum M (terminalCutoff B.P H) V) ∧
    (torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ B.terminalWeight m h H b V) := by
  have hH8 : 8 ≤ H := le_trans B.hH0 hH
  have hH_pos : 0 < H := by linarith
  have hlogH_pos : 0 < Real.log H := Real.log_pos (by linarith)
  have ht_pos : 0 < terminalCutoff B.P H := by
    unfold terminalCutoff
    exact mul_pos (Real.rpow_pos_of_pos hH_pos _) (Real.rpow_pos_of_pos hlogH_pos _)
  have hS_nn : 0 ≤ torusCappedChordSum M (terminalCutoff B.P H) V := by
    unfold torusCappedChordSum
    refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_
    · exact le_min (sq_nonneg _) (mul_nonneg (le_of_lt ht_pos) (Real.sqrt_nonneg _))
    · exact le_min (sq_nonneg _) (mul_nonneg (le_of_lt ht_pos) (Real.sqrt_nonneg _))
  have hE_lb := B.energy_lower m h (terminalCutoff B.P H) V ht_pos
  have hE_nn : 0 ≤ B.retainedEnergy m h (terminalCutoff B.P H) V :=
    le_trans (mul_nonneg (le_of_lt B.hd0) hS_nn) hE_lb
  have hR_abs := abs_le.mp (B.error_bound m h H b V hH hb1 hb2)
  have hXi_nn := B.cover_nonneg m h (terminalCutoff B.P H) b V
  have hXi_ub := B.cover_upper m h H b V hH hb1 hb2
  unfold BlockClosureExternalInputs.terminalWeight BlockClosureExternalInputs.layerWeight
    retainedDensityWeight
  refine ⟨mul_nonneg (le_of_lt (Real.exp_pos _)) hXi_nn, ?_, ?_⟩
  · have hmul : Real.exp (-b * B.retainedEnergy m h (terminalCutoff B.P H) V -
          B.retainedError m h (terminalCutoff B.P H) b V) *
        B.retainedCover m h (terminalCutoff B.P H) b V ≤
        Real.exp (-b * B.retainedEnergy m h (terminalCutoff B.P H) V -
          B.retainedError m h (terminalCutoff B.P H) b V) *
        Real.exp (B.CXi * (m : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hXi_ub (le_of_lt (Real.exp_pos _))
    rw [← Real.exp_add] at hmul
    refine le_trans hmul (Real.exp_le_exp.mpr ?_)
    have hbE : B.cW * H * torusCappedChordSum M (terminalCutoff B.P H) V ≤
        b * B.retainedEnergy m h (terminalCutoff B.P H) V := by
      unfold BlockClosureExternalInputs.cW
      calc (B.d0 / 2) * H * torusCappedChordSum M (terminalCutoff B.P H) V
          = (H / 2) * (B.d0 * torusCappedChordSum M (terminalCutoff B.P H) V) := by ring
        _ ≤ b * B.retainedEnergy m h (terminalCutoff B.P H) V :=
            mul_le_mul hb1 hE_lb (mul_nonneg (le_of_lt B.hd0) hS_nn) (by linarith)
    unfold BlockClosureExternalInputs.CW
    have hCE_nn : 0 ≤ B.CE := B.hCE
    have hm2_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · intro hsmall
    obtain ⟨hXi_one, hE_ub⟩ := B.small_ball_cover_one m h H b V hH hb1 hb2 hsmall
    rw [hXi_one, mul_one]
    apply Real.exp_le_exp.mpr
    have hbE : b * B.retainedEnergy m h (terminalCutoff B.P H) V ≤ 2 * B.CE * (m : ℝ) ^ 2 := by
      have h1 := mul_le_mul hb2 hE_ub hE_nn (by linarith)
      have h2 : 2 * H * (B.CE * (m : ℝ) ^ 2 / H) = 2 * B.CE * (m : ℝ) ^ 2 := by
        field_simp [ne_of_gt hH_pos]
      linarith
    unfold BlockClosureExternalInputs.CW
    have hCXi_nn : 0 ≤ B.CXi := B.hCXi
    have hm2_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    nlinarith

private lemma torusDim_admitted {m L : ℕ} (hm : IsAdmittedPeriod m)
    (hL : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q) :
    ∀ s : ℕ, IsAdmittedPeriod (torusDim m L s) := by
  rcases hm with ⟨p, hp, rfl⟩
  rcases hL with ⟨q, hq, rfl⟩
  intro s
  induction s with
  | zero => exact ⟨p, hp, rfl⟩
  | succ k ih =>
    rcases ih with ⟨r, hr, heq⟩
    refine ⟨r + q, by omega, ?_⟩
    dsimp only [torusDim]
    rw [heq, pow_add]

private lemma torusZ_pos_of_nonneg (M : PCMGroupRep) (m : ℕ) [NeZero m] {β : ℝ} (hβ : 0 ≤ β) :
    0 < torusZ M m β := by
  -- Bound `frobNormSq (ρ u - ρ v) ≤ 4 * repDim` so `torusBoltzmannWeight ≥ exp(-β/2 * 8 m^2 repDim) > 0`
  have hunit_norm : ∀ g : M.G, frobNormSq (M.ρ g) = (M.repDim : ℝ) := by
    intro g
    unfold frobNormSq frobInner
    rw [M.ρ_unitary g, Matrix.trace_one, Fintype.card_fin]
    simp
  have hchord_le : ∀ u v : M.G, M.chordDist u v ^ 2 ≤ 4 * (M.repDim : ℝ) := by
    intro u v
    have hnn : 0 ≤ frobNormSq (M.ρ u - M.ρ v) := by
      unfold frobNormSq frobInner
      change 0 ≤ (∑ i : Fin M.repDim, ((M.ρ u - M.ρ v)ᴴ * (M.ρ u - M.ρ v)) i i).re
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_re,
                 Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg ((M.ρ u - M.ρ v) j i).re, sq_nonneg ((M.ρ u - M.ρ v) j i).im]
    unfold PCMGroupRep.chordDist
    rw [Real.sq_sqrt hnn]
    have hadd_nn : 0 ≤ frobNormSq (M.ρ u + M.ρ v) := by
      unfold frobNormSq frobInner
      change 0 ≤ (∑ i : Fin M.repDim, ((M.ρ u + M.ρ v)ᴴ * (M.ρ u + M.ρ v)) i i).re
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_re,
                 Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg ((M.ρ u + M.ρ v) j i).re, sq_nonneg ((M.ρ u + M.ρ v) j i).im]
    have hpar : frobNormSq (M.ρ u - M.ρ v) + frobNormSq (M.ρ u + M.ρ v) =
        2 * frobNormSq (M.ρ u) + 2 * frobNormSq (M.ρ v) := by
      unfold frobNormSq frobInner
      have h1 : (M.ρ u - M.ρ v)ᴴ * (M.ρ u - M.ρ v) + (M.ρ u + M.ρ v)ᴴ * (M.ρ u + M.ρ v) =
          (2 : ℂ) • ((M.ρ u)ᴴ * M.ρ u) + (2 : ℂ) • ((M.ρ v)ᴴ * M.ρ v) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_add, sub_mul, add_mul,
                   mul_sub, mul_add, two_smul]
        abel
      have htr := congrArg (fun X => (Matrix.trace X).re) h1
      simp only [Matrix.trace_add, Matrix.trace_smul, Complex.add_re, smul_eq_mul,
                 Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at htr
      linarith
    rw [hunit_norm u, hunit_norm v] at hpar
    linarith
  set Cmax : ℝ := (Fintype.card (TorusSite m) : ℝ) * (8 * (M.repDim : ℝ))
  have hW_lb : ∀ V : TorusConfig M m, Real.exp (-(β / 2) * Cmax) ≤ torusBoltzmannWeight M m β V := by
    intro V
    unfold torusBoltzmannWeight
    apply Real.exp_le_exp.mpr
    have hE_le : torusSqChordEnergy M V ≤ Cmax := by
      unfold torusSqChordEnergy torusEdgeChord
      calc ∑ x : TorusSite m, (M.chordDist (V x) (V (x + stepX m)) ^ 2 +
              M.chordDist (V x) (V (x + stepY m)) ^ 2)
          ≤ ∑ _x : TorusSite m, (4 * (M.repDim : ℝ) + 4 * (M.repDim : ℝ)) :=
            Finset.sum_le_sum fun x _ => add_le_add (hchord_le _ _) (hchord_le _ _)
        _ = Cmax := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            dsimp [Cmax]; ring
    nlinarith
  have hW_ub : ∀ V : TorusConfig M m, ‖torusBoltzmannWeight M m β V‖ ≤ 1 := by
    intro V
    have hE_nn : 0 ≤ torusSqChordEnergy M V := by
      unfold torusSqChordEnergy
      exact Finset.sum_nonneg fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    unfold torusBoltzmannWeight
    rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hW_cont : Continuous (torusBoltzmannWeight M m β) := by
    unfold torusBoltzmannWeight torusSqChordEnergy torusEdgeChord PCMGroupRep.chordDist
      frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => (A.trace).re) :=
      Complex.continuous_re.comp (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).comp (continuous_apply i))
    have hterm : ∀ x s : TorusSite m,
        Continuous (fun V : TorusConfig M m =>
          Real.sqrt ((((M.ρ (V x) - M.ρ (V (x + s)))ᴴ * (M.ρ (V x) - M.ρ (V (x + s)))).trace).re) ^ 2) := by
      intro x s
      have hdiff : Continuous (fun V : TorusConfig M m => M.ρ (V x) - M.ρ (V (x + s))) :=
        (M.ρ_continuous.comp (continuous_apply x)).sub (M.ρ_continuous.comp (continuous_apply (x + s)))
      exact (Real.continuous_sqrt.comp (htr.comp ((hct.comp hdiff).matrix_mul hdiff))).pow 2
    exact Real.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum _ fun x _ =>
        (hterm x (stepX m)).add (hterm x (stepY m))))
  have hW_int : Integrable (torusBoltzmannWeight M m β) (M.productHaar (TorusSite m)) :=
    (integrable_const (1 : ℝ)).mono' hW_cont.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hW_ub)
  have hmono := integral_mono (integrable_const (Real.exp (-(β / 2) * Cmax))) hW_int hW_lb
  have hconst : ∫ _V : TorusConfig M m, Real.exp (-(β / 2) * Cmax) ∂(M.productHaar (TorusSite m)) =
      Real.exp (-(β / 2) * Cmax) := by simp
  unfold torusZ
  linarith [Real.exp_pos (-(β / 2) * Cmax)]

private lemma torusDim_ge_base {m L : ℕ} (hL : 1 ≤ L) : ∀ s : ℕ, m ≤ torusDim m L s
  | 0 => le_rfl
  | k + 1 => by
      have ih := torusDim_ge_base (m := m) hL k
      dsimp only [torusDim]
      exact le_trans ih (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one hL))

private lemma torusDim_admittedAt {M : PCMGroupRep} (B : BlockClosureExternalInputs M)
    {β H : ℝ} {N m : ℕ} (hH1 : 1 ≤ H) (hHN_le_β : blockHj M B.L H N ≤ β)
    (hm : IsAdmittedPeriodAt B.C_adm β m) :
    ∀ s : ℕ, s < N →
      IsAdmittedPeriodAt B.C_adm (blockHj M B.L H (s + 1)) (torusDim m B.L s) := by
  intro s hs
  refine ⟨torusDim_admitted hm.1 B.hL_dyadic s, ?_⟩
  have hγ : 0 < blockGamma M B.L := blockGamma_pos M B
  have hHs_ge1 : 1 ≤ blockHj M B.L H (s + 1) := by
    unfold blockHj
    have : 0 ≤ blockGamma M B.L * ((s + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hHs_le_β : blockHj M B.L H (s + 1) ≤ β := by
    have hle : ((s + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hs
    have hHj_le : blockHj M B.L H (s + 1) ≤ blockHj M B.L H N := by
      unfold blockHj
      have := mul_le_mul_of_nonneg_left hle (le_of_lt hγ)
      linarith
    exact le_trans hHj_le hHN_le_β
  have hlog_nn : 0 ≤ Real.log (blockHj M B.L H (s + 1)) := Real.log_nonneg hHs_ge1
  have hlog_le : Real.log (blockHj M B.L H (s + 1)) ≤ Real.log β :=
    Real.log_le_log (by linarith) hHs_le_β
  have hsq_le : (Real.log (blockHj M B.L H (s + 1))) ^ 2 ≤ (Real.log β) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_le 2
  have hceil_le : (Nat.ceil ((Real.log (blockHj M B.L H (s + 1))) ^ 2) : ℝ) ≤
      (Nat.ceil ((Real.log β) ^ 2) : ℝ) := by
    exact_mod_cast Nat.ceil_mono hsq_le
  have hmul_le : B.C_adm * (Nat.ceil ((Real.log (blockHj M B.L H (s + 1))) ^ 2) : ℝ) ≤
      B.C_adm * (Nat.ceil ((Real.log β) ^ 2) : ℝ) :=
    mul_le_mul_of_nonneg_left hceil_le (le_of_lt B.hC_adm)
  have hm_le : (m : ℝ) ≤ (torusDim m B.L s : ℝ) := by
    exact_mod_cast torusDim_ge_base (m := m) (le_trans (by norm_num : 1 ≤ 2) B.hL) s
  exact le_trans (le_trans hmul_le hm.2) hm_le

private lemma iterated_pushforward_renewal {M : PCMGroupRep} (B : BlockClosureExternalInputs M)
    (β H : ℝ) (N : ℕ) (_hβ : 0 ≤ β) (hH : B.H0 ≤ H)
    (hband : ∀ k ≤ N,
      blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
      blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k))
    (m : ℕ) [NeZero m]
    (hAdm : ∀ s : ℕ, s < N →
      IsAdmittedPeriodAt B.C_adm (blockHj M B.L H (s + 1)) (torusDim m B.L s)) :
    ∀ r : ℕ, ∀ h : ℕ, h + r = N →
      let mr := torusDim m B.L r
      let Hr := blockHj M B.L H r
      let bh := blockCouplingSeq M B β H N h
      let bN := blockCouplingSeq M B β H N N
      let Wh := B.layerWeight mr h Hr bh
      let Zh := ∫ V, Wh V ∂(M.productHaar (TorusSite mr))
      let WN := B.terminalWeight m N H bN
      let ZN := ∫ V, WN V ∂(M.productHaar (TorusSite m))
      0 < Zh →
        0 < ZN ∧
        ((M.productHaar (TorusSite mr)).withDensity
          (fun V => ENNReal.ofReal (Wh V / Zh))).bind
            (iterateBlockKernelsTraj B.L B.oneStepBlockKernel m
              (fun k => blockCouplingSeq M B β H N (N - 1 - k)) r) =
        (M.productHaar (TorusSite m)).withDensity
          (fun V => ENNReal.ofReal (WN V / ZN)) := by
  intro r
  induction r with
  | zero =>
    intro h hsum
    dsimp only
    intro hZh
    have hhN : h = N := by omega
    subst hhN
    have hH0_eq : blockHj M B.L H 0 = H := by simp [blockHj]
    dsimp only [torusDim, iterateBlockKernelsTraj, BlockClosureExternalInputs.terminalWeight]
    rw [hH0_eq] at hZh ⊢
    refine ⟨hZh, ?_⟩
    exact Measure.bind_dirac
  | succ s ih =>
    intro h hsum
    dsimp only
    intro _hZh
    have hj_pos : 1 ≤ s + 1 := Nat.succ_pos s
    have hs_lt : s < N := by omega
    have hh_le : h ≤ N := by omega
    have hNh : N - h = s + 1 := by omega
    have hNs : N - 1 - s = h := by omega
    have hband_h := hband h hh_le
    rw [hNh] at hband_h
    set ms := torusDim m B.L s
    have hms_adm : IsAdmittedPeriodAt B.C_adm (blockHj M B.L H (s + 1)) ms := hAdm s hs_lt
    have hren := B.one_step_density_renewal
      (fun A X hX => group_block_geometry_checks_proof.{0, 0}.1 A X hX)
      (fun gSub v w hv hw => group_block_geometry_checks_proof.{0, 0}.2.1 gSub v w hv hw)
      (fun {ι} _ {E} _ _ b_wt q hb hsum =>
        (group_block_geometry_checks_proof.{0, 0}.2.2.1 b_wt q hb hsum).2)
      (fun m' _ H' t' V' hH' hmax' => torus_small_ball_capped_sum M m' H' t' V' hH' hmax')
      ms h (s + 1) H (blockCouplingSeq M B β H N h)
      hms_adm hj_pos hH hband_h.1 hband_h.2
    have hb_succ :
        blockCouplingSeq M B β H N (h + 1) =
        blockCouplingSeq M B β H N h + B.alpha h + B.kappa_seq h / blockCouplingSeq M B β H N h +
          B.delta_rem h (blockHj M B.L H (s + 1)) (blockCouplingSeq M B β H N h) := by
      simp only [blockCouplingSeq, hNh]
    have hZ_next_pos :
        0 < ∫ V, B.layerWeight ms (h + 1) (blockHj M B.L H s) (blockCouplingSeq M B β H N (h + 1)) V
          ∂(M.productHaar (TorusSite ms)) := by
      rw [hb_succ]
      exact hren.2.1
    have hstep_bind :
        ((M.productHaar (TorusSite (ms * B.L))).withDensity
          (fun V => ENNReal.ofReal
            (B.layerWeight (ms * B.L) h (blockHj M B.L H (s + 1)) (blockCouplingSeq M B β H N h) V /
              ∫ V, B.layerWeight (ms * B.L) h (blockHj M B.L H (s + 1)) (blockCouplingSeq M B β H N h) V
                ∂(M.productHaar (TorusSite (ms * B.L)))))).bind
            (B.oneStepBlockKernel ms (blockCouplingSeq M B β H N h)) =
        (M.productHaar (TorusSite ms)).withDensity
          (fun V => ENNReal.ofReal
            (B.layerWeight ms (h + 1) (blockHj M B.L H s) (blockCouplingSeq M B β H N (h + 1)) V /
              ∫ V, B.layerWeight ms (h + 1) (blockHj M B.L H s) (blockCouplingSeq M B β H N (h + 1)) V
                ∂(M.productHaar (TorusSite ms)))) := by
      rw [hb_succ]
      exact hren.2.2
    obtain ⟨hZN, hih_bind⟩ := ih (h + 1) (by omega) hZ_next_pos
    refine ⟨hZN, ?_⟩
    dsimp only [iterateBlockKernelsTraj]
    rw [hNs]
    have hassoc := Measure.comp_assoc
      (μ := (M.productHaar (TorusSite (ms * B.L))).withDensity
        (fun V => ENNReal.ofReal
          (B.layerWeight (ms * B.L) h (blockHj M B.L H (s + 1)) (blockCouplingSeq M B β H N h) V /
            ∫ V, B.layerWeight (ms * B.L) h (blockHj M B.L H (s + 1)) (blockCouplingSeq M B β H N h) V
              ∂(M.productHaar (TorusSite (ms * B.L))))))
      (κ := B.oneStepBlockKernel ms (blockCouplingSeq M B β H N h))
      (η := iterateBlockKernelsTraj B.L B.oneStepBlockKernel m
        (fun k => blockCouplingSeq M B β H N (N - 1 - k)) s)
    exact hassoc.symm.trans (by rw [hstep_bind]; exact hih_bind)

public theorem cor_3_2_terminal_density_proof (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M)
    (hdrift : ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀) :
    ∃ (β₀ Clog : ℝ), 16 ≤ β₀ ∧ 0 < Clog ∧
      ∀ β ≥ β₀,
        let H := Real.sqrt β
        let N := Nat.floor ((β - H) / blockGamma M B.L)
        let b_term := blockCouplingSeq M B β H N N
        B.H0 ≤ H ∧
        blockHj M B.L H N ≤ β ∧
        (∀ k ≤ N,
          blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
          blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k)) ∧
        |b_term - H| ≤ Clog * Real.log β ∧
        |(N : ℝ) * Real.log (B.L : ℝ) - (8 * Real.pi / M.cG) * β| ≤
          (8 * Real.pi / M.cG) * Real.sqrt β + Real.log (B.L : ℝ) ∧
        (∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt B.C_adm β m →
          let W_m := B.terminalWeight m N H b_term
          let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
          0 < Z_m ∧
          (torusGibbsMeasure M (torusDim m B.L N) β).bind (B.iteratedBlockKernel m β H N) =
            (M.productHaar (TorusSite m)).withDensity
              (fun V => ENNReal.ofReal (W_m V / Z_m))) ∧
        (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
          0 ≤ B.terminalWeight m N H b_term V ∧
          B.terminalWeight m N H b_term V ≤
            Real.exp (B.CW * (m : ℝ) ^ 2 -
              B.cW * H * torusCappedChordSum M (terminalCutoff B.P H) V)) ∧
        (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
          torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
          Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ B.terminalWeight m N H b_term V) := by
  obtain ⟨C₀, hC₀, hdrift⟩ := hdrift
  set γ := blockGamma M B.L
  have hγ : 0 < γ := blockGamma_pos M B
  let Clog : ℝ := γ + C₀ + 3 * B.CL / (2 * γ) + 1
  have hClog : 0 < Clog := by
    dsimp [Clog]
    have h1 : 0 < 3 * B.CL / (2 * γ) := by have := B.hCL; positivity
    linarith
  let β₀ : ℝ := max (max 16 (B.H0 ^ 2)) ((16 * Clog) ^ 4)
  have hβ₀_16 : 16 ≤ β₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  refine ⟨β₀, Clog, hβ₀_16, hClog, ?_⟩
  intro β hβ
  dsimp only
  set H := Real.sqrt β
  set N := Nat.floor ((β - H) / γ)
  have hβ16 : 16 ≤ β := le_trans hβ₀_16 hβ
  have hβ_pos : 0 < β := by linarith
  have hH_pos : 0 < H := Real.sqrt_pos.mpr hβ_pos
  have hH_ge_H0 : B.H0 ≤ H := by
    have h1 : B.H0 ^ 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hH0_nn : 0 ≤ B.H0 := by linarith [B.hH0]
    rw [← Real.sqrt_sq hH0_nn]
    exact Real.sqrt_le_sqrt h1
  have hH_le_β : H ≤ β := by
    have hsq : H ^ 2 = β := Real.sq_sqrt (le_of_lt hβ_pos)
    have hH4 : 4 ≤ H := by
      have h4 : (4 : ℝ) = Real.sqrt (4 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      rw [h4]; exact Real.sqrt_le_sqrt (by linarith)
    nlinarith
  have hdiv_nn : 0 ≤ (β - H) / γ := div_nonneg (by linarith) (le_of_lt hγ)
  have hN_le : (N : ℝ) ≤ (β - H) / γ := Nat.floor_le hdiv_nn
  have hN_gt : (β - H) / γ - 1 < (N : ℝ) := by
    linarith [Nat.lt_floor_add_one ((β - H) / γ)]
  have hHN_le_β : blockHj M B.L H N ≤ β := by
    unfold blockHj
    have := mul_le_mul_of_nonneg_left hN_le (le_of_lt hγ)
    have hsimp : γ * ((β - H) / γ) = β - H := mul_div_cancel₀ _ (ne_of_gt hγ)
    linarith
  have hβ_sub_HN : 0 ≤ β - blockHj M B.L H N ∧ β - blockHj M B.L H N ≤ γ := by
    constructor
    · linarith
    · unfold blockHj
      have := mul_lt_mul_of_pos_left hN_gt hγ
      have hsimp : γ * ((β - H) / γ - 1) = β - H - γ := by field_simp [ne_of_gt hγ]
      linarith
  have hlogβ_ge1 : 1 ≤ Real.log β := by
    have h2 : Real.exp 1 ≤ β := le_trans exp_one_le_four (by linarith)
    have := Real.log_le_log (Real.exp_pos 1) h2
    rwa [Real.log_exp] at this
  have hClog_small : Clog * Real.log β ≤ H / 2 := by
    have h1 : max 16 ((16 * Clog) ^ 4) ≤ β := max_le hβ16 (le_trans (le_max_right _ _) hβ)
    exact log_le_sqrt_div_const hClog h1
  have htele : ∀ k ≤ N,
      blockCouplingSeq M B β H N k - blockHj M B.L H (N - k) =
        (β - blockHj M B.L H N) +
        ((∑ h ∈ Finset.range k, B.alpha h) + γ * (k : ℝ)) +
        ∑ h ∈ Finset.range k,
          (B.kappa_seq h / blockCouplingSeq M B β H N h +
            B.delta_rem h (blockHj M B.L H (N - h)) (blockCouplingSeq M B β H N h)) := by
    intro k hk
    induction k with
    | zero => simp [blockCouplingSeq]
    | succ m ih =>
      have hm_le : m ≤ N := Nat.le_of_succ_le hk
      have ih_m := ih hm_le
      simp only [blockCouplingSeq, Finset.sum_range_succ]
      have hHj_diff : blockHj M B.L H (N - m) - blockHj M B.L H (N - (m + 1)) = γ := by
        unfold blockHj
        have hsub : ((N - m : ℕ) : ℝ) - ((N - (m + 1) : ℕ) : ℝ) = 1 := by
          have h1 : N - m = N - (m + 1) + 1 := by omega
          rw [h1]; push_cast; ring
        calc H + γ * ((N - m : ℕ) : ℝ) - (H + γ * ((N - (m + 1) : ℕ) : ℝ))
            = γ * (((N - m : ℕ) : ℝ) - ((N - (m + 1) : ℕ) : ℝ)) := by ring
          _ = γ * 1 := by rw [hsub]
          _ = γ := mul_one γ
      push_cast
      linarith
  have hband_and_err : ∀ k ≤ N,
      |blockCouplingSeq M B β H N k - blockHj M B.L H (N - k)| ≤ Clog * Real.log β ∧
      blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
      blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k) := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      have hrem_sum :
          |∑ h ∈ Finset.range k,
            (B.kappa_seq h / blockCouplingSeq M B β H N h +
              B.delta_rem h (blockHj M B.L H (N - h)) (blockCouplingSeq M B β H N h))| ≤
          3 * B.CL / (2 * γ) * Real.log β := by
        calc |∑ h ∈ Finset.range k, _|
            ≤ ∑ h ∈ Finset.range k,
                |B.kappa_seq h / blockCouplingSeq M B β H N h +
                  B.delta_rem h (blockHj M B.L H (N - h)) (blockCouplingSeq M B β H N h)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ h ∈ Finset.range k, (3 * B.CL) * (1 / blockHj M B.L H (N - h)) := by
              refine Finset.sum_le_sum fun h hh => ?_
              have hh_lt : h < k := Finset.mem_range.mp hh
              have hh_le : h ≤ N := le_trans (le_of_lt hh_lt) hk
              have ⟨_, hb1, hb2⟩ := ih h hh_lt hh_le
              set Hj := blockHj M B.L H (N - h)
              have hHj_ge_H : H ≤ Hj := by
                unfold Hj blockHj
                have : 0 ≤ γ * ((N - h : ℕ) : ℝ) := by positivity
                linarith
              have hHj_ge_H0 : B.H0 ≤ Hj := le_trans hH_ge_H0 hHj_ge_H
              have hHj_pos : 0 < Hj := lt_of_lt_of_le hH_pos hHj_ge_H
              have hHj_ge1 : 1 ≤ Hj := by linarith [B.hH0]
              have hbk_pos : 0 < blockCouplingSeq M B β H N h := by linarith
              have hκ_le : |B.kappa_seq h| ≤ B.CL := by
                have := B.alpha_kappa_bound h
                linarith [abs_nonneg (B.alpha h)]
              have hterm1 : |B.kappa_seq h / blockCouplingSeq M B β H N h| ≤ 2 * B.CL / Hj := by
                rw [abs_div, abs_of_pos hbk_pos]
                calc |B.kappa_seq h| / blockCouplingSeq M B β H N h
                    ≤ B.CL / (Hj / 2) :=
                      div_le_div₀ (le_of_lt B.hCL) hκ_le (by linarith) hb1
                  _ = 2 * B.CL / Hj := by field_simp [ne_of_gt hHj_pos]
              have hterm2 : |B.delta_rem h Hj (blockCouplingSeq M B β H N h)| ≤ B.CL / Hj := by
                have hd := B.delta_bound h Hj (blockCouplingSeq M B β H N h) hHj_ge_H0 hb1 hb2
                have hpow : Hj ^ (-(1.05 : ℝ)) ≤ Hj ^ (-(1 : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le hHj_ge1 (by norm_num)
                rw [Real.rpow_neg_one] at hpow
                calc |B.delta_rem h Hj (blockCouplingSeq M B β H N h)|
                    ≤ B.CL * Hj ^ (-(1.05 : ℝ)) := hd
                  _ ≤ B.CL * Hj⁻¹ := mul_le_mul_of_nonneg_left hpow (le_of_lt B.hCL)
                  _ = B.CL / Hj := by rw [div_eq_mul_inv]
              calc |B.kappa_seq h / blockCouplingSeq M B β H N h +
                    B.delta_rem h Hj (blockCouplingSeq M B β H N h)|
                  ≤ |B.kappa_seq h / blockCouplingSeq M B β H N h| +
                    |B.delta_rem h Hj (blockCouplingSeq M B β H N h)| := abs_add_le _ _
                _ ≤ 2 * B.CL / Hj + B.CL / Hj := add_le_add hterm1 hterm2
                _ = (3 * B.CL) * (1 / Hj) := by ring
          _ = (3 * B.CL) * ∑ h ∈ Finset.range k, 1 / blockHj M B.L H (N - h) := by
              rw [Finset.mul_sum]
          _ ≤ (3 * B.CL) * ∑ j ∈ Finset.range N, 1 / (H + γ * ((j + 1 : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith [B.hCL])
              have hmap : ∑ h ∈ Finset.range k, 1 / blockHj M B.L H (N - h) =
                  ∑ j ∈ (Finset.range k).image (fun h => N - h - 1),
                    1 / (H + γ * ((j + 1 : ℕ) : ℝ)) := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun h hh => ?_
                  have hh' : h < k := Finset.mem_range.mp hh
                  have heq : N - h - 1 + 1 = N - h := by omega
                  unfold blockHj
                  rw [heq]
                · intro a ha b hb hab
                  dsimp only at hab
                  have ha' : a < k := Finset.mem_range.mp (Finset.mem_coe.mp ha)
                  have hb' : b < k := Finset.mem_range.mp (Finset.mem_coe.mp hb)
                  omega
              rw [hmap]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
              · intro j hj
                rcases Finset.mem_image.mp hj with ⟨h, hh, rfl⟩
                have hh' : h < k := Finset.mem_range.mp hh
                exact Finset.mem_range.mpr (by omega)
              · intro j _ _
                have : 0 < H + γ * ((j + 1 : ℕ) : ℝ) := by positivity
                positivity
          _ ≤ (3 * B.CL) * ((1 / γ) * Real.log ((H + γ * (N : ℝ)) / H)) :=
              mul_le_mul_of_nonneg_left (harmonic_block_sum_le hH_pos hγ N) (by linarith [B.hCL])
          _ ≤ (3 * B.CL) * ((1 / γ) * Real.log (β / H)) := by
              apply mul_le_mul_of_nonneg_left _ (by linarith [B.hCL])
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.log_le_log (by positivity)
              exact div_le_div_of_nonneg_right hHN_le_β (le_of_lt hH_pos)
          _ = 3 * B.CL / (2 * γ) * Real.log β := by
              have hdiv : β / H = H := by
                have hsq : H * H = β := Real.mul_self_sqrt (le_of_lt hβ_pos)
                field_simp [ne_of_gt hH_pos]; linarith
              rw [hdiv, Real.log_sqrt (le_of_lt hβ_pos)]; ring
      have herr : |blockCouplingSeq M B β H N k - blockHj M B.L H (N - k)| ≤ Clog * Real.log β := by
        have h1 : |β - blockHj M B.L H N| ≤ γ := by
          rw [abs_of_nonneg hβ_sub_HN.1]; exact hβ_sub_HN.2
        have h2 := hdrift k
        have htri := abs_add_le
          ((β - blockHj M B.L H N) + ((∑ h ∈ Finset.range k, B.alpha h) + γ * (k : ℝ)))
          (∑ h ∈ Finset.range k,
            (B.kappa_seq h / blockCouplingSeq M B β H N h +
              B.delta_rem h (blockHj M B.L H (N - h)) (blockCouplingSeq M B β H N h)))
        have htri2 := abs_add_le (β - blockHj M B.L H N)
          ((∑ h ∈ Finset.range k, B.alpha h) + γ * (k : ℝ))
        have hsum_le : |blockCouplingSeq M B β H N k - blockHj M B.L H (N - k)| ≤
            γ + C₀ + 3 * B.CL / (2 * γ) * Real.log β := by
          rw [htele k hk]; linarith
        have h3 : γ + C₀ + 3 * B.CL / (2 * γ) * Real.log β ≤ Clog * Real.log β := by
          dsimp [Clog]
          nlinarith [hγ, hC₀, hlogβ_ge1]
        linarith
      have hH_le_Hk : H ≤ blockHj M B.L H (N - k) := by
        unfold blockHj
        have : 0 ≤ γ * ((N - k : ℕ) : ℝ) := by positivity
        linarith
      have hsmall : |blockCouplingSeq M B β H N k - blockHj M B.L H (N - k)| ≤
          blockHj M B.L H (N - k) / 2 := by
        linarith [herr, hClog_small]
      have habs := abs_le.mp hsmall
      exact ⟨herr, by linarith, by linarith⟩
  have hN_band := hband_and_err N le_rfl
  have hHN0 : blockHj M B.L H (N - N) = H := by simp [blockHj]
  rw [hHN0] at hN_band
  refine ⟨hH_ge_H0, hHN_le_β, fun k hk => (hband_and_err k hk).2, hN_band.1, ?_, ?_, ?_, ?_⟩
  · have hcG : 0 < M.cG := M.cG_pos
    have hpi : 0 < Real.pi := Real.pi_pos
    have hNlogL : (N : ℝ) * Real.log (B.L : ℝ) = (8 * Real.pi / M.cG) * (γ * (N : ℝ)) := by
      dsimp [γ]; unfold blockGamma; field_simp [ne_of_gt hcG, ne_of_gt hpi]
    have hlow : β - H - γ ≤ γ * (N : ℝ) := by
      have := mul_lt_mul_of_pos_left hN_gt hγ
      have hsimp : γ * ((β - H) / γ - 1) = β - H - γ := by field_simp [ne_of_gt hγ]
      linarith
    have hhigh : γ * (N : ℝ) ≤ β - H := by
      have := mul_le_mul_of_nonneg_left hN_le (le_of_lt hγ)
      have hsimp : γ * ((β - H) / γ) = β - H := mul_div_cancel₀ _ (ne_of_gt hγ)
      linarith
    have hmul_low := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 8 * Real.pi / M.cG)
    have hmul_high := mul_le_mul_of_nonneg_left hhigh (by positivity : 0 ≤ 8 * Real.pi / M.cG)
    have hγ_cancel : (8 * Real.pi / M.cG) * γ = Real.log (B.L : ℝ) := by
      dsimp [γ]; unfold blockGamma; field_simp [ne_of_gt hcG, ne_of_gt hpi]
    rw [hNlogL, abs_le]
    constructor <;> nlinarith
  · intro m _ hm_adm
    have hW0_eq :
        B.layerWeight (torusDim m B.L N) 0 (blockHj M B.L H N) (blockCouplingSeq M B β H N 0) =
        torusBoltzmannWeight M (torusDim m B.L N) β := by
      funext V
      unfold BlockClosureExternalInputs.layerWeight blockCouplingSeq
      exact B.initial_weight_eq (torusDim m B.L N) (terminalCutoff B.P (blockHj M B.L H N)) β V
    have hZ0_eq :
        ∫ V, B.layerWeight (torusDim m B.L N) 0 (blockHj M B.L H N) (blockCouplingSeq M B β H N 0) V
          ∂(M.productHaar (TorusSite (torusDim m B.L N))) =
        torusZ M (torusDim m B.L N) β := by
      rw [hW0_eq]; rfl
    have hZ0_pos :
        0 < ∫ V, B.layerWeight (torusDim m B.L N) 0 (blockHj M B.L H N) (blockCouplingSeq M B β H N 0) V
          ∂(M.productHaar (TorusSite (torusDim m B.L N))) := by
      rw [hZ0_eq]
      exact torusZ_pos_of_nonneg M (torusDim m B.L N) (le_of_lt hβ_pos)
    have hH1 : 1 ≤ H := le_trans (by linarith [B.hH0]) hH_ge_H0
    have hiter := iterated_pushforward_renewal B β H N (le_of_lt hβ_pos) hH_ge_H0
      (fun k hk => (hband_and_err k hk).2) m (torusDim_admittedAt B hH1 hHN_le_β hm_adm) N 0
      (zero_add N) hZ0_pos
    have hgibbs_eq : torusGibbsMeasure M (torusDim m B.L N) β =
        (M.productHaar (TorusSite (torusDim m B.L N))).withDensity
          (fun V => ENNReal.ofReal
            (B.layerWeight (torusDim m B.L N) 0 (blockHj M B.L H N) (blockCouplingSeq M B β H N 0) V /
              ∫ V, B.layerWeight (torusDim m B.L N) 0 (blockHj M B.L H N) (blockCouplingSeq M B β H N 0) V
                ∂(M.productHaar (TorusSite (torusDim m B.L N))))) := by
      unfold torusGibbsMeasure
      rw [hW0_eq]
      rfl
    rw [hgibbs_eq]
    exact hiter
  · intro m _ V
    have hb := terminalWeight_bounds_of_band B m N H (blockCouplingSeq M B β H N N)
      hH_ge_H0 hN_band.2.1 hN_band.2.2 V
    exact ⟨hb.1, hb.2.1⟩
  · intro m _ V hsmall
    have hb := terminalWeight_bounds_of_band B m N H (blockCouplingSeq M B β H N N)
      hH_ge_H0 hN_band.2.1 hN_band.2.2 V
    exact hb.2.2 hsmall

end PCMMassGap.Proofs
