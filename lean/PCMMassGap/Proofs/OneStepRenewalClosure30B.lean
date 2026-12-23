-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 One-Step Renewal Closure: Regular Error, KP `η`, Cover Renewal & Coupling-Band Induction

Proves five core one-step and multi-step closure theorems of `v1.tex §3`
(`915–930, 1085–1100, 1132–1154, 1244–1265, 1295–1305`, `[SharpO4 (5.29)–(5.30), (5.40)–(5.42)]`)
directly in Lean with ZERO extra axioms:

1. **Regular-Error `H_j^{-2.05}` One-Step Contraction & Raw-Hessian Extraction (`v1.tex:1244–1255`):**
   - `regular_error_one_step_closure_and_delta_bound`: choosing `L` first (`C_contr / L ≤ 1/4`)
     and then `H₀`, for all `H_j ≥ H₀` (`H_{j-1} = H_j - γ ≥ 8`), `b ∈ [H_j / 2, 2 H_j]`,
     `g = b^{-1/2}`:
     - `C_tail * g^{4.6} ≤ (1/4) H_j^{-2.05}`,
     - `(C_contr / L + o₁) H_j^{-2.05} + C_tail g^{4.6} ≤ (3/4) H_j^{-2.05} ≤ H_{j-1}^{-2.05}`,
     - `|Δ| ≤ C_hess * (terminalCutoff P H_{j-1})^{-2} * H_j^{-2.05} ⟹ |Δ| ≤ C_hess * H_j^{-1.05}`.
2. **Output-Seeded Component Cover Renewal (`v1.tex:1258–1265`):**
   - `output_seeded_cover_cap_renewal`: for `P ≥ 2`, `γ > 0`, `H_{j-1} ≥ 8`, `H_j = H_{j-1} + γ`,
     `exp(-p_j^{3/10}) ≤ exp(-p_{j-1}^{1/4})`.
3. **KP Primitive Small-Parameter Closure `C_L * M² * η < 1 / 4` (`v1.tex:1132–1154`):**
   - `kp_primitive_eta_closure`: combining regular letters (`C_reg g M^D p_j^D`), old regular
     errors (`C_old M^D H_j^{-2.05}`), compulsory components (`∑_{s ≥ 1} (C_comp M^D)^s exp(-c_comp p_j² s)`),
     and Gaussian failure tests (`C_fail M^D exp(-c_fail p_j² / M^D)`), choosing `P ≥ max 2 (2 D + 1)`
     and then `H₀` closes `C_L * M² * η < 1 / 4` for all `H_j ≥ H₀`.
4. **Protected Gaussian Score & Derivative-Loss Absorption (`v1.tex:1085–1100`):**
   - `protected_gaussian_score_absorption`: polynomial read-count and `g^{-k}` inverse-tangent
     derivative losses are absorbed by any `exp(-c_fail p_j² / M^D)` exceptional reserve on
     `H_j ≥ H₀` once `P ≥ max 2 (2 D + 1)`.
5. **Exact `N`-Step Coupling-Band & `O_L(log β)` Trajectory Closure (`v1.tex:915–930, 1295–1305`):**
   - `harmonic_sum_le_one_add_log`: elementary `∑_{j = 1}^n 1 / j ≤ 1 + log n`.
   - `coupling_band_preserved_along_trajectory`: from `|∑_{h < s} α_h + γ s| ≤ C_α`, `|κ_h| ≤ C_L`,
     and `|Δ(h, H_j, b)| ≤ C_L H_j^{-1.05}` on `[H_j/2, 2 H_j]`, proves by strong induction on
     `k ≤ N = ⌊(β - H) / γ⌋` (`H = √β`) that EVERY `b_k` stays inside `[H_{N-k}/2, 2 H_{N-k}]`
     with `|b_k - H_{N-k}| ≤ C_α + γ + (3 C_L / γ)(1 + log (β / γ + 1))`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Regular-Error `H_j^{-2.05}` Contraction & `|Δ| ≤ C_L H_j^{-1.05}` Extraction -/

/-- Exact one-step regular-error contraction and raw-Hessian extraction (`v1.tex:1244–1255`,
`[SharpO4 (5.40)–(5.42)]`):
1. Choosing `L ≥ L₀` gives `C_contr / L ≤ 1 / 4`;
2. Choosing `H₀ ≥ max 8 (γ + 8)` gives `C_tail * g^{4.6} ≤ (1 / 4) * H_j^{-2.05}` for every
   `H_j ≥ H₀`, `b ∈ [H_j / 2, 2 H_j]`, `g = b^{-1/2}`;
3. Consequently, for any `o₁ ≤ 1 / 4`, the renewed regular error satisfies
   `(C_contr / L + o₁) * H_j^{-2.05} + C_tail * g^{4.6} ≤ (3 / 4) * H_j^{-2.05} ≤ H_{j-1}^{-2.05}`;
4. Raw Hessian removal `(5.40)–(5.42)` yields
   `|Δ| ≤ C_hess * (terminalCutoff P H_{j-1})^{-2} * H_j^{-2.05} ⟹ |Δ| ≤ C_hess * H_j^{-1.05}`! -/
public theorem regular_error_one_step_closure_and_delta_bound
    {C_contr C_tail C_hess γ P : ℝ}
    (_hCc : 0 ≤ C_contr) (hCt : 0 ≤ C_tail) (hCh : 0 ≤ C_hess) (hγ : 0 < γ) (hP : 2 ≤ P) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
      ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧
        ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
          let Hprev : ℝ := H_j - γ
          let g : ℝ := b ^ (-(1 / 2 : ℝ))
          C_contr / (L : ℝ) ≤ 1 / 4 ∧
          C_tail * g ^ (4.6 : ℝ) ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) ∧
          (C_contr / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
            Hprev ^ (-(2.05 : ℝ)) ∧
          ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
            |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ)) := by
  let L₀ : ℕ := max 2 (Nat.ceil (4 * C_contr) + 1)
  refine ⟨L₀, le_max_left _ _, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 2 ≤ L := le_trans (le_max_left _ _) hL; exact_mod_cast (by omega : 0 < L)
  have hL_contr : C_contr / (L : ℝ) ≤ 1 / 4 := by
    have h1 : 4 * C_contr ≤ (L : ℝ) := by
      have hc : 4 * C_contr ≤ (Nat.ceil (4 * C_contr) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (4 * C_contr) ≤ L :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right _ _)) hL
      have hcast : (Nat.ceil (4 * C_contr) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hL_pos]; linarith
  -- Want `C_tail * (2 ^ (2.3)) * H_j ^ (-0.25) ≤ 1 / 4`, i.e., `(4 * C_tail * 2^2.3)^4 ≤ H_j`!
  let K_tail : ℝ := (4 * C_tail * (2 : ℝ) ^ (2.3 : ℝ) + 1) ^ 4
  let H₀ : ℝ := max (max 8 (γ + 8)) K_tail
  refine ⟨H₀, le_max_left _ _, fun H_j b o₁ hHj hb_lo _hb_hi ho₁ => ?_⟩
  intro Hprev g
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hHj
  have hHj_pos : 0 < H_j := by linarith
  have hHprev_ge8 : 8 ≤ Hprev := by
    have h1 : γ + 8 ≤ H_j := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hHj
    dsimp only [Hprev]; linarith
  have hHprev_pos : 0 < Hprev := by linarith
  have hb_pos : 0 < b := by linarith
  -- Step 1: `g ^ 4.6 = b ^ (-2.3) ≤ (H_j / 2) ^ (-2.3) = 2 ^ 2.3 * H_j ^ (-2.3)`
  have hg46 : g ^ (4.6 : ℝ) ≤ (2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(2.3 : ℝ)) := by
    have h1 : g ^ (4.6 : ℝ) = b ^ (-(2.3 : ℝ)) := by
      dsimp only [g]
      rw [← Real.rpow_mul hb_pos.le]; congr 1; norm_num
    have h2 : b ^ (-(2.3 : ℝ)) ≤ (H_j / 2) ^ (-(2.3 : ℝ)) := by
      rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hb_lo (by norm_num))
    have h3 : (H_j / 2) ^ (-(2.3 : ℝ)) = (2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(2.3 : ℝ)) := by
      rw [Real.div_rpow hHj_pos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    linarith
  have hH_quarter : 4 * C_tail * (2 : ℝ) ^ (2.3 : ℝ) ≤ H_j ^ (0.25 : ℝ) := by
    have hK_le : K_tail ≤ H_j := le_trans (le_max_right _ _) hHj
    have h1 : 4 * C_tail * (2 : ℝ) ^ (2.3 : ℝ) + 1 ≤ H_j ^ (0.25 : ℝ) := by
      have hnn : 0 ≤ 4 * C_tail * (2 : ℝ) ^ (2.3 : ℝ) + 1 := by positivity
      have hrp := Real.rpow_le_rpow (by dsimp only [K_tail]; positivity) hK_le (by norm_num : (0 : ℝ) ≤ 0.25)
      dsimp only [K_tail] at hrp
      rw [← Real.rpow_natCast (4 * C_tail * (2 : ℝ) ^ (2.3 : ℝ) + 1) 4,
          ← Real.rpow_mul hnn, show ((4 : ℕ) : ℝ) * (0.25 : ℝ) = 1 by norm_num, Real.rpow_one] at hrp
      exact hrp
    linarith
  have htail : C_tail * g ^ (4.6 : ℝ) ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) := by
    have h1 : C_tail * g ^ (4.6 : ℝ) ≤ C_tail * ((2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(2.3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hg46 hCt
    have hsplit : H_j ^ (-(2.3 : ℝ)) = H_j ^ (-(0.25 : ℝ)) * H_j ^ (-(2.05 : ℝ)) := by
      rw [← Real.rpow_add hHj_pos]; congr 1; norm_num
    have hinv_le : C_tail * (2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(0.25 : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg hHj_pos.le, ← div_eq_mul_inv,
          div_le_iff₀ (Real.rpow_pos_of_pos hHj_pos _)]
      linarith
    have h2 : C_tail * ((2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(2.3 : ℝ))) =
        (C_tail * (2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(0.25 : ℝ))) * H_j ^ (-(2.05 : ℝ)) := by
      rw [hsplit]; ring
    calc C_tail * g ^ (4.6 : ℝ)
        ≤ (C_tail * (2 : ℝ) ^ (2.3 : ℝ) * H_j ^ (-(0.25 : ℝ))) * H_j ^ (-(2.05 : ℝ)) := by linarith
      _ ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) :=
          mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg hHj_pos.le _)
  -- Step 2: `(C_contr / L + o₁) H_j^{-2.05} + C_tail g^{4.6} ≤ (3/4) H_j^{-2.05} ≤ Hprev^{-2.05}`
  have hmono_H : H_j ^ (-(2.05 : ℝ)) ≤ Hprev ^ (-(2.05 : ℝ)) := by
    rw [Real.rpow_neg hHj_pos.le, Real.rpow_neg hHprev_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hHprev_pos _)
      (Real.rpow_le_rpow hHprev_pos.le (by dsimp only [Hprev]; linarith) (by norm_num))
  have hrenew : (C_contr / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
      Hprev ^ (-(2.05 : ℝ)) := by
    have hsum : C_contr / (L : ℝ) + o₁ ≤ 1 / 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hHj_pos.le (-(2.05 : ℝ)))
    have hpos_H := Real.rpow_nonneg hHj_pos.le (-(2.05 : ℝ))
    linarith
  refine ⟨hL_contr, htail, hrenew, fun Δ hΔ => ?_⟩
  -- Step 3: `(terminalCutoff P Hprev)^(-2) = Hprev * (log Hprev)^(-2 P) ≤ Hprev ≤ H_j`!
  have hlog_ge2 : 2 ≤ Real.log Hprev := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have h1 := Real.log_le_log (Real.exp_pos 2) (hexp2.trans hHprev_ge8)
    rwa [Real.log_exp] at h1
  have hp_ge1 : 1 ≤ (Real.log Hprev) ^ P := Real.one_le_rpow (by linarith) (by linarith)
  have ht_inv2 : (terminalCutoff P Hprev) ^ (-(2 : ℝ)) ≤ H_j := by
    unfold terminalCutoff
    rw [Real.mul_rpow (Real.rpow_nonneg hHprev_pos.le _) (by linarith),
        ← Real.rpow_mul hHprev_pos.le,
        show (-(1 / 2 : ℝ)) * -(2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hp_inv : ((Real.log Hprev) ^ P) ^ (-(2 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp_ge1 (by norm_num))
    calc Hprev * ((Real.log Hprev) ^ P) ^ (-(2 : ℝ))
        ≤ Hprev * 1 := mul_le_mul_of_nonneg_left hp_inv hHprev_pos.le
      _ = Hprev := mul_one Hprev
      _ ≤ H_j := by dsimp only [Hprev]; linarith
  have hHj_comb : H_j * H_j ^ (-(2.05 : ℝ)) = H_j ^ (-(1.05 : ℝ)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one H_j]
    rw [← Real.rpow_add hHj_pos]; congr 1; norm_num
  calc |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) := hΔ
    _ ≤ C_hess * H_j * H_j ^ (-(2.05 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv2 hCh)
          (Real.rpow_nonneg hHj_pos.le _)
    _ = C_hess * (H_j * H_j ^ (-(2.05 : ℝ))) := by ring
    _ = C_hess * H_j ^ (-(1.05 : ℝ)) := by rw [hHj_comb]

/-! ### 2. Output-Seeded Component Cover Renewal (`v1.tex:1258–1265`) -/

/-- Exact output-seeded component covering-cap renewal (`v1.tex:1264–1265`):
for `P ≥ 2`, `γ > 0`, `Hprev ≥ 8`, `H_j = Hprev + γ`, any output-seeded component retaining
`exp(-p_j^{3/10})` satisfies the next-scale covering cap `≤ exp(-p_{j-1}^{1/4})`! -/
public theorem output_seeded_cover_cap_renewal {P γ Hprev : ℝ}
    (hP : 2 ≤ P) (hγ : 0 < γ) (hHprev : 8 ≤ Hprev) :
    let H_j := Hprev + γ
    let p_prev := (Real.log Hprev) ^ P
    let p_j := (Real.log H_j) ^ P
    Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(p_prev ^ (1 / 4 : ℝ))) := by
  intro H_j p_prev p_j
  have hHprev_pos : 0 < Hprev := by linarith
  have hlog_ge2 : 2 ≤ Real.log Hprev := by
    have hexp2 : Real.exp 2 ≤ 8 := by
      have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    have h1 := Real.log_le_log (Real.exp_pos 2) (hexp2.trans hHprev)
    rwa [Real.log_exp] at h1
  have hlog_le : Real.log Hprev ≤ Real.log H_j :=
    Real.log_le_log hHprev_pos (by dsimp only [H_j]; linarith)
  have hp_ge1 : 1 ≤ p_prev := Real.one_le_rpow (by linarith) (by linarith)
  have hp_le : p_prev ≤ p_j :=
    Real.rpow_le_rpow (by linarith) hlog_le (by linarith)
  have hpow : p_prev ^ (1 / 4 : ℝ) ≤ p_j ^ (3 / 10 : ℝ) :=
    (Real.rpow_le_rpow (by linarith) hp_le (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  exact Real.exp_le_exp.mpr (by linarith)

/-! ### 3. KP Primitive Small-Parameter Closure `C_L * M² * η < 1 / 4` & Protected Gaussian Absorption -/

/-- Auxiliary polynomial-vs-exponential decay: for any `c > 0`, `C ≥ 0`, `K : ℕ`, `ε > 0`, there
exists `u₀ ≥ 2` such that for all `u ≥ u₀`, `C * u^K * exp(-c * u) ≤ ε`. -/
public lemma poly_exp_decay_single {c C ε : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hε : 0 < ε) (K : ℕ) :
    ∃ u₀ : ℝ, 2 ≤ u₀ ∧ ∀ u : ℝ, u₀ ≤ u → C * u ^ K * Real.exp (-c * u) ≤ ε := by
  let N : ℕ := K + 1
  have hfac_pos : (0 : ℝ) < (Nat.factorial N : ℝ) := by exact_mod_cast Nat.factorial_pos N
  let A : ℝ := C * (Nat.factorial N : ℝ) / (c ^ N * ε)
  refine ⟨max 2 (A + 1), le_max_left _ _, fun u hu => ?_⟩
  have hu_ge2 : 2 ≤ u := le_trans (le_max_left _ _) hu
  have hu_pos : 0 < u := by linarith
  have hu_A : A ≤ u := by linarith [le_max_right (2 : ℝ) (A + 1)]
  have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le hu_pos.le) (N + 1)
  have hsingle : (c * u) ^ N / (Nat.factorial N : ℝ) ≤ Real.exp (c * u) :=
    (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (by positivity) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self N))).trans hsum
  have hexp_inv : Real.exp (-c * u) ≤ (Nat.factorial N : ℝ) / (c * u) ^ N := by
    rw [show -c * u = -(c * u) by ring, Real.exp_neg, le_div_iff₀ (pow_pos (by positivity) N)]
    have h1 : (c * u) ^ N ≤ (Nat.factorial N : ℝ) * Real.exp (c * u) := by
      rw [mul_comm (Nat.factorial N : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hsingle
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (Real.exp_pos (c * u)).le)
    have hcancel : (Real.exp (c * u))⁻¹ * ((Nat.factorial N : ℝ) * Real.exp (c * u)) =
        (Nat.factorial N : ℝ) := by field_simp [(Real.exp_pos (c * u)).ne']
    linarith
  calc C * u ^ K * Real.exp (-c * u)
      ≤ C * u ^ K * ((Nat.factorial N : ℝ) / (c * u) ^ N) :=
        mul_le_mul_of_nonneg_left hexp_inv (by positivity)
    _ = (C * (Nat.factorial N : ℝ) / c ^ N) / u := by
        rw [mul_pow, show u ^ N = u ^ K * u by dsimp only [N]; rw [pow_succ]]
        have hcne : c ^ N ≠ 0 := (pow_pos hc N).ne'
        have hune : u ≠ 0 := hu_pos.ne'
        have huKne : u ^ K ≠ 0 := (pow_pos hu_pos K).ne'
        field_simp [hcne, hune, huKne]
    _ ≤ ε := by
        rw [div_le_iff₀ hu_pos]
        have hAeq : C * (Nat.factorial N : ℝ) / c ^ N = A * ε := by
          dsimp only [A]; field_simp [(pow_pos hc N).ne', hε.ne']
        rw [hAeq, mul_comm ε u]
        exact mul_le_mul_of_nonneg_right hu_A hε.le

/-- Exact KP primitive small-parameter closure `C_L * M² * η < 1 / 4` (`v1.tex:1132–1154`,
`[SharpO4 (5.29)–(5.30)]`):
with `P := max 2 (2 * D + 1)` so `p_j² / M^D ≥ 2^{-D} (log H_j)^{2 D + 2} ≥ 2^{-D} (log H_j)²`,
for sufficiently large `H₀ ≥ 8`, ALL FOUR primitive majorants sum to `η` satisfying
`C_L * M² * η < 1 / 4` for every `H_j ≥ H₀` and `b ∈ [H_j / 2, 2 H_j]`:
1. Regular letters: `C_reg * g * M^D * p_j^D`,
2. Old regular errors: `C_old * M^D * H_j^{-2.05}`,
3. Compulsory components: `∑' s : ℕ, (C_comp * M^D)^{s + 1} * exp(-c_comp * p_j² * (s + 1))`,
4. Gaussian failure test: `C_fail * M^D * exp(-c_fail * p_j² / M^D)`! -/
public theorem kp_primitive_eta_closure
    {C_L C_reg C_old C_comp c_comp C_fail c_fail : ℝ}
    (hCL : 0 < C_L) (hCreg : 0 ≤ C_reg) (hCold : 0 ≤ C_old) (hCcomp : 0 ≤ C_comp)
    (hccomp : 0 < c_comp) (hCfail : 0 ≤ C_fail) (hcfail : 0 < c_fail) (D : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧
      ∀ H_j b : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b →
        let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        let η_reg : ℝ := C_reg * g * M ^ D * p_j ^ D
        let η_old : ℝ := C_old * M ^ D * H_j ^ (-(2.05 : ℝ))
        let compTerm : ℕ → ℝ := fun s =>
          (C_comp * M ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
        let η_fail : ℝ := C_fail * M ^ D * Real.exp (-c_fail * p_j ^ 2 / M ^ D)
        Summable compTerm ∧
        C_L * M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail) < 1 / 4 := by
  intro P
  have hP2 : 2 ≤ P := le_max_left _ _
  have hPD : ((2 * D + 1 : ℕ) : ℝ) ≤ P := le_max_right _ _
  let K_P : ℕ := Nat.ceil P
  let ε₀ : ℝ := 1 / (32 * C_L)
  have hε₀ : 0 < ε₀ := by positivity
  -- Term 1 (`M^2 * η_reg ≤ C_reg * √2 * 2^(D+2) * u^(2 D + 4 + D * K_P) * exp(-u / 2)`)
  obtain ⟨u₁, hu₁, h1⟩ := poly_exp_decay_single (c := 1 / 2)
    (C := C_reg * Real.sqrt 2 * (2 : ℝ) ^ (D + 2)) (ε := ε₀) (by norm_num) (by positivity) hε₀
    (2 * D + 4 + D * K_P)
  -- Term 2 (`M^2 * η_old ≤ C_old * 2^(D+2) * u^(2 D + 4) * exp(-2.05 u)`)
  obtain ⟨u₂, hu₂, h2⟩ := poly_exp_decay_single (c := 2.05)
    (C := C_old * (2 : ℝ) ^ (D + 2)) (ε := ε₀) (by norm_num) (by positivity) hε₀ (2 * D + 4)
  -- Term 3 (`(C_comp * 2^D * u^(2 D)) * exp(-c_comp * u) ≤ min (1/2) (ε₀ / (8 * u^4))`)
  obtain ⟨u₃a, hu₃a, h3a⟩ := poly_exp_decay_single (c := c_comp)
    (C := C_comp * (2 : ℝ) ^ D) (ε := 1 / 2) hccomp (by positivity) (by norm_num) (2 * D)
  obtain ⟨u₃b, hu₃b, h3b⟩ := poly_exp_decay_single (c := c_comp)
    (C := 2 * C_comp * (2 : ℝ) ^ (D + 2)) (ε := ε₀) hccomp (by positivity) hε₀ (2 * D + 4)
  -- Term 4 (`M^2 * η_fail ≤ C_fail * 2^(D+2) * u^(2 D + 4) * exp(-(c_fail / 2^D) * u)`)
  have hcf2 : 0 < c_fail / (2 : ℝ) ^ D := by positivity
  obtain ⟨u₄, hu₄, h4⟩ := poly_exp_decay_single (c := c_fail / (2 : ℝ) ^ D)
    (C := C_fail * (2 : ℝ) ^ (D + 2)) (ε := ε₀) hcf2 (by positivity) hε₀ (2 * D + 4)
  let u₀ : ℝ := max (max u₁ u₂) (max (max u₃a u₃b) u₄)
  refine ⟨max 8 (Real.exp u₀), le_max_left _ _, fun H_j b hHj hb_lo => ?_⟩
  intro M p_j g η_reg η_old compTerm η_fail
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj_pos : 0 < H_j := by linarith
  have hb_pos : 0 < b := by linarith
  let u : ℝ := Real.log H_j
  have hu_ge : u₀ ≤ u := by
    have h1' : Real.exp u₀ ≤ H_j := le_trans (le_max_right _ _) hHj
    have h2' := Real.log_le_log (Real.exp_pos u₀) h1'
    rwa [Real.log_exp] at h2'
  have hu1 : u₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu_ge
  have hu2 : u₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu_ge
  have hu3a : u₃a ≤ u := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hu_ge
  have hu3b : u₃b ≤ u := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hu_ge
  have hu4 : u₄ ≤ u := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hu_ge)
  have hu_ge2 : 2 ≤ u := le_trans hu₁ hu1
  have hu_pos : 0 < u := by linarith
  have hHj_eq : H_j = Real.exp u := (Real.exp_log hHj_pos).symm
  have hM_le : M ≤ 2 * u ^ 2 := by
    dsimp only [M]; have := (Nat.ceil_lt_add_one (sq_nonneg u)).le; nlinarith
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]
    have : 1 ≤ u ^ 2 := by nlinarith
    exact this.trans (Nat.le_ceil _)
  have hM_nn : 0 ≤ M := by linarith
  have hMD_le : M ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
    calc M ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ hM_nn hM_le D
      _ = (2 : ℝ) ^ D * (u ^ 2) ^ D := mul_pow _ _ _
      _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [← pow_mul]
  have hM2_le : M ^ 2 ≤ 4 * u ^ 4 := by
    calc M ^ 2 ≤ (2 * u ^ 2) ^ 2 := pow_le_pow_left₀ hM_nn hM_le 2
      _ = 4 * u ^ 4 := by ring
  have hMD2_le : M ^ 2 * M ^ D ≤ (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4) := by
    calc M ^ 2 * M ^ D ≤ (4 * u ^ 4) * ((2 : ℝ) ^ D * u ^ (2 * D)) :=
          mul_le_mul hM2_le hMD_le (pow_nonneg hM_nn D) (by positivity)
      _ = (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4) := by
          rw [pow_add (2 : ℝ) D 2, pow_add u (2 * D) 4]; norm_num; ring
  -- Bound `p_j ≤ u ^ K_P` and `p_j ^ 2 ≥ u ^ (4 D + 2)`
  have hpj_le : p_j ≤ u ^ K_P := by
    dsimp only [p_j, K_P]
    calc u ^ P ≤ u ^ ((Nat.ceil P : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil P)
      _ = u ^ (Nat.ceil P) := Real.rpow_natCast u _
  have hpj2_ge : u ^ (4 * D + 2) ≤ p_j ^ 2 := by
    dsimp only [p_j]
    rw [← Real.rpow_natCast (u ^ P) 2, ← Real.rpow_mul (by linarith)]
    calc u ^ (4 * D + 2) = u ^ ((4 * D + 2 : ℕ) : ℝ) := (Real.rpow_natCast u _).symm
      _ ≤ u ^ (P * (2 : ℕ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          push_cast at hPD ⊢; linarith
  have hpj2_ge_u : u ≤ p_j ^ 2 :=
    (le_self_pow₀ (by linarith) (by omega : 4 * D + 2 ≠ 0)).trans hpj2_ge
  -- Bound 1: `M^2 * η_reg ≤ ε₀`
  have hT1 : M ^ 2 * η_reg ≤ ε₀ := by
    have hg_le : g ≤ Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
      dsimp only [g]
      have h1' : b ^ (-(1 / 2 : ℝ)) ≤ (H_j / 2) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hb_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hb_lo (by norm_num))
      have h2' : (H_j / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * u) := by
        rw [Real.div_rpow hHj_pos.le (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm,
            ← Real.sqrt_eq_rpow, hHj_eq, ← Real.exp_mul]
        congr 2; ring
      linarith
    have hpjD_le : p_j ^ D ≤ u ^ (D * K_P) := by
      calc p_j ^ D ≤ (u ^ K_P) ^ D := pow_le_pow_left₀ (Real.rpow_nonneg hu_pos.le _) hpj_le D
        _ = u ^ (D * K_P) := by rw [← pow_mul, mul_comm]
    calc M ^ 2 * η_reg
        = C_reg * g * (M ^ 2 * M ^ D) * p_j ^ D := by dsimp only [η_reg]; ring
      _ ≤ C_reg * (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * u)) *
            ((2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4)) * u ^ (D * K_P) := by
          have hA : C_reg * g ≤ C_reg * (Real.sqrt 2 * Real.exp (-(1 / 2 : ℝ) * u)) :=
            mul_le_mul_of_nonneg_left hg_le hCreg
          have hB := mul_le_mul hA hMD2_le (by positivity) (by positivity)
          exact mul_le_mul hB hpjD_le (by positivity) (by positivity)
      _ = C_reg * Real.sqrt 2 * (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4 + D * K_P) *
            Real.exp (-(1 / 2 : ℝ) * u) := by rw [pow_add]; ring
      _ ≤ ε₀ := h1 u hu1
  -- Bound 2: `M^2 * η_old ≤ ε₀`
  have hT2 : M ^ 2 * η_old ≤ ε₀ := by
    have hH205 : H_j ^ (-(2.05 : ℝ)) = Real.exp (-(2.05 : ℝ) * u) := by
      rw [hHj_eq, ← Real.exp_mul]; congr 1; ring
    calc M ^ 2 * η_old = C_old * (M ^ 2 * M ^ D) * Real.exp (-(2.05 : ℝ) * u) := by
          dsimp only [η_old]; rw [hH205]; ring
      _ ≤ C_old * ((2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4)) * Real.exp (-(2.05 : ℝ) * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMD2_le hCold) (Real.exp_pos _).le
      _ = C_old * (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4) * Real.exp (-(2.05 : ℝ) * u) := by ring
      _ ≤ ε₀ := h2 u hu2
  -- Bound 3: `compTerm` is `Summable` and `M^2 * ∑' s, compTerm s ≤ ε₀`
  let q_comp : ℝ := C_comp * M ^ D * Real.exp (-c_comp * p_j ^ 2)
  have hq_nn : 0 ≤ q_comp := by positivity
  have hq_le_half : q_comp ≤ 1 / 2 := by
    have hexp : Real.exp (-c_comp * p_j ^ 2) ≤ Real.exp (-c_comp * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc q_comp ≤ (C_comp * ((2 : ℝ) ^ D * u ^ (2 * D))) * Real.exp (-c_comp * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMD_le hCcomp) hexp (Real.exp_pos _).le (by positivity)
      _ = C_comp * (2 : ℝ) ^ D * u ^ (2 * D) * Real.exp (-c_comp * u) := by ring
      _ ≤ 1 / 2 := h3a u hu3a
  have hcomp_eq : ∀ s : ℕ, compTerm s = q_comp * q_comp ^ s := fun s => by
    dsimp only [compTerm, q_comp]
    rw [← pow_succ', mul_pow (C_comp * M ^ D), ← Real.exp_nat_mul]
    congr 2; ring
  have hcomp_le : ∀ s : ℕ, compTerm s ≤ q_comp * (1 / 2 : ℝ) ^ s := fun s => by
    rw [hcomp_eq s]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_nn hq_le_half s) hq_nn
  have hgeom_sum : Summable (fun s : ℕ => q_comp * (1 / 2 : ℝ) ^ s) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left q_comp
  have hcomp_sum : Summable compTerm :=
    Summable.of_nonneg_of_le (fun s => by dsimp only [compTerm]; positivity) hcomp_le hgeom_sum
  have hT3 : M ^ 2 * (∑' s : ℕ, compTerm s) ≤ ε₀ := by
    have htsum_le : ∑' s : ℕ, compTerm s ≤ 2 * q_comp := by
      have hle := hcomp_sum.tsum_le_tsum hcomp_le hgeom_sum
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
      linarith
    have hexp : Real.exp (-c_comp * p_j ^ 2) ≤ Real.exp (-c_comp * u) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc M ^ 2 * (∑' s : ℕ, compTerm s)
        ≤ M ^ 2 * (2 * q_comp) := mul_le_mul_of_nonneg_left htsum_le (sq_nonneg M)
      _ = 2 * C_comp * (M ^ 2 * M ^ D) * Real.exp (-c_comp * p_j ^ 2) := by dsimp only [q_comp]; ring
      _ ≤ 2 * C_comp * ((2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4)) * Real.exp (-c_comp * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMD2_le (by positivity)) hexp
            (Real.exp_pos _).le (by positivity)
      _ = 2 * C_comp * (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4) * Real.exp (-c_comp * u) := by ring
      _ ≤ ε₀ := h3b u hu3b
  -- Bound 4: `M^2 * η_fail ≤ ε₀`
  have hT4 : M ^ 2 * η_fail ≤ ε₀ := by
    have hratio : (1 / (2 : ℝ) ^ D) * u ≤ p_j ^ 2 / M ^ D := by
      have hMD_pos : 0 < M ^ D := pow_pos (by linarith) D
      rw [le_div_iff₀ hMD_pos]
      have hu_pow : u * u ^ (2 * D) ≤ u ^ (4 * D + 2) := by
        rw [show u * u ^ (2 * D) = u ^ (2 * D + 1) by rw [pow_succ, mul_comm]]
        exact pow_le_pow_right₀ (by linarith) (by omega)
      calc (1 / (2 : ℝ) ^ D) * u * M ^ D
          ≤ (1 / (2 : ℝ) ^ D) * u * ((2 : ℝ) ^ D * u ^ (2 * D)) :=
            mul_le_mul_of_nonneg_left hMD_le (by positivity)
        _ = u * u ^ (2 * D) := by field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) D).ne']
        _ ≤ u ^ (4 * D + 2) := hu_pow
        _ ≤ p_j ^ 2 := hpj2_ge
    have hexp : Real.exp (-c_fail * p_j ^ 2 / M ^ D) ≤ Real.exp (-(c_fail / (2 : ℝ) ^ D) * u) := by
      apply Real.exp_le_exp.mpr
      have h1 : (c_fail / (2 : ℝ) ^ D) * u ≤ c_fail * (p_j ^ 2 / M ^ D) := by
        have hmul := mul_le_mul_of_nonneg_left hratio hcfail.le
        have hrew : c_fail * (1 / (2 : ℝ) ^ D * u) = (c_fail / (2 : ℝ) ^ D) * u := by ring
        linarith
      rw [show -c_fail * p_j ^ 2 / M ^ D = -(c_fail * (p_j ^ 2 / M ^ D)) by ring]
      linarith
    calc M ^ 2 * η_fail = C_fail * (M ^ 2 * M ^ D) * Real.exp (-c_fail * p_j ^ 2 / M ^ D) := by
          dsimp only [η_fail]; ring
      _ ≤ C_fail * ((2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4)) * Real.exp (-(c_fail / (2 : ℝ) ^ D) * u) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMD2_le hCfail) hexp (Real.exp_pos _).le (by positivity)
      _ = C_fail * (2 : ℝ) ^ (D + 2) * u ^ (2 * D + 4) * Real.exp (-(c_fail / (2 : ℝ) ^ D) * u) := by ring
      _ ≤ ε₀ := h4 u hu4
  refine ⟨hcomp_sum, ?_⟩
  have hsum4 : M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail) ≤ 4 * ε₀ := by linarith
  have hmul : C_L * (M ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail)) ≤ C_L * (4 * ε₀) :=
    mul_le_mul_of_nonneg_left hsum4 hCL.le
  have hval : C_L * (4 * ε₀) = 1 / 8 := by dsimp only [ε₀]; field_simp [hCL.ne']; norm_num
  linarith

/-! ### 4. Protected Gaussian Score & Derivative-Loss Absorption (`v1.tex:1085–1100`) -/

/-- Protected Gaussian integration-by-parts score bound and derivative-loss absorption
(`v1.tex:1085–1100`): for any fixed derivative order `k_der : ℕ`, polynomial read-count loss
`(I_card)^k_der`, and inverse-tangent cost `g^{-k_der}` (`g = b^{-1/2}`, `b ≥ H_j / 2`),
choosing `P = max 2 (2 D + 1)` ensures `p_j² / M^D ≥ 2^{-D} (log H_j)²` beats ANY polynomial
power of `H_j` and `log H_j`, so `C_prot * (M^D)^k_der * g^{-k_der} * exp(-c_fail p_j² / M^D) ≤ 1`
(and in fact `≤ exp(-(c_fail / 2) p_j² / M^D)`) for all `H_j ≥ H₀`! -/
public theorem protected_gaussian_score_absorption
    {C_prot c_fail : ℝ} (hCp : 0 ≤ C_prot) (hcf : 0 < c_fail) (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧
      ∀ H_j b : ℝ, H₀ ≤ H_j → b ≤ 2 * H_j → 0 < b →
        let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) * Real.exp (-c_fail * p_j ^ 2 / M ^ D) ≤
          Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := by
  intro P
  have hPD : ((2 * D + 1 : ℕ) : ℝ) ≤ P := le_max_right _ _
  -- Since `g^(-k) = b^(k/2) ≤ (2 H_j)^(k/2) = 2^(k/2) exp((k/2) u)` while
  -- `(c_fail / 2) p_j^2 / M^D ≥ (c_fail / (2 * 2^D)) * u^2`, quadratic `u^2` beats linear `(k/2) u`!
  let c_quad : ℝ := c_fail / (2 * (2 : ℝ) ^ D)
  have hcq : 0 < c_quad := by positivity
  -- Choose `u₀` so `c_quad * u ≥ (k_der : ℝ) / 2 + 1` (then `c_quad * u^2 - (k_der/2) u ≥ u`),
  -- AND `C_prot * 2^(D * k_der) * 2^(k_der / 2) * u^(2 * D * k_der) * exp(-u) ≤ 1`!
  obtain ⟨u₁, hu₁, h1⟩ := poly_exp_decay_single (c := 1)
    (C := C_prot * (2 : ℝ) ^ (D * k_der) * (2 : ℝ) ^ ((k_der : ℝ) / 2)) (ε := 1)
    zero_lt_one (by positivity) zero_lt_one (2 * D * k_der)
  let u₂ : ℝ := ((k_der : ℝ) / 2 + 1) / c_quad + 2
  refine ⟨max 8 (Real.exp (max u₁ u₂)), le_max_left _ _, fun H_j b hHj hb_hi hb_pos => ?_⟩
  intro M p_j g
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_max_left _ _) hHj
  have hHj_pos : 0 < H_j := by linarith
  let u : ℝ := Real.log H_j
  have hu_ge : max u₁ u₂ ≤ u := by
    have h1' : Real.exp (max u₁ u₂) ≤ H_j := le_trans (le_max_right _ _) hHj
    have h2' := Real.log_le_log (Real.exp_pos _) h1'
    rwa [Real.log_exp] at h2'
  have hu1 : u₁ ≤ u := le_trans (le_max_left _ _) hu_ge
  have hu2 : u₂ ≤ u := le_trans (le_max_right _ _) hu_ge
  have hu_ge2 : 2 ≤ u := le_trans hu₁ hu1
  have hu_pos : 0 < u := by linarith
  have hHj_eq : H_j = Real.exp u := (Real.exp_log hHj_pos).symm
  have hM_le : M ≤ 2 * u ^ 2 := by
    dsimp only [M]; have := (Nat.ceil_lt_add_one (sq_nonneg u)).le; nlinarith
  have hM_ge1 : 1 ≤ M := by
    dsimp only [M]; exact (by nlinarith : (1 : ℝ) ≤ u ^ 2).trans (Nat.le_ceil _)
  have hMD_le : M ^ D ≤ (2 : ℝ) ^ D * u ^ (2 * D) := by
    calc M ^ D ≤ (2 * u ^ 2) ^ D := pow_le_pow_left₀ (by linarith) hM_le D
      _ = (2 : ℝ) ^ D * u ^ (2 * D) := by rw [mul_pow, ← pow_mul]
  have hMDk_le : (M ^ D) ^ k_der ≤ (2 : ℝ) ^ (D * k_der) * u ^ (2 * D * k_der) := by
    calc (M ^ D) ^ k_der ≤ ((2 : ℝ) ^ D * u ^ (2 * D)) ^ k_der :=
          pow_le_pow_left₀ (by positivity) hMD_le k_der
      _ = (2 : ℝ) ^ (D * k_der) * u ^ (2 * D * k_der) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hgk_le : g ^ (-(k_der : ℝ)) ≤ (2 : ℝ) ^ ((k_der : ℝ) / 2) * Real.exp (((k_der : ℝ) / 2) * u) := by
    have h1' : g ^ (-(k_der : ℝ)) = b ^ ((k_der : ℝ) / 2) := by
      dsimp only [g]
      rw [← Real.rpow_mul hb_pos.le]; congr 1; ring
    rw [h1']
    calc b ^ ((k_der : ℝ) / 2) ≤ (2 * H_j) ^ ((k_der : ℝ) / 2) :=
          Real.rpow_le_rpow hb_pos.le hb_hi (by positivity)
      _ = (2 : ℝ) ^ ((k_der : ℝ) / 2) * H_j ^ ((k_der : ℝ) / 2) :=
          Real.mul_rpow (by norm_num) hHj_pos.le
      _ = (2 : ℝ) ^ ((k_der : ℝ) / 2) * Real.exp (((k_der : ℝ) / 2) * u) := by
          rw [hHj_eq, ← Real.exp_mul, mul_comm u]
  -- Lower bound `(c_fail / 2) * p_j^2 / M^D ≥ c_quad * u^2 ≥ ((k_der / 2) + 1) * u`
  have hpj2_ge : u ^ (4 * D + 2) ≤ p_j ^ 2 := by
    dsimp only [p_j]
    rw [← Real.rpow_natCast (u ^ P) 2, ← Real.rpow_mul (by linarith)]
    calc u ^ (4 * D + 2) = u ^ ((4 * D + 2 : ℕ) : ℝ) := (Real.rpow_natCast u _).symm
      _ ≤ u ^ (P * (2 : ℕ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
          push_cast at hPD ⊢; linarith
  have hratio : u ^ 2 / (2 : ℝ) ^ D ≤ p_j ^ 2 / M ^ D := by
    have hMD_pos : 0 < M ^ D := pow_pos (by linarith) D
    rw [le_div_iff₀ hMD_pos]
    have hu_pow : u ^ 2 * u ^ (2 * D) ≤ u ^ (4 * D + 2) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
    calc u ^ 2 / (2 : ℝ) ^ D * M ^ D
        ≤ u ^ 2 / (2 : ℝ) ^ D * ((2 : ℝ) ^ D * u ^ (2 * D)) :=
          mul_le_mul_of_nonneg_left hMD_le (by positivity)
      _ = u ^ 2 * u ^ (2 * D) := by field_simp [(pow_pos (by norm_num : (0 : ℝ) < 2) D).ne']
      _ ≤ u ^ (4 * D + 2) := hu_pow
      _ ≤ p_j ^ 2 := hpj2_ge
  have hquad_ge : ((k_der : ℝ) / 2 + 1) * u ≤ (c_fail / 2) * p_j ^ 2 / M ^ D := by
    have hcu : (k_der : ℝ) / 2 + 1 ≤ c_quad * u := by
      have h1' : ((k_der : ℝ) / 2 + 1) / c_quad ≤ u := by dsimp only [u₂] at hu2; linarith
      have h2' := (div_le_iff₀ hcq).mp h1'
      linarith
    calc ((k_der : ℝ) / 2 + 1) * u ≤ (c_quad * u) * u := mul_le_mul_of_nonneg_right hcu hu_pos.le
      _ = (c_fail / 2) * (u ^ 2 / (2 : ℝ) ^ D) := by dsimp only [c_quad]; ring
      _ ≤ (c_fail / 2) * (p_j ^ 2 / M ^ D) := mul_le_mul_of_nonneg_left hratio (by linarith)
      _ = (c_fail / 2) * p_j ^ 2 / M ^ D := by ring
  have hexp_split : Real.exp (-c_fail * p_j ^ 2 / M ^ D) =
      Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := by
    rw [← Real.exp_add]; congr 1; ring
  have hhalf_le : Real.exp (((k_der : ℝ) / 2) * u) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) ≤
      Real.exp (-1 * u) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [show -(c_fail / 2) * p_j ^ 2 / M ^ D = -((c_fail / 2) * p_j ^ 2 / M ^ D) by ring]
    linarith
  rw [hexp_split]
  have hpref : C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) ≤ 1 := by
    calc C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D)
        ≤ C_prot * ((2 : ℝ) ^ (D * k_der) * u ^ (2 * D * k_der)) *
            ((2 : ℝ) ^ ((k_der : ℝ) / 2) * Real.exp (((k_der : ℝ) / 2) * u)) *
            Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := by
          have hA := mul_le_mul_of_nonneg_left hMDk_le hCp
          have hB := mul_le_mul hA hgk_le (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le
      _ = (C_prot * (2 : ℝ) ^ (D * k_der) * (2 : ℝ) ^ ((k_der : ℝ) / 2) * u ^ (2 * D * k_der)) *
            (Real.exp (((k_der : ℝ) / 2) * u) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D)) := by ring
      _ ≤ (C_prot * (2 : ℝ) ^ (D * k_der) * (2 : ℝ) ^ ((k_der : ℝ) / 2) * u ^ (2 * D * k_der)) *
            Real.exp (-1 * u) := mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      _ ≤ 1 := h1 u hu1
  calc C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) *
        (Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D))
      = (C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D)) *
          Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := by ring
    _ ≤ 1 * Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := one_mul _

/-! ### 5. Exact `N`-Step Coupling-Band & `O_L(log β)` Trajectory Closure (`v1.tex:915–930, 1295–1305`) -/

/-- Elementary harmonic series upper bound: for ALL `n : ℕ`,
`∑_{j ∈ Finset.range n} 1 / (j + 1) ≤ 1 + Real.log (n + 1)`. -/
public lemma harmonic_sum_le_one_add_log (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
  have hsharp : ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ Finset.range m, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_range_succ]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      -- `log (k / (k + 1)) ≤ k / (k + 1) - 1 = -1 / (k + 1)`, so `1 / (k + 1) ≤ log (k + 1) - log k`!
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hk1_pos.ne']; ring
        linarith
      linarith
  cases n with
  | zero => simp
  | succ m =>
    have h1 := hsharp (m + 1) (Nat.succ_pos m)
    have h2 : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith

/-- Exact `N`-step coupling-band preservation & `O_L(log β)` trajectory drift closure
(`v1.tex:915–930, 1295–1305`):
given `|∑_{h < s} α_h + γ s| ≤ C_α`, `|κ_h| ≤ C_L`, and `|Δ(h, H_j, b)| ≤ C_L H_j^{-1.05}` on
`[H_j / 2, 2 H_j]`, for `H = √β` and `N = ⌊(β - H) / γ⌋` with `β` above an explicit threshold `β₀`:
at EVERY step `k ≤ N` along the coupled recursion
`b_{k+1} = b_k + α_k + κ_k / b_k + Δ(k, H_{N - k}, b_k)` (`b_0 = β`),
1. `|b_k - H_{N - k}| ≤ C_α + γ + (3 C_L / γ) * (1 + Real.log (N + 1))` (`O_L(log β)`!), AND
2. `H_{N - k} / 2 ≤ b_k ∧ b_k ≤ 2 * H_{N - k}` (full `AdmittedTerminalDepth` band closure!). -/
public theorem coupling_band_preserved_along_trajectory
    {γ C_α C_L H₀ : ℝ} (hγ : 0 < γ) (hCα : 0 ≤ C_α) (hCL : 0 ≤ C_L) (hH0 : 8 ≤ H₀)
    (α κ : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ → ℝ)
    (hα_sum : ∀ s : ℕ, |(∑ h ∈ Finset.range s, α h) + γ * (s : ℝ)| ≤ C_α)
    (hκ_bdd : ∀ h : ℕ, |κ h| ≤ C_L)
    (hΔ_bdd : ∀ h Hj b, H₀ ≤ Hj → Hj / 2 ≤ b → b ≤ 2 * Hj →
      |Δ h Hj b| ≤ C_L * Hj ^ (-(1.05 : ℝ))) :
    ∃ β₀ : ℝ, 64 ≤ β₀ ∧
      ∀ β : ℝ, β₀ ≤ β →
        let H : ℝ := Real.sqrt β
        let N : ℕ := Nat.floor ((β - H) / γ)
        let Hj : ℕ → ℝ := fun j => H + γ * (j : ℝ)
        let bSeq : ℕ → ℝ := Nat.rec β (fun k bk =>
          bk + α k + κ k / bk + Δ k (Hj (N - k)) bk)
        H₀ ≤ H ∧ Hj N ≤ β ∧
        ∀ k ≤ N,
          |bSeq k - Hj (N - k)| ≤ C_α + γ + (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ∧
          Hj (N - k) / 2 ≤ bSeq k ∧ bSeq k ≤ 2 * Hj (N - k) := by
  -- Choose `β₀` so `H = √β ≥ max H₀ 8`, `β - H ≥ 0`, AND
  -- `C_α + γ + (3 C_L / γ) * (1 + log (β / γ + 1)) ≤ H / 2`!
  -- Since `log (β / γ + 1) ≤ log ((β + γ) / γ) = log(β + γ) - log γ` and `log x ≤ √x`:
  -- use `log (β / γ + 1) ≤ (β / γ + 1)^(1/4) ≤ (β / γ + 1)^(1/2)`? Even simpler:
  -- `log y = 4 log (y^(1/4)) ≤ 4 y^(1/4)`, and for `β ≥ β₀`, `√β` beats `β^(1/4)`!
  let A_log : ℝ := 3 * C_L / γ + 1
  have hAlog_pos : 0 < A_log := by positivity
  let c_γ : ℝ := (1 / γ + 1) ^ (1 / 4 : ℝ)
  have hcγ_pos : 0 < c_γ := Real.rpow_pos_of_pos (by positivity) _
  let H_req : ℝ := max (max H₀ 8) (4 * (C_α + γ + A_log) + (16 * A_log * c_γ) ^ 2 + 16)
  let β₀ : ℝ := max 64 (H_req ^ 2)
  refine ⟨β₀, le_max_left _ _, fun β hβ => ?_⟩
  intro H N Hj bSeq
  have hβ_ge64 : 64 ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := by linarith
  have hH_ge_req : H_req ≤ H := by
    have h1 : H_req ^ 2 ≤ β := le_trans (le_max_right _ _) hβ
    have hHreq_nn : 0 ≤ H_req := le_trans (by norm_num) (le_trans (le_max_right H₀ 8) (le_max_left _ _))
    calc H_req = Real.sqrt (H_req ^ 2) := (Real.sqrt_sq hHreq_nn).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt h1
  have hH_ge_H0 : H₀ ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH_ge_req
  have hH_ge8 : 8 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH_ge_req
  have hH_pos : 0 < H := by linarith
  have hH_le_β : H ≤ β := by
    have : 1 ≤ H := by linarith
    have hsq : H ^ 2 = β := Real.sq_sqrt hβ_pos.le
    nlinarith
  have hHjN_le : Hj N ≤ β := by
    dsimp only [Hj, N]
    have hfl : (Nat.floor ((β - H) / γ) : ℝ) ≤ (β - H) / γ :=
      Nat.floor_le (div_nonneg (by linarith) hγ.le)
    have hmul := mul_le_mul_of_nonneg_left hfl hγ.le
    rw [mul_div_cancel₀ _ hγ.ne'] at hmul
    linarith
  have hHjN_ge : β - γ < Hj N := by
    dsimp only [Hj, N]
    have hfl : (β - H) / γ - 1 < (Nat.floor ((β - H) / γ) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((β - H) / γ)]
    have hmul := mul_lt_mul_of_pos_left hfl hγ
    have hrew : γ * ((β - H) / γ - 1) = β - H - γ := by field_simp [hγ.ne']
    linarith
  -- Key drift budget: `C_α + γ + (3 C_L / γ) * (1 + log (N + 1)) ≤ H / 2`!
  have hbudget : C_α + γ + (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ≤ H / 2 := by
    have hN1_le : ((N + 1 : ℕ) : ℝ) ≤ (1 / γ + 1) * β := by
      dsimp only [N]
      have hfl : (Nat.floor ((β - H) / γ) : ℝ) ≤ (β - H) / γ :=
        Nat.floor_le (div_nonneg (by linarith) hγ.le)
      have h1 : (β - H) / γ + 1 ≤ β / γ + 1 := by
        have : (β - H) / γ ≤ β / γ := div_le_div_of_nonneg_right (by linarith) hγ.le
        linarith
      have h2 : β / γ + 1 ≤ (1 / γ + 1) * β := by
        have : (1 / γ + 1) * β = β / γ + β := by ring
        linarith
      push_cast; linarith
    have hlog_N1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ 4 * c_γ * Real.sqrt H := by
      have h1 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((1 / γ + 1) * β) :=
        Real.log_le_log (by positivity) hN1_le
      have h2 : Real.log ((1 / γ + 1) * β) ≤ 4 * (((1 / γ + 1) * β) ^ (1 / 4 : ℝ)) := by
        have hpos : 0 < ((1 / γ + 1) * β) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
        have hl := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_rpow (by positivity)] at hl
        linarith
      have h3 : ((1 / γ + 1) * β) ^ (1 / 4 : ℝ) = c_γ * Real.sqrt H := by
        rw [Real.mul_rpow (by positivity) hβ_pos.le]
        dsimp only [c_γ, H]
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ_pos.le]
        congr 2; norm_num
      linarith
    have hH_big : 4 * (C_α + γ + A_log) + (16 * A_log * c_γ) ^ 2 ≤ H := by
      have := le_max_right (max H₀ 8) (4 * (C_α + γ + A_log) + (16 * A_log * c_γ) ^ 2 + 16)
      linarith
    have hsqrt_le : A_log * (4 * c_γ * Real.sqrt H) ≤ H / 4 := by
      have h1 : 16 * A_log * c_γ ≤ Real.sqrt H := by
        have hsq : (16 * A_log * c_γ) ^ 2 ≤ H := by
          have : 0 ≤ 4 * (C_α + γ + A_log) := by positivity
          linarith
        calc 16 * A_log * c_γ = Real.sqrt ((16 * A_log * c_γ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt H := Real.sqrt_le_sqrt hsq
      have h2 : (16 * A_log * c_γ) * Real.sqrt H ≤ Real.sqrt H * Real.sqrt H :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg H)
      rw [Real.mul_self_sqrt hH_pos.le] at h2
      linarith
    have hA_term : (3 * C_L / γ) * Real.log ((N + 1 : ℕ) : ℝ) ≤ H / 4 := by
      have h1 : (3 * C_L / γ) * Real.log ((N + 1 : ℕ) : ℝ) ≤ A_log * (4 * c_γ * Real.sqrt H) := by
        have hA : 3 * C_L / γ ≤ A_log := by dsimp only [A_log]; linarith
        have hlog_nn : 0 ≤ Real.log ((N + 1 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
        exact mul_le_mul hA hlog_N1 hlog_nn hAlog_pos.le
      linarith
    have hconst : C_α + γ + (3 * C_L / γ) ≤ H / 4 := by
      have : 3 * C_L / γ ≤ A_log := by dsimp only [A_log]; linarith
      have : 0 ≤ (16 * A_log * c_γ) ^ 2 := sq_nonneg _
      linarith
    linarith
  refine ⟨hH_ge_H0, hHjN_le, ?_⟩
  -- Strong induction on `k ≤ N`!
  have hind : ∀ k ≤ N,
      |bSeq k - Hj (N - k)| ≤ C_α + γ + (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) ∧
      Hj (N - k) / 2 ≤ bSeq k ∧ bSeq k ≤ 2 * Hj (N - k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkN
      -- Exact telescoping sum for `bSeq k - β`:
      have htelesc : ∀ m ≤ k, bSeq m = β + (∑ r ∈ Finset.range m, α r) +
          (∑ r ∈ Finset.range m, (κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r))) := by
        intro m hm
        induction m with
        | zero => simp [bSeq]
        | succ m' ihm =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          have hstep : bSeq (m' + 1) = bSeq m' + α m' + κ m' / bSeq m' + Δ m' (Hj (N - m')) (bSeq m') := rfl
          rw [hstep, ihm (Nat.le_of_succ_le hm)]; ring
      have htel := htelesc k le_rfl
      -- Bound each remainder term `|κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r)| ≤ 3 C_L / Hj (N - r)` for `r < k`!
      have hrem_sum :
          |∑ r ∈ Finset.range k, (κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r))| ≤
          (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        have hterm : ∀ r ∈ Finset.range k,
            |κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r)| ≤ (3 * C_L / γ) * ((1 : ℝ) / ((N - r : ℕ) : ℝ)) := by
          intro r hr
          have hrk : r < k := Finset.mem_range.mp hr
          have hrN : r ≤ N := le_trans (le_of_lt hrk) hkN
          obtain ⟨_, hbr_lo, hbr_hi⟩ := ih r hrk hrN
          have hHjr_ge : H₀ ≤ Hj (N - r) := by
            dsimp only [Hj]
            have hnn : 0 ≤ γ * ((N - r : ℕ) : ℝ) := by positivity
            linarith
          have hHjr_pos : 0 < Hj (N - r) := by linarith
          have hbr_pos : 0 < bSeq r := by linarith
          have hκ_term : |κ r / bSeq r| ≤ 2 * C_L / Hj (N - r) := by
            rw [abs_div, abs_of_pos hbr_pos]
            calc |κ r| / bSeq r ≤ C_L / (Hj (N - r) / 2) :=
                  div_le_div₀ hCL (hκ_bdd r) (by linarith) hbr_lo
              _ = 2 * C_L / Hj (N - r) := by field_simp [hHjr_pos.ne']
          have hΔ_term : |Δ r (Hj (N - r)) (bSeq r)| ≤ C_L / Hj (N - r) := by
            have h1 := hΔ_bdd r (Hj (N - r)) (bSeq r) hHjr_ge hbr_lo hbr_hi
            have h2 : Hj (N - r) ^ (-(1.05 : ℝ)) ≤ Hj (N - r) ^ (-(1 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            rw [Real.rpow_neg_one] at h2
            calc |Δ r (Hj (N - r)) (bSeq r)| ≤ C_L * Hj (N - r) ^ (-(1.05 : ℝ)) := h1
              _ ≤ C_L * (Hj (N - r))⁻¹ := mul_le_mul_of_nonneg_left h2 hCL
              _ = C_L / Hj (N - r) := div_eq_mul_inv _ _ |>.symm
          have hNr_pos : (0 : ℝ) < ((N - r : ℕ) : ℝ) := by
            have : 1 ≤ N - r := by omega
            exact_mod_cast (by omega : 0 < N - r)
          have hHjr_lower : γ * ((N - r : ℕ) : ℝ) ≤ Hj (N - r) := by
            dsimp only [Hj]; linarith
          have hadd_div : 2 * C_L / Hj (N - r) + C_L / Hj (N - r) = 3 * C_L / Hj (N - r) := by ring
          calc |κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r)|
              ≤ |κ r / bSeq r| + |Δ r (Hj (N - r)) (bSeq r)| := abs_add_le _ _
            _ ≤ 3 * C_L / Hj (N - r) := by linarith
            _ ≤ 3 * C_L / (γ * ((N - r : ℕ) : ℝ)) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hHjr_lower
            _ = (3 * C_L / γ) * ((1 : ℝ) / ((N - r : ℕ) : ℝ)) := by ring
        have hsum_harm : (∑ r ∈ Finset.range k, (1 : ℝ) / ((N - r : ℕ) : ℝ)) ≤
            ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
          -- Map `r ∈ range k` injectively into `j = N - r - 1 ∈ range N`!
          let f_idx : ℕ → ℕ := fun r => N - r - 1
          have hinj : Set.InjOn f_idx (Finset.range k : Set ℕ) := by
            intro r₁ hr₁ r₂ hr₂ heq
            have h1 : r₁ < k := Finset.mem_range.mp hr₁
            have h2 : r₂ < k := Finset.mem_range.mp hr₂
            dsimp only [f_idx] at heq; omega
          have hsub : (Finset.range k).image f_idx ⊆ Finset.range N := by
            intro j hj
            rcases Finset.mem_image.mp hj with ⟨r, hr, rfl⟩
            have hrk : r < k := Finset.mem_range.mp hr
            rw [Finset.mem_range]; dsimp only [f_idx]; omega
          have hrew : (∑ r ∈ Finset.range k, (1 : ℝ) / ((N - r : ℕ) : ℝ)) =
              ∑ j ∈ (Finset.range k).image f_idx, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrk : r < k := Finset.mem_range.mp hr
            congr 2; dsimp only [f_idx]; omega
          rw [hrew]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        calc |∑ r ∈ Finset.range k, (κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r))|
            ≤ ∑ r ∈ Finset.range k, |κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r ∈ Finset.range k, (3 * C_L / γ) * ((1 : ℝ) / ((N - r : ℕ) : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = (3 * C_L / γ) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((N - r : ℕ) : ℝ) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (3 * C_L / γ) * ∑ j ∈ Finset.range N, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_harm (by positivity)
          _ ≤ (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log N) (by positivity)
      -- Combine `bSeq k - Hj (N - k) = (β - Hj N) + (∑ α + γ k) + (∑ rem)`!
      have hdiff_eq : bSeq k - Hj (N - k) =
          (β - Hj N) + ((∑ r ∈ Finset.range k, α r) + γ * (k : ℝ)) +
          (∑ r ∈ Finset.range k, (κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r))) := by
        rw [htel]
        dsimp only [Hj]
        have hsub_cast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hkN
        rw [hsub_cast]; ring
      have hinit_diff : |β - Hj N| ≤ γ := by
        rw [abs_of_nonneg (by linarith)]; linarith
      have hdist : |bSeq k - Hj (N - k)| ≤
          C_α + γ + (3 * C_L / γ) * (1 + Real.log ((N + 1 : ℕ) : ℝ)) := by
        rw [hdiff_eq]
        have h1 := abs_add_le ((β - Hj N) + ((∑ r ∈ Finset.range k, α r) + γ * (k : ℝ)))
          (∑ r ∈ Finset.range k, (κ r / bSeq r + Δ r (Hj (N - r)) (bSeq r)))
        have h2 := abs_add_le (β - Hj N) ((∑ r ∈ Finset.range k, α r) + γ * (k : ℝ))
        have h3 := hα_sum k
        linarith
      have hHjk_ge : H ≤ Hj (N - k) := by
        dsimp only [Hj]
        have hnn : 0 ≤ γ * ((N - k : ℕ) : ℝ) := by positivity
        linarith
      have hhalf : |bSeq k - Hj (N - k)| ≤ Hj (N - k) / 2 := by linarith
      rcases abs_le.mp hhalf with ⟨hlo, hhi⟩
      exact ⟨hdist, by linarith, by linarith⟩
  exact hind

end PCMMassGap
