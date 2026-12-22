-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.OneStepRenewalClosure30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.BlockDensityRenewal30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Raw-Hessian `S_o` Normalization, Mask-Complement Letter & Concrete Finite-Torus Primary-Pattern Geometry

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) of two
concrete assemblies for `v1.tex §3` (`[SharpO4 §5.2–5.3, (5.40)–(5.42)]`):

1. **Uniform `C^8` Compensator Bound for `S_o`, Raw-Hessian Budget & Mask-Complement Letter:**
   - `rel_path_deriv_sum_257` & `compensator_So_c8_norm_bound`: proves the exact subset-split
     derivative bound `∑_{S ⊆ Fin n} (256 t')^{|S|} (t')^{n - |S|} = (257 t')^n` (`1 ≤ n ≤ 8`),
     the order-`0..8` bound `4 * 257^n * t'`, the Leibniz squared-norm bound
     `∑_{k=0}^n C(n, k) (4 * 257^k t')(4 * 257^{n-k} t') = 16 * 514^n * (t')^2`,
     `[S_o]_8 ≤ K_So * (t')^2` (`K_So = 16 * ∑_{n=0}^8 514^n`), and the uniform residual bound
     `[f_X - v_X - b_X S_o]_8 ≤ (2 + K_So) * N_X` independent of `L`, support, and period.
   - `raw_hessian_budget_and_delta_extraction`: invokes
     `OneStepRenewalClosure30B.regular_error_one_step_closure_and_delta_bound` with `C_contr = 0`
     to retain the separate `H_j^{-2.05} / 4` tail conjunct BEFORE passing to `Hprev`, reserves
     any fixed normalization cost factor `D ≥ 1` (`D * R ≤ H_j^{-2.05} / 2`), and extracts
     `|Δ| ≤ R / (t')^2 ≤ (1 / 2) * H_j^{-1.05}` on bulk labels at a single anchor.
   - `mask_complement_letter_bound` & `mask_complement_site_hit_sum_le`: the exact negative-log identity
     `m * f_X = h_X + m * (f_X - h_X) - (1 - m) * h_X`, the positive-exponent letter bound
     `|exp((1 - m) * h_X) - 1| ≤ exp(A_X) * A_X` with `A_X = (1 + 4 * M.repDim / (t')^2) * N_X`,
     and the anchored site-hit sum bound
     `≤ e * (1 + 4 * M.repDim * H_j) * R_tot * ∑_{s} (2 * R_rad s + 1)^2 * exp(-η * s)`.

2. **Concrete Finite-Torus Primary-Pattern Geometry (`50 M`-Footprint / `20 M` / `14 M` / `8 M` /
   `5 M` / `3 M`) & Volume-Independent Remote Resolvent Decoupling:**
   - Defines `torusL1Ball`, `cluster100M` (`torusL1Dist ≤ 100 * M_rad`, joining all seeds whose
     radius-`50 M` footprints intersect, matching `[SharpO4.txt:2364–2366, 5036–5055]`),
     `footprint50M`, `hole3M`, `ext3M`, `halo20M`, `assign5M`, `statSquare8M`, and `IsRemote14M`
     (`∀ x ∈ P_bad, 14 * M_rad < torusL1Dist n z x`, matching `[SharpO4.txt:2557–2558]`) directly
     on `TorusSite n = ZMod n × ZMod n` using `torusL1Dist`.
   - Proves exact partition & `> 100 M` inter-cluster separation (`primary_pattern_torus_geometry`),
     pairwise disjointness of radius-`50 M` footprints (`Disjoint (footprint50M C₁) (footprint50M C₂)`),
     pairwise disjointness of `20 M`-halos with `> 60 M` separation, uniqueness of `5 M`-row and
     `8 M`-stationary-square cluster assignment, and `> 11 M` hole clearance for all `14 M`-remote
     exterior sites.
   - Proves the volume-independent 2D torus exponential kernel sum
     `∑ w : TorusSite n, exp(-r * torusL1Dist n x w) ≤ (2 / (1 - exp(-r)))^2`, and wires
     `hole3M` directly into `FrozenAngleChartsAndHoleResolvent30B.hole_exterior_inv_sub_torusC_le`
     to obtain volume-independent exponential decoupling of `(holeExteriorMatrix ...)⁻¹ - torusC`
     at rate `holeCTRate fam * (14 * M_rad)` (`primary_pattern_remote_resolvent_decoupling`,
     since `(1/2 + 1) * 11 M = 16.5 M ≥ 14 M`)!
3. **Smooth-`Δ` Deficit & Compensated Path `P_{o, z}` `C^8` Norm (`[SharpO4 (5.40)–(5.43)]`):**
   - `delta_deficit_sign_and_path_c8_bound`: proves the exact deficit/sign identity
     `-Δ * (E - S_tot) = -Δ * P_sm - Δ * P_bad + Δ * D` (`E - S_tot = P_sm + P_bad - D`,
     multiplicative correction `exp(Δ * P_bad - Δ * D)` with opposite signs!) and the uniform
     `C^8` bound `[P_{o, z}]_8 ≤ (16 * ∑_{n=0}^8 2^n + compensatorSoConst) * t^2 * (1 + r)^{66}`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Uniform `C^8` Compensator Bound for `S_o` (`[SharpO4 §5.5–5.8]`) -/

/-- Exact `C^8` compensator constant `K_So = 16 * ∑_{n=0}^8 514^n`. -/
noncomputable def compensatorSoConst : ℝ :=
  16 * ∑ n ∈ Finset.range 9, (514 : ℝ) ^ n

public lemma compensatorSoConst_pos : 0 < compensatorSoConst := by
  unfold compensatorSoConst
  have hsum : 0 < ∑ n ∈ Finset.range 9, (514 : ℝ) ^ n :=
    Finset.sum_pos (fun _ _ => by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩
  positivity

/-- Exact subset-split bound for an `n`-fold mixed derivative of
`exp(∑ θ_i v_{i, x}) U exp(-∑ θ_i v_{i, o})` when `‖v_{i, x}‖ ≤ 256 t'` and `‖v_{i, o}‖ ≤ t'`:
`∑_{S ⊆ Fin n} (256 t')^{|S|} (t')^{n - |S|} = (257 t')^n`. -/
public theorem rel_path_deriv_sum_257 (n : ℕ) (t' : ℝ) :
    (∑ S : Finset (Fin n), (256 * t') ^ S.card * t' ^ (n - S.card)) = (257 * t') ^ n := by
  have hadd : (257 * t') ^ n = (256 * t' + t') ^ n := by ring
  rw [hadd, add_pow]
  have hcard : ∀ k ∈ Finset.range (n + 1),
      ((Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)).card : ℝ) =
        (Nat.choose n k : ℝ) := by
    intro k _
    have hpow : Finset.univ.filter (fun S : Finset (Fin n) => S.card = k) =
        Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpart : (∑ S : Finset (Fin n), (256 * t') ^ S.card * t' ^ (n - S.card)) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          (256 * t') ^ S.card * t' ^ (n - S.card) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun S : Finset (Fin n) => S.card)
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        simpa [Fintype.card_fin] using Finset.card_le_univ S)))]
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hcongr : (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
      (256 * t') ^ S.card * t' ^ (n - S.card)) =
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        (256 * t') ^ k * t' ^ (n - k) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard k hk]
  ring

/-- Uniform `C^8` norm bound for the nearest-neighbor compensator `S_o` and compensated residual
`f_X - v_X - b_X S_o`:
- for `0 < t' ≤ 1`, order-0 bound `4 t'` and orders `1 ≤ n ≤ 8` bound `(257 t')^n` both sit below
  `4 * 257^n * t'`;
- the Leibniz product rule for `‖y_o(x)‖^2` and 4-neighbor averaging yield
  `|D^n S_o| ≤ 16 * 514^n * (t')^2` (`0 ≤ n ≤ 8`) and `[S_o]_8 ≤ compensatorSoConst * (t')^2`;
- any raw label with norm `N_X ≥ 0`, `|v_X| ≤ N_X`, `(t')^2 * |b_X| ≤ N_X` satisfies
  `[f_X - v_X - b_X S_o]_8 ≤ (2 + compensatorSoConst) * N_X`, independent of `L`, support,
  and period! -/
public theorem compensator_So_c8_norm_bound
    {t' : ℝ} (ht_pos : 0 < t') (ht_le : t' ≤ 1)
    (dy : Fin 4 → ℕ → ℝ) (dSo : ℕ → ℝ)
    (hdy0 : ∀ j, |dy j 0| ≤ 4 * t')
    (hdy_pos : ∀ j n, 1 ≤ n → n ≤ 8 → |dy j n| ≤ (257 * t') ^ n)
    (hLeib : ∀ n, n ≤ 8 →
      |dSo n| ≤ (1 / 4 : ℝ) * ∑ j : Fin 4,
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |dy j k| * |dy j (n - k)|) :
    (∀ n, n ≤ 8 → |dSo n| ≤ 16 * (514 : ℝ) ^ n * t' ^ 2) ∧
    (∑ n ∈ Finset.range 9, |dSo n| ≤ compensatorSoConst * t' ^ 2) ∧
    (∀ (N_X v_X b_X norm_f : ℝ), 0 ≤ N_X → |v_X| ≤ N_X → t' ^ 2 * |b_X| ≤ N_X →
      norm_f ≤ N_X →
      norm_f + |v_X| + |b_X| * (∑ n ∈ Finset.range 9, |dSo n|) ≤
        (2 + compensatorSoConst) * N_X) := by
  have hdy_all : ∀ j n, n ≤ 8 → |dy j n| ≤ 4 * (257 : ℝ) ^ n * t' := by
    intro j n hn
    cases n with
    | zero => simpa using hdy0 j
    | succ k =>
      have h1 := hdy_pos j (k + 1) (Nat.succ_pos k) hn
      have hpow : t' ^ (k + 1) ≤ t' := by
        rw [pow_succ']
        have hk : t' ^ k ≤ 1 := pow_le_one₀ ht_pos.le ht_le
        nlinarith
      calc |dy j (k + 1)| ≤ (257 * t') ^ (k + 1) := h1
        _ = (257 : ℝ) ^ (k + 1) * t' ^ (k + 1) := mul_pow _ _ _
        _ ≤ (257 : ℝ) ^ (k + 1) * t' := by
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
        _ ≤ 4 * (257 : ℝ) ^ (k + 1) * t' := by
            have : 0 ≤ (257 : ℝ) ^ (k + 1) * t' := by positivity
            linarith
  have hdSo_bd : ∀ n, n ≤ 8 → |dSo n| ≤ 16 * (514 : ℝ) ^ n * t' ^ 2 := by
    intro n hn
    have hbin : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (4 * (257 : ℝ) ^ k * t') * (4 * (257 : ℝ) ^ (n - k) * t') =
        16 * (514 : ℝ) ^ n * t' ^ 2 := by
      have h514 : (514 : ℝ) ^ n = (257 + 257 : ℝ) ^ n := by norm_num
      rw [h514, add_pow, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    calc |dSo n|
        ≤ (1 / 4 : ℝ) * ∑ j : Fin 4,
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |dy j k| * |dy j (n - k)| :=
          hLeib n hn
      _ ≤ (1 / 4 : ℝ) * ∑ _j : Fin 4,
            ∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (4 * (257 : ℝ) ^ k * t') * (4 * (257 : ℝ) ^ (n - k) * t') := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k hk => ?_) (by norm_num)
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := hdy_all j k (le_trans hk_le hn)
          have h2 := hdy_all j (n - k) (le_trans (Nat.sub_le n k) hn)
          have hc_nn : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
          have hmul1 : (Nat.choose n k : ℝ) * |dy j k| ≤
              (Nat.choose n k : ℝ) * (4 * (257 : ℝ) ^ k * t') :=
            mul_le_mul_of_nonneg_left h1 hc_nn
          exact mul_le_mul hmul1 h2 (abs_nonneg _) (by positivity)
      _ = (1 / 4 : ℝ) * (4 * (16 * (514 : ℝ) ^ n * t' ^ 2)) := by
          simp_rw [hbin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ = 16 * (514 : ℝ) ^ n * t' ^ 2 := by ring
  have hsum_bd : ∑ n ∈ Finset.range 9, |dSo n| ≤ compensatorSoConst * t' ^ 2 := by
    calc ∑ n ∈ Finset.range 9, |dSo n|
        ≤ ∑ n ∈ Finset.range 9, (16 * (514 : ℝ) ^ n * t' ^ 2) :=
          Finset.sum_le_sum fun n hn => hdSo_bd n (by have := Finset.mem_range.mp hn; omega)
      _ = (16 * ∑ n ∈ Finset.range 9, (514 : ℝ) ^ n) * t' ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = compensatorSoConst * t' ^ 2 := rfl
  refine ⟨hdSo_bd, hsum_bd, fun N_X v_X b_X norm_f hN hv hb hf => ?_⟩
  have hb_term : |b_X| * (∑ n ∈ Finset.range 9, |dSo n|) ≤ compensatorSoConst * N_X := by
    calc |b_X| * (∑ n ∈ Finset.range 9, |dSo n|)
        ≤ |b_X| * (compensatorSoConst * t' ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
      _ = compensatorSoConst * (t' ^ 2 * |b_X|) := by ring
      _ ≤ compensatorSoConst * N_X :=
          mul_le_mul_of_nonneg_left hb compensatorSoConst_pos.le
  linarith

/-! ### 2. Raw-Hessian Budget (Retaining Tail Conjunct Before `Hprev`) & `|Δ| ≤ H_j^{-1.05} / 2` -/

/-- Helper: `(terminalCutoff P Hprev)^{-2} ≤ H_j` for `P ≥ 2`, `Hprev ≥ 8`, `Hprev ≤ H_j`. -/
public lemma inv_sq_terminalCutoff_le {P Hprev H_j : ℝ}
    (hP : 2 ≤ P) (hHprev : 8 ≤ Hprev) (hHle : Hprev ≤ H_j) :
    (terminalCutoff P Hprev) ^ (-(2 : ℝ)) ≤ H_j := by
  have hHp_pos : 0 < Hprev := by linarith
  have hlog_ge1 : 1 ≤ Real.log Hprev := by
    have hexp : Real.exp 1 ≤ Hprev := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    exact (Real.le_log_iff_exp_le hHp_pos).mpr hexp
  have hlog_pos : 0 < Real.log Hprev := by linarith
  have hpow_ge1 : 1 ≤ (Real.log Hprev) ^ P := Real.one_le_rpow hlog_ge1 (by linarith)
  have ht_pos : 0 < terminalCutoff P Hprev := by
    unfold terminalCutoff; positivity
  have hinv_eq : (terminalCutoff P Hprev) ^ (-(2 : ℝ)) =
      Hprev / ((Real.log Hprev) ^ P) ^ 2 := by
    rw [Real.rpow_neg ht_pos.le, Real.rpow_two]
    unfold terminalCutoff
    rw [mul_pow, ← Real.rpow_natCast (Hprev ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hHp_pos.le]
    have hmul : (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 := by norm_num
    rw [hmul, Real.rpow_neg_one, mul_inv, inv_inv, div_eq_mul_inv]
  rw [hinv_eq]
  have hden_ge1 : 1 ≤ ((Real.log Hprev) ^ P) ^ 2 := by nlinarith
  exact (div_le_self hHp_pos.le hden_ge1).trans hHle

/-- **Bulk Raw-Hessian Budget & `|Δ| ≤ H_j^{-1.05} / 2` Extraction:**
invokes `OneStepRenewalClosure30B.regular_error_one_step_closure_and_delta_bound` with
`C_contr = 0` so its SECOND conjunct gives the separate tail bound
`D * C_tail * g^{4.6} ≤ (1 / 4) * H_j^{-2.05}` BEFORE passing to `Hprev`. Combining with any
old-error bound `D * R_old ≤ (1 / 4) * H_j^{-2.05}` yields:
- reserved normalized budget `D * (R_old + R_tail) ≤ (1 / 2) * H_j^{-2.05}`,
- raw budget `R ≤ (1 / 2) * H_j^{-2.05}` (since `D ≥ 1`), and
- single-anchor bulk Hessian shift `|Δ| ≤ R / (t')^2 ≤ (1 / 2) * H_j^{-1.05}`! -/
public theorem raw_hessian_budget_and_delta_extraction
    {D C_tail γ P : ℝ} (hD : 1 ≤ D) (hCt : 0 ≤ C_tail) (hγ : 0 < γ) (hP : 2 ≤ P) :
    ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧
      ∀ (H_j b R_old R_tail Δ : ℝ),
        H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j →
        0 ≤ R_old → 0 ≤ R_tail →
        D * R_old ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) →
        R_tail ≤ C_tail * (b ^ (-(1 / 2 : ℝ))) ^ (4.6 : ℝ) →
        let Hprev : ℝ := H_j - γ
        let t' : ℝ := terminalCutoff P Hprev
        let R : ℝ := R_old + R_tail
        |Δ| ≤ R / t' ^ 2 →
        D * R ≤ (1 / 2 : ℝ) * H_j ^ (-(2.05 : ℝ)) ∧
        R ≤ (1 / 2 : ℝ) * H_j ^ (-(2.05 : ℝ)) ∧
        |Δ| ≤ (1 / 2 : ℝ) * H_j ^ (-(1.05 : ℝ)) := by
  obtain ⟨L₀, hL₀, hmain⟩ := regular_error_one_step_closure_and_delta_bound
    (C_contr := 0) (C_tail := D * C_tail) (C_hess := 1) (γ := γ) (P := P)
    le_rfl (mul_nonneg (by linarith) hCt) zero_le_one hγ hP
  obtain ⟨H₀, hH₀, hstep⟩ := hmain L₀ le_rfl
  refine ⟨H₀, hH₀, fun H_j b R_old R_tail Δ hHj hb1 hb2 hRold_nn hRtail_nn hRold hRtail => ?_⟩
  intro Hprev t' R hΔ
  have hcl := hstep H_j b (1 / 4) hHj hb1 hb2 le_rfl
  have htail_D : D * R_tail ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) := by
    calc D * R_tail
        ≤ D * (C_tail * (b ^ (-(1 / 2 : ℝ))) ^ (4.6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hRtail (by linarith)
      _ = (D * C_tail) * (b ^ (-(1 / 2 : ℝ))) ^ (4.6 : ℝ) := by ring
      _ ≤ (1 / 4 : ℝ) * H_j ^ (-(2.05 : ℝ)) := hcl.2.1
  have hDR : D * R ≤ (1 / 2 : ℝ) * H_j ^ (-(2.05 : ℝ)) := by
    dsimp only [R]; linarith
  have hR : R ≤ (1 / 2 : ℝ) * H_j ^ (-(2.05 : ℝ)) := by
    have hR_nn : 0 ≤ R := add_nonneg hRold_nn hRtail_nn
    have h1 : R ≤ D * R := by nlinarith
    linarith
  have hHj_ge8 : 8 ≤ H_j := le_trans (le_trans (le_max_left _ _) hH₀) hHj
  have hHprev_ge8 : 8 ≤ Hprev := by
    have h1 : γ + 8 ≤ H_j := le_trans (le_trans (le_max_right _ _) hH₀) hHj
    dsimp only [Hprev]; linarith
  have hHj_pos : 0 < H_j := by linarith
  have ht_pos : 0 < t' := by
    have hHp_pos : 0 < Hprev := by linarith
    have hlog : 0 < Real.log Hprev := Real.log_pos (by linarith)
    unfold t' terminalCutoff; positivity
  have hinv_t2 : (t' ^ 2)⁻¹ ≤ H_j := by
    have h := inv_sq_terminalCutoff_le (H_j := H_j) hP hHprev_ge8 (by dsimp only [Hprev]; linarith)
    rwa [Real.rpow_neg ht_pos.le, Real.rpow_two] at h
  have hΔ_bd : |Δ| ≤ (1 / 2 : ℝ) * H_j ^ (-(1.05 : ℝ)) := by
    calc |Δ| ≤ R / t' ^ 2 := hΔ
      _ = R * (t' ^ 2)⁻¹ := div_eq_mul_inv _ _
      _ ≤ ((1 / 2 : ℝ) * H_j ^ (-(2.05 : ℝ))) * H_j :=
          mul_le_mul hR hinv_t2 (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
      _ = (1 / 2 : ℝ) * (H_j ^ (-(2.05 : ℝ)) * H_j ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (1 / 2 : ℝ) * H_j ^ (-(1.05 : ℝ)) := by
          rw [← Real.rpow_add hHj_pos]; congr 2; norm_num
  exact ⟨hDR, hR, hΔ_bd⟩

/-! ### 3. Mask-Complement Letter & Anchored Site-Hit Sum -/

/-- Exact negative-log mask-complement decomposition, positive-exponent multiplicative letter
bound `|exp((1 - m) h_X) - 1| ≤ exp(A_X) * A_X`, and anchored site-hit sum bound across charged
records of load `s ≥ 1`! -/
public theorem mask_complement_letter_bound
    {d_rep t' N_X v_X b_X S_o m_bit : ℝ}
    (hd : 0 ≤ d_rep) (ht_pos : 0 < t') (hN : 0 ≤ N_X)
    (hv : |v_X| ≤ N_X) (hb : t' ^ 2 * |b_X| ≤ N_X)
    (hSo_nn : 0 ≤ S_o) (hSo_ub : S_o ≤ 4 * d_rep)
    (hm0 : 0 ≤ m_bit) (hm1 : m_bit ≤ 1) :
    let h_X := v_X + b_X * S_o
    let A_X := (1 + 4 * d_rep / t' ^ 2) * N_X
    (∀ f_X : ℝ, m_bit * f_X = h_X + m_bit * (f_X - h_X) - (1 - m_bit) * h_X) ∧
    |h_X| ≤ A_X ∧
    |Real.exp ((1 - m_bit) * h_X) - 1| ≤ Real.exp A_X * A_X := by
  intro h_X A_X
  have h1m_nn : 0 ≤ 1 - m_bit := by linarith
  have h1m_le1 : 1 - m_bit ≤ 1 := by linarith
  have hA_nn : 0 ≤ A_X := by dsimp only [A_X]; positivity
  have hhX_bd : |h_X| ≤ A_X := by
    have hb_div : |b_X| ≤ N_X / t' ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]; linarith
    have hmul : |b_X| * S_o ≤ (4 * d_rep / t' ^ 2) * N_X := by
      calc |b_X| * S_o ≤ (N_X / t' ^ 2) * (4 * d_rep) :=
            mul_le_mul hb_div hSo_ub hSo_nn (by positivity)
        _ = (4 * d_rep / t' ^ 2) * N_X := by ring
    calc |h_X| = |v_X + b_X * S_o| := rfl
      _ ≤ |v_X| + |b_X * S_o| := abs_add_le _ _
      _ = |v_X| + |b_X| * S_o := by rw [abs_mul, abs_of_nonneg hSo_nn]
      _ ≤ N_X + (4 * d_rep / t' ^ 2) * N_X := add_le_add hv hmul
      _ = A_X := by dsimp only [A_X]; ring
  have hletter : |Real.exp ((1 - m_bit) * h_X) - 1| ≤ Real.exp A_X * A_X := by
    set u := (1 - m_bit) * h_X
    have hu_le : |u| ≤ A_X := by
      dsimp only [u]
      rw [abs_mul, abs_of_nonneg h1m_nn]
      calc (1 - m_bit) * |h_X| ≤ 1 * |h_X| :=
            mul_le_mul_of_nonneg_right h1m_le1 (abs_nonneg _)
        _ = |h_X| := one_mul _
        _ ≤ A_X := hhX_bd
    have hstep : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
      by_cases hu0 : 0 ≤ u
      · rw [abs_of_nonneg hu0, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu0))]
        have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
        linarith
      · push Not at hu0
        rw [abs_of_neg hu0, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu0.le))]
        have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
        nlinarith
    calc |Real.exp u - 1| ≤ |u| * Real.exp |u| := hstep
      _ ≤ A_X * Real.exp A_X :=
          mul_le_mul hu_le (Real.exp_le_exp.mpr hu_le) (Real.exp_nonneg _) hA_nn
      _ = Real.exp A_X * A_X := mul_comm _ _
  exact ⟨fun f_X => by dsimp only [h_X]; ring, hhX_bd, hletter⟩

/-- Anchored site-hit sum bound for mask-complement multiplicative letters across loads `s ∈ S_load`:
if at each anchor `a` and load `s` the summed raw norm is `≤ R_tot * exp(-η * s)`, every
individual `A_X ≤ 1`, `(t')^{-2} ≤ H_j`, and at most `(2 * R_rad s + 1)^2` anchors can hit `x₀`
at load `s`, then the total site-hit sum is at most
`Real.exp 1 * (1 + 4 * d_rep * H_j) * R_tot * ∑ s ∈ S_load, (2 * R_rad s + 1)^2 * exp(-η * s)`. -/
public theorem mask_complement_site_hit_sum_le
    {α ι : Type*} (S_load : Finset ℕ) (hitAnchors : ℕ → Finset α)
    (records : ℕ → α → Finset ι)
    (d_rep H_j R_tot η t' : ℝ) (R_rad : ℕ → ℕ)
    (letterVal N_rec : ℕ → α → ι → ℝ)
    (hd : 0 ≤ d_rep) (_ht_pos : 0 < t') (hinv_t2 : (t' ^ 2)⁻¹ ≤ H_j)
    (hH_nn : 0 ≤ H_j) (hR_nn : 0 ≤ R_tot)
    (hcard : ∀ s ∈ S_load, ((hitAnchors s).card : ℝ) ≤ (2 * (R_rad s : ℝ) + 1) ^ 2)
    (hrec_bd : ∀ s ∈ S_load, ∀ a ∈ hitAnchors s, ∀ x ∈ records s a,
      |letterVal s a x| ≤ Real.exp 1 * ((1 + 4 * d_rep / t' ^ 2) * N_rec s a x))
    (hN_nn : ∀ s ∈ S_load, ∀ a ∈ hitAnchors s, ∀ x ∈ records s a, 0 ≤ N_rec s a x)
    (hanchor_sum : ∀ s ∈ S_load, ∀ a ∈ hitAnchors s,
      ∑ x ∈ records s a, N_rec s a x ≤ R_tot * Real.exp (-η * (s : ℝ))) :
    ∑ s ∈ S_load, ∑ a ∈ hitAnchors s, ∑ x ∈ records s a, |letterVal s a x| ≤
      Real.exp 1 * (1 + 4 * d_rep * H_j) * R_tot *
        ∑ s ∈ S_load, (2 * (R_rad s : ℝ) + 1) ^ 2 * Real.exp (-η * (s : ℝ)) := by
  have hfac_le : 1 + 4 * d_rep / t' ^ 2 ≤ 1 + 4 * d_rep * H_j := by
    rw [div_eq_mul_inv]
    nlinarith [mul_le_mul_of_nonneg_left hinv_t2 (show 0 ≤ 4 * d_rep by linarith)]
  have hfac_nn : 0 ≤ 1 + 4 * d_rep * H_j := by positivity
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hinner : ∀ a ∈ hitAnchors s,
      ∑ x ∈ records s a, |letterVal s a x| ≤
        Real.exp 1 * (1 + 4 * d_rep * H_j) * (R_tot * Real.exp (-η * (s : ℝ))) := by
    intro a ha
    calc ∑ x ∈ records s a, |letterVal s a x|
        ≤ ∑ x ∈ records s a, Real.exp 1 * ((1 + 4 * d_rep / t' ^ 2) * N_rec s a x) :=
          Finset.sum_le_sum fun x hx => hrec_bd s hs a ha x hx
      _ = Real.exp 1 * (1 + 4 * d_rep / t' ^ 2) * ∑ x ∈ records s a, N_rec s a x := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
      _ ≤ Real.exp 1 * (1 + 4 * d_rep * H_j) * (R_tot * Real.exp (-η * (s : ℝ))) := by
          have h1 : Real.exp 1 * (1 + 4 * d_rep / t' ^ 2) ≤
              Real.exp 1 * (1 + 4 * d_rep * H_j) :=
            mul_le_mul_of_nonneg_left hfac_le (Real.exp_pos 1).le
          exact mul_le_mul h1 (hanchor_sum s hs a ha)
            (Finset.sum_nonneg fun x hx => hN_nn s hs a ha x hx) (by positivity)
  calc ∑ a ∈ hitAnchors s, ∑ x ∈ records s a, |letterVal s a x|
      ≤ ∑ _a ∈ hitAnchors s,
          Real.exp 1 * (1 + 4 * d_rep * H_j) * (R_tot * Real.exp (-η * (s : ℝ))) :=
        Finset.sum_le_sum hinner
    _ = ((hitAnchors s).card : ℝ) *
          (Real.exp 1 * (1 + 4 * d_rep * H_j) * (R_tot * Real.exp (-η * (s : ℝ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (R_rad s : ℝ) + 1) ^ 2 *
          (Real.exp 1 * (1 + 4 * d_rep * H_j) * (R_tot * Real.exp (-η * (s : ℝ)))) :=
        mul_le_mul_of_nonneg_right (hcard s hs) (by positivity)
    _ = Real.exp 1 * (1 + 4 * d_rep * H_j) * R_tot *
          ((2 * (R_rad s : ℝ) + 1) ^ 2 * Real.exp (-η * (s : ℝ))) := by ring

/-! ### 4. Concrete Finite-Torus Primary-Pattern Geometry (`50M` / `20M` / `14M` / `5M` / `3M`) -/

/-- Closed `torusL1Dist`-neighborhood of radius `R` around a finite site set `S` on `TorusSite n`. -/
noncomputable def torusL1Ball (n : ℕ) [NeZero n] (R : ℝ) (S : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  Finset.univ.filter (fun y => ∃ x ∈ S, torusL1Dist n x y ≤ R)

public lemma mem_torusL1Ball_iff {n : ℕ} [NeZero n] {R : ℝ} {S : Finset (TorusSite n)}
    {y : TorusSite n} :
    y ∈ torusL1Ball n R S ↔ ∃ x ∈ S, torusL1Dist n x y ≤ R := by
  simp [torusL1Ball]

public lemma subset_torusL1Ball {n : ℕ} [NeZero n] {R : ℝ} (hR : 0 ≤ R)
    (S : Finset (TorusSite n)) :
    S ⊆ torusL1Ball n R S := fun x hx =>
  mem_torusL1Ball_iff.mpr ⟨x, hx, by rw [torusL1Dist_self]; exact hR⟩

public lemma torusL1Ball_mono_set {n : ℕ} [NeZero n] {R : ℝ} {S₁ S₂ : Finset (TorusSite n)}
    (h : S₁ ⊆ S₂) :
    torusL1Ball n R S₁ ⊆ torusL1Ball n R S₂ := fun _ hy => by
  rcases mem_torusL1Ball_iff.mp hy with ⟨x, hx, hd⟩
  exact mem_torusL1Ball_iff.mpr ⟨x, h hx, hd⟩

public lemma torusL1Ball_mono_rad {n : ℕ} [NeZero n] {R₁ R₂ : ℝ} (h : R₁ ≤ R₂)
    (S : Finset (TorusSite n)) :
    torusL1Ball n R₁ S ⊆ torusL1Ball n R₂ S := fun _ hy => by
  rcases mem_torusL1Ball_iff.mp hy with ⟨x, hx, hd⟩
  exact mem_torusL1Ball_iff.mpr ⟨x, hx, hd.trans h⟩

public lemma torusL1Ball_trans {n : ℕ} [NeZero n] {R₁ R₂ : ℝ} (S : Finset (TorusSite n)) :
    torusL1Ball n R₁ (torusL1Ball n R₂ S) ⊆ torusL1Ball n (R₁ + R₂) S := fun z hz => by
  rcases mem_torusL1Ball_iff.mp hz with ⟨y, hy, hdyz⟩
  rcases mem_torusL1Ball_iff.mp hy with ⟨x, hx, hdxy⟩
  refine mem_torusL1Ball_iff.mpr ⟨x, hx, ?_⟩
  have htri := torusL1Dist_triangle n x y z
  linarith

/-- `100 M`-reachability inside a finite primary bad-site set `P_bad ⊆ TorusSite n`
(joining all seeds whose radius-`50 M` footprints intersect, `[SharpO4.txt:2364–2366, 5036–5055]`). -/
def Reach100M (n : ℕ) (M_rad : ℝ) (P_bad : Finset (TorusSite n)) (u v : TorusSite n) : Prop :=
  Relation.ReflTransGen
    (fun x y => x ∈ P_bad ∧ y ∈ P_bad ∧ torusL1Dist n x y ≤ 100 * M_rad) u v

private lemma reach100M_symm {n : ℕ} {M_rad : ℝ} {P_bad : Finset (TorusSite n)}
    {u v : TorusSite n} (h : Reach100M n M_rad P_bad u v) : Reach100M n M_rad P_bad v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    have hrev : Reach100M n M_rad P_bad _ _ :=
      Relation.ReflTransGen.single ⟨hstep.2.1, hstep.1, by rw [torusL1Dist_symm]; exact hstep.2.2⟩
    exact Relation.ReflTransGen.trans hrev ih

/-- Connected `100 M`-cluster of `u` inside `P_bad`. -/
noncomputable def cluster100MOf (n : ℕ) (M_rad : ℝ) (P_bad : Finset (TorusSite n))
    (u : TorusSite n) : Finset (TorusSite n) :=
  P_bad.filter (fun v => Reach100M n M_rad P_bad u v)

/-- The finite family of `100 M`-clusters partitioning `P_bad` (disjoint `50 M`-footprints). -/
noncomputable def cluster100M (n : ℕ) (M_rad : ℝ) (P_bad : Finset (TorusSite n)) :
    Finset (Finset (TorusSite n)) :=
  P_bad.image (cluster100MOf n M_rad P_bad)

/-- Concrete radius-`50 M` footprint of a cluster `C`. -/
noncomputable def footprint50M (n : ℕ) [NeZero n] (M_rad : ℝ) (C : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  torusL1Ball n (50 * M_rad) C

/-- Concrete `3 M`-hole set around `P_bad`. -/
noncomputable def hole3M (n : ℕ) [NeZero n] (M_rad : ℝ) (P_bad : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  torusL1Ball n (3 * M_rad) P_bad

/-- Concrete `3 M`-hole exterior `univ \ hole3M`. -/
noncomputable def ext3M (n : ℕ) [NeZero n] (M_rad : ℝ) (P_bad : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  Finset.univ \ hole3M n M_rad P_bad

/-- Concrete `20 M`-halo of a cluster `C`. -/
noncomputable def halo20M (n : ℕ) [NeZero n] (M_rad : ℝ) (C : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  torusL1Ball n (20 * M_rad) C

/-- Concrete `5 M`-assignment neighborhood of a cluster `C`. -/
noncomputable def assign5M (n : ℕ) [NeZero n] (M_rad : ℝ) (C : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  torusL1Ball n (5 * M_rad) C

/-- Concrete `8 M`-stationary-square neighborhood of a cluster `C`. -/
noncomputable def statSquare8M (n : ℕ) [NeZero n] (M_rad : ℝ) (C : Finset (TorusSite n)) :
    Finset (TorusSite n) :=
  torusL1Ball n (8 * M_rad) C

/-- Concrete `14 M`-remote exterior site predicate (`[SharpO4.txt:2557–2558]`):
strictly farther than `14 * M_rad` from every primary bad seed in `P_bad`. -/
def IsRemote14M (n : ℕ) (M_rad : ℝ) (P_bad : Finset (TorusSite n)) (z : TorusSite n) : Prop :=
  ∀ x ∈ P_bad, 14 * M_rad < torusL1Dist n z x

/-- **Concrete `50 M`-Footprint / `20 M` / `14 M` / `8 M` / `5 M` / `3 M` Primary-Pattern Geometry
on `TorusSite n` (`[SharpO4.txt:2364–2366, 2557–2558, 5036–5055]`):**
for any `M_rad ≥ 0` and any finite primary bad-site set `P_bad ⊆ TorusSite n`:
1. `cluster100M` partitions `P_bad` into nonempty subsets with strict `> 100 M` separation between
   distinct clusters;
2. distinct clusters have strictly **disjoint radius-`50 M` footprints** `footprint50M`;
3. distinct `20 M`-halos are pairwise disjoint with strict `> 60 M` separation between them;
4. every site within `5 M` (resp. `8 M`) of `P_bad` belongs to `assign5M` (resp. `statSquare8M`)
   of a UNIQUE cluster `C ∈ cluster100M`;
5. every `14 M`-remote site (`> 14 M` from `P_bad`) lies in `ext3M` and has strict `> 11 M`
   clearance from every hole site `w ∈ hole3M`! -/
public theorem primary_pattern_torus_geometry (n : ℕ) [NeZero n]
    {M_rad : ℝ} (hM : 0 ≤ M_rad) (P_bad : Finset (TorusSite n)) :
    let pat := cluster100M n M_rad P_bad
    (∀ C ∈ pat, C.Nonempty ∧ C ⊆ P_bad) ∧
    (pat.biUnion id = P_bad) ∧
    (∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      ∀ x ∈ C₁, ∀ y ∈ C₂, 100 * M_rad < torusL1Dist n x y) ∧
    (∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      Disjoint (footprint50M n M_rad C₁) (footprint50M n M_rad C₂)) ∧
    (∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      Disjoint (halo20M n M_rad C₁) (halo20M n M_rad C₂) ∧
      ∀ a ∈ halo20M n M_rad C₁, ∀ b ∈ halo20M n M_rad C₂, 60 * M_rad < torusL1Dist n a b) ∧
    (∀ z ∈ torusL1Ball n (5 * M_rad) P_bad,
      ∃! C, C ∈ pat ∧ z ∈ assign5M n M_rad C) ∧
    (∀ z ∈ torusL1Ball n (8 * M_rad) P_bad,
      ∃! C, C ∈ pat ∧ z ∈ statSquare8M n M_rad C) ∧
    (∀ z, IsRemote14M n M_rad P_bad z →
      z ∈ ext3M n M_rad P_bad ∧ ∀ w ∈ hole3M n M_rad P_bad, 11 * M_rad < torusL1Dist n z w) := by
  intro pat
  have hcomp_eq : ∀ u ∈ P_bad, ∀ v ∈ cluster100MOf n M_rad P_bad u,
      cluster100MOf n M_rad P_bad v = cluster100MOf n M_rad P_bad u := by
    intro u _ v hv
    have huv : Reach100M n M_rad P_bad u v := (Finset.mem_filter.mp hv).2
    ext w
    simp only [cluster100MOf, Finset.mem_filter]
    exact ⟨fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩,
           fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (reach100M_symm huv) huw⟩⟩
  have h1 : ∀ C ∈ pat, C.Nonempty ∧ C ⊆ P_bad := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩
    refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩,
      Finset.filter_subset _ _⟩
  have h2 : pat.biUnion id = P_bad := by
    ext u
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hu⟩; exact (h1 C hC).2 hu
    · intro hu
      exact ⟨cluster100MOf n M_rad P_bad u,
        Finset.mem_image.mpr ⟨u, hu, rfl⟩,
        Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩⟩
  have h3 : ∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      ∀ x ∈ C₁, ∀ y ∈ C₂, 100 * M_rad < torusL1Dist n x y := by
    intro C₁ hC₁ C₂ hC₂ hne x hx y hy
    by_contra hle
    push Not at hle
    rcases Finset.mem_image.mp hC₁ with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hC₂ with ⟨u₂, hu₂, rfl⟩
    have hxP : x ∈ P_bad := (Finset.mem_filter.mp hx).1
    have hyP : y ∈ P_bad := (Finset.mem_filter.mp hy).1
    have hxy : Reach100M n M_rad P_bad x y :=
      Relation.ReflTransGen.single ⟨hxP, hyP, hle⟩
    have hu₁y : Reach100M n M_rad P_bad u₁ y :=
      Relation.ReflTransGen.trans (Finset.mem_filter.mp hx).2 hxy
    have hy_in_1 : y ∈ cluster100MOf n M_rad P_bad u₁ :=
      Finset.mem_filter.mpr ⟨hyP, hu₁y⟩
    have heq : cluster100MOf n M_rad P_bad u₁ = cluster100MOf n M_rad P_bad u₂ := by
      rw [← hcomp_eq u₁ hu₁ y hy_in_1, hcomp_eq u₂ hu₂ y hy]
    exact hne heq
  have h3_fp : ∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      Disjoint (footprint50M n M_rad C₁) (footprint50M n M_rad C₂) := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun z hz1 hz2 => ?_
    rcases mem_torusL1Ball_iff.mp hz1 with ⟨x, hx, hxz⟩
    rcases mem_torusL1Ball_iff.mp hz2 with ⟨y, hy, hyz⟩
    have hxy := h3 C₁ hC₁ C₂ hC₂ hne x hx y hy
    have htri := torusL1Dist_triangle n x z y
    rw [torusL1Dist_symm n y z] at hyz
    linarith
  have h4 : ∀ C₁ ∈ pat, ∀ C₂ ∈ pat, C₁ ≠ C₂ →
      Disjoint (halo20M n M_rad C₁) (halo20M n M_rad C₂) ∧
      ∀ a ∈ halo20M n M_rad C₁, ∀ b ∈ halo20M n M_rad C₂, 60 * M_rad < torusL1Dist n a b := by
    intro C₁ hC₁ C₂ hC₂ hne
    have hsep : ∀ a ∈ halo20M n M_rad C₁, ∀ b ∈ halo20M n M_rad C₂,
        60 * M_rad < torusL1Dist n a b := by
      intro a ha b hb
      rcases mem_torusL1Ball_iff.mp ha with ⟨x, hx, hxa⟩
      rcases mem_torusL1Ball_iff.mp hb with ⟨y, hy, hyb⟩
      have hxy := h3 C₁ hC₁ C₂ hC₂ hne x hx y hy
      have htri1 := torusL1Dist_triangle n x a y
      have htri2 := torusL1Dist_triangle n a b y
      rw [torusL1Dist_symm n y b] at hyb
      linarith
    refine ⟨Finset.disjoint_left.mpr fun a ha1 ha2 => ?_, hsep⟩
    have hgt := hsep a ha1 a ha2
    rw [torusL1Dist_self] at hgt
    linarith
  have h5_gen : ∀ R : ℝ, R ≤ 50 * M_rad →
      ∀ z ∈ torusL1Ball n R P_bad, ∃! C, C ∈ pat ∧ z ∈ torusL1Ball n R C := by
    intro R hR z hz
    rcases mem_torusL1Ball_iff.mp hz with ⟨x, hx, hxz⟩
    let C₀ := cluster100MOf n M_rad P_bad x
    have hC₀_mem : C₀ ∈ pat := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hx_C₀ : x ∈ C₀ := Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    refine ⟨C₀, ⟨hC₀_mem, mem_torusL1Ball_iff.mpr ⟨x, hx_C₀, hxz⟩⟩, ?_⟩
    rintro C ⟨hC_mem, hzC⟩
    by_contra hne
    rcases mem_torusL1Ball_iff.mp hzC with ⟨y, hy, hyz⟩
    have hxy := h3 C hC_mem C₀ hC₀_mem hne y hy x hx_C₀
    have htri := torusL1Dist_triangle n y z x
    rw [torusL1Dist_symm n x z] at hxz
    linarith
  have h6 : ∀ z, IsRemote14M n M_rad P_bad z →
      z ∈ ext3M n M_rad P_bad ∧ ∀ w ∈ hole3M n M_rad P_bad, 11 * M_rad < torusL1Dist n z w := by
    intro z hrem
    have hhole_clear : ∀ w ∈ hole3M n M_rad P_bad, 11 * M_rad < torusL1Dist n z w := by
      intro w hw
      rcases mem_torusL1Ball_iff.mp hw with ⟨x, hx, hxw⟩
      have hzx := hrem x hx
      have htri := torusL1Dist_triangle n z w x
      rw [torusL1Dist_symm n x w] at hxw
      linarith
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun hzh => ?_⟩, hhole_clear⟩
    have hlt := hhole_clear z hzh
    rw [torusL1Dist_self] at hlt
    linarith
  exact ⟨h1, h2, h3, h3_fp, h4, h5_gen (5 * M_rad) (by linarith),
    h5_gen (8 * M_rad) (by linarith), h6⟩

/-! ### 5. Volume-Independent 2D Torus Exponential Sum & Remote Hole-Resolvent Decoupling -/

private lemma zmod_exp_dist_sum_le (n : ℕ) [NeZero n] (a : ZMod n) {r : ℝ} (hr : 0 < r) :
    ∑ b : ZMod n, Real.exp (-r * (zmodDist n a b : ℝ)) ≤ 2 / (1 - Real.exp (-r)) := by
  have hq_lt1 : Real.exp (-r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-r) := by linarith
  have hgeom : ∀ (f : ZMod n → ZMod n), Function.Bijective f →
      ∑ b : ZMod n, Real.exp (-r * ((f b).val : ℝ)) ≤ 1 / (1 - Real.exp (-r)) := by
    intro f hf
    have h1 : ∑ b : ZMod n, Real.exp (-r * ((f b).val : ℝ)) =
        ∑ u : ZMod n, Real.exp (-r * (u.val : ℝ)) :=
      Fintype.sum_bijective f hf _ _ fun _ => rfl
    rw [h1]
    have h2 : ∑ u : ZMod n, Real.exp (-r * (u.val : ℝ)) =
        ∑ k ∈ Finset.range n, (Real.exp (-r)) ^ k := by
      refine Finset.sum_bij (fun (u : ZMod n) _ => u.val)
        (fun u _ => Finset.mem_range.mpr u.val_lt)
        (fun _ _ _ _ h => ZMod.val_injective n h)
        (fun k hk => ⟨(k : ZMod n), Finset.mem_univ _,
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun u _ => by rw [← Real.exp_nat_mul]; congr 1; ring)
    rw [h2, geom_sum_eq (ne_of_lt hq_lt1)]
    have hpow_nn : 0 ≤ (Real.exp (-r)) ^ n := pow_nonneg (Real.exp_pos _).le n
    have hrew : ((Real.exp (-r)) ^ n - 1) / (Real.exp (-r) - 1) =
        (1 - (Real.exp (-r)) ^ n) / (1 - Real.exp (-r)) := by
      field_simp [hden_pos.ne', (show Real.exp (-r) - 1 ≠ 0 by linarith)]
      ring
    rw [hrew]
    exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
  have hpt : ∀ b : ZMod n, Real.exp (-r * (zmodDist n a b : ℝ)) ≤
      Real.exp (-r * ((a - b).val : ℝ)) + Real.exp (-r * ((b - a).val : ℝ)) := by
    intro b
    unfold zmodDist
    rcases le_total (a - b).val (b - a).val with h | h
    · rw [min_eq_left h]; linarith [Real.exp_pos (-r * ((b - a).val : ℝ))]
    · rw [min_eq_right h]; linarith [Real.exp_pos (-r * ((a - b).val : ℝ))]
  calc ∑ b : ZMod n, Real.exp (-r * (zmodDist n a b : ℝ))
      ≤ ∑ b : ZMod n, (Real.exp (-r * ((a - b).val : ℝ)) + Real.exp (-r * ((b - a).val : ℝ))) :=
        Finset.sum_le_sum fun b _ => hpt b
    _ = (∑ b : ZMod n, Real.exp (-r * ((a - b).val : ℝ))) +
        (∑ b : ZMod n, Real.exp (-r * ((b - a).val : ℝ))) := Finset.sum_add_distrib
    _ ≤ 1 / (1 - Real.exp (-r)) + 1 / (1 - Real.exp (-r)) := by
        refine add_le_add (hgeom (fun b => a - b) ⟨fun x y h => by linear_combination -h,
            fun y => ⟨a - y, by ring⟩⟩)
          (hgeom (fun b => b - a) ⟨fun x y h => by linear_combination h,
            fun y => ⟨y + a, by ring⟩⟩)
    _ = 2 / (1 - Real.exp (-r)) := by ring

/-- **Volume-Independent 2D Torus Exponential Kernel Sum:**
for ANY period `n ≥ 1`, any site `x : TorusSite n`, and any rate `r > 0`,
`∑ w : TorusSite n, Real.exp (-r * torusL1Dist n x w) ≤ (2 / (1 - Real.exp (-r))) ^ 2`. -/
public theorem torus_exp_l1_sum_le (n : ℕ) [NeZero n] (x : TorusSite n) {r : ℝ} (hr : 0 < r) :
    ∑ w : TorusSite n, Real.exp (-r * torusL1Dist n x w) ≤
      (2 / (1 - Real.exp (-r))) ^ 2 := by
  have hprod : ∑ w : TorusSite n, Real.exp (-r * torusL1Dist n x w) =
      (∑ b₁ : ZMod n, Real.exp (-r * (zmodDist n x.1 b₁ : ℝ))) *
      (∑ b₂ : ZMod n, Real.exp (-r * (zmodDist n x.2 b₂ : ℝ))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    unfold torusL1Dist
    rw [mul_add, Real.exp_add]
  rw [hprod, sq]
  have h1 := zmod_exp_dist_sum_le n x.1 hr
  have h2 := zmod_exp_dist_sum_le n x.2 hr
  have hden : 0 < 1 - Real.exp (-r) := by linarith [Real.exp_lt_one_iff.mpr (show -r < 0 by linarith)]
  exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity)

/-- **Volume-Independent Remote Hole-Resolvent Decoupling (`[SharpO4 §5.2–5.3]`):**
plugging the concrete `3 M`-hole set `H_hole = hole3M (m * L) M_rad P_bad` directly into
`FrozenAngleChartsAndHoleResolvent30B.hole_exterior_inv_sub_torusC_le`, proves that for EVERY
pair of `14 M`-remote sites `x, y` (`> 14 * M_rad` from `P_bad`, hence `> 11 * M_rad` from
every hole site, giving `(1/2 + 1) * 11 M = 16.5 M ≥ 14 M`), the exterior-vs-full covariance
difference decays exponentially in `14 * M_rad` with a constant COMPLETELY INDEPENDENT of `m`,
`h`, and `|P_bad|`! -/
public theorem primary_pattern_remote_resolvent_decoupling {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] {M_rad : ℝ} (hM : 0 ≤ M_rad)
    (P_bad : Finset (TorusSite (m * L)))
    (x y : TorusSite (m * L))
    (hx_rem : IsRemote14M (m * L) M_rad P_bad x)
    (hy_rem : IsRemote14M (m * L) M_rad P_bad y) :
    let H_hole := hole3M (m * L) M_rad P_bad
    have hx_ext : x ∈ holeExteriorSites m L H_hole :=
      (primary_pattern_torus_geometry (m * L) hM P_bad).2.2.2.2.2.2.2 x hx_rem |>.1
    have hy_ext : y ∈ holeExteriorSites m L H_hole :=
      (primary_pattern_torus_geometry (m * L) hM P_bad).2.2.2.2.2.2.2 y hy_rem |>.1
    |(holeExteriorMatrix fam h m H_hole)⁻¹ ⟨x, hx_ext⟩ ⟨y, hy_ext⟩ - torusC fam h m x y| ≤
      (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
        (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2 *
        Real.exp (-holeCTRate fam * (14 * M_rad)) := by
  intro H_hole hx_ext hy_ext
  have hbase := hole_exterior_inv_sub_torusC_le hL fam hL_hist h m H_hole
    ⟨x, hx_ext⟩ ⟨y, hy_ext⟩
  set α := holeCTRate fam
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hgeo := (primary_pattern_torus_geometry (m * L) hM P_bad).2.2.2.2.2.2.2
  have hsum_le :
      ∑ w ∈ H_hole, Real.exp (-α * (torusL1Dist (m * L) x w + torusL1Dist (m * L) w y)) ≤
        (2 / (1 - Real.exp (-(α / 2)))) ^ 2 * Real.exp (-α * (14 * M_rad)) := by
    have hpt : ∀ w ∈ H_hole,
        Real.exp (-α * (torusL1Dist (m * L) x w + torusL1Dist (m * L) w y)) ≤
          Real.exp (-(α / 2) * torusL1Dist (m * L) x w) * Real.exp (-α * (14 * M_rad)) := by
      intro w hw
      have hxw : 11 * M_rad < torusL1Dist (m * L) x w := (hgeo x hx_rem).2 w hw
      have hwy : 11 * M_rad < torusL1Dist (m * L) w y := by
        rw [torusL1Dist_symm]; exact (hgeo y hy_rem).2 w hw
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc ∑ w ∈ H_hole, Real.exp (-α * (torusL1Dist (m * L) x w + torusL1Dist (m * L) w y))
        ≤ ∑ w ∈ H_hole,
            Real.exp (-(α / 2) * torusL1Dist (m * L) x w) * Real.exp (-α * (14 * M_rad)) :=
          Finset.sum_le_sum hpt
      _ = (∑ w ∈ H_hole, Real.exp (-(α / 2) * torusL1Dist (m * L) x w)) *
            Real.exp (-α * (14 * M_rad)) := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ w : TorusSite (m * L), Real.exp (-(α / 2) * torusL1Dist (m * L) x w)) *
            Real.exp (-α * (14 * M_rad)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
      _ ≤ (2 / (1 - Real.exp (-(α / 2)))) ^ 2 * Real.exp (-α * (14 * M_rad)) :=
          mul_le_mul_of_nonneg_right (torus_exp_l1_sum_le (m * L) x (by linarith))
            (Real.exp_pos _).le
  have hpre_nn : 0 ≤ (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) := by
    have hc := holePrecLowerConst_pos hL
    have hk : 0 ≤ famKExpConst fam := by
      unfold famKExpConst
      have := fam.hm_op; have := fam.hC0; have := fam.hC1; have := fam.hC2
      have := fam.hC_M; have := fam.hC_hist; positivity
    positivity
  calc |(holeExteriorMatrix fam h m H_hole)⁻¹ ⟨x, hx_ext⟩ ⟨y, hy_ext⟩ - torusC fam h m x y|
      ≤ (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
          ∑ w ∈ H_hole, Real.exp (-α * (torusL1Dist (m * L) x w + torusL1Dist (m * L) w y)) :=
        hbase
    _ ≤ (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
          ((2 / (1 - Real.exp (-(α / 2)))) ^ 2 * Real.exp (-α * (14 * M_rad))) :=
        mul_le_mul_of_nonneg_left hsum_le hpre_nn
    _ = (4 / holePrecLowerConst L ^ 2) * (famKExpConst fam + Real.exp 1) *
          (2 / (1 - Real.exp (-(α / 2)))) ^ 2 * Real.exp (-α * (14 * M_rad)) := by ring

/-! ### 6. Smooth-`Δ` Deficit Sign Identity & Compensated Path `P_{o, z}` `C^8` Norm (`[SharpO4 (5.40)–(5.43)]`) -/

/-- Exact `C^8` path-compensation constant `16 * ∑_{n=0}^8 2^n + compensatorSoConst`. -/
noncomputable def compensatedPathC8Const : ℝ :=
  16 * (∑ n ∈ Finset.range 9, (2 : ℝ) ^ n) + compensatorSoConst

/-- **Smooth-`Δ` Deficit Sign Identity & Compensated Path `P_{o, z}` `C^8` Norm:**
1. With deficit `D = F - E` and `F - S_tot = P_sm + P_bad` (`E - S_tot = P_sm + P_bad - D`),
   the coupling shift `Δ * (E - S_tot)` splits with exact opposite signs as
   `Δ * (E - S_tot) = Δ * P_sm + (Δ * P_bad - Δ * D)` (and its negative as
   `-(Δ * (E - S_tot)) = -(Δ * P_sm) + (-(Δ * P_bad) + Δ * D)`), so the multiplicative
   correction carries opposite signs on `(1 - χ) P_{o, z}` and the deficit `D`.
2. For `0 < t ≤ 1`, `r ≥ 0`, `R = 1 + r ≥ 1`, any path `Q(o + g z) - Q(o)` whose order-0 norm is
   `≤ 4 * R * t` and mixed `n`-th derivatives (`1 ≤ n ≤ 8`) are `≤ 2 * (t * R^8)^n` satisfies
   common order-`0..8` bound `4 * t * R^(8*n + 1)`, squared-norm derivative bound
   `≤ 16 * 2^n * t^2 * R^(8*n + 2) ≤ 16 * 2^n * t^2 * R^66`, and compensated `C^8` norm
   `[P_{o, z}]_8 ≤ compensatedPathC8Const * t^2 * R^66`! -/
public theorem delta_deficit_sign_and_path_c8_bound
    {t r : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) (hr : 0 ≤ r)
    (dq : Fin 8 → ℕ → ℝ) (dSq dSo : ℕ → ℝ)
    (hdq0 : ∀ g, |dq g 0| ≤ 4 * (1 + r) * t)
    (hdq_pos : ∀ g n, 1 ≤ n → n ≤ 8 → |dq g n| ≤ 2 * (t * (1 + r) ^ 8) ^ n)
    (hLeib : ∀ n, n ≤ 8 →
      |dSq n| ≤ (1 / 8 : ℝ) * ∑ g : Fin 8,
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |dq g k| * |dq g (n - k)|)
    (hSo : ∑ n ∈ Finset.range 9, |dSo n| ≤ compensatorSoConst * t ^ 2) :
    let R := 1 + r
    (∀ Δ E F S_tot P_sm P_bad : ℝ,
      F - S_tot = P_sm + P_bad →
      Δ * (E - S_tot) = Δ * P_sm + (Δ * P_bad - Δ * (F - E)) ∧
      -(Δ * (E - S_tot)) = -(Δ * P_sm) + (-(Δ * P_bad) + Δ * (F - E))) ∧
    (∀ n, n ≤ 8 → |dSq n| ≤ 16 * (2 : ℝ) ^ n * t ^ 2 * R ^ (8 * n + 2)) ∧
    (∑ n ∈ Finset.range 9, |dSq n - (r ^ 2) * dSo n| ≤
      (16 * (∑ n ∈ Finset.range 9, (2 : ℝ) ^ n) + compensatorSoConst) * t ^ 2 * R ^ 66) := by
  intro R
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  have hdq_all : ∀ g n, n ≤ 8 → |dq g n| ≤ 4 * t * R ^ (8 * n + 1) := by
    intro g n hn
    cases n with
    | zero =>
      have h0 := hdq0 g
      simpa [R, mul_comm, mul_left_comm, mul_assoc] using h0
    | succ k =>
      have h1 := hdq_pos g (k + 1) (Nat.succ_pos k) hn
      have ht_pow : t ^ (k + 1) ≤ t := by
        rw [pow_succ']; nlinarith [pow_le_one₀ ht_pos.le ht_le (n := k)]
      have hR_le : R ^ (8 * (k + 1)) ≤ R ^ (8 * (k + 1) + 1) :=
        pow_le_pow_right₀ hR_ge1 (Nat.le_succ _)
      calc |dq g (k + 1)|
          ≤ 2 * (t * R ^ 8) ^ (k + 1) := h1
        _ = 2 * (t ^ (k + 1) * R ^ (8 * (k + 1))) := by rw [mul_pow, ← pow_mul]
        _ ≤ 2 * (t * R ^ (8 * (k + 1) + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact mul_le_mul ht_pow hR_le (by positivity) ht_pos.le
        _ ≤ 4 * t * R ^ (8 * (k + 1) + 1) := by
            have : 0 ≤ t * R ^ (8 * (k + 1) + 1) := by positivity
            linarith
  have hdSq_bd : ∀ n, n ≤ 8 → |dSq n| ≤ 16 * (2 : ℝ) ^ n * t ^ 2 * R ^ (8 * n + 2) := by
    intro n hn
    have hbin : ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℝ) * (4 * t * R ^ (8 * k + 1)) * (4 * t * R ^ (8 * (n - k) + 1)) =
        16 * (2 : ℝ) ^ n * t ^ 2 * R ^ (8 * n + 2) := by
      have h2 : (2 : ℝ) ^ n = (1 + 1 : ℝ) ^ n := by norm_num
      rw [h2, add_pow, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : 8 * k + 1 + (8 * (n - k) + 1) = 8 * n + 2 := by omega
      have hRpow : R ^ (8 * k + 1) * R ^ (8 * (n - k) + 1) = R ^ (8 * n + 2) := by
        rw [← pow_add, hexp]
      calc (Nat.choose n k : ℝ) * (4 * t * R ^ (8 * k + 1)) * (4 * t * R ^ (8 * (n - k) + 1))
          = (Nat.choose n k : ℝ) * 16 * t ^ 2 * (R ^ (8 * k + 1) * R ^ (8 * (n - k) + 1)) := by ring
        _ = (Nat.choose n k : ℝ) * 16 * t ^ 2 * R ^ (8 * n + 2) := by rw [hRpow]
        _ = 16 * (1 ^ k * 1 ^ (n - k) * (Nat.choose n k : ℝ)) * t ^ 2 * R ^ (8 * n + 2) := by
            simp only [one_pow, one_mul]; ring
    calc |dSq n|
        ≤ (1 / 8 : ℝ) * ∑ g : Fin 8,
            ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * |dq g k| * |dq g (n - k)| :=
          hLeib n hn
      _ ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8,
            ∑ k ∈ Finset.range (n + 1),
              (Nat.choose n k : ℝ) * (4 * t * R ^ (8 * k + 1)) * (4 * t * R ^ (8 * (n - k) + 1)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
            Finset.sum_le_sum fun k hk => ?_) (by norm_num)
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h1 := hdq_all g k (le_trans hk_le hn)
          have h2 := hdq_all g (n - k) (le_trans (Nat.sub_le n k) hn)
          have hc_nn : (0 : ℝ) ≤ (Nat.choose n k : ℝ) := Nat.cast_nonneg _
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc_nn) h2 (abs_nonneg _) (by positivity)
      _ = (1 / 8 : ℝ) * (8 * (16 * (2 : ℝ) ^ n * t ^ 2 * R ^ (8 * n + 2))) := by
          simp_rw [hbin, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
      _ = 16 * (2 : ℝ) ^ n * t ^ 2 * R ^ (8 * n + 2) := by ring
  refine ⟨fun Δ E F S_tot P_sm P_bad hFS =>
    ⟨by linear_combination Δ * hFS, by linear_combination -Δ * hFS⟩, hdSq_bd, ?_⟩
  have hr2_le : r ^ 2 ≤ R ^ 66 := by
    have h1 : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr (by dsimp only [R]; linarith) 2
    exact h1.trans (pow_le_pow_right₀ hR_ge1 (by omega))
  calc ∑ n ∈ Finset.range 9, |dSq n - r ^ 2 * dSo n|
      ≤ ∑ n ∈ Finset.range 9, (|dSq n| + r ^ 2 * |dSo n|) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have h := abs_sub (dSq n) (r ^ 2 * dSo n)
        rwa [abs_mul, abs_of_nonneg (sq_nonneg r)] at h
    _ = (∑ n ∈ Finset.range 9, |dSq n|) + r ^ 2 * (∑ n ∈ Finset.range 9, |dSo n|) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ n ∈ Finset.range 9, 16 * (2 : ℝ) ^ n * t ^ 2 * R ^ 66) +
          R ^ 66 * (compensatorSoConst * t ^ 2) := by
        refine add_le_add (Finset.sum_le_sum fun n hn => ?_) ?_
        · have hn8 : n ≤ 8 := by have := Finset.mem_range.mp hn; omega
          have hpow : R ^ (8 * n + 2) ≤ R ^ 66 := pow_le_pow_right₀ hR_ge1 (by omega)
          exact (hdSq_bd n hn8).trans (mul_le_mul_of_nonneg_left hpow (by positivity))
        · exact mul_le_mul hr2_le hSo (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
    _ = (16 * (∑ n ∈ Finset.range 9, (2 : ℝ) ^ n) + compensatorSoConst) * t ^ 2 * R ^ 66 := by
        have hsum_eq : ∑ n ∈ Finset.range 9, 16 * (2 : ℝ) ^ n * t ^ 2 * R ^ 66 =
            (16 * ∑ n ∈ Finset.range 9, (2 : ℝ) ^ n) * t ^ 2 * R ^ 66 := by
          rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        rw [hsum_eq]; ring

end PCMMassGap
