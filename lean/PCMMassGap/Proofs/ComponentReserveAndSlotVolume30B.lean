-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
public import PCMMassGap.Proofs.BlockMeanReserveAndHistory30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Log-Det & Inverse Derivatives Along Interpolation, Componentwise Failed-Mask & Long-Chord Linear Reserve, 7-Slot Volume Bound `C_R` & All-Good Small-Ball Kinetic Bound `C_E = 4`

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) discharging
four exact analytical estimates for Section 3 (`[SharpO4 §5.2–5.6]`, `v1.tex:870–1015`):

1. **Matrix Log-Determinant & Inverse First Derivatives Along Covariance Interpolation
   (`cov_interp_logdet_and_inv_deriv`):**
   - For symmetric positive-definite `S` (`B = S⁻¹`) and symmetric `H`, applies
     `WindowResolvent30B.log_det_one_add_nonhermitian_of_pd_factor` (`R = 1`) and
     `WindowResolvent30B.neumann_inverse_remainder_bound` (`R = 2`) with `E = δ * (B * H)` to
     prove exact `HasDerivAt`:
     - `HasDerivAt (fun δ => Real.log (S + δ • H).det) (Matrix.trace (B * H)) 0`,
     - `HasDerivAt (fun δ => (S + δ • H).det) (S.det * Matrix.trace (B * H)) 0`,
     - `HasDerivAt (fun δ => (S + δ • H)⁻¹ i j) (-(B * H * B) i j) 0`,
     supplying `B' = -B H B` and `detS' = det S * tr(B H)` directly to `protected_chart_log_density_deriv`!
2. **Componentwise Failed-Mask & Long-Chord Linear Reserve Account
   (`component_failed_mask_witness_loss_le`, `component_long_chord_reserve_before_seed_count`):**
   - Using `PrintedMandatoryCover30B.endpointMinDist_ball_card_le` and
     `BlockMeanReserveAndHistory30B.failed_mask_witness_cost_le`, proves for any failed-mask edge
     set `D` witnessed by bad input edges `U` (`r_f > t`):
     `t² * |D| ≤ 4 * C_w * t * ∑_{f ∈ U} r_f` (`C_w = 8 * (5 + 4 * R_*)²`),
     and splits the numerical `ℓ_s` row sum into chords `≤ t` and `> t` to obtain
     `∑_{e ∈ D} (A t / L) * ‖X₂,e‖ ≤ A * (4 * C_w * B_r + B_c) * (t / L) * ∑_{f ∈ U} r_f`.
   - Deducts both `1/L` losses (failed masks + projection errors) and the large-block small-chord
     cost `2 * A_proj * C_mean * L * (t / T) * t * S`, retaining `(d₀ / 8) * t * S` BEFORE
     converting to a seed count, yielding the common seed coefficient
     `min(c₀ / 64, d₀ / 8, W² / 8, c₀ / 2 - d₀)`.
3. **Explicit 7-Slot Volume Bound `C_R` (`u_pow_four_le_exp_weight`, `seven_slot_volume_bound_CR`):**
   - Proves `u^4 ≤ (1 + u)^2 * (2 / σ^2) * exp(σ * u)` (`u ≥ 0, σ > 0`) and `b * t^4 ≤ 2`
     eventually on `[H/2, 2H]`, giving an explicit uniform volume cap `C_R` across all 7 canonical
     slots (`b P_4, b P_5, b P_6, I_2, I_3, I_4, b⁻¹ J_2`) plus regular errors!
4. **All-Good Exact Small-Ball Kinetic Energy Bound `C_E = 4` (`torusK_quad_le_sum_sq`,
   `all_good_torusK_small_ball_bound`):**
   - Setting `u = 0` in `TorusPeriodizedOperators30B.torus_one_step_schur_quad` + nonnegativity
     from `DihedralPacketAndSchurCov30B.torusK_quad_nonneg_and_d4_invariant`, proves
     `⟨v, torusK fam (h + 1) m v⟩ ≤ ∑ Y, (v Y)^2` (zero history ratio needed!).
   - Summing over real & imaginary entries of `M.ρ (V x) - 1` proves that the full all-good
     `torusK` energy is `≤ m² / (2 H) ≤ 4 m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`, matching
     the `h = 0` constant `C_E = 4`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open Filter

/-! ### 1. Matrix Log-Determinant & Inverse First Derivatives Along Covariance Interpolation -/

private lemma hasDerivAt_of_quadratic_remainder {f : ℝ → ℝ} {L : ℝ} {C r : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r)
    (hrem : ∀ δ : ℝ, |δ| < r → |f δ - f 0 - δ * L| ≤ C * δ ^ 2) :
    HasDerivAt f L 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min r (ε / (C + 1))
  have hη_pos : 0 < η := lt_min hr (div_pos hε (by linarith only [hC]))
  refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball (0 : ℝ) η \ {0},
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds 0 hη_pos) {0}, fun δ hδ => ?_⟩
  have hδ_lt : |δ| < η := by simpa [Metric.mem_ball, Real.dist_eq] using hδ.1
  have hδ_ne : δ ≠ 0 := by simpa using hδ.2
  have hδ_r : |δ| < r := lt_of_lt_of_le hδ_lt (min_le_left _ _)
  have hδ_eps : |δ| < ε / (C + 1) := lt_of_lt_of_le hδ_lt (min_le_right _ _)
  rw [Real.dist_eq, smul_eq_mul, zero_add]
  have hrew : δ⁻¹ * (f δ - f 0) - L = (f δ - f 0 - δ * L) / δ := by
    field_simp [hδ_ne]
  rw [hrew, abs_div]
  have h1 := hrem δ hδ_r
  have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne
  calc |f δ - f 0 - δ * L| / |δ|
      ≤ (C * δ ^ 2) / |δ| := div_le_div_of_nonneg_right h1 hδ_abs_pos.le
    _ = C * |δ| := by
        rw [← sq_abs, sq, mul_div_assoc, mul_div_cancel_right₀ _ hδ_abs_pos.ne']
    _ ≤ (C + 1) * |δ| := mul_le_mul_of_nonneg_right (by linarith) hδ_abs_pos.le
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hδ_eps (by linarith only [hC])
    _ = ε := by field_simp [(show C + 1 ≠ 0 by linarith only [hC])]

/-- **Matrix Log-Determinant & Inverse First Derivatives Along Covariance Interpolation:**
for ANY symmetric positive-definite `S : Matrix (Fin k) (Fin k) ℝ` with `B = S⁻¹` (`B.IsHermitian`,
`B * S = 1`, `b_min ‖v‖² ≤ ⟨v, B v⟩`) and ANY symmetric `H : Matrix (Fin k) (Fin k) ℝ`:
1. `HasDerivAt (fun δ => Real.log (S + δ • H).det) (Matrix.trace (B * H)) 0`,
2. `HasDerivAt (fun δ => (S + δ • H).det) (S.det * Matrix.trace (B * H)) 0`,
3. `∀ i j, HasDerivAt (fun δ => (S + δ • H)⁻¹ i j) (-(B * H * B) i j) 0`! -/
public theorem cov_interp_logdet_and_inv_deriv {k : ℕ}
    (S B H : Matrix (Fin k) (Fin k) ℝ)
    (hS : S.IsHermitian) (hB : B.IsHermitian) (hH : H.IsHermitian)
    (hBS : B * S = 1) (hS_det_pos : 0 < S.det)
    {b_min : ℝ} (hb_pos : 0 < b_min)
    (hBlo : ∀ v : Fin k → ℝ, b_min * (∑ i : Fin k, v i ^ 2) ≤ dotProduct v (B *ᵥ v)) :
    HasDerivAt (fun δ : ℝ => Real.log (S + δ • H).det) (Matrix.trace (B * H)) 0 ∧
    HasDerivAt (fun δ : ℝ => (S + δ • H).det) (S.det * Matrix.trace (B * H)) 0 ∧
    (∀ i j : Fin k, HasDerivAt (fun δ : ℝ => (S + δ • H)⁻¹ i j) (-(B * H * B) i j) 0) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin k) (α := ℝ)
  let M_norm : ℝ := ‖B * H‖
  have hM_nn : 0 ≤ M_norm := norm_nonneg _
  let r : ℝ := 1 / (2 * (M_norm + 1))
  have hr_pos : 0 < r := by positivity
  have hrow_le_norm : ∀ (A : Matrix (Fin k) (Fin k) ℝ) (i : Fin k),
      ∑ j : Fin k, |A i j| ≤ ‖A‖ := fun A i => by
    have hsup : ∑ j : Fin k, ‖A i j‖₊ ≤ Finset.univ.sup fun x : Fin k => ∑ y : Fin k, ‖A x y‖₊ :=
      Finset.le_sup (f := fun x : Fin k => ∑ y : Fin k, ‖A x y‖₊) (Finset.mem_univ i)
    rw [Matrix.linfty_opNorm_def]
    have hcoe := NNReal.coe_le_coe.mpr hsup
    simpa [NNReal.coe_sum, Real.norm_eq_abs] using hcoe
  have hnorm_le_of_row : ∀ (A : Matrix (Fin k) (Fin k) ℝ) (C : ℝ), 0 ≤ C →
      (∀ i : Fin k, ∑ j : Fin k, |A i j| ≤ C) → ‖A‖ ≤ C := fun A C hC hrow => by
    rw [Matrix.linfty_opNorm_def]
    have hnn : (Finset.univ.sup fun x : Fin k => ∑ y : Fin k, ‖A x y‖₊) ≤ ⟨C, hC⟩ := by
      refine Finset.sup_le fun x _ => ?_
      have hx : ((∑ y : Fin k, ‖A x y‖₊ : NNReal) : ℝ) ≤ ((⟨C, hC⟩ : NNReal) : ℝ) := by
        simpa [NNReal.coe_sum, Real.norm_eq_abs] using hrow x
      exact NNReal.coe_le_coe.mp hx
    exact NNReal.coe_le_coe.mpr hnn
  have hentry_le_norm : ∀ (A : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k),
      |A i j| ≤ ‖A‖ := fun A i j => by
    have h1 : |A i j| ≤ ∑ y : Fin k, |A i y| :=
      Finset.single_le_sum (f := fun y => |A i y|) (fun y _ => abs_nonneg _) (Finset.mem_univ j)
    exact h1.trans (hrow_le_norm A i)
  have hsmall_δ : ∀ δ : ℝ, |δ| < r → |δ| * M_norm < 1 / 2 := fun δ hδ => by
    have h1 : |δ| * (M_norm + 1) < 1 / 2 := by
      have hpos : 0 < M_norm + 1 := by linarith only [hM_nn]
      have h2 := mul_lt_mul_of_pos_right hδ hpos
      have h3 : r * (M_norm + 1) = 1 / 2 := by dsimp only [r]; field_simp [hpos.ne']
      linarith only [h2, h3]
    nlinarith only [h1, abs_nonneg δ]
  -- 1. Log-determinant derivative via `log_det_one_add_nonhermitian_of_pd_factor` (`R = 1`)
  have hlog_rem : ∀ δ : ℝ, |δ| < r →
      |Real.log (S + δ • H).det - Real.log S.det - δ * (B * H).trace| ≤
        ((k : ℝ) * M_norm ^ 2) * δ ^ 2 := by
    intro δ hδ
    let C_s : Matrix (Fin k) (Fin k) ℝ := S + δ • H
    have hCs_herm : C_s.IsHermitian := by
      change (S + δ • H)ᴴ = S + δ • H
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hS.eq, hH.eq]
    have hE_eq : B * C_s - 1 = δ • (B * H) := by
      dsimp only [C_s]
      rw [Matrix.mul_add, hBS, Matrix.mul_smul, add_sub_cancel_left]
    let ρ : ℝ := |δ| * M_norm
    have hρ_lt_half : ρ < 1 / 2 := hsmall_δ δ hδ
    have hρ_lt1 : ρ < 1 := by linarith only [hρ_lt_half]
    have hrow_E : ∀ i : Fin k, ∑ j : Fin k, |(B * C_s - 1) i j| ≤ ρ := fun i => by
      rw [hE_eq]
      have h1 : ∑ j : Fin k, |(δ • (B * H)) i j| = |δ| * ∑ j : Fin k, |(B * H) i j| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by simp [abs_mul]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hrow_le_norm (B * H) i) (abs_nonneg δ)
    have hld := log_det_one_add_nonhermitian_of_pd_factor B C_s hB hCs_herm b_min hb_pos hBlo
      ρ hρ_lt1 hrow_E 1
    have h1E : 1 + (B * C_s - 1) = B * C_s := by abel
    have hB_det : B.det * S.det = 1 := by rw [← Matrix.det_mul, hBS, Matrix.det_one]
    have hB_det_pos : 0 < B.det := by
      have : B.det = S.det⁻¹ := by field_simp [hS_det_pos.ne']; linarith only [hB_det]
      rw [this]; exact inv_pos.mpr hS_det_pos
    have hCs_det_pos : 0 < C_s.det := by
      have hpos := hld.1
      rw [h1E, Matrix.det_mul] at hpos
      exact pos_of_mul_pos_right hpos hB_det_pos.le
    have hlog_eq : Real.log (1 + (B * C_s - 1)).det = Real.log C_s.det - Real.log S.det := by
      rw [h1E, Matrix.det_mul, Real.log_mul hB_det_pos.ne' hCs_det_pos.ne']
      have hlogB : Real.log B.det = -Real.log S.det := by
        have h1 : Real.log B.det + Real.log S.det = 0 := by
          rw [← Real.log_mul hB_det_pos.ne' hS_det_pos.ne', hB_det, Real.log_one]
        linarith only [h1]
      linarith only [hlogB]
    have hsum1 : ∑ j ∈ Finset.Icc (1 : ℕ) 1, (-1 : ℝ) ^ (j + 1) * ((B * C_s - 1) ^ j).trace / (j : ℝ) =
        δ * (B * H).trace := by
      simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, div_one, hE_eq,
        Matrix.trace_smul, smul_eq_mul]
      norm_num
    have hbd := hld.2
    rw [hlog_eq, hsum1, Fintype.card_fin] at hbd
    have hden_ge1 : (1 : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) * (1 - ρ) := by
      push_cast; linarith only [hρ_lt_half]
    have hnum_nn : 0 ≤ (k : ℝ) * ρ ^ (1 + 1) := by positivity
    have hdiv_le : (k : ℝ) * ρ ^ (1 + 1) / ((((1 : ℕ) : ℝ) + 1) * (1 - ρ)) ≤ (k : ℝ) * ρ ^ 2 := by
      have h1 : (k : ℝ) * ρ ^ (1 + 1) / ((((1 : ℕ) : ℝ) + 1) * (1 - ρ)) ≤
          (k : ℝ) * ρ ^ (1 + 1) / 1 :=
        div_le_div_of_nonneg_left hnum_nn zero_lt_one hden_ge1
      simpa using h1
    have hρ2 : (k : ℝ) * ρ ^ 2 = ((k : ℝ) * M_norm ^ 2) * δ ^ 2 := by
      dsimp only [ρ]; rw [mul_pow, sq_abs]; ring
    exact hbd.trans (hdiv_le.trans_eq hρ2)
  have hlog_deriv : HasDerivAt (fun δ : ℝ => Real.log (S + δ • H).det) (B * H).trace 0 := by
    have h0 : Real.log (S + (0 : ℝ) • H).det = Real.log S.det := by simp
    refine hasDerivAt_of_quadratic_remainder (by positivity : 0 ≤ (k : ℝ) * M_norm ^ 2) hr_pos ?_
    intro δ hδ; rw [h0]; exact hlog_rem δ hδ
  -- 2. Determinant derivative by exponentiating `log det` on `(-r, r)`!
  have hdet_deriv : HasDerivAt (fun δ : ℝ => (S + δ • H).det) (S.det * (B * H).trace) 0 := by
    have hexp_d : HasDerivAt (fun δ : ℝ => Real.exp (Real.log (S + δ • H).det))
        (Real.exp (Real.log (S + (0 : ℝ) • H).det) * (B * H).trace) 0 := hlog_deriv.exp
    have hval0 : Real.exp (Real.log (S + (0 : ℝ) • H).det) = S.det := by
      simp [Real.exp_log hS_det_pos]
    rw [hval0] at hexp_d
    refine hexp_d.congr_of_eventuallyEq ?_
    refine Filter.eventually_iff_exists_mem.mpr ⟨Metric.ball (0 : ℝ) r,
      Metric.ball_mem_nhds 0 hr_pos, fun δ hδ => ?_⟩
    have hδ_lt : |δ| < r := by simpa [Metric.mem_ball, Real.dist_eq] using hδ
    let C_s : Matrix (Fin k) (Fin k) ℝ := S + δ • H
    have hCs_herm : C_s.IsHermitian := by
      change (S + δ • H)ᴴ = S + δ • H
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hS.eq, hH.eq]
    have hE_eq : B * C_s - 1 = δ • (B * H) := by
      dsimp only [C_s]; rw [Matrix.mul_add, hBS, Matrix.mul_smul, add_sub_cancel_left]
    have hρ_lt1 : |δ| * M_norm < 1 := by linarith only [hsmall_δ δ hδ_lt]
    have hrow_E : ∀ i : Fin k, ∑ j : Fin k, |(B * C_s - 1) i j| ≤ |δ| * M_norm := fun i => by
      rw [hE_eq]
      have h1 : ∑ j : Fin k, |(δ • (B * H)) i j| = |δ| * ∑ j : Fin k, |(B * H) i j| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by simp [abs_mul]
      rw [h1]; exact mul_le_mul_of_nonneg_left (hrow_le_norm (B * H) i) (abs_nonneg δ)
    have hld := log_det_one_add_nonhermitian_of_pd_factor B C_s hB hCs_herm b_min hb_pos hBlo
      (|δ| * M_norm) hρ_lt1 hrow_E 1
    have h1E : 1 + (B * C_s - 1) = B * C_s := by abel
    have hB_det : B.det * S.det = 1 := by rw [← Matrix.det_mul, hBS, Matrix.det_one]
    have hB_det_pos : 0 < B.det := by
      have : B.det = S.det⁻¹ := by field_simp [hS_det_pos.ne']; linarith only [hB_det]
      rw [this]; exact inv_pos.mpr hS_det_pos
    have hCs_det_pos : 0 < C_s.det := by
      have hpos := hld.1; rw [h1E, Matrix.det_mul] at hpos
      exact pos_of_mul_pos_right hpos hB_det_pos.le
    exact (Real.exp_log hCs_det_pos).symm
  -- 3. Entrywise inverse derivative via `neumann_inverse_remainder_bound` (`R = 2`)
  refine ⟨hlog_deriv, hdet_deriv, fun i j => ?_⟩
  have hSinv_eq : S⁻¹ = B := by
    have hright : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS_det_pos.ne')
    calc S⁻¹ = 1 * S⁻¹ := (Matrix.one_mul _).symm
      _ = (B * S) * S⁻¹ := by rw [hBS]
      _ = B * (S * S⁻¹) := Matrix.mul_assoc _ _ _
      _ = B := by rw [hright, Matrix.mul_one]
  refine hasDerivAt_of_quadratic_remainder (by positivity : 0 ≤ 2 * M_norm ^ 2 * ‖B‖) hr_pos ?_
  intro δ hδ
  let C_s : Matrix (Fin k) (Fin k) ℝ := S + δ • H
  have hCs_herm : C_s.IsHermitian := by
    change (S + δ • H)ᴴ = S + δ • H
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hS.eq, hH.eq]
  have hE_eq : B * C_s - 1 = δ • (B * H) := by
    dsimp only [C_s]; rw [Matrix.mul_add, hBS, Matrix.mul_smul, add_sub_cancel_left]
  have hEnorm_le : ‖δ • (B * H)‖ ≤ |δ| * M_norm := by
    refine hnorm_le_of_row (δ • (B * H)) (|δ| * M_norm) (by positivity) fun a => ?_
    have h1 : ∑ b : Fin k, |(δ • (B * H)) a b| = |δ| * ∑ b : Fin k, |(B * H) a b| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by simp [abs_mul]
    rw [h1]; exact mul_le_mul_of_nonneg_left (hrow_le_norm (B * H) a) (abs_nonneg δ)
  have hEnorm_half : ‖δ • (B * H)‖ < 1 / 2 := lt_of_le_of_lt hEnorm_le (hsmall_δ δ hδ)
  have hEnorm_lt1 : ‖δ • (B * H)‖ < 1 := by linarith only [hEnorm_half]
  have hrow_E : ∀ a : Fin k, ∑ b : Fin k, |(B * C_s - 1) a b| ≤ |δ| * M_norm := fun a => by
    rw [hE_eq]
    have h1 : ∑ b : Fin k, |(δ • (B * H)) a b| = |δ| * ∑ b : Fin k, |(B * H) a b| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by simp [abs_mul]
    rw [h1]; exact mul_le_mul_of_nonneg_left (hrow_le_norm (B * H) a) (abs_nonneg δ)
  have hld := log_det_one_add_nonhermitian_of_pd_factor B C_s hB hCs_herm b_min hb_pos hBlo
    (|δ| * M_norm) (by linarith only [hsmall_δ δ hδ]) hrow_E 1
  have h1E : 1 + (B * C_s - 1) = B * C_s := by abel
  have hB_det : B.det * S.det = 1 := by rw [← Matrix.det_mul, hBS, Matrix.det_one]
  have hB_det_pos : 0 < B.det := by
    have : B.det = S.det⁻¹ := by field_simp [hS_det_pos.ne']; linarith only [hB_det]
    rw [this]; exact inv_pos.mpr hS_det_pos
  have hCs_det_pos : 0 < C_s.det := by
    have hpos := hld.1; rw [h1E, Matrix.det_mul] at hpos
    exact pos_of_mul_pos_right hpos hB_det_pos.le
  have hCs_inv : C_s * C_s⁻¹ = 1 := Matrix.mul_nonsing_inv C_s (isUnit_iff_ne_zero.mpr hCs_det_pos.ne')
  have hNeum_eq : (1 + δ • (B * H)) * C_s⁻¹ = B := by
    rw [← hE_eq, h1E, Matrix.mul_assoc, hCs_inv, Matrix.mul_one]
  have hN := (neumann_inverse_remainder_bound B (δ • (B * H)) C_s⁻¹ hNeum_eq hEnorm_lt1 2).2
  have hsum2 : ∑ r ∈ Finset.range 2, (-(δ • (B * H))) ^ r * B = B - δ • (B * H * B) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Matrix.one_mul, pow_one, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc]
    abel
  rw [hsum2] at hN
  have h0_eq : (S + (0 : ℝ) • H)⁻¹ i j = B i j := by simp [hSinv_eq]
  rw [h0_eq]
  have hentry : |(C_s⁻¹ - (B - δ • (B * H * B))) i j| ≤ ‖C_s⁻¹ - (B - δ • (B * H * B))‖ :=
    hentry_le_norm _ i j
  have hrew_ij : C_s⁻¹ i j - B i j - δ * -(B * H * B) i j =
      (C_s⁻¹ - (B - δ • (B * H * B))) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [hrew_ij]
  have hden_ge : (1 / 2 : ℝ) ≤ 1 - ‖δ • (B * H)‖ := by linarith only [hEnorm_half]
  have hnum_nn : 0 ≤ ‖δ • (B * H)‖ ^ 2 * ‖B‖ := by positivity
  calc |(C_s⁻¹ - (B - δ • (B * H * B))) i j|
      ≤ ‖C_s⁻¹ - (B - δ • (B * H * B))‖ := hentry
    _ ≤ ‖δ • (B * H)‖ ^ 2 * ‖B‖ / (1 - ‖δ • (B * H)‖) := hN
    _ ≤ ‖δ • (B * H)‖ ^ 2 * ‖B‖ / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left hnum_nn (by norm_num) hden_ge
    _ ≤ (|δ| * M_norm) ^ 2 * ‖B‖ / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hEnorm_le 2) (norm_nonneg _)) (by norm_num)
    _ = 2 * M_norm ^ 2 * ‖B‖ * δ ^ 2 := by
        rw [mul_pow, sq_abs]; ring

/-! ### 2. Componentwise Failed-Mask & Long-Chord Linear Reserve Account -/

/-- **Componentwise Failed-Mask Witness Count & Second-Slot Loss (`v1.tex:1000–1003`):**
if every failed-mask input edge `e ∈ D` has a strict witness `f ∈ U` (`r f > t > 0`) with
`endpointMinDist m f e ≤ 2 * ⌈R_* * log(r f / t)⌉` (`R_* > 0`), and every failed row `e ∈ D` has
`|X₂ e| ≤ B_r * t + ∑ f ∈ U, |ℓ e f| * r f` with column sum `∑ e ∈ D, |ℓ e f| ≤ B_c`:
putting `C_w := 8 * (5 + 4 * R_*)^2`:
1. `t² * |D| ≤ 4 * C_w * t * ∑ f ∈ U, r f`, and
2. `∑ e ∈ D, (A * t / L) * |X₂ e| ≤ A * (4 * C_w * B_r + B_c) * (t / L) * ∑ f ∈ U, r f`! -/
public theorem component_failed_mask_witness_loss_le (m : ℕ) [NeZero m]
    (D U : Finset (TorusBond m)) (r : TorusBond m → ℝ)
    {t R_star A L B_r B_c : ℝ}
    (ht : 0 < t) (hR : 0 < R_star) (hA : 0 ≤ A) (hL : 0 < L) (hBr : 0 ≤ B_r)
    (hbad : ∀ f ∈ U, t < r f)
    (hwit : ∀ e ∈ D, ∃ f ∈ U,
      endpointMinDist m f e ≤ 2 * Nat.ceil (R_star * Real.log (r f / t)))
    (X2 : TorusBond m → ℝ) (ell : TorusBond m → TorusBond m → ℝ)
    (hX2 : ∀ e ∈ D, |X2 e| ≤ B_r * t + ∑ f ∈ U, |ell e f| * r f)
    (hcol : ∀ f ∈ U, ∑ e ∈ D, |ell e f| ≤ B_c) :
    let C_w : ℝ := 8 * (5 + 4 * R_star) ^ 2
    t ^ 2 * (D.card : ℝ) ≤ 4 * C_w * t * ∑ f ∈ U, r f ∧
    ∑ e ∈ D, (A * t / L) * |X2 e| ≤ A * (4 * C_w * B_r + B_c) * (t / L) * ∑ f ∈ U, r f := by
  intro C_w
  -- Bound `|D|` by union over `f ∈ U` of the `endpointMinDist` balls of radius `2 * ⌈R_* log(r_f/t)⌉`
  have hD_sub : D ⊆ U.biUnion fun f =>
      Finset.univ.filter (fun e : TorusBond m =>
        endpointMinDist m f e ≤ 2 * Nat.ceil (R_star * Real.log (r f / t))) := by
    intro e heD
    obtain ⟨f, hfU, hdist⟩ := hwit e heD
    exact Finset.mem_biUnion.mpr ⟨f, hfU, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hdist⟩⟩
  have hcard_le : (D.card : ℝ) ≤ ∑ f ∈ U, C_w * (1 + Real.log (r f / t)) ^ 2 := by
    have hnat : D.card ≤ ∑ f ∈ U,
        (Finset.univ.filter (fun e : TorusBond m =>
          endpointMinDist m f e ≤ 2 * Nat.ceil (R_star * Real.log (r f / t)))).card :=
      (Finset.card_le_card hD_sub).trans Finset.card_biUnion_le
    have hcast : (D.card : ℝ) ≤ ∑ f ∈ U,
        ((Finset.univ.filter (fun e : TorusBond m =>
          endpointMinDist m f e ≤ 2 * Nat.ceil (R_star * Real.log (r f / t)))).card : ℝ) := by
      exact_mod_cast hnat
    refine hcast.trans (Finset.sum_le_sum fun f hfU => ?_)
    let x_f : ℝ := Real.log (r f / t)
    have hxf_nn : 0 ≤ x_f := Real.log_nonneg ((one_le_div ht).mpr (hbad f hfU).le)
    let R_f : ℕ := Nat.ceil (R_star * x_f)
    have hball : ((Finset.univ.filter (fun e : TorusBond m =>
        endpointMinDist m f e ≤ 2 * R_f)).card : ℝ) ≤ 8 * (4 * (R_f : ℝ) + 1) ^ 2 := by
      exact_mod_cast endpointMinDist_ball_card_le m f R_f
    have hRf_le : (R_f : ℝ) ≤ R_star * x_f + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hR.le hxf_nn)).le
    have h4Rf : 4 * (R_f : ℝ) + 1 ≤ (5 + 4 * R_star) * (1 + x_f) := by
      nlinarith only [hRf_le, hR, hxf_nn]
    have hsq : (4 * (R_f : ℝ) + 1) ^ 2 ≤ ((5 + 4 * R_star) * (1 + x_f)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4Rf 2
    calc _ ≤ 8 * (4 * (R_f : ℝ) + 1) ^ 2 := hball
      _ ≤ 8 * ((5 + 4 * R_star) * (1 + x_f)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = C_w * (1 + x_f) ^ 2 := by dsimp only [C_w]; ring
  have ht2D : t ^ 2 * (D.card : ℝ) ≤ 4 * C_w * t * ∑ f ∈ U, r f := by
    calc t ^ 2 * (D.card : ℝ)
        ≤ t ^ 2 * ∑ f ∈ U, C_w * (1 + Real.log (r f / t)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcard_le (sq_nonneg t)
      _ = ∑ f ∈ U, C_w * (1 + Real.log (r f / t)) ^ 2 * t ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ ≤ ∑ f ∈ U, 4 * C_w * t * r f := Finset.sum_le_sum fun f hfU =>
          failed_mask_witness_cost_le (by positivity) ht (hbad f hfU).le
      _ = 4 * C_w * t * ∑ f ∈ U, r f := (Finset.mul_sum _ _ _).symm
  refine ⟨ht2D, ?_⟩
  have hAtL_nn : 0 ≤ A * t / L := by positivity
  have hX2_sum : ∑ e ∈ D, |X2 e| ≤ B_r * t * (D.card : ℝ) + B_c * ∑ f ∈ U, r f := by
    calc ∑ e ∈ D, |X2 e|
        ≤ ∑ e ∈ D, (B_r * t + ∑ f ∈ U, |ell e f| * r f) := Finset.sum_le_sum fun e he => hX2 e he
      _ = (∑ _e ∈ D, B_r * t) + ∑ e ∈ D, ∑ f ∈ U, |ell e f| * r f := Finset.sum_add_distrib
      _ = B_r * t * (D.card : ℝ) + ∑ f ∈ U, (∑ e ∈ D, |ell e f|) * r f := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
          congr 1; · ring
          · exact Finset.sum_congr rfl fun f _ => (Finset.sum_mul _ _ _).symm
      _ ≤ B_r * t * (D.card : ℝ) + ∑ f ∈ U, B_c * r f := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun f hfU => ?_)
          have hrf_nn : 0 ≤ r f := lt_trans ht (hbad f hfU) |>.le
          exact mul_le_mul_of_nonneg_right (hcol f hfU) hrf_nn
      _ = B_r * t * (D.card : ℝ) + B_c * ∑ f ∈ U, r f := by rw [Finset.mul_sum]
  calc ∑ e ∈ D, (A * t / L) * |X2 e|
      = (A * t / L) * ∑ e ∈ D, |X2 e| := (Finset.mul_sum _ _ _).symm
    _ ≤ (A * t / L) * (B_r * t * (D.card : ℝ) + B_c * ∑ f ∈ U, r f) :=
        mul_le_mul_of_nonneg_left hX2_sum hAtL_nn
    _ = (A / L) * (B_r * (t ^ 2 * (D.card : ℝ)) + B_c * t * ∑ f ∈ U, r f) := by ring
    _ ≤ (A / L) * (B_r * (4 * C_w * t * ∑ f ∈ U, r f) + B_c * t * ∑ f ∈ U, r f) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ht2D hBr) le_rfl)
          (div_nonneg hA hL.le)
    _ = A * (4 * C_w * B_r + B_c) * (t / L) * ∑ f ∈ U, r f := by ring

/-- **Long-Chord Linear Reserve Survival Before Converting to Seed Count:**
if `d₀ * t * S / 2` pays BOTH `1/L` losses (`(A_mask + A_proj * C_mean) / L ≤ d₀ / 4`) AND the
large-block small-chord loss (`2 * A_proj * C_mean * L * t / T ≤ d₀ / 8`), then at least
`(d₀ / 8) * t * S` survives! -/
public theorem component_long_chord_reserve_before_seed_count
    {d0 A_mask A_proj C_mean L t T S : ℝ}
    (_hd0 : 0 < d0) (ht : 0 ≤ t) (_hT : 0 < T) (hS : 0 ≤ S) (hL : 0 < L)
    (h1L : (A_mask + A_proj * C_mean) / L ≤ d0 / 4)
    (hT_rat : 2 * A_proj * C_mean * L * (t / T) ≤ d0 / 8) :
    (d0 / 8) * t * S ≤
      (d0 / 2) * t * S - A_mask * (t / L) * S - A_proj * C_mean * (t / L) * S -
        2 * A_proj * C_mean * L * (t / T) * t * S := by
  have htS : 0 ≤ t * S := mul_nonneg ht hS
  have h1 : (A_mask * (t / L) * S + A_proj * C_mean * (t / L) * S) =
      ((A_mask + A_proj * C_mean) / L) * (t * S) := by field_simp [hL.ne']
  have h2 : 2 * A_proj * C_mean * L * (t / T) * t * S =
      (2 * A_proj * C_mean * L * (t / T)) * (t * S) := by ring
  have h3 : ((A_mask + A_proj * C_mean) / L) * (t * S) ≤ (d0 / 4) * (t * S) :=
    mul_le_mul_of_nonneg_right h1L htS
  have h4 : (2 * A_proj * C_mean * L * (t / T)) * (t * S) ≤ (d0 / 8) * (t * S) :=
    mul_le_mul_of_nonneg_right hT_rat htS
  linarith only [h1, h2, h3, h4]

/-! ### 3. Explicit 7-Slot Volume Bound `C_R` -/

/-- Elementary quartic-vs-exponential path weight bound:
for ALL `u ≥ 0` and `σ > 0`, `u^4 ≤ (1 + u)^2 * (2 / σ^2) * Real.exp (σ * u)`! -/
public theorem u_pow_four_le_exp_weight {u σ : ℝ} (hu : 0 ≤ u) (hσ : 0 < σ) :
    u ^ 4 ≤ (1 + u) ^ 2 * (2 / σ ^ 2) * Real.exp (σ * u) := by
  have hquad : (σ * u) ^ 2 / 2 ≤ Real.exp (σ * u) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hσ.le hu) 3
    have h2 : (σ * u) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (σ * u) :=
      (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg (mul_nonneg hσ.le hu) i)
        (Nat.cast_nonneg _)) (Finset.mem_range.mpr (by decide : 2 < 3))).trans hsum
    simpa [Nat.factorial] using h2
  have hu2 : u ^ 2 ≤ (2 / σ ^ 2) * Real.exp (σ * u) := by
    have h1 := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ 2 / σ ^ 2)
    have hrew : (2 / σ ^ 2) * ((σ * u) ^ 2 / 2) = u ^ 2 := by field_simp [hσ.ne']
    linarith only [h1, hrew]
  have hu1 : u ^ 2 ≤ (1 + u) ^ 2 := pow_le_pow_left₀ hu (by linarith only [hu]) 2
  calc u ^ 4 = u ^ 2 * u ^ 2 := by ring
    _ ≤ (1 + u) ^ 2 * ((2 / σ ^ 2) * Real.exp (σ * u)) :=
        mul_le_mul hu1 hu2 (sq_nonneg u) (sq_nonneg (1 + u))
    _ = (1 + u) ^ 2 * (2 / σ ^ 2) * Real.exp (σ * u) := by ring

/-- **Explicit 7-Slot Volume Bound `C_R` (`|R(V)| ≤ C_R * m²`):**
for ANY `P ≥ 2`, `σ > 0`, `c ≥ 0`, `D ≥ 1`, and fixed slot caps `B_P4, B_P5, B_P6, B_I2, B_I3, B_I4, B_J2 ≥ 0`:
there exists `H₀ ≥ 8` such that for ALL `H ≥ H₀` and `b ∈ [H/2, 2H]`:
`b * (terminalCutoff P H)^4 ≤ 2`, and the per-anchor sum of all 7 canonical slots plus regular
error (`≤ 1`) is bounded by an explicit `(H, m)`-independent constant `C_R`, yielding
`|∑ Y : TorusSite m, r_anchor Y| ≤ C_R * m²`! -/
public theorem seven_slot_volume_bound_CR {P σ c D : ℝ}
    (_hP : 2 ≤ P) (hσ : 0 < σ) (_hc : 0 ≤ c) (hD : 1 ≤ D)
    {B_P4 B_P5 B_P6 B_I2 B_I3 B_I4 B_J2 : ℝ}
    (hBP4 : 0 ≤ B_P4) (hBP5 : 0 ≤ B_P5) (hBP6 : 0 ≤ B_P6)
    (hBI2 : 0 ≤ B_I2) (hBI3 : 0 ≤ B_I3) (hBI4 : 0 ≤ B_I4) (hBJ2 : 0 ≤ B_J2) :
    let C_R : ℝ :=
      (4 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) +
      (B_I2 * D ^ 2 + B_I3 * D ^ 3 + B_I4 * D ^ 4 + B_J2 * D ^ 2 / 4) + 1
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧ 0 ≤ C_R ∧
      ∀ H b : ℝ, H₀ ≤ H → H / 2 ≤ b → b ≤ 2 * H →
        let t := terminalCutoff P H
        b * t ^ 4 ≤ 2 ∧
        (2 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) * (b * t ^ 4) +
          (B_I2 * D ^ 2 + B_I3 * D ^ 3 + B_I4 * D ^ 4 + B_J2 * D ^ 2 / b) + 1 ≤ C_R ∧
        ∀ (m : ℕ) [NeZero m] (r_anc : TorusSite m → ℝ),
          (∀ Y, |r_anc Y| ≤ C_R) →
          |∑ Y : TorusSite m, r_anc Y| ≤ C_R * (m : ℝ) ^ 2 := by
  intro C_R
  have hCR_nn : 0 ≤ C_R := by dsimp only [C_R]; positivity
  -- Choose `H₀ ≥ 8` so `(log H)^(4 P) ≤ H` (hence `b * t^4 ≤ 2 * (log H)^(4 P) / H ≤ 2`)!
  let K : ℕ := 4 * Nat.ceil P + 1
  have hfac_pos : (0 : ℝ) < (Nat.factorial K : ℝ) := by exact_mod_cast Nat.factorial_pos K
  let u₀ : ℝ := max 2 ((Nat.factorial K : ℝ) + 1)
  refine ⟨max 8 (Real.exp u₀), le_max_left _ _, hCR_nn, fun H b hH hb1 hb2 => ?_⟩
  intro t
  have hH8 : 8 ≤ H := le_trans (le_max_left _ _) hH
  have hH_pos : 0 < H := by linarith only [hH8]
  let u : ℝ := Real.log H
  have hu_ge : u₀ ≤ u := by
    have h1 : Real.exp u₀ ≤ H := le_trans (le_max_right _ _) hH
    have h2 := Real.log_le_log (Real.exp_pos u₀) h1
    rwa [Real.log_exp] at h2
  have hu2 : 2 ≤ u := le_trans (le_max_left _ _) hu_ge
  have hu_pos : 0 < u := by linarith only [hu2]
  have hu4P_le_H : u ^ (4 * P) ≤ H := by
    have h1 : u ^ (4 * P) ≤ u ^ (4 * Nat.ceil P) := by
      calc u ^ (4 * P) ≤ u ^ ((4 * Nat.ceil P : ℕ) : ℝ) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith only [hu2]) ?_
            push_cast; linarith only [Nat.le_ceil P]
        _ = u ^ (4 * Nat.ceil P) := Real.rpow_natCast u _
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le (K + 1)
    have hK_le : u ^ K / (Nat.factorial K : ℝ) ≤ H := by
      have h2 : u ^ K / (Nat.factorial K : ℝ) ≤ Real.exp u :=
        (Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hu_pos.le i) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self K))).trans hsum
      rwa [Real.exp_log hH_pos] at h2
    have hfac_le_u : (Nat.factorial K : ℝ) ≤ u := by
      have := le_trans (le_max_right _ _) hu_ge; linarith only [this]
    have hpow_le : u ^ (4 * Nat.ceil P) ≤ u ^ K / (Nat.factorial K : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      dsimp only [K]; rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hfac_le_u (pow_nonneg hu_pos.le _)
    exact h1.trans (hpow_le.trans hK_le)
  have hbt4 : b * t ^ 4 ≤ 2 := by
    have ht4 : t ^ 4 = H ^ (-(2 : ℝ)) * u ^ (4 * P) := by
      dsimp only [t, terminalCutoff, u]
      rw [mul_pow, ← Real.rpow_natCast (H ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul hH_pos.le,
        ← Real.rpow_natCast (Real.log H ^ P) 4, ← Real.rpow_mul hu_pos.le]
      congr 2
      · norm_num
      · ring
    have hH2 : H ^ (-(2 : ℝ)) = (H ^ 2)⁻¹ := by
      rw [Real.rpow_neg hH_pos.le, Real.rpow_two]
    rw [ht4, hH2]
    have h1 : b * ((H ^ 2)⁻¹ * u ^ (4 * P)) ≤ (2 * H) * ((H ^ 2)⁻¹ * H) :=
      mul_le_mul hb2 (mul_le_mul_of_nonneg_left hu4P_le_H (by positivity)) (by positivity) (by positivity)
    have h2 : (2 * H) * ((H ^ 2)⁻¹ * H) = 2 := by field_simp [hH_pos.ne']
    linarith only [h1, h2]
  have hb4 : 4 ≤ b := by linarith only [hH8, hb1]
  have hslot_le : (2 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) * (b * t ^ 4) +
      (B_I2 * D ^ 2 + B_I3 * D ^ 3 + B_I4 * D ^ 4 + B_J2 * D ^ 2 / b) + 1 ≤ C_R := by
    have h1 : (2 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) * (b * t ^ 4) ≤
        (4 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) := by
      have hnn : 0 ≤ (2 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hbt4 hnn
      linarith only [hmul, show (2 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) * 2 =
        (4 * c ^ 4 / σ ^ 2) * (B_P4 + B_P5 * D + B_P6 * D ^ 2) by ring]
    have h2 : B_J2 * D ^ 2 / b ≤ B_J2 * D ^ 2 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) hb4
    dsimp only [C_R]; linarith only [h1, h2]
  refine ⟨hbt4, hslot_le, fun m _ r_anc hr => ?_⟩
  calc |∑ Y : TorusSite m, r_anc Y|
      ≤ ∑ Y : TorusSite m, |r_anc Y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _Y : TorusSite m, C_R := Finset.sum_le_sum fun Y _ => hr Y
    _ = C_R * (m : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
        push_cast; ring

/-! ### 4. All-Good Exact Small-Ball Kinetic Energy Bound (`C_E = 4`) -/

/-- **Unconditional Operator Upper Bound `K_{h+1} ≤ I` on Every Torus:**
setting `u = 0` in `torus_one_step_schur_quad` and dropping the nonnegative residual terms via
`torusK_quad_nonneg_and_d4_invariant`, proves
`∑ Y, ∑ Z, v Y * torusK fam (h + 1) m Y Z * v Z ≤ ∑ Y, (v Y)^2`
for EVERY `L ≥ 6`, `h : ℕ`, `m ≥ 1`, and `v : TorusSite m → ℝ` (zero history smallness needed)! -/
public theorem torusK_quad_le_sum_sq {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) :
    (∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam (h + 1) m Y Z * v Z) ≤
      ∑ Y : TorusSite m, (v Y) ^ 2 := by
  have hsch := torus_one_step_schur_quad hL fam h m (fun _ => 0) v
  dsimp only [] at hsch
  have h0_K : ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L),
      (0 : ℝ) * torusK fam h (m * L) x y * 0 = 0 := by simp
  have h0_Q : ∀ Y : TorusSite m,
      ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * 0 = 0 := fun _ => by simp
  rw [h0_K, zero_add] at hsch
  simp_rw [h0_Q, sub_zero] at hsch
  have hr_nn : 0 ≤ ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L),
      (0 - ∑ Y : TorusSite m, torusP fam h m x Y * v Y) * torusK fam h (m * L) x y *
        (0 - ∑ Y : TorusSite m, torusP fam h m y Y * v Y) :=
    (torusK_quad_nonneg_and_d4_invariant hL fam h).1 (m * L) _
  have hQr_nn : 0 ≤ ∑ Y : TorusSite m,
      (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x *
        (0 - ∑ Z : TorusSite m, torusP fam h m x Z * v Z)) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hsch, hr_nn, hQr_nn]

/-- **All-Good Exact Small-Ball Kinetic Energy Bound (`C_E = 4` across ALL `h ≥ 1`):**
summing `torusK_quad_le_sum_sq` over real & imaginary entries of `M.ρ (V x) - 1`, proves that
on `torusMaxDistId M V ≤ H^{-1/2}` (`H > 0`), the full matrix-space all-good `torusK` energy
`(1/2) ∑_{i, j} (⟨Re(ρ(V)-1)_{i j}, K_{h+1} Re(ρ(V)-1)_{i j}⟩ + ⟨Im(ρ(V)-1)_{i j}, K_{h+1} Im(ρ(V)-1)_{i j}⟩)`
is bounded by `m² / (2 * H) ≤ 4 * m² / H` uniformly in `h` and `m`! -/
public theorem all_good_torusK_small_ball_bound (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    {H : ℝ} (hH : 0 < H) (V : TorusConfig M m)
    (hV : torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ))) :
    let E_K : ℝ := (1 / 2 : ℝ) * ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
      ((∑ Y : TorusSite m, ∑ Z : TorusSite m,
          ((M.ρ (V Y) - 1) i j).re * torusK fam (h + 1) m Y Z * ((M.ρ (V Z) - 1) i j).re) +
       (∑ Y : TorusSite m, ∑ Z : TorusSite m,
          ((M.ρ (V Y) - 1) i j).im * torusK fam (h + 1) m Y Z * ((M.ρ (V Z) - 1) i j).im))
    E_K ≤ (m : ℝ) ^ 2 / (2 * H) ∧ E_K ≤ 4 * (m : ℝ) ^ 2 / H := by
  intro E_K
  have h1 : E_K ≤ (1 / 2 : ℝ) * ∑ Y : TorusSite m, frobNormSq (M.ρ (V Y) - 1) := by
    have hsum_ij : ∀ i j : Fin M.repDim,
        (∑ Y : TorusSite m, ∑ Z : TorusSite m,
            ((M.ρ (V Y) - 1) i j).re * torusK fam (h + 1) m Y Z * ((M.ρ (V Z) - 1) i j).re) +
        (∑ Y : TorusSite m, ∑ Z : TorusSite m,
            ((M.ρ (V Y) - 1) i j).im * torusK fam (h + 1) m Y Z * ((M.ρ (V Z) - 1) i j).im) ≤
        ∑ Y : TorusSite m, (((M.ρ (V Y) - 1) i j).re ^ 2 + ((M.ρ (V Y) - 1) i j).im ^ 2) := by
      intro i j
      rw [Finset.sum_add_distrib]
      exact add_le_add (torusK_quad_le_sum_sq hL fam h m _) (torusK_quad_le_sum_sq hL fam h m _)
    have hfrob_eq : ∀ Y : TorusSite m,
        frobNormSq (M.ρ (V Y) - 1) =
          ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
            (((M.ρ (V Y) - 1) i j).re ^ 2 + ((M.ρ (V Y) - 1) i j).im ^ 2) := by
      intro Y
      unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (starRingEnd ℂ ((M.ρ (V Y) - 1) i j) * (M.ρ (V Y) - 1) i j).re = _
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    dsimp only [E_K]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, _
        ≤ ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
            ∑ Y : TorusSite m, (((M.ρ (V Y) - 1) i j).re ^ 2 + ((M.ρ (V Y) - 1) i j).im ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsum_ij i j
      _ = ∑ i : Fin M.repDim, ∑ Y : TorusSite m, ∑ j : Fin M.repDim,
            (((M.ρ (V Y) - 1) i j).re ^ 2 + ((M.ρ (V Y) - 1) i j).im ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ Y : TorusSite m, ∑ i : Fin M.repDim, ∑ j : Fin M.repDim,
            (((M.ρ (V Y) - 1) i j).re ^ 2 + ((M.ρ (V Y) - 1) i j).im ^ 2) := Finset.sum_comm
      _ = ∑ Y : TorusSite m, frobNormSq (M.ρ (V Y) - 1) :=
          Finset.sum_congr rfl fun Y _ => (hfrob_eq Y).symm
  have hpt : ∀ Y : TorusSite m, frobNormSq (M.ρ (V Y) - 1) ≤ H⁻¹ := by
    intro Y
    have hcd : M.chordDist (V Y) 1 ≤ H ^ (-(1 / 2 : ℝ)) :=
      (Finset.le_sup' (fun x : TorusSite m => M.chordDist (V x) 1) (Finset.mem_univ Y)).trans hV
    have hsq : M.chordDist (V Y) 1 ^ 2 ≤ (H ^ (-(1 / 2 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hcd 2
    have hrho1 : M.ρ 1 = 1 := map_one M.ρ
    unfold PCMGroupRep.chordDist at hsq
    rw [hrho1, Real.sq_sqrt (by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      change 0 ≤ (starRingEnd ℂ ((M.ρ (V Y) - 1) j i) * (M.ρ (V Y) - 1) j i).re
      rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg ((M.ρ (V Y) - 1) j i).re, sq_nonneg ((M.ρ (V Y) - 1) j i).im])] at hsq
    have hrpow : (H ^ (-(1 / 2 : ℝ))) ^ 2 = H⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
      norm_num; exact Real.rpow_neg_one H
    rwa [hrpow] at hsq
  have hmain : E_K ≤ (m : ℝ) ^ 2 / (2 * H) := by
    calc E_K ≤ (1 / 2 : ℝ) * ∑ Y : TorusSite m, frobNormSq (M.ρ (V Y) - 1) := h1
      _ ≤ (1 / 2 : ℝ) * ∑ _Y : TorusSite m, H⁻¹ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun Y _ => hpt Y) (by norm_num)
      _ = (m : ℝ) ^ 2 / (2 * H) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; field_simp [hH.ne']
  refine ⟨hmain, hmain.trans ?_⟩
  have hnn : 0 ≤ (m : ℝ) ^ 2 / H := div_nonneg (sq_nonneg _) hH.le
  have hrew : (m : ℝ) ^ 2 / (2 * H) = (1 / 2 : ℝ) * ((m : ℝ) ^ 2 / H) := by ring
  have hrew4 : 4 * (m : ℝ) ^ 2 / H = 4 * ((m : ℝ) ^ 2 / H) := by ring
  linarith only [hnn, hrew, hrew4]

end PCMMassGap
