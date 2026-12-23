-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.TorusPolymerClusterCover30B
public import PCMMassGap.Proofs.ShiftedWindowRecenteringAndPrep30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Residual Window Precision, Affine-Square `(5.19)` & Overlapping-Failure Profile Bounds

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) sharpening and
connecting the shifted-window Gaussian preparation of `v1.tex §3` (`[SharpO4 (5.18)–(5.19), §5.4–§5.5]`):

1. **Schur `ℓ¹`-to-`ℓ²` Operator Bound (`schur_l2_op_le_of_row_col_l1`):**
   - For any finite matrix `E : Matrix V V ℝ` with row `ℓ¹` sums `≤ r_row` and column `ℓ¹` sums
     `≤ r_col`, `∑ i, (E *ᵥ v) i ^ 2 ≤ (r_row * r_col) * ∑ j, v j ^ 2` via weighted Cauchy-Schwarz.
2. **One-Residual Symmetrized Window Covariance & Sharper `2 C_hi ε` Precision Bound
   (`one_residual_symm_window_cov_and_precision_diff`):**
   - Uses ONLY the single right residual `E = A * P0 - 1` (`‖E v‖₂ ≤ ε ‖v‖₂`, `ε ≤ c_lo / (2 * C_hi)`)
     and `pd_shift_invertible_and_bounds` (no spectral decomposition!), proving on ANY finite index
     type `V`:
     - `C_s := (1 / 2) • (P0 + P0ᵀ)` satisfies `‖(C_s - A⁻¹) v‖₂ ≤ (ε / c_lo) ‖v‖₂` and
       `(1 / (2 * C_hi)) ‖v‖² ≤ ⟨v, C_s v⟩ ≤ (3 / (2 * c_lo)) ‖v‖²`;
     - `P_s := C_s⁻¹` satisfies `(2 * c_lo / 3) ‖v‖² ≤ ⟨v, P_s v⟩ ≤ (2 * C_hi) ‖v‖²` and the sharper
       condition-number-free precision bound `‖(P_s - A) v‖₂ ≤ (2 * C_hi * ε) ‖v‖₂`!
3. **Physical Finite-Torus Hole-Exterior Window Precision Instantiation
   (`physical_hole_window_symm_cov_and_precision_diff`):**
   - Plugs `FrozenAngleChartsAndHoleResolvent30B.hole_window_neumann_and_logdet` directly into
     `schur_l2_op_le_of_row_col_l1` and `one_residual_symm_window_cov_and_precision_diff` on the
     concrete finite-torus precision `A_ext = holeExteriorMatrix fam h m H_hole` and principal-window
     approximate inverse `Pi_ext = holeWindowApproxInv fam h m H_hole R_win`!
4. **Affine-Square `(5.19)` Outside Constant & Exact Linear Residual Identity
   (`shifted_window_affine_square_and_exact_linear_residual`):**
   - For `A = D_rowᵀ * D_row`, `F_lin = D_rowᵀ *ᵥ F0`, `μ = -(P0ᵀ *ᵥ F_lin)`, `E0 = A * P0 - 1`,
     `Es = A * C_s - 1`, proves the exact residual identity `A *ᵥ μ + F_lin = (E0 - 2 • Es) *ᵥ F_lin`
     and restores `Real.exp (-(b / 2) * ∑ r, (D_row *ᵥ μ + F0) r ^ 2)` outside the re-centered
     `(5.19)` integral!
5. **Selected-Profile Overlapping-Failure Bound (`profile_opening_overlapping_failure_bound`):**
   - Splits `∏_{x ∈ F} δ_site x` into chart-failure sets `A ⊆ F` and ordinary Haar sites `F \ A`
     (per-site cost `≤ h_cost`), bounds disjoint chart failures via `gauss_simultaneous_failure_tail_le`
     (`ν = 1`) and `gauss_simultaneous_failure_exp_absorb`, intersects with ANY overlapping failure
     event `E_other` (`(P E_other).toReal ≤ exp (-τ_o * n)`) via the geometric mean (no independence
     assumed!), and sums over `A ⊆ F` to obtain
     `∫ ω in E_other, |∏ x ∈ F, δ_site ω x| * M_rem ω ∂P ≤ B_rem * exp (-τ_o * n / 4) * (h_cost + exp (-τ_c / 4)) ^ |F|`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Schur `ℓ¹`-to-`ℓ²` Operator Bound & One-Residual Window Precision -/

private lemma cauchy_schwarz_gen {V : Type*} [Fintype V] (u v : V → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (∑ i : V, u i ^ 2) * Real.sqrt (∑ i : V, v i ^ 2) := by
  have hsq : (dotProduct u v) ^ 2 ≤ (∑ i : V, u i ^ 2) * (∑ i : V, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 : |dotProduct u v| = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

/-- **Schur `ℓ¹`-to-`ℓ²` Operator Bound:** for ANY finite matrix `E : Matrix V V ℝ` whose row `ℓ¹`
sums are `≤ r_row` and column `ℓ¹` sums are `≤ r_col` (`0 ≤ r_row, r_col`),
`∑ i, (E *ᵥ v) i ^ 2 ≤ (r_row * r_col) * ∑ j, v j ^ 2`. -/
public theorem schur_l2_op_le_of_row_col_l1 {V : Type*} [Fintype V]
    (E : Matrix V V ℝ) {r_row r_col : ℝ} (hrow_nn : 0 ≤ r_row) (_hcol_nn : 0 ≤ r_col)
    (hrow : ∀ i : V, ∑ j : V, |E i j| ≤ r_row)
    (hcol : ∀ j : V, ∑ i : V, |E i j| ≤ r_col) :
    ∀ v : V → ℝ, ∑ i : V, (E *ᵥ v) i ^ 2 ≤ (r_row * r_col) * ∑ j : V, v j ^ 2 := by
  intro v
  have hrow_sq : ∀ i : V, (E *ᵥ v) i ^ 2 ≤ r_row * ∑ j : V, |E i j| * v j ^ 2 := by
    intro i
    have habs : |(E *ᵥ v) i| ≤ ∑ j : V, Real.sqrt |E i j| * (Real.sqrt |E i j| * |v j|) := by
      calc |(E *ᵥ v) i|
          = |∑ j : V, E i j * v j| := rfl
        _ ≤ ∑ j : V, |E i j * v j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : V, |E i j| * |v j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
        _ = ∑ j : V, Real.sqrt |E i j| * (Real.sqrt |E i j| * |v j|) :=
            Finset.sum_congr rfl fun j _ => by
              rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun j => Real.sqrt |E i j|) (fun j => Real.sqrt |E i j| * |v j|)
    have hsq1 : (E *ᵥ v) i ^ 2 ≤
        (∑ j : V, Real.sqrt |E i j| ^ 2) * ∑ j : V, (Real.sqrt |E i j| * |v j|) ^ 2 := by
      calc (E *ᵥ v) i ^ 2 = |(E *ᵥ v) i| ^ 2 := (sq_abs _).symm
        _ ≤ (∑ j : V, Real.sqrt |E i j| * (Real.sqrt |E i j| * |v j|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ _ := hcs
    have hs1 : ∑ j : V, Real.sqrt |E i j| ^ 2 = ∑ j : V, |E i j| :=
      Finset.sum_congr rfl fun j _ => Real.sq_sqrt (abs_nonneg _)
    have hs2 : ∑ j : V, (Real.sqrt |E i j| * |v j|) ^ 2 = ∑ j : V, |E i j| * v j ^ 2 :=
      Finset.sum_congr rfl fun j _ => by
        rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    rw [hs1, hs2] at hsq1
    exact hsq1.trans (mul_le_mul_of_nonneg_right (hrow i)
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  calc ∑ i : V, (E *ᵥ v) i ^ 2
      ≤ ∑ i : V, r_row * ∑ j : V, |E i j| * v j ^ 2 := Finset.sum_le_sum fun i _ => hrow_sq i
    _ = r_row * ∑ i : V, ∑ j : V, |E i j| * v j ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = r_row * ∑ j : V, ∑ i : V, |E i j| * v j ^ 2 := by rw [Finset.sum_comm]
    _ = r_row * ∑ j : V, (∑ i : V, |E i j|) * v j ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ ≤ r_row * ∑ j : V, r_col * v j ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hrow_nn
    _ = (r_row * r_col) * ∑ j : V, v j ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

/-- **One-Residual Symmetrized Window Covariance & Sharper `2 C_hi ε` Precision Bound
(`[SharpO4 (5.18)–(5.19)]`):**
for ANY finite index type `V`, ANY symmetric positive-definite `A : Matrix V V ℝ` with
`c_lo ‖v‖² ≤ ⟨v, A v⟩ ≤ C_hi ‖v‖²` (`0 < c_lo`, `0 < C_hi`), and ANY approximate inverse
`P0 : Matrix V V ℝ` satisfying ONLY the single right residual bound
`∑ i, ((A * P0 - 1) *ᵥ v) i ^ 2 ≤ ε ^ 2 * ∑ i, v i ^ 2` with `0 ≤ ε ≤ c_lo / (2 * C_hi)`:
1. `C_s := (1 / 2) • (P0 + P0ᵀ)` is symmetric (`IsHermitian`) with
   `∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2` and
   `(1 / (2 * C_hi)) ‖v‖² ≤ ⟨v, C_s v⟩ ≤ (3 / (2 * c_lo)) ‖v‖²`;
2. `P_s := C_s⁻¹` is invertible (`IsUnit C_s.det`, `C_s * P_s = 1`, `P_s * C_s = 1`), symmetric
   (`P_s.IsHermitian`), satisfies `(2 * c_lo / 3) ‖v‖² ≤ ⟨v, P_s v⟩ ≤ (2 * C_hi) ‖v‖²`, and obeys
   the sharper condition-number-free precision estimate
   `Real.sqrt (∑ i, ((P_s - A) *ᵥ v) i ^ 2) ≤ (2 * C_hi * ε) * Real.sqrt (∑ i, v i ^ 2)`! -/
public theorem one_residual_symm_window_cov_and_precision_diff
    {V : Type*} [Fintype V] [DecidableEq V]
    (A P0 : Matrix V V ℝ) (hA : A.IsHermitian)
    {c_lo C_hi ε : ℝ} (hc_pos : 0 < c_lo) (hC_pos : 0 < C_hi)
    (hε_nn : 0 ≤ ε) (hε_small : ε ≤ c_lo / (2 * C_hi))
    (hlo : ∀ v : V → ℝ, c_lo * ∑ i, v i ^ 2 ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : V → ℝ, dotProduct v (A *ᵥ v) ≤ C_hi * ∑ i, v i ^ 2)
    (hres : ∀ v : V → ℝ, ∑ i, ((A * P0 - 1) *ᵥ v) i ^ 2 ≤ ε ^ 2 * ∑ i, v i ^ 2) :
    let C_s : Matrix V V ℝ := (1 / 2 : ℝ) • (P0 + P0ᵀ)
    let P_s : Matrix V V ℝ := C_s⁻¹
    C_s.IsHermitian ∧
    (∀ v : V → ℝ, ∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2) ∧
    (∀ v : V → ℝ, (1 / (2 * C_hi)) * ∑ i, v i ^ 2 ≤ dotProduct v (C_s *ᵥ v)) ∧
    (∀ v : V → ℝ, dotProduct v (C_s *ᵥ v) ≤ (3 / (2 * c_lo)) * ∑ i, v i ^ 2) ∧
    IsUnit C_s.det ∧
    C_s * P_s = 1 ∧ P_s * C_s = 1 ∧
    P_s.IsHermitian ∧
    (∀ v : V → ℝ, (2 * c_lo / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v)) ∧
    (∀ v : V → ℝ, dotProduct v (P_s *ᵥ v) ≤ (2 * C_hi) * ∑ i, v i ^ 2) ∧
    (∀ v : V → ℝ, Real.sqrt (∑ i, ((P_s - A) *ᵥ v) i ^ 2) ≤
      (2 * C_hi * ε) * Real.sqrt (∑ i, v i ^ 2)) := by
  intro C_s P_s
  set G : Matrix V V ℝ := A⁻¹
  set E : Matrix V V ℝ := A * P0 - 1
  set Δ : Matrix V V ℝ := C_s - G
  have hpdA := pd_shift_invertible_and_bounds A hA c_lo C_hi 0 hc_pos le_rfl hlo hhi
  simp only [zero_smul, add_zero] at hpdA
  have hAG : A * G = 1 := hpdA.2.1
  have hGA : G * A = 1 := hpdA.2.2.1
  have hG_herm : G.IsHermitian := hpdA.2.2.2.1
  have hG_norm : ∀ v : V → ℝ, Real.sqrt (∑ i, (G *ᵥ v) i ^ 2) ≤ c_lo⁻¹ * Real.sqrt (∑ i, v i ^ 2) :=
    hpdA.2.2.2.2.1
  have hG_hi : ∀ v : V → ℝ, dotProduct v (G *ᵥ v) ≤ c_lo⁻¹ * ∑ i, v i ^ 2 := hpdA.2.2.2.2.2.1
  have hG_lo : ∀ v : V → ℝ, C_hi⁻¹ * ∑ i, v i ^ 2 ≤ dotProduct v (G *ᵥ v) := fun v =>
    hpdA.2.2.2.2.2.2 v hC_pos
  have hAT : Aᵀ = A := by
    have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hGT : Gᵀ = G := by
    have := hG_herm.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hCs_herm : C_s.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C_s]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hE_norm : ∀ v : V → ℝ, Real.sqrt (∑ i, (E *ᵥ v) i ^ 2) ≤ ε * Real.sqrt (∑ i, v i ^ 2) := by
    intro v
    calc Real.sqrt (∑ i, (E *ᵥ v) i ^ 2)
        ≤ Real.sqrt (ε ^ 2 * ∑ i, v i ^ 2) := Real.sqrt_le_sqrt (hres v)
      _ = ε * Real.sqrt (∑ i, v i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_nn]
  -- Operator bound `‖A x‖₂ ≤ C_hi ‖x‖₂` without spectral theorem, via `hG_lo (A *ᵥ x)`!
  have hA_norm : ∀ x : V → ℝ, Real.sqrt (∑ i, (A *ᵥ x) i ^ 2) ≤ C_hi * Real.sqrt (∑ i, x i ^ 2) := by
    intro x
    have h1 := hG_lo (A *ᵥ x)
    have hGAx : G *ᵥ (A *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
    rw [hGAx, dotProduct_comm] at h1
    have h2 : C_hi⁻¹ * ∑ i, (A *ᵥ x) i ^ 2 ≤ C_hi * ∑ i, x i ^ 2 := h1.trans (hhi x)
    have h3 : ∑ i, (A *ᵥ x) i ^ 2 ≤ C_hi ^ 2 * ∑ i, x i ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left h2 hC_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hm
      linarith [show C_hi * (C_hi * ∑ i, x i ^ 2) = C_hi ^ 2 * ∑ i, x i ^ 2 by ring]
    calc Real.sqrt (∑ i, (A *ᵥ x) i ^ 2)
        ≤ Real.sqrt (C_hi ^ 2 * ∑ i, x i ^ 2) := Real.sqrt_le_sqrt h3
      _ = C_hi * Real.sqrt (∑ i, x i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg C_hi), Real.sqrt_sq hC_pos.le]
  -- Key bilinear identity: `2 ⟨x, Δ y⟩ = ⟨G x, E y⟩ + ⟨G y, E x⟩`
  have hP0_sub_G : P0 - G = G * E := by
    dsimp only [E]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hGA, Matrix.one_mul]
  have hbilin : ∀ x y : V → ℝ,
      2 * dotProduct x (Δ *ᵥ y) = dotProduct (G *ᵥ x) (E *ᵥ y) + dotProduct (G *ᵥ y) (E *ᵥ x) := by
    intro x y
    have h2Δ : (2 : ℝ) • Δ = (P0 - G) + (P0 - G)ᵀ := by
      dsimp only [Δ, C_s]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
        smul_eq_mul]
      have hGij : G j i = G i j := congrFun (congrFun hGT i) j
      rw [hGij]; ring
    have hstep1 : 2 * dotProduct x (Δ *ᵥ y) =
        dotProduct x ((P0 - G) *ᵥ y) + dotProduct x ((P0 - G)ᵀ *ᵥ y) := by
      rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h2Δ,
        Matrix.add_mulVec, dotProduct_add]
    have hterm1 : dotProduct x ((P0 - G) *ᵥ y) = dotProduct (G *ᵥ x) (E *ᵥ y) := by
      rw [hP0_sub_G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hGT]
    have hterm2 : dotProduct x ((P0 - G)ᵀ *ᵥ y) = dotProduct (G *ᵥ y) (E *ᵥ x) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        dotProduct_comm, hP0_sub_G, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, hGT]
    rw [hstep1, hterm1, hterm2]
  -- Bilinear bound `|⟨x, Δ y⟩| ≤ (ε / c_lo) ‖x‖ ‖y‖`
  have hΔ_bilin : ∀ x y : V → ℝ,
      |dotProduct x (Δ *ᵥ y)| ≤
        (ε / c_lo) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
    intro x y
    have h2 : |2 * dotProduct x (Δ *ᵥ y)| ≤
        |dotProduct (G *ᵥ x) (E *ᵥ y)| + |dotProduct (G *ᵥ y) (E *ᵥ x)| := by
      rw [hbilin x y]; exact abs_add_le _ _
    have ht1 : |dotProduct (G *ᵥ x) (E *ᵥ y)| ≤
        (ε / c_lo) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
      calc |dotProduct (G *ᵥ x) (E *ᵥ y)|
          ≤ Real.sqrt (∑ i, (G *ᵥ x) i ^ 2) * Real.sqrt (∑ i, (E *ᵥ y) i ^ 2) :=
            cauchy_schwarz_gen _ _
        _ ≤ (c_lo⁻¹ * Real.sqrt (∑ i, x i ^ 2)) * (ε * Real.sqrt (∑ i, y i ^ 2)) :=
            mul_le_mul (hG_norm x) (hE_norm y) (Real.sqrt_nonneg _) (by positivity)
        _ = (ε / c_lo) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
            rw [div_eq_mul_inv]; ring
    have ht2 : |dotProduct (G *ᵥ y) (E *ᵥ x)| ≤
        (ε / c_lo) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
      calc |dotProduct (G *ᵥ y) (E *ᵥ x)|
          ≤ Real.sqrt (∑ i, (G *ᵥ y) i ^ 2) * Real.sqrt (∑ i, (E *ᵥ x) i ^ 2) :=
            cauchy_schwarz_gen _ _
        _ ≤ (c_lo⁻¹ * Real.sqrt (∑ i, y i ^ 2)) * (ε * Real.sqrt (∑ i, x i ^ 2)) :=
            mul_le_mul (hG_norm y) (hE_norm x) (Real.sqrt_nonneg _) (by positivity)
        _ = (ε / c_lo) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
            rw [div_eq_mul_inv]; ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  -- Operator bound on `Δ = C_s - A⁻¹`
  have hΔ_norm : ∀ y : V → ℝ,
      Real.sqrt (∑ i, (Δ *ᵥ y) i ^ 2) ≤ (ε / c_lo) * Real.sqrt (∑ i, y i ^ 2) := by
    intro y
    have hself : dotProduct (Δ *ᵥ y) (Δ *ᵥ y) = ∑ i, (Δ *ᵥ y) i ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
    have hbd := hΔ_bilin (Δ *ᵥ y) y
    rw [hself, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hbd
    have hsq : ∑ i, (Δ *ᵥ y) i ^ 2 =
        Real.sqrt (∑ i, (Δ *ᵥ y) i ^ 2) * Real.sqrt (∑ i, (Δ *ᵥ y) i ^ 2) :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    by_cases h0 : Real.sqrt (∑ i, (Δ *ᵥ y) i ^ 2) = 0
    · rw [h0]; positivity
    · have hpos : 0 < Real.sqrt (∑ i, (Δ *ᵥ y) i ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith [hsq, hbd]
  have hΔ_sq : ∀ y : V → ℝ, ∑ i, (Δ *ᵥ y) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, y i ^ 2 := by
    intro y
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hΔ_norm y) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1
  -- Quadratic bounds on `C_s = G + Δ` (works even if `V` is empty!)
  have hCs_lo : ∀ v : V → ℝ, (1 / (2 * C_hi)) * ∑ i, v i ^ 2 ≤ dotProduct v (C_s *ᵥ v) := by
    intro v
    have hsplit : dotProduct v (C_s *ᵥ v) = dotProduct v (G *ᵥ v) + dotProduct v (Δ *ᵥ v) := by
      have : C_s = G + Δ := by dsimp only [Δ]; abel
      rw [this, Matrix.add_mulVec, dotProduct_add]
    have hΔv : |dotProduct v (Δ *ᵥ v)| ≤ (ε / c_lo) * ∑ i, v i ^ 2 := by
      have h := hΔ_bilin v v
      rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
      exact h
    have hε_bound : ε / c_lo ≤ 1 / (2 * C_hi) := by
      rw [div_le_div_iff₀ hc_pos (by positivity)]
      have hm := mul_le_mul_of_nonneg_right hε_small (by positivity : 0 ≤ 2 * C_hi)
      rw [div_mul_cancel₀ _ (by positivity : (2 * C_hi : ℝ) ≠ 0)] at hm
      linarith
    have hnn : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1 : dotProduct v (Δ *ᵥ v) ≥ -(1 / (2 * C_hi)) * ∑ i, v i ^ 2 := by
      have hab := neg_le_of_abs_le hΔv
      nlinarith
    have h2 := hG_lo v
    have hCinv : C_hi⁻¹ - 1 / (2 * C_hi) = 1 / (2 * C_hi) := by field_simp [hC_pos.ne']; ring
    rw [hsplit]
    nlinarith [hCinv]
  have hCs_hi : ∀ v : V → ℝ, dotProduct v (C_s *ᵥ v) ≤ (3 / (2 * c_lo)) * ∑ i, v i ^ 2 := by
    intro v
    by_cases hv0 : ∑ i, v i ^ 2 = 0
    · have hvz : v = 0 := by
        funext i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (v j))).mp hv0 i
          (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hi
      rw [hv0, mul_zero, hvz, Matrix.mulVec_zero, dotProduct_zero]
    · have hv_pos : 0 < ∑ i, v i ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hv0)
      have hcC : c_lo ≤ C_hi := by nlinarith [hlo v, hhi v]
      have hsplit : dotProduct v (C_s *ᵥ v) = dotProduct v (G *ᵥ v) + dotProduct v (Δ *ᵥ v) := by
        have : C_s = G + Δ := by dsimp only [Δ]; abel
        rw [this, Matrix.add_mulVec, dotProduct_add]
      have hΔv : |dotProduct v (Δ *ᵥ v)| ≤ (ε / c_lo) * ∑ i, v i ^ 2 := by
        have h := hΔ_bilin v v
        rw [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h
        exact h
      have hε_bound : ε / c_lo ≤ 1 / (2 * c_lo) := by
        have h1 : ε / c_lo ≤ 1 / (2 * C_hi) := by
          rw [div_le_div_iff₀ hc_pos (by positivity)]
          have hm := mul_le_mul_of_nonneg_right hε_small (by positivity : 0 ≤ 2 * C_hi)
          rw [div_mul_cancel₀ _ (by positivity : (2 * C_hi : ℝ) ≠ 0)] at hm
          linarith
        have h2 : 1 / (2 * C_hi) ≤ 1 / (2 * c_lo) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans h2
      have h1 : dotProduct v (Δ *ᵥ v) ≤ (1 / (2 * c_lo)) * ∑ i, v i ^ 2 := by
        have hab := le_of_abs_le hΔv
        nlinarith
      have h2 := hG_hi v
      have h3 : c_lo⁻¹ + 1 / (2 * c_lo) = 3 / (2 * c_lo) := by field_simp [hc_pos.ne']; ring
      rw [hsplit]
      nlinarith [h3]
  -- Invert `C_s` via `pd_shift_invertible_and_bounds` at `u = 0`!
  have hpdCs := pd_shift_invertible_and_bounds C_s hCs_herm
    (1 / (2 * C_hi)) (3 / (2 * c_lo)) 0 (by positivity) le_rfl hCs_lo hCs_hi
  simp only [zero_smul, add_zero] at hpdCs
  have hCs_unit : IsUnit C_s.det := hpdCs.1
  have hCsPs : C_s * P_s = 1 := hpdCs.2.1
  have hPsCs : P_s * C_s = 1 := hpdCs.2.2.1
  have hPs_herm : P_s.IsHermitian := hpdCs.2.2.2.1
  have hPs_lo : ∀ v : V → ℝ, (2 * c_lo / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v) := fun v => by
    have h := hpdCs.2.2.2.2.2.2 v (by positivity)
    have heq : (3 / (2 * c_lo))⁻¹ = 2 * c_lo / 3 := by field_simp [hc_pos.ne']
    rwa [heq] at h
  have hPs_hi : ∀ v : V → ℝ, dotProduct v (P_s *ᵥ v) ≤ (2 * C_hi) * ∑ i, v i ^ 2 := fun v => by
    have h := hpdCs.2.2.2.2.2.1 v
    have heq : (1 / (2 * C_hi))⁻¹ = 2 * C_hi := by field_simp [hC_pos.ne']
    rwa [heq] at h
  -- Sharper precision bound `‖(P_s - A) v‖₂ ≤ (2 * C_hi * ε) ‖v‖₂`!
  have hAΔA_bilin : ∀ x y : V → ℝ,
      |dotProduct (A *ᵥ x) (Δ *ᵥ (A *ᵥ y))| ≤
        (C_hi * ε) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
    intro x y
    have hb := hbilin (A *ᵥ x) (A *ᵥ y)
    have hGAx : G *ᵥ (A *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
    have hGAy : G *ᵥ (A *ᵥ y) = y := by rw [Matrix.mulVec_mulVec, hGA, Matrix.one_mulVec]
    rw [hGAx, hGAy] at hb
    have h2 : |2 * dotProduct (A *ᵥ x) (Δ *ᵥ (A *ᵥ y))| ≤
        |dotProduct x (E *ᵥ (A *ᵥ y))| + |dotProduct y (E *ᵥ (A *ᵥ x))| := by
      rw [hb]; exact abs_add_le _ _
    have ht1 : |dotProduct x (E *ᵥ (A *ᵥ y))| ≤
        (C_hi * ε) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
      calc |dotProduct x (E *ᵥ (A *ᵥ y))|
          ≤ Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, (E *ᵥ (A *ᵥ y)) i ^ 2) :=
            cauchy_schwarz_gen _ _
        _ ≤ Real.sqrt (∑ i, x i ^ 2) * (ε * (C_hi * Real.sqrt (∑ i, y i ^ 2))) :=
            mul_le_mul_of_nonneg_left
              ((hE_norm (A *ᵥ y)).trans (mul_le_mul_of_nonneg_left (hA_norm y) hε_nn))
              (Real.sqrt_nonneg _)
        _ = (C_hi * ε) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by ring
    have ht2 : |dotProduct y (E *ᵥ (A *ᵥ x))| ≤
        (C_hi * ε) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by
      calc |dotProduct y (E *ᵥ (A *ᵥ x))|
          ≤ Real.sqrt (∑ i, y i ^ 2) * Real.sqrt (∑ i, (E *ᵥ (A *ᵥ x)) i ^ 2) :=
            cauchy_schwarz_gen _ _
        _ ≤ Real.sqrt (∑ i, y i ^ 2) * (ε * (C_hi * Real.sqrt (∑ i, x i ^ 2))) :=
            mul_le_mul_of_nonneg_left
              ((hE_norm (A *ᵥ x)).trans (mul_le_mul_of_nonneg_left (hA_norm x) hε_nn))
              (Real.sqrt_nonneg _)
        _ = (C_hi * ε) * Real.sqrt (∑ i, x i ^ 2) * Real.sqrt (∑ i, y i ^ 2) := by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    linarith
  have hPs_sub_A : ∀ v : V → ℝ,
      Real.sqrt (∑ i, ((P_s - A) *ᵥ v) i ^ 2) ≤ (2 * C_hi * ε) * Real.sqrt (∑ i, v i ^ 2) := by
    intro v
    set w : V → ℝ := (P_s - A) *ᵥ v
    -- Exact identity: `w + A * Δ * w = -(A * Δ * A * v)`
    have hmat_id : A * C_s * (P_s - A) = -(A * Δ * A) := by
      have hCs_eq : C_s = G + Δ := by dsimp only [Δ]; abel
      calc A * C_s * (P_s - A)
          = A * (C_s * P_s) - A * C_s * A := by rw [Matrix.mul_sub, Matrix.mul_assoc]
        _ = A - A * (G + Δ) * A := by rw [hCsPs, Matrix.mul_one, hCs_eq]
        _ = A - ((A * G) * A + A * Δ * A) := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc A G A]
        _ = -(A * Δ * A) := by rw [hAG, Matrix.one_mul]; abel
    have hACs_w : (A * C_s) *ᵥ w = w + A *ᵥ (Δ *ᵥ w) := by
      have hCs_eq : C_s = G + Δ := by dsimp only [Δ]; abel
      rw [hCs_eq, Matrix.mul_add, hAG, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hw_eq : w = -(A *ᵥ (Δ *ᵥ (A *ᵥ v))) - A *ᵥ (Δ *ᵥ w) := by
      have h1 : (A * C_s) *ᵥ w = -(A *ᵥ (Δ *ᵥ (A *ᵥ v))) := by
        dsimp only [w]
        rw [Matrix.mulVec_mulVec, hmat_id, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec]
      rw [hACs_w] at h1
      ext i
      have hi := congrFun h1 i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at hi ⊢
      linarith
    have hdot_sym : ∀ u : V → ℝ, dotProduct w (A *ᵥ u) = dotProduct (A *ᵥ w) u := fun u => by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAT]
    have hw_sq_eq : ∑ i, w i ^ 2 =
        -dotProduct (A *ᵥ w) (Δ *ᵥ (A *ᵥ v)) - dotProduct (A *ᵥ w) (Δ *ᵥ w) := by
      have hself : ∑ i, w i ^ 2 = dotProduct w w := by
        unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hself]
      conv_lhs => rhs; rw [hw_eq]
      rw [dotProduct_sub, dotProduct_neg, hdot_sym, hdot_sym]
    have ht1 : -dotProduct (A *ᵥ w) (Δ *ᵥ (A *ᵥ v)) ≤
        (C_hi * ε) * Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, v i ^ 2) :=
      (neg_le_abs _).trans (hAΔA_bilin w v)
    have ht2 : -dotProduct (A *ᵥ w) (Δ *ᵥ w) ≤ (1 / 2 : ℝ) * ∑ i, w i ^ 2 := by
      have hcs : |dotProduct (A *ᵥ w) (Δ *ᵥ w)| ≤
          (C_hi * (ε / c_lo)) * ∑ i, w i ^ 2 := by
        calc |dotProduct (A *ᵥ w) (Δ *ᵥ w)|
            ≤ Real.sqrt (∑ i, (A *ᵥ w) i ^ 2) * Real.sqrt (∑ i, (Δ *ᵥ w) i ^ 2) :=
              cauchy_schwarz_gen _ _
          _ ≤ (C_hi * Real.sqrt (∑ i, w i ^ 2)) * ((ε / c_lo) * Real.sqrt (∑ i, w i ^ 2)) :=
              mul_le_mul (hA_norm w) (hΔ_norm w) (Real.sqrt_nonneg _) (by positivity)
          _ = (C_hi * (ε / c_lo)) *
                (Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, w i ^ 2)) := by ring
          _ = (C_hi * (ε / c_lo)) * ∑ i, w i ^ 2 := by
              rw [Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hhalf : C_hi * (ε / c_lo) ≤ 1 / 2 := by
        have hm := mul_le_mul_of_nonneg_right hε_small (by positivity : 0 ≤ 2 * C_hi)
        rw [div_mul_cancel₀ _ (by positivity : (2 * C_hi : ℝ) ≠ 0)] at hm
        rw [mul_div_assoc', div_le_iff₀ hc_pos]; linarith
      exact (neg_le_abs _).trans (hcs.trans (mul_le_mul_of_nonneg_right hhalf
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
    have hcomb : (1 / 2 : ℝ) * ∑ i, w i ^ 2 ≤
        (C_hi * ε) * Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
      linarith [hw_sq_eq, ht1, ht2]
    have hsq : ∑ i, w i ^ 2 = Real.sqrt (∑ i, w i ^ 2) * Real.sqrt (∑ i, w i ^ 2) :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    by_cases h0 : Real.sqrt (∑ i, w i ^ 2) = 0
    · rw [h0]; positivity
    · have hpos : 0 < Real.sqrt (∑ i, w i ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      nlinarith [hsq, hcomb]
  exact ⟨hCs_herm, hΔ_sq, hCs_lo, hCs_hi, hCs_unit, hCsPs, hPsCs, hPs_herm,
    hPs_lo, hPs_hi, hPs_sub_A⟩

/-! ### 2. Direct Physical Finite-Torus Hole-Exterior Window Precision Instantiation -/

/-- **Physical Finite-Torus Hole-Exterior Symmetrized Window Precision (`[SharpO4 §5.3, (5.19)]`):**
directly instantiates `one_residual_symm_window_cov_and_precision_diff` on the concrete finite-torus
hole-exterior precision `A_ext = holeExteriorMatrix fam h m H_hole` and principal-window approximate
inverse `Pi_ext = holeWindowApproxInv fam h m H_hole R_win` via `hole_window_neumann_and_logdet` and
`schur_l2_op_le_of_row_col_l1`. Whenever
`ρ_win = holeWinConst fam * exp(-(holeCTRate fam / 2) * R_win) ≤ holePrecLowerConst L / (2 * holePrecUpperConst fam)`,
the symmetrized window covariance `C_s = (Pi_ext + Pi_extᵀ)/2` and precision `P_s = C_s⁻¹` satisfy
the uniform spectral bounds and `‖(P_s - A_ext) v‖₂ ≤ 2 * holePrecUpperConst fam * ρ_win * ‖v‖₂`! -/
public theorem physical_hole_window_symm_cov_and_precision_diff
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (hρ_small : holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) ≤
      holePrecLowerConst L / (2 * holePrecUpperConst fam)) :
    let ρ_win := holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)
    let A_ext := holeExteriorMatrix fam h m H_hole
    let Pi_ext := holeWindowApproxInv fam h m H_hole R_win
    let C_s := (1 / 2 : ℝ) • (Pi_ext + Pi_extᵀ)
    let P_s := C_s⁻¹
    C_s.IsHermitian ∧
    (∀ v, ∑ i, ((C_s - A_ext⁻¹) *ᵥ v) i ^ 2 ≤ (ρ_win / holePrecLowerConst L) ^ 2 * ∑ i, v i ^ 2) ∧
    (∀ v, (1 / (2 * holePrecUpperConst fam)) * ∑ i, v i ^ 2 ≤ dotProduct v (C_s *ᵥ v)) ∧
    (∀ v, dotProduct v (C_s *ᵥ v) ≤ (3 / (2 * holePrecLowerConst L)) * ∑ i, v i ^ 2) ∧
    IsUnit C_s.det ∧
    C_s * P_s = 1 ∧ P_s * C_s = 1 ∧
    P_s.IsHermitian ∧
    (∀ v, (2 * holePrecLowerConst L / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v)) ∧
    (∀ v, dotProduct v (P_s *ᵥ v) ≤ (2 * holePrecUpperConst fam) * ∑ i, v i ^ 2) ∧
    (∀ v, Real.sqrt (∑ i, ((P_s - A_ext) *ᵥ v) i ^ 2) ≤
      (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2)) := by
  intro ρ_win A_ext Pi_ext C_s P_s
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hC_pos : 0 < holePrecUpperConst fam := holePrecUpperConst_pos fam
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hwin := hole_window_neumann_and_logdet hL fam hL_hist h m H_hole R_win hR
  have hρ_nn : 0 ≤ ρ_win := by
    dsimp only [ρ_win, holeWinConst]
    have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
      have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
      linarith only [h0, Real.exp_pos 1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn)
      (sq_nonneg _)) (Real.exp_pos _).le
  have hres : ∀ v, ∑ i, ((A_ext * Pi_ext - 1) *ᵥ v) i ^ 2 ≤ ρ_win ^ 2 * ∑ i, v i ^ 2 := by
    intro v
    have hsc := schur_l2_op_le_of_row_col_l1 (A_ext * Pi_ext - 1) hρ_nn hρ_nn hwin.1 hwin.2.1 v
    simpa only [sq] using hsc
  exact one_residual_symm_window_cov_and_precision_diff A_ext Pi_ext hsp.1
    hc_pos hC_pos hρ_nn hρ_small hsp.2.1 hsp.2.2.1 hres

/-! ### 3. Affine-Square `(5.19)` Outside Constant & Exact Linear Residual Identity -/

/-- **Affine-Square `(5.19)` Re-Centering & Exact Linear Residual (`[SharpO4 (5.19)]`):**
for ANY row operator `D_row : Matrix (Fin M) (Fin D) ℝ`, forcing `F0 : Fin M → ℝ`, approximate
inverse `P0 : Matrix (Fin D) (Fin D) ℝ`, and symmetric PD window precision `P_s` (`c_min ≤ P_s`):
setting `A := D_rowᵀ * D_row`, `F_lin := D_rowᵀ *ᵥ F0`, `μ := -(P0ᵀ *ᵥ F_lin)`,
`C_s := (1 / 2) • (P0 + P0ᵀ)`, `E0 := A * P0 - 1`, `Es := A * C_s - 1`:
1. The exact linear residual satisfies `A *ᵥ μ + F_lin = (E0 - 2 • Es) *ᵥ F_lin` (with no extra
   matrix inverse!).
2. Restoring `Real.exp (-(b / 2) * ∑ r, F0 r ^ 2)` on both sides of `shifted_window_recentering_5_19`
   yields the exact affine-square integral identity with outside constant
   `g ^ D * gaussZ P_s * Real.exp (-(b / 2) * ∑ r, (D_row *ᵥ μ + F0) r ^ 2)` and inside exponent
   `(1 / 2) ⟨Z, (P_s - A) Z⟩ - (1 / g) ⟨(E0 - 2 • Es) *ᵥ F_lin, Z⟩`! -/
public theorem shifted_window_affine_square_and_exact_linear_residual
    {M D : ℕ} (D_row : Matrix (Fin M) (Fin D) ℝ) (F0 : Fin M → ℝ)
    (P0 P_s : Matrix (Fin D) (Fin D) ℝ) (hPs : P_s.IsHermitian)
    {c_min b : ℝ} (hc_pos : 0 < c_min) (hb : 0 < b)
    (hlo : ∀ v : Fin D → ℝ, c_min * (∑ i : Fin D, v i ^ 2) ≤ dotProduct v (P_s *ᵥ v))
    (G : (Fin D → ℝ) → ℝ) (hG : Measurable G) :
    let g : ℝ := (Real.sqrt b)⁻¹
    let A : Matrix (Fin D) (Fin D) ℝ := D_rowᵀ * D_row
    let F_lin : Fin D → ℝ := D_rowᵀ *ᵥ F0
    let μ : Fin D → ℝ := -(P0ᵀ *ᵥ F_lin)
    let C_s : Matrix (Fin D) (Fin D) ℝ := (1 / 2 : ℝ) • (P0 + P0ᵀ)
    let E0 : Matrix (Fin D) (Fin D) ℝ := A * P0 - 1
    let Es : Matrix (Fin D) (Fin D) ℝ := A * C_s - 1
    A *ᵥ μ + F_lin = (E0 - (2 : ℝ) • Es) *ᵥ F_lin ∧
    (∫ y : Fin D → ℝ,
        Real.exp (-(b / 2) * ∑ r : Fin M, (D_row *ᵥ y + F0) r ^ 2) * G y) =
      g ^ D * gaussZ P_s *
        Real.exp (-(b / 2) * ∑ r : Fin M, (D_row *ᵥ μ + F0) r ^ 2) *
        ∫ Z : Fin D → ℝ,
          Real.exp ((1 / 2 : ℝ) * dotProduct Z ((P_s - A) *ᵥ Z) -
            (1 / g) * dotProduct ((E0 - (2 : ℝ) • Es) *ᵥ F_lin) Z) *
            G (fun i => μ i + g * Z i)
          ∂(centeredGaussProb P_s) := by
  intro g A F_lin μ C_s E0 Es
  -- 1. Exact linear residual identity `A *ᵥ μ + F_lin = (E0 - (2 : ℝ) • Es) *ᵥ F_lin`
  have hlin_id : A *ᵥ μ + F_lin = (E0 - (2 : ℝ) • Es) *ᵥ F_lin := by
    have hP0T : -P0ᵀ = P0 - (2 : ℝ) • C_s := by
      dsimp only [C_s]
      ext i j
      simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
        smul_eq_mul]
      ring
    have hmat : A * (-P0ᵀ) + 1 = E0 - (2 : ℝ) • Es := by
      rw [hP0T]
      dsimp only [E0, Es]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      have h1 : ∑ k : Fin D, A i k * (P0 k j - 2 * C_s k j) =
          (∑ k : Fin D, A i k * P0 k j) - 2 * ∑ k : Fin D, A i k * C_s k j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1]; ring
    calc A *ᵥ μ + F_lin
        = (A * (-P0ᵀ)) *ᵥ F_lin + (1 : Matrix (Fin D) (Fin D) ℝ) *ᵥ F_lin := by
            dsimp only [μ]
            rw [Matrix.mul_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.one_mulVec,
              Matrix.mulVec_mulVec F_lin A P0ᵀ]
      _ = (A * (-P0ᵀ) + 1) *ᵥ F_lin := (Matrix.add_mulVec _ _ _).symm
      _ = (E0 - (2 : ℝ) • Es) *ᵥ F_lin := by rw [hmat]
  refine ⟨hlin_id, ?_⟩
  -- 2. Symmetry of `A = D_rowᵀ * D_row` and exact affine-square expansion
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [A]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hsq_exp : ∀ y : Fin D → ℝ,
      ∑ r : Fin M, (D_row *ᵥ y + F0) r ^ 2 =
        dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y + ∑ r : Fin M, F0 r ^ 2 := by
    intro y
    have h1 : ∑ r : Fin M, (D_row *ᵥ y) r ^ 2 = dotProduct y (A *ᵥ y) := by
      have hdot : ∑ r : Fin M, (D_row *ᵥ y) r ^ 2 = dotProduct (D_row *ᵥ y) (D_row *ᵥ y) := by
        unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        dotProduct_comm]
    have h2 : ∑ r : Fin M, (D_row *ᵥ y) r * F0 r = dotProduct F_lin y := by
      have hdot : ∑ r : Fin M, (D_row *ᵥ y) r * F0 r = dotProduct (D_row *ᵥ y) F0 := rfl
      rw [hdot, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    calc ∑ r : Fin M, (D_row *ᵥ y + F0) r ^ 2
        = ∑ r : Fin M, ((D_row *ᵥ y) r ^ 2 + 2 * ((D_row *ᵥ y) r * F0 r) + F0 r ^ 2) := by
            refine Finset.sum_congr rfl fun r _ => by simp only [Pi.add_apply]; ring
      _ = (∑ r : Fin M, (D_row *ᵥ y) r ^ 2) +
            2 * (∑ r : Fin M, (D_row *ᵥ y) r * F0 r) + ∑ r : Fin M, F0 r ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y + ∑ r : Fin M, F0 r ^ 2 := by
            rw [h1, h2]
  have hbase := (shifted_window_recentering_5_19 P_s A hPs hA_herm hc_pos hb hlo F_lin μ G hG).2.2
  rw [hlin_id] at hbase
  let cF0 : ℝ := Real.exp (-(b / 2) * ∑ r : Fin M, F0 r ^ 2)
  have hLHS : (∫ y : Fin D → ℝ,
        Real.exp (-(b / 2) * ∑ r : Fin M, (D_row *ᵥ y + F0) r ^ 2) * G y) =
      cF0 * ∫ y : Fin D → ℝ,
        Real.exp (-(b / 2) * (dotProduct y (A *ᵥ y) + 2 * dotProduct F_lin y)) * G y := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [cF0]
    rw [hsq_exp y, mul_add, Real.exp_add]; ring
  have hRHS_exp : cF0 * Real.exp (-(b / 2) * (dotProduct μ (A *ᵥ μ) + 2 * dotProduct F_lin μ)) =
      Real.exp (-(b / 2) * ∑ r : Fin M, (D_row *ᵥ μ + F0) r ^ 2) := by
    dsimp only [cF0]
    rw [← Real.exp_add, hsq_exp μ]
    congr 1; ring
  rw [hLHS, hbase]
  calc cF0 * (g ^ D * gaussZ P_s *
        Real.exp (-(b / 2) * (dotProduct μ (A *ᵥ μ) + 2 * dotProduct F_lin μ)) *
        ∫ Z : Fin D → ℝ,
          Real.exp ((1 / 2 : ℝ) * dotProduct Z ((P_s - A) *ᵥ Z) -
            (1 / g) * dotProduct ((E0 - (2 : ℝ) • Es) *ᵥ F_lin) Z) *
            G (fun i => μ i + g * Z i)
          ∂(centeredGaussProb P_s))
      = g ^ D * gaussZ P_s *
          (cF0 * Real.exp (-(b / 2) * (dotProduct μ (A *ᵥ μ) + 2 * dotProduct F_lin μ))) *
          ∫ Z : Fin D → ℝ,
            Real.exp ((1 / 2 : ℝ) * dotProduct Z ((P_s - A) *ᵥ Z) -
              (1 / g) * dotProduct ((E0 - (2 : ℝ) • Es) *ᵥ F_lin) Z) *
              G (fun i => μ i + g * Z i)
            ∂(centeredGaussProb P_s) := by ring
    _ = _ := by rw [hRHS_exp]

/-! ### 4. Selected-Profile Overlapping-Failure Bound (Zero Independence!) -/

private lemma integral_indicator_le_sqrt_prob_mul_l2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Set Ω} (hEm : MeasurableSet E)
    (M : Ω → ℝ) (hM_meas : Measurable M) (hM_nn : ∀ ω, 0 ≤ M ω)
    (hM_sq_int : Integrable (fun ω => M ω ^ 2) P)
    {B : ℝ} (hB_nn : 0 ≤ B) (hM_l2 : ∫ ω, M ω ^ 2 ∂P ≤ B ^ 2) :
    Integrable (E.indicator M) P ∧
    ∫ ω, E.indicator M ω ∂P ≤ B * Real.sqrt ((P E).toReal) := by
  have hind_one_int : Integrable (E.indicator (fun _ : Ω => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hEm
  have hdom_t : ∀ t : ℝ, 0 < t → ∀ ω : Ω,
      E.indicator M ω ≤ (t / 2) * E.indicator (fun _ : Ω => (1 : ℝ)) ω +
        (1 / (2 * t)) * M ω ^ 2 := by
    intro t ht ω
    by_cases hω : ω ∈ E
    · simp only [Set.indicator_of_mem hω]
      have hsq : 0 ≤ (t - M ω) ^ 2 / (2 * t) := div_nonneg (sq_nonneg _) (by positivity)
      have heq : (t / 2) * 1 + (1 / (2 * t)) * M ω ^ 2 - M ω = (t - M ω) ^ 2 / (2 * t) := by
        field_simp [ht.ne']; ring
      linarith
    · simp only [Set.indicator_of_notMem hω, mul_zero, zero_add]
      exact mul_nonneg (by positivity) (sq_nonneg _)
  have hint : Integrable (E.indicator M) P := by
    refine Integrable.mono'
      ((hind_one_int.const_mul (1 / 2 : ℝ)).add (hM_sq_int.const_mul (1 / 2 : ℝ)))
      (hM_meas.indicator hEm).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => hM_nn _) ω)]
    have h1 := hdom_t 1 one_pos ω
    simpa only [Pi.add_apply, mul_one] using h1
  refine ⟨hint, ?_⟩
  have hind_one_eq : ∫ ω, E.indicator (fun _ : Ω => (1 : ℝ)) ω ∂P = (P E).toReal := by
    rw [integral_indicator_const _ hEm, smul_eq_mul, mul_one, Measure.real_def]
  have hstep_t : ∀ t : ℝ, 0 < t →
      ∫ ω, E.indicator M ω ∂P ≤ (t / 2) * (P E).toReal + (1 / (2 * t)) * B ^ 2 := by
    intro t ht
    have h1 : ∫ ω, E.indicator M ω ∂P ≤
        ∫ ω, ((t / 2) * E.indicator (fun _ : Ω => (1 : ℝ)) ω + (1 / (2 * t)) * M ω ^ 2) ∂P :=
      integral_mono hint ((hind_one_int.const_mul _).add (hM_sq_int.const_mul _)) (hdom_t t ht)
    rw [integral_add (hind_one_int.const_mul _) (hM_sq_int.const_mul _),
      integral_const_mul, integral_const_mul, hind_one_eq] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM_l2 (by positivity)))
  by_cases hp0 : (P E).toReal = 0
  · rw [hp0, Real.sqrt_zero, mul_zero]
    by_contra hlt
    push Not at hlt
    set δ := ∫ ω, E.indicator M ω ∂P
    have hδ_pos : 0 < δ := hlt
    have hbd := hstep_t (B ^ 2 / δ + 1) (by positivity)
    rw [hp0, mul_zero, zero_add] at hbd
    have ht_ge : B ^ 2 / δ < B ^ 2 / δ + 1 := by linarith
    have h1 : (1 / (2 * (B ^ 2 / δ + 1))) * B ^ 2 ≤ δ / 2 := by
      have hpos_den : 0 < 2 * (B ^ 2 / δ + 1) := by positivity
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hpos_den (by norm_num : (0 : ℝ) < 2)]
      have hmul : 2 * B ^ 2 ≤ δ * (2 * (B ^ 2 / δ + 1)) := by
        have heq : δ * (2 * (B ^ 2 / δ + 1)) = 2 * B ^ 2 + 2 * δ := by
          field_simp [hδ_pos.ne']
        linarith
      linarith
    linarith
  · have hp_pos : 0 < (P E).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
    by_cases hB0 : B = 0
    · rw [hB0, zero_mul]
      by_contra hlt
      push Not at hlt
      set δ := ∫ ω, E.indicator M ω ∂P
      have hbd := hstep_t (δ / (P E).toReal) (div_pos hlt hp_pos)
      rw [hB0, zero_pow two_ne_zero, mul_zero, add_zero] at hbd
      have heq : δ / (P E).toReal / 2 * (P E).toReal = δ / 2 := by
        field_simp [hp_pos.ne']
      linarith
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hsp_pos : 0 < Real.sqrt ((P E).toReal) := Real.sqrt_pos.mpr hp_pos
      have hbd := hstep_t (B / Real.sqrt ((P E).toReal)) (div_pos hB_pos hsp_pos)
      have heq : (B / Real.sqrt ((P E).toReal)) / 2 * (P E).toReal +
          (1 / (2 * (B / Real.sqrt ((P E).toReal)))) * B ^ 2 =
          B * Real.sqrt ((P E).toReal) := by
        have hsq : Real.sqrt ((P E).toReal) ^ 2 = (P E).toReal := Real.sq_sqrt hp_pos.le
        field_simp [hB_pos.ne', hsp_pos.ne']
        nlinarith [hsq]
      linarith

/-- **Selected-Profile Overlapping-Failure Bound (`[SharpO4 §5.4–§5.5]`):**
for ANY centered Gaussian `Z : Ω → (Fin N → ℝ)` with covariance ceiling `c_star > 0` on a
probability space `(Ω, P)`, disjoint `d`-coordinate site blocks `coord : ι → Fin d → Fin N`
(`1 ≤ d`), shifted local coordinates `y ω x a = μ x a + g * Z ω (coord x a)` (`0 < g`) with
uniform prediction bound `∑ a, (μ x a)^2 ≤ (ρ / 2)^2` (`0 < ρ`), profile/cutoff/determinant
factors `prof, cut, detJ` with `prof, cut ∈ [0, 1]`, `prof = 1` on radius `ρ`, `supp(cut) ⊆ B(R)`,
and `|detJ - 1| ≤ h_cost` on `B(R)`, threshold `T := ρ / (2 * g * √d)` obeying
`Real.log (2 * d) ≤ T^2 / (4 * c_star)` (`τ_c := T^2 / (4 * c_star)`), ANY overlapping failure
event `E_other` with `(P E_other).toReal ≤ Real.exp (-τ_o * n)` (`0 ≤ τ_o`), and ANY nonnegative
`L²` majorant `M_rem` (`∫ M_rem^2 ≤ B_rem^2`), the selected site-opening product
`δ_site ω x := (prof x (y ω x) - 1) + prof x (y ω x) * cut x (y ω x) * (detJ x (y ω x) - 1)`
obeys (with ZERO independence assumption between `E_other` and chart failures!):
`∫ ω, E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ∂P ≤`
`  B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * (h_cost + Real.exp (-τ_c / 4)) ^ F.card`! -/
public theorem profile_opening_overlapping_failure_bound
    {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {N d : ℕ} (hd : 1 ≤ d) {c_star g ρ R h_cost : ℝ}
    (hc_star : 0 < c_star) (hg : 0 < g) (hρ : 0 < ρ) (hh_nn : 0 ≤ h_cost)
    (Z : Ω → (Fin N → ℝ))
    (hZ_meas : ∀ i : Fin N, Measurable (fun ω => Z ω i))
    (hZ_law : ∀ v : Fin N → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ c_star * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i, v i * Z ω i) (gaussianReal 0 σsq) P)
    (coord : ι → Fin d → Fin N)
    (hcoord_inj : ∀ x₁ x₂ a₁ a₂, coord x₁ a₁ = coord x₂ a₂ → x₁ = x₂ ∧ a₁ = a₂)
    (F : Finset ι)
    (μ : ι → Fin d → ℝ)
    (hμ_bd : ∀ x ∈ F, ∑ a : Fin d, (μ x a) ^ 2 ≤ (ρ / 2) ^ 2)
    (prof cut detJ : ι → (Fin d → ℝ) → ℝ)
    (hprof_01 : ∀ x ∈ F, ∀ v, 0 ≤ prof x v ∧ prof x v ≤ 1)
    (hcut_01 : ∀ x ∈ F, ∀ v, 0 ≤ cut x v ∧ cut x v ≤ 1)
    (hprof_plat : ∀ x ∈ F, ∀ v, ∑ a : Fin d, (v a) ^ 2 ≤ ρ ^ 2 → prof x v = 1)
    (hcut_supp : ∀ x ∈ F, ∀ v, cut x v ≠ 0 → ∑ a : Fin d, (v a) ^ 2 ≤ R ^ 2)
    (hdetJ_cost : ∀ x ∈ F, ∀ v, ∑ a : Fin d, (v a) ^ 2 ≤ R ^ 2 → |detJ x v - 1| ≤ h_cost)
    (hlog : Real.log (2 * (d : ℝ)) ≤
      (ρ / (2 * g * Real.sqrt (d : ℝ))) ^ 2 / (4 * c_star))
    {E_other : Set Ω} (hEo_meas : MeasurableSet E_other)
    {τ_o : ℝ} {n : ℕ} (hEo_prob : (P E_other).toReal ≤ Real.exp (-τ_o * (n : ℝ)))
    (M_rem : Ω → ℝ) (hM_meas : Measurable M_rem) (hM_nn : ∀ ω, 0 ≤ M_rem ω)
    (hM_sq_int : Integrable (fun ω => M_rem ω ^ 2) P)
    {B_rem : ℝ} (hB_nn : 0 ≤ B_rem) (hM_l2 : ∫ ω, M_rem ω ^ 2 ∂P ≤ B_rem ^ 2)
    (hδ_meas : ∀ x ∈ F, Measurable (fun ω =>
      let y : Fin d → ℝ := fun a => μ x a + g * Z ω (coord x a)
      (prof x y - 1) + prof x y * cut x y * (detJ x y - 1))) :
    let T : ℝ := ρ / (2 * g * Real.sqrt (d : ℝ))
    let τ_c : ℝ := T ^ 2 / (4 * c_star)
    let δ_site : Ω → ι → ℝ := fun ω x =>
      let y : Fin d → ℝ := fun a => μ x a + g * Z ω (coord x a)
      (prof x y - 1) + prof x y * cut x y * (detJ x y - 1)
    ∫ ω, E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ∂P ≤
      B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * (h_cost + Real.exp (-τ_c / 4)) ^ F.card := by
  intro T τ_c δ_site
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  -- Chart failure event for any subset `A ⊆ F`
  let E_chart : Finset ι → Set Ω := fun A =>
    {ω | ∀ x ∈ A, ∃ a : Fin d, T ≤ |Z ω (coord x a)|}
  -- 1. If `prof x (y ω x) - 1 ≠ 0` for `x ∈ F`, then `∃ a : Fin d, T ≤ |Z ω (coord x a)|`
  have hprof_fail : ∀ x ∈ F, ∀ ω : Ω,
      prof x (fun a => μ x a + g * Z ω (coord x a)) - 1 ≠ 0 →
      ∃ a : Fin d, T ≤ |Z ω (coord x a)| := by
    intro x hx ω hne
    let y : Fin d → ℝ := fun a => μ x a + g * Z ω (coord x a)
    have hy_gt : ρ ^ 2 < ∑ a : Fin d, (y a) ^ 2 := by
      by_contra hle
      push Not at hle
      have hp1 := hprof_plat x hx y hle
      exact hne (sub_eq_zero.mpr hp1)
    -- Triangle inequality: `√(∑ y²) ≤ √(∑ μ²) + √(∑ (g Z)²)`, so `ρ / 2 ≤ √(∑ (g Z)²)`
    have htri : Real.sqrt (∑ a : Fin d, (y a) ^ 2) ≤
        Real.sqrt (∑ a : Fin d, (μ x a) ^ 2) +
        Real.sqrt (∑ a : Fin d, (g * Z ω (coord x a)) ^ 2) := by
      have hsq_le : ∑ a : Fin d, (y a) ^ 2 ≤
          (Real.sqrt (∑ a : Fin d, (μ x a) ^ 2) +
           Real.sqrt (∑ a : Fin d, (g * Z ω (coord x a)) ^ 2)) ^ 2 := by
        have hcs := cauchy_schwarz_gen (fun a => μ x a) (fun a => g * Z ω (coord x a))
        have hexp : ∑ a : Fin d, (y a) ^ 2 =
            (∑ a : Fin d, (μ x a) ^ 2) +
            2 * dotProduct (fun a => μ x a) (fun a => g * Z ω (coord x a)) +
            ∑ a : Fin d, (g * Z ω (coord x a)) ^ 2 := by
          dsimp only [y, dotProduct]
          have h1 : ∀ a : Fin d, (μ x a + g * Z ω (coord x a)) ^ 2 =
              (μ x a) ^ 2 + 2 * (μ x a * (g * Z ω (coord x a))) + (g * Z ω (coord x a)) ^ 2 :=
            fun a => by ring
          rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum]
        rw [hexp, add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        linarith [le_of_abs_le hcs]
      calc Real.sqrt (∑ a : Fin d, (y a) ^ 2)
          ≤ Real.sqrt ((Real.sqrt (∑ a : Fin d, (μ x a) ^ 2) +
              Real.sqrt (∑ a : Fin d, (g * Z ω (coord x a)) ^ 2)) ^ 2) :=
            Real.sqrt_le_sqrt hsq_le
        _ = Real.sqrt (∑ a : Fin d, (μ x a) ^ 2) +
            Real.sqrt (∑ a : Fin d, (g * Z ω (coord x a)) ^ 2) :=
            Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hμ_r : Real.sqrt (∑ a : Fin d, (μ x a) ^ 2) ≤ ρ / 2 := by
      calc Real.sqrt (∑ a : Fin d, (μ x a) ^ 2)
          ≤ Real.sqrt ((ρ / 2) ^ 2) := Real.sqrt_le_sqrt (hμ_bd x hx)
        _ = ρ / 2 := Real.sqrt_sq (by positivity)
    have hy_r : ρ < Real.sqrt (∑ a : Fin d, (y a) ^ 2) := by
      rw [← Real.sqrt_sq hρ.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg ρ) hy_gt
    have hgZ_r : ρ / 2 < Real.sqrt (∑ a : Fin d, (g * Z ω (coord x a)) ^ 2) := by linarith
    have hgZ_sq : (ρ / 2) ^ 2 < ∑ a : Fin d, (g * Z ω (coord x a)) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hgZ_r (by positivity) two_ne_zero
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    have hZ_sq : (d : ℝ) * T ^ 2 < ∑ a : Fin d, (Z ω (coord x a)) ^ 2 := by
      have hfac : ∑ a : Fin d, (g * Z ω (coord x a)) ^ 2 =
          g ^ 2 * ∑ a : Fin d, (Z ω (coord x a)) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hfac] at hgZ_sq
      have hT_eq : g ^ 2 * ((d : ℝ) * T ^ 2) = (ρ / 2) ^ 2 := by
        dsimp only [T]
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
        field_simp [hg.ne', hd_pos.ne']
      nlinarith [sq_pos_of_pos hg]
    -- Pigeonhole: if every `|Z ω (coord x a)| < T`, sum of squares is `≤ d * T^2`
    by_contra hall
    push Not at hall
    have hsum_le : ∑ a : Fin d, (Z ω (coord x a)) ^ 2 ≤ (d : ℝ) * T ^ 2 := by
      calc ∑ a : Fin d, (Z ω (coord x a)) ^ 2
          = ∑ a : Fin d, |Z ω (coord x a)| ^ 2 := Finset.sum_congr rfl fun _ _ => (sq_abs _).symm
        _ ≤ ∑ _a : Fin d, T ^ 2 := Finset.sum_le_sum fun a _ =>
            pow_le_pow_left₀ (abs_nonneg _) (hall a).le 2
        _ = (d : ℝ) * T ^ 2 := by simp
    linarith
  -- 2. Pointwise site bounds on ordinary Haar terms `|prof * cut * (detJ - 1)| ≤ h_cost`
  have hord_bd : ∀ x ∈ F, ∀ ω : Ω,
      let y : Fin d → ℝ := fun a => μ x a + g * Z ω (coord x a)
      |prof x y * cut x y * (detJ x y - 1)| ≤ h_cost := by
    intro x hx ω y
    by_cases hc0 : cut x y = 0
    · simp only [hc0, mul_zero, zero_mul, abs_zero]; exact hh_nn
    · have hyR := hcut_supp x hx y hc0
      have hp_01 := hprof_01 x hx y
      have hc_01 := hcut_01 x hx y
      have hdet := hdetJ_cost x hx y hyR
      rw [abs_mul, abs_mul, abs_of_nonneg hp_01.1, abs_of_nonneg hc_01.1]
      have hpc_le : prof x y * cut x y ≤ 1 := by nlinarith
      calc prof x y * cut x y * |detJ x y - 1|
          ≤ 1 * |detJ x y - 1| := mul_le_mul_of_nonneg_right hpc_le (abs_nonneg _)
        _ = |detJ x y - 1| := one_mul _
        _ ≤ h_cost := hdet
  -- 3. Pointwise powerset expansion bound:
  --    `|∏ x ∈ F, δ_site ω x| ≤ ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_chart A).indicator 1 ω`
  have hpoint : ∀ ω : Ω,
      |∏ x ∈ F, δ_site ω x| ≤
        ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_chart A).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    have hexp : ∏ x ∈ F, δ_site ω x =
        ∑ A ∈ F.powerset,
          (∏ x ∈ A, (prof x (fun a => μ x a + g * Z ω (coord x a)) - 1)) *
          (∏ x ∈ F \ A, (prof x (fun a => μ x a + g * Z ω (coord x a)) *
            cut x (fun a => μ x a + g * Z ω (coord x a)) *
            (detJ x (fun a => μ x a + g * Z ω (coord x a)) - 1))) := by
      simpa only [δ_site] using Finset.prod_add
        (fun x => prof x (fun a => μ x a + g * Z ω (coord x a)) - 1)
        (fun x => prof x (fun a => μ x a + g * Z ω (coord x a)) *
          cut x (fun a => μ x a + g * Z ω (coord x a)) *
          (detJ x (fun a => μ x a + g * Z ω (coord x a)) - 1)) F
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun A hA => ?_)
    have hAF : A ⊆ F := Finset.mem_powerset.mp hA
    rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
    have hprod_le_const : ∀ (s : Finset ι) (f : ι → ℝ) (c : ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ c) → ∏ x ∈ s, f x ≤ c ^ s.card := by
      intro s f c hf0 hfc
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
        have hfa0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
        have hfac : f a ≤ c := hfc a (Finset.mem_insert_self a s)
        have hps0 : 0 ≤ ∏ x ∈ s, f x :=
          Finset.prod_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
        exact mul_le_mul hfac
          (ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
            (fun x hx => hfc x (Finset.mem_insert_of_mem hx)))
          hps0 (hfa0.trans hfac)
    have hord_prod : (∏ x ∈ F \ A,
        |prof x (fun a => μ x a + g * Z ω (coord x a)) *
          cut x (fun a => μ x a + g * Z ω (coord x a)) *
          (detJ x (fun a => μ x a + g * Z ω (coord x a)) - 1)|) ≤ h_cost ^ (F \ A).card :=
      hprod_le_const (F \ A) _ h_cost (fun _ _ => abs_nonneg _)
        (fun x hx => hord_bd x (Finset.sdiff_subset hx) ω)
    by_cases hmem : ω ∈ E_chart A
    · simp only [Set.indicator_of_mem hmem, mul_one]
      have hfail_prod : (∏ x ∈ A, |prof x (fun a => μ x a + g * Z ω (coord x a)) - 1|) ≤ 1 := by
        have h1 := hprod_le_const A
          (fun x => |prof x (fun a => μ x a + g * Z ω (coord x a)) - 1|) (1 : ℝ)
          (fun _ _ => abs_nonneg _) fun x hx => by
            have hp := hprof_01 x (hAF hx) (fun a => μ x a + g * Z ω (coord x a))
            rw [abs_le]; constructor <;> linarith
        simpa only [one_pow] using h1
      calc (∏ x ∈ A, |prof x (fun a => μ x a + g * Z ω (coord x a)) - 1|) *
            (∏ x ∈ F \ A, _)
          ≤ 1 * h_cost ^ (F \ A).card :=
            mul_le_mul hfail_prod hord_prod
              (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
        _ = h_cost ^ (F \ A).card := one_mul _
    · simp only [Set.indicator_of_notMem hmem, mul_zero]
      -- Some `x ∈ A` has NO coordinate `|Z| ≥ T`, so `prof x (y ω x) - 1 = 0`!
      have hex : ∃ x ∈ A, ¬ ∃ a : Fin d, T ≤ |Z ω (coord x a)| := by
        by_contra hall; push Not at hall; exact hmem hall
      rcases hex with ⟨x₀, hx₀A, hno⟩
      have hp0 : prof x₀ (fun a => μ x₀ a + g * Z ω (coord x₀ a)) - 1 = 0 := by
        by_contra hne
        exact hno (hprof_fail x₀ (hAF hx₀A) ω hne)
      have hprod0 : (∏ x ∈ A, |prof x (fun a => μ x a + g * Z ω (coord x a)) - 1|) = 0 :=
        Finset.prod_eq_zero hx₀A (by rw [hp0, abs_zero])
      rw [hprod0, zero_mul]
  -- 4. Measurability and probability bound for each `E_chart A` (`A ⊆ F`) via `ν = 1`
  have hEchart_props : ∀ A : Finset ι,
      MeasurableSet (E_chart A) ∧
      (P (E_chart A)).toReal ≤ Real.exp (-τ_c * (A.card : ℝ)) := by
    intro A
    by_cases hA0 : A.card = 0
    · have hAe : A = ∅ := Finset.card_eq_zero.mp hA0
      have hset : E_chart A = Set.univ := by ext ω; simp [E_chart, hAe]
      rw [hset, hA0]
      simp only [Nat.cast_zero, mul_zero, Real.exp_zero, measure_univ, ENNReal.toReal_one]
      exact ⟨MeasurableSet.univ, le_rfl⟩
    · have hA_pos : 1 ≤ A.card := Nat.one_le_iff_ne_zero.mpr hA0
      let e : {x // x ∈ A} ≃ Fin A.card := A.equivFin
      let S : Fin A.card → Finset (Fin N) := fun k => Finset.univ.image (coord (e.symm k).1)
      have hS_card : ∀ k : Fin A.card, (S k).card ≤ d := fun k =>
        Finset.card_image_le.trans (by simp)
      have hS_ov : ∀ i : Fin N, (Finset.univ.filter (fun k : Fin A.card => i ∈ S k)).card ≤ 1 := by
        intro i
        refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image] at hk₁ hk₂
        rcases hk₁ with ⟨a₁, h₁⟩
        rcases hk₂ with ⟨a₂, h₂⟩
        have hxeq : (e.symm k₁).1 = (e.symm k₂).1 := (hcoord_inj _ _ _ _ (h₁.trans h₂.symm)).1
        exact e.symm.injective (Subtype.ext hxeq)
      have htail := gauss_simultaneous_failure_tail_le hc_star P Z hZ_meas hZ_law
        hA_pos hd le_rfl S hS_card hS_ov hT_pos.le
      have hset_eq : E_chart A = {ω | ∀ k : Fin A.card, ∃ i ∈ S k, T ≤ |Z ω i|} := by
        ext ω
        constructor
        · intro hω k
          rcases hω (e.symm k).1 (e.symm k).2 with ⟨a, ha⟩
          exact ⟨coord (e.symm k).1 a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩, ha⟩
        · intro hω x hx
          rcases hω (e ⟨x, hx⟩) with ⟨i, hi, hTi⟩
          simp only [S, Equiv.symm_apply_apply, Finset.mem_image, Finset.mem_univ, true_and] at hi
          rcases hi with ⟨a, rfl⟩
          exact ⟨a, hTi⟩
      rw [hset_eq]
      refine ⟨htail.1, ?_⟩
      have habs := gauss_simultaneous_failure_exp_absorb (n := A.card) hc_star hd le_rfl
        (by simpa only [Nat.cast_one, mul_one] using hlog)
      refine (htail.2.trans habs).trans_eq ?_
      dsimp only [τ_c]
      congr 1; simp only [Nat.cast_one, mul_one]; ring
  -- 5. Per-subset `A ⊆ F` bound on `∫ (E_other ∩ E_chart A).indicator M_rem` via geometric mean
  have hsub_int : ∀ A ∈ F.powerset,
      Integrable ((E_other ∩ E_chart A).indicator M_rem) P ∧
      ∫ ω, (E_other ∩ E_chart A).indicator M_rem ω ∂P ≤
        B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * Real.exp (-τ_c / 4) ^ A.card := by
    intro A _
    have hEc := hEchart_props A
    have hinter_meas : MeasurableSet (E_other ∩ E_chart A) := hEo_meas.inter hEc.1
    have hcs := integral_indicator_le_sqrt_prob_mul_l2 P hinter_meas M_rem hM_meas hM_nn
      hM_sq_int hB_nn hM_l2
    refine ⟨hcs.1, hcs.2.trans ?_⟩
    -- Geometric mean: `p(E_other ∩ E_chart A) ≤ √(p(E_other) * p(E_chart A))`
    have hp_le1 : (P (E_other ∩ E_chart A)).toReal ≤ (P E_other).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_left)
    have hp_le2 : (P (E_other ∩ E_chart A)).toReal ≤ (P (E_chart A)).toReal :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono Set.inter_subset_right)
    have hp_sq : (P (E_other ∩ E_chart A)).toReal ^ 2 ≤
        Real.exp (-τ_o * (n : ℝ)) * Real.exp (-τ_c * (A.card : ℝ)) := by
      calc (P (E_other ∩ E_chart A)).toReal ^ 2
          = (P (E_other ∩ E_chart A)).toReal * (P (E_other ∩ E_chart A)).toReal := sq _
        _ ≤ (P E_other).toReal * (P (E_chart A)).toReal :=
            mul_le_mul hp_le1 hp_le2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        _ ≤ Real.exp (-τ_o * (n : ℝ)) * Real.exp (-τ_c * (A.card : ℝ)) :=
            mul_le_mul hEo_prob hEc.2 ENNReal.toReal_nonneg (Real.exp_pos _).le
    have hp_geom : (P (E_other ∩ E_chart A)).toReal ≤
        Real.exp (-τ_o * (n : ℝ) / 2) * Real.exp (-τ_c * (A.card : ℝ) / 2) := by
      have h1 := Real.sqrt_le_sqrt hp_sq
      rw [Real.sqrt_sq ENNReal.toReal_nonneg, Real.sqrt_mul (Real.exp_pos _).le,
        ← Real.exp_half, ← Real.exp_half] at h1
      simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
    have hsqrt_p : Real.sqrt ((P (E_other ∩ E_chart A)).toReal) ≤
        Real.exp (-τ_o * (n : ℝ) / 4) * Real.exp (-τ_c / 4) ^ A.card := by
      have h1 := Real.sqrt_le_sqrt hp_geom
      rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half, ← Real.exp_half] at h1
      refine h1.trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1 <;> (congr 1; ring)
    calc B_rem * Real.sqrt ((P (E_other ∩ E_chart A)).toReal)
        ≤ B_rem * (Real.exp (-τ_o * (n : ℝ) / 4) * Real.exp (-τ_c / 4) ^ A.card) :=
          mul_le_mul_of_nonneg_left hsqrt_p hB_nn
      _ = B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * Real.exp (-τ_c / 4) ^ A.card := by ring
  -- 6. Integrate the pointwise powerset majorant and sum via `Finset.prod_add`!
  have hRHS_int : Integrable (fun ω =>
      ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_other ∩ E_chart A).indicator M_rem ω) P :=
    integrable_finsetSum _ fun A hA => (hsub_int A hA).1.const_mul _
  have hLHS_le_RHS : ∀ ω : Ω,
      E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ≤
        ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_other ∩ E_chart A).indicator M_rem ω := by
    intro ω
    by_cases hEo : ω ∈ E_other
    · simp only [Set.indicator_of_mem hEo]
      calc |∏ x ∈ F, δ_site ω x| * M_rem ω
          ≤ (∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_chart A).indicator (fun _ => (1 : ℝ)) ω) *
              M_rem ω := mul_le_mul_of_nonneg_right (hpoint ω) (hM_nn ω)
        _ = ∑ A ∈ F.powerset, h_cost ^ (F \ A).card *
              ((E_chart A).indicator (fun _ => (1 : ℝ)) ω * M_rem ω) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun A _ => by ring
        _ = ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * (E_other ∩ E_chart A).indicator M_rem ω := by
            refine Finset.sum_congr rfl fun A _ => ?_
            congr 1
            by_cases hEc : ω ∈ E_chart A
            · simp [hEo, hEc]
            · simp [hEo, hEc]
    · simp only [Set.indicator_of_notMem hEo]
      refine Finset.sum_nonneg fun A _ => mul_nonneg (pow_nonneg hh_nn _) ?_
      exact Set.indicator_nonneg (fun _ _ => hM_nn _) ω
  have hLHS_meas : Measurable (E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω)) := by
    have hprod_meas : Measurable (fun ω => ∏ x ∈ F, δ_site ω x) :=
      Finset.measurable_prod F fun x hx => hδ_meas x hx
    exact ((continuous_abs.measurable.comp hprod_meas).mul hM_meas).indicator hEo_meas
  have hLHS_int : Integrable (E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω)) P := by
    refine Integrable.mono' hRHS_int hLHS_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (Set.indicator_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (hM_nn _)) ω)]
    exact hLHS_le_RHS ω
  have hint_mono :
      ∫ ω, E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ∂P ≤
        ∑ A ∈ F.powerset, h_cost ^ (F \ A).card *
          ∫ ω, (E_other ∩ E_chart A).indicator M_rem ω ∂P := by
    calc ∫ ω, E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ∂P
        ≤ ∫ ω, (∑ A ∈ F.powerset, h_cost ^ (F \ A).card *
            (E_other ∩ E_chart A).indicator M_rem ω) ∂P :=
          integral_mono hLHS_int hRHS_int hLHS_le_RHS
      _ = ∑ A ∈ F.powerset, ∫ ω, h_cost ^ (F \ A).card *
            (E_other ∩ E_chart A).indicator M_rem ω ∂P :=
          integral_finsetSum _ fun A hA => (hsub_int A hA).1.const_mul _
      _ = ∑ A ∈ F.powerset, h_cost ^ (F \ A).card *
            ∫ ω, (E_other ∩ E_chart A).indicator M_rem ω ∂P :=
          Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  have hbinom :
      ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * Real.exp (-τ_c / 4) ^ A.card =
        (h_cost + Real.exp (-τ_c / 4)) ^ F.card := by
    have h1 := Finset.prod_add (fun _ : ι => Real.exp (-τ_c / 4)) (fun _ : ι => h_cost) F
    simp only [Finset.prod_const] at h1
    rw [add_comm] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun A _ => mul_comm _ _
  calc ∫ ω, E_other.indicator (fun ω => |∏ x ∈ F, δ_site ω x| * M_rem ω) ω ∂P
      ≤ ∑ A ∈ F.powerset, h_cost ^ (F \ A).card *
          (B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * Real.exp (-τ_c / 4) ^ A.card) :=
        hint_mono.trans (Finset.sum_le_sum fun A hA =>
          mul_le_mul_of_nonneg_left (hsub_int A hA).2 (pow_nonneg hh_nn _))
    _ = B_rem * Real.exp (-τ_o * (n : ℝ) / 4) *
          ∑ A ∈ F.powerset, h_cost ^ (F \ A).card * Real.exp (-τ_c / 4) ^ A.card := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A _ => by ring
    _ = B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * (h_cost + Real.exp (-τ_c / 4)) ^ F.card := by
        rw [hbinom]

end PCMMassGap
