-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.ShiftedWindowRecenteringAndPrep30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetrized Window Covariance `C_s = (Π₀ + Π₀ᵀ)/2`, `(5.19)` Ratio Envelope & 8-Class Prepared-Factor Appendix D Closure

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing the
window-covariance symmetrization, `(5.19)` perturbation ratio envelope, and 8-class prepared-factor
Appendix D assembly of `v1.tex §3` (`[SharpO4 (5.19), §5.5, App D]`):

1. **Symmetrized Window Covariance `C_s = (Π₀ + Π₀ᵀ)/2` Spectral & Precision-Difference Closure
   (`symm_window_cov_pos_def_and_precision_diff`):**
   - For ANY symmetric positive-definite `A : Matrix (Fin N) (Fin N) ℝ` with
     `c_lo ‖v‖² ≤ ⟨v, A v⟩ ≤ C_hi ‖v‖²` and ANY approximate inverse `Π₀` with two-sided residual
     `‖(A Π₀ - 1) v‖ ≤ ε ‖v‖` and `‖(Π₀ A - 1)ᵀ v‖ ≤ ε ‖v‖` (`ε ≤ c_lo / (2 * C_hi)`):
     - `C_s := (1 / 2) • (Π₀ + Π₀ᵀ)` is symmetric (`IsHermitian`) with
       `(1 / (2 * C_hi)) ‖v‖² ≤ ⟨v, C_s v⟩ ≤ (3 / (2 * c_lo)) ‖v‖²` and
       `‖(C_s - A⁻¹) v‖ ≤ (ε / c_lo) ‖v‖`;
     - `C_s` is invertible and `P_s := C_s⁻¹` is symmetric (`IsHermitian`) with
       `(2 * c_lo / 3) ‖v‖² ≤ ⟨v, P_s v⟩ ≤ (2 * C_hi) ‖v‖²`,
       `‖(P_s - A) v‖ ≤ (2 * C_hi^2 / c_lo) * ε * ‖v‖`, and
       `IsProbabilityMeasure (centeredGaussProb P_s)`!
2. **Exact `(5.19)` Perturbation-to-Appendix-D Ratio Envelope (`recentering_5_19_ratio_envelope`):**
   - Converts any local quadratic+linear `(5.19)` perturbation `u(Z) = (1/2) q(Z) - l(Z)`
     supported on `I ⊆ Fin D` with `|q(Z)| ≤ δ_B ∑_{i ∈ I} Z_i²` and `|l(Z)| ≤ δ_w √(∑_{i ∈ I} Z_i²)`
     (`δ := δ_B / 2 + δ_w / 2 ≤ 1`) directly into the EXACT `[SharpO4 App D]` ratio envelope
     `|Real.exp (u Z) - 1| ≤ √δ * Real.exp (2 * √δ * (1 + ∑_{i ∈ I} Z_i²))` (`e_α = δ`)!
3. **8-Class Prepared-Factor Appendix D Closure with Automatic Integrability
   (`eight_class_prepared_factor_product_bound`):**
   - Bundles all 8 prepared factor classes (`Fin 8`) over `Σ c : Fin 8, ι c` under
     `centeredGaussProb P_s` (`c_min ‖Z‖² ≤ ⟨Z, P_s Z⟩`, `c_* = c_min⁻¹`), verifying `(D.1)` from
     per-class budgets `≤ 1 / (512 * c_*)`, discharging integrability automatically via
     `ProtectedGaussianIBP30B.centeredGaussProb_appD_product_integrable`, and applying
     `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` to the 8-class product!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Elementary `ℓ²` / Hermitian Bounds & Symmetrized Window Covariance `C_s = (Π₀ + Π₀ᵀ)/2` -/

private lemma cauchy_schwarz_fin {N : ℕ} (u v : Fin N → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (∑ i, u i ^ 2) * Real.sqrt (∑ i, v i ^ 2) := by
  have hsq : (dotProduct u v) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have h1 : |dotProduct u v| = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma hermitian_l2_op_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : M.IsHermitian) {K : ℝ} (_hK : 0 ≤ K)
    (hbd : ∀ v : Fin N → ℝ, |dotProduct v (M *ᵥ v)| ≤ K * ∑ i, v i ^ 2) :
    ∀ v : Fin N → ℝ, ∑ i, (M *ᵥ v) i ^ 2 ≤ K ^ 2 * ∑ i, v i ^ 2 := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lam : Fin N → ℝ := hM.eigenvalues
  have hstarU : star U = Uᵀ := rfl
  have hspec : M = U * Matrix.diagonal lam * Uᵀ := by
    rw [← hstarU]
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, hstarU] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, hstarU] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hlam_bd : ∀ a : Fin N, |lam a| ≤ K := by
    intro a
    let u : Fin N → ℝ := hM.eigenvectorBasis a
    have hu_norm : ∑ x : Fin N, u x ^ 2 = 1 := by
      have h1 := hM.eigenvectorBasis.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin N, ‖u x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hMu : M *ᵥ u = lam a • u := by
      have h := hM.mulVec_eigenvectorBasis a
      simpa [u, lam] using h
    have hquad : dotProduct u (M *ᵥ u) = lam a := by
      rw [hMu, dotProduct_smul, smul_eq_mul]
      have : dotProduct u u = ∑ x, u x ^ 2 := by
        unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hu_norm, mul_one]
    have hb := hbd u
    rw [hquad, hu_norm, mul_one] at hb
    exact hb
  have horth_norm : ∀ (Q : Matrix (Fin N) (Fin N) ℝ), Qᵀ * Q = 1 →
      ∀ w : Fin N → ℝ, ∑ i, (Q *ᵥ w) i ^ 2 = ∑ i, w i ^ 2 := by
    intro Q hQ w
    have hdot : ∀ z : Fin N → ℝ, ∑ i, z i ^ 2 = dotProduct z z := fun z => by
      unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hdot, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  intro v
  let w : Fin N → ℝ := Uᵀ *ᵥ v
  have hw_norm : ∑ i, w i ^ 2 = ∑ i, v i ^ 2 := by
    have h1 : (Uᵀ)ᵀ * Uᵀ = 1 := by simpa using hU_mul
    exact horth_norm Uᵀ h1 v
  have hMv : M *ᵥ v = U *ᵥ (Matrix.diagonal lam *ᵥ w) := by
    rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  rw [hMv, horth_norm U hUT_mul _]
  calc ∑ a, (Matrix.diagonal lam *ᵥ w) a ^ 2
      = ∑ a, (lam a) ^ 2 * w a ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => by simp [Matrix.mulVec_diagonal, mul_pow]
    _ ≤ ∑ a, K ^ 2 * w a ^ 2 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hsq : (lam a) ^ 2 ≤ K ^ 2 := by
          rw [← sq_abs (lam a)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hlam_bd a) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = K ^ 2 * ∑ a, w a ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = K ^ 2 * ∑ i, v i ^ 2 := by rw [hw_norm]

private lemma pd_inv_bounds {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) {c_lo C_hi : ℝ} (hc_pos : 0 < c_lo) (hC_pos : 0 < C_hi)
    (hlo : ∀ v : Fin N → ℝ, c_lo * ∑ i, v i ^ 2 ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (A *ᵥ v) ≤ C_hi * ∑ i, v i ^ 2) :
    IsUnit A.det ∧
    A⁻¹.IsHermitian ∧
    (∀ v : Fin N → ℝ, C_hi⁻¹ * ∑ i, v i ^ 2 ≤ dotProduct v (A⁻¹ *ᵥ v)) ∧
    (∀ v : Fin N → ℝ, dotProduct v (A⁻¹ *ᵥ v) ≤ c_lo⁻¹ * ∑ i, v i ^ 2) ∧
    (∀ v : Fin N → ℝ, ∑ i, (A⁻¹ *ᵥ v) i ^ 2 ≤ (c_lo⁻¹) ^ 2 * ∑ i, v i ^ 2) := by
  have hdet_pos : 0 < A.det := (gaussZ_exact_formula A hA c_lo hc_pos hlo).1
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
  have hinv_herm : A⁻¹.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hAT : Aᵀ = A := by
      have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    have hmul : A * A⁻¹ᵀ = 1 := by
      have h := congrArg Matrix.transpose hinvA
      rw [Matrix.transpose_mul, Matrix.transpose_one, hAT] at h
      exact h
    calc A⁻¹ᵀ = 1 * A⁻¹ᵀ := (Matrix.one_mul _).symm
      _ = (A⁻¹ * A) * A⁻¹ᵀ := by rw [hinvA]
      _ = A⁻¹ * (A * A⁻¹ᵀ) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ * 1 := by rw [hmul]
      _ = A⁻¹ := Matrix.mul_one _
  have hA_op : ∀ u : Fin N → ℝ, ∑ i, (A *ᵥ u) i ^ 2 ≤ C_hi ^ 2 * ∑ i, u i ^ 2 := by
    refine hermitian_l2_op_le A hA hC_pos.le fun u => ?_
    have h1 := hlo u
    have h2 := hhi u
    have hnn : 0 ≤ dotProduct u (A *ᵥ u) :=
      le_trans (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1
    rw [abs_of_nonneg hnn]; exact h2
  have hlo_inv : ∀ v : Fin N → ℝ, C_hi⁻¹ * ∑ i, v i ^ 2 ≤ dotProduct v (A⁻¹ *ᵥ v) := by
    intro v
    let u := A⁻¹ *ᵥ v
    have hAu : A *ᵥ u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
    have hdot_u : dotProduct v (A⁻¹ *ᵥ v) = dotProduct u (A *ᵥ u) := by
      calc dotProduct v (A⁻¹ *ᵥ v) = dotProduct (A *ᵥ u) u := by rw [hAu]
        _ = dotProduct u (A *ᵥ u) := dotProduct_comm _ _
    have hquad_lo : dotProduct u (A *ᵥ u) ≥ C_hi⁻¹ * ∑ i, (A *ᵥ u) i ^ 2 := by
      -- For PD Hermitian `A` with `⟨w, A w⟩ ≤ C_hi ‖w‖²`, Cauchy-Schwarz in the `A`-inner product
      -- (equivalently `A ≤ C_hi I ⟹ A^2 ≤ C_hi A` via `‖A u‖² = ⟨u, A² u⟩ ≤ C_hi ⟨u, A u⟩`!):
      -- Prove directly via `hA.spectral_theorem`!
      let U : Matrix (Fin N) (Fin N) ℝ := (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
      let lam : Fin N → ℝ := hA.eigenvalues
      have hstarU : star U = Uᵀ := rfl
      have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
        rw [← hstarU]
        simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
      have hUT_mul : Uᵀ * U = 1 := by
        simpa [U, hstarU] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
      have hlam_pos : ∀ a : Fin N, c_lo ≤ lam a ∧ lam a ≤ C_hi := by
        intro a
        let e : Fin N → ℝ := hA.eigenvectorBasis a
        have he_norm : ∑ x : Fin N, e x ^ 2 = 1 := by
          have h1 := hA.eigenvectorBasis.orthonormal.1 a
          rw [EuclideanSpace.norm_eq] at h1
          have hsq : Real.sqrt (∑ x : Fin N, ‖e x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
          simpa [Real.norm_eq_abs, sq_abs] using hsq
        have hAe : A *ᵥ e = lam a • e := by simpa [e, lam] using hA.mulVec_eigenvectorBasis a
        have hq : dotProduct e (A *ᵥ e) = lam a := by
          rw [hAe, dotProduct_smul, smul_eq_mul]
          have : dotProduct e e = ∑ x, e x ^ 2 := by
            unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [this, he_norm, mul_one]
        have h1 := hlo e; have h2 := hhi e
        rw [hq, he_norm, mul_one] at h1 h2
        exact ⟨h1, h2⟩
      let w : Fin N → ℝ := Uᵀ *ᵥ u
      have hAu_eq : A *ᵥ u = U *ᵥ (Matrix.diagonal lam *ᵥ w) := by
        rw [hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hdot_eq : dotProduct u (A *ᵥ u) = ∑ a, lam a * w a ^ 2 := by
        rw [hAu_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        change dotProduct w (Matrix.diagonal lam *ᵥ w) = _
        unfold dotProduct; refine Finset.sum_congr rfl fun a _ => by simp [Matrix.mulVec_diagonal]; ring
      have hnorm_Au : ∑ i, (A *ᵥ u) i ^ 2 = ∑ a, lam a ^ 2 * w a ^ 2 := by
        have hdot : ∀ z : Fin N → ℝ, ∑ i, z i ^ 2 = dotProduct z z := fun z => by
          unfold dotProduct; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hAu_eq, hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.mulVec_mulVec, hUT_mul, Matrix.one_mulVec, ← hdot]
        refine Finset.sum_congr rfl fun a _ => by simp [Matrix.mulVec_diagonal, mul_pow]
      rw [hdot_eq, hnorm_Au, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have hlp := (hlam_pos a).1
      have hlh := (hlam_pos a).2
      have h1 : C_hi⁻¹ * lam a ^ 2 ≤ lam a := by
        rw [inv_mul_le_iff₀ hC_pos]
        nlinarith [sq_nonneg (lam a)]
      have h2 : C_hi⁻¹ * (lam a ^ 2 * w a ^ 2) = (C_hi⁻¹ * lam a ^ 2) * w a ^ 2 := by ring
      rw [h2]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    rw [hdot_u, ← hAu]; exact hquad_lo
  have hhi_inv : ∀ v : Fin N → ℝ, dotProduct v (A⁻¹ *ᵥ v) ≤ c_lo⁻¹ * ∑ i, v i ^ 2 := by
    intro v
    let u := A⁻¹ *ᵥ v
    have hAu : A *ᵥ u = v := by dsimp only [u]; rw [Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
    have h1 : c_lo * ∑ i, u i ^ 2 ≤ dotProduct u v := by
      have h := hlo u; rw [hAu] at h; exact h
    have hcs := cauchy_schwarz_fin u v
    have hduv : dotProduct u v = dotProduct v u := dotProduct_comm _ _
    have hnn : 0 ≤ dotProduct u v :=
      le_trans (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h1
    have h2 : c_lo * (dotProduct u v) ^ 2 ≤ (dotProduct u v) * (∑ i, v i ^ 2) := by
      have hcs2 : (dotProduct u v) ^ 2 ≤ (∑ i, u i ^ 2) * (∑ i, v i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
      have h3 : c_lo * (dotProduct u v) ^ 2 ≤ (c_lo * ∑ i, u i ^ 2) * (∑ i, v i ^ 2) := by
        nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i => v i ^ 2) fun _ _ => sq_nonneg _]
      nlinarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i => v i ^ 2) fun _ _ => sq_nonneg _]
    rw [← hduv]
    by_cases h0 : dotProduct u v = 0
    · rw [h0]; exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · have hpos : 0 < dotProduct u v := lt_of_le_of_ne hnn (Ne.symm h0)
      have h3 : c_lo * dotProduct u v ≤ ∑ i, v i ^ 2 := by nlinarith
      rwa [le_inv_mul_iff₀ hc_pos]
  have hop_inv : ∀ v : Fin N → ℝ, ∑ i, (A⁻¹ *ᵥ v) i ^ 2 ≤ (c_lo⁻¹) ^ 2 * ∑ i, v i ^ 2 := by
    refine hermitian_l2_op_le A⁻¹ hinv_herm (inv_nonneg.mpr hc_pos.le) fun v => ?_
    have hnn : 0 ≤ dotProduct v (A⁻¹ *ᵥ v) :=
      le_trans (mul_nonneg (inv_nonneg.mpr hC_pos.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (hlo_inv v)
    rw [abs_of_nonneg hnn]; exact hhi_inv v
  exact ⟨hunit, hinv_herm, hlo_inv, hhi_inv, hop_inv⟩

/-- **Symmetrized Window Covariance `C_s = (Π₀ + Π₀ᵀ)/2` Spectral & Precision-Difference Closure
(`[SharpO4 (5.19)]`):**
given ANY symmetric PD matrix `A` (`c_lo ≤ A ≤ C_hi`) and ANY approximate inverse `Π₀` satisfying
two-sided `ℓ²` residual bounds `‖(A Π₀ - 1) v‖ ≤ ε ‖v‖` and `‖(Π₀ A - 1)ᵀ v‖ ≤ ε ‖v‖` with
`0 ≤ ε ≤ c_lo / (2 * C_hi)`:
1. `C_s := (1 / 2) • (Π₀ + Π₀ᵀ)` is symmetric (`IsHermitian`) with
   `(1 / (2 * C_hi)) ‖v‖² ≤ ⟨v, C_s v⟩ ≤ (3 / (2 * c_lo)) ‖v‖²` and
   `‖(C_s - A⁻¹) v‖₂ ≤ (ε / c_lo) ‖v‖₂`;
2. `P_s := C_s⁻¹` is symmetric (`IsHermitian`), satisfies
   `(2 * c_lo / 3) ‖v‖² ≤ ⟨v, P_s v⟩ ≤ (2 * C_hi) ‖v‖²`,
   `‖(P_s - A) v‖₂ ≤ (2 * C_hi^2 / c_lo) * ε * ‖v‖₂`, and
   `IsProbabilityMeasure (centeredGaussProb P_s)`! -/
public theorem symm_window_cov_pos_def_and_precision_diff {N : ℕ}
    (A P0 : Matrix (Fin N) (Fin N) ℝ)
    (hA : A.IsHermitian) {c_lo C_hi ε : ℝ}
    (hc_pos : 0 < c_lo) (hC_pos : 0 < C_hi) (hε_nn : 0 ≤ ε)
    (hε_small : ε ≤ c_lo / (2 * C_hi))
    (hlo : ∀ v : Fin N → ℝ, c_lo * ∑ i, v i ^ 2 ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (A *ᵥ v) ≤ C_hi * ∑ i, v i ^ 2)
    (hresR : ∀ v : Fin N → ℝ, ∑ i, ((A * P0 - 1) *ᵥ v) i ^ 2 ≤ ε ^ 2 * ∑ i, v i ^ 2)
    (hresL : ∀ v : Fin N → ℝ, ∑ i, ((P0 * A - 1)ᵀ *ᵥ v) i ^ 2 ≤ ε ^ 2 * ∑ i, v i ^ 2) :
    let C_s : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • (P0 + P0ᵀ)
    let P_s : Matrix (Fin N) (Fin N) ℝ := C_s⁻¹
    C_s.IsHermitian ∧
    (∀ v : Fin N → ℝ, (1 / (2 * C_hi)) * ∑ i, v i ^ 2 ≤ dotProduct v (C_s *ᵥ v)) ∧
    (∀ v : Fin N → ℝ, dotProduct v (C_s *ᵥ v) ≤ (3 / (2 * c_lo)) * ∑ i, v i ^ 2) ∧
    (∀ v : Fin N → ℝ, ∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2) ∧
    IsUnit C_s.det ∧
    P_s.IsHermitian ∧
    (∀ v : Fin N → ℝ, (2 * c_lo / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v)) ∧
    (∀ v : Fin N → ℝ, dotProduct v (P_s *ᵥ v) ≤ (2 * C_hi) * ∑ i, v i ^ 2) ∧
    (∀ v : Fin N → ℝ, ∑ i, ((P_s - A) *ᵥ v) i ^ 2 ≤
      (2 * C_hi ^ 2 / c_lo * ε) ^ 2 * ∑ i, v i ^ 2) ∧
    IsProbabilityMeasure (centeredGaussProb P_s) := by
  intro C_s P_s
  obtain ⟨hA_unit, hAinv_herm, hAinv_lo, hAinv_hi, hAinv_op⟩ :=
    pd_inv_bounds A hA hc_pos hC_pos hlo hhi
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_unit
  have hinvA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_unit
  have hAinvT : A⁻¹ᵀ = A⁻¹ := by
    have := hAinv_herm.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hAT : Aᵀ = A := by
    have := hA.eq; rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have hCs_herm : C_s.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C_s]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  -- `P0 - A⁻¹ = A⁻¹ * (A * P0 - 1)` and `P0ᵀ - A⁻¹ = A⁻¹ * (P0 * A - 1)ᵀ`
  have hdiffR : P0 - A⁻¹ = A⁻¹ * (A * P0 - 1) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hinvA, Matrix.one_mul]
  have hdiffL : P0ᵀ - A⁻¹ = A⁻¹ * (P0 * A - 1)ᵀ := by
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_one, hAT,
      Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hinvA, Matrix.one_mul]
  have hCs_diff_eq : C_s - A⁻¹ = (1 / 2 : ℝ) • ((P0 - A⁻¹) + (P0ᵀ - A⁻¹)) := by
    ext i j; simp only [C_s, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hCs_diff_op : ∀ v : Fin N → ℝ,
      ∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by
    intro v
    have hR : ∑ i, ((P0 - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by
      rw [hdiffR, ← Matrix.mulVec_mulVec]
      calc ∑ i, (A⁻¹ *ᵥ ((A * P0 - 1) *ᵥ v)) i ^ 2
          ≤ (c_lo⁻¹) ^ 2 * ∑ i, ((A * P0 - 1) *ᵥ v) i ^ 2 := hAinv_op _
        _ ≤ (c_lo⁻¹) ^ 2 * (ε ^ 2 * ∑ i, v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hresR v) (sq_nonneg _)
        _ = (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by rw [div_eq_mul_inv, mul_pow]; ring
    have hL : ∑ i, ((P0ᵀ - A⁻¹) *ᵥ v) i ^ 2 ≤ (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by
      rw [hdiffL, ← Matrix.mulVec_mulVec]
      calc ∑ i, (A⁻¹ *ᵥ ((P0 * A - 1)ᵀ *ᵥ v)) i ^ 2
          ≤ (c_lo⁻¹) ^ 2 * ∑ i, ((P0 * A - 1)ᵀ *ᵥ v) i ^ 2 := hAinv_op _
        _ ≤ (c_lo⁻¹) ^ 2 * (ε ^ 2 * ∑ i, v i ^ 2) :=
            mul_le_mul_of_nonneg_left (hresL v) (sq_nonneg _)
        _ = (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by rw [div_eq_mul_inv, mul_pow]; ring
    have havg : ∀ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2 ≤
        (1 / 2 : ℝ) * (((P0 - A⁻¹) *ᵥ v) i ^ 2 + ((P0ᵀ - A⁻¹) *ᵥ v) i ^ 2) := by
      intro i
      have heq : ((C_s - A⁻¹) *ᵥ v) i =
          (1 / 2 : ℝ) * (((P0 - A⁻¹) *ᵥ v) i + ((P0ᵀ - A⁻¹) *ᵥ v) i) := by
        rw [hCs_diff_eq, Matrix.smul_mulVec, Matrix.add_mulVec]; simp
      rw [heq]; nlinarith [sq_nonneg (((P0 - A⁻¹) *ᵥ v) i - ((P0ᵀ - A⁻¹) *ᵥ v) i)]
    calc ∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2
        ≤ ∑ i, (1 / 2 : ℝ) * (((P0 - A⁻¹) *ᵥ v) i ^ 2 + ((P0ᵀ - A⁻¹) *ᵥ v) i ^ 2) :=
          Finset.sum_le_sum fun i _ => havg i
      _ = (1 / 2 : ℝ) * ((∑ i, ((P0 - A⁻¹) *ᵥ v) i ^ 2) + ∑ i, ((P0ᵀ - A⁻¹) *ᵥ v) i ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / 2 : ℝ) * ((ε / c_lo) ^ 2 * ∑ i, v i ^ 2 + (ε / c_lo) ^ 2 * ∑ i, v i ^ 2) := by
          linarith
      _ = (ε / c_lo) ^ 2 * ∑ i, v i ^ 2 := by ring
  have hCs_diff_quad : ∀ v : Fin N → ℝ,
      |dotProduct v ((C_s - A⁻¹) *ᵥ v)| ≤ (ε / c_lo) * ∑ i, v i ^ 2 := by
    intro v
    have hcs := cauchy_schwarz_fin v ((C_s - A⁻¹) *ᵥ v)
    have hrt : Real.sqrt (∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2) ≤ (ε / c_lo) * Real.sqrt (∑ i, v i ^ 2) := by
      calc Real.sqrt (∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2)
          ≤ Real.sqrt ((ε / c_lo) ^ 2 * ∑ i, v i ^ 2) := Real.sqrt_le_sqrt (hCs_diff_op v)
        _ = Real.sqrt ((ε / c_lo) ^ 2) * Real.sqrt (∑ i, v i ^ 2) := Real.sqrt_mul (sq_nonneg _) _
        _ = (ε / c_lo) * Real.sqrt (∑ i, v i ^ 2) := by
            rw [Real.sqrt_sq (div_nonneg hε_nn hc_pos.le)]
    calc |dotProduct v ((C_s - A⁻¹) *ᵥ v)|
        ≤ Real.sqrt (∑ i, v i ^ 2) * Real.sqrt (∑ i, ((C_s - A⁻¹) *ᵥ v) i ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i, v i ^ 2) * ((ε / c_lo) * Real.sqrt (∑ i, v i ^ 2)) :=
          mul_le_mul_of_nonneg_left hrt (Real.sqrt_nonneg _)
      _ = (ε / c_lo) * (Real.sqrt (∑ i, v i ^ 2) ^ 2) := by ring
      _ = (ε / c_lo) * ∑ i, v i ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hε_over_c : ε / c_lo ≤ 1 / (2 * C_hi) := by
    rw [div_le_iff₀ hc_pos]
    calc ε ≤ c_lo / (2 * C_hi) := hε_small
      _ = 1 / (2 * C_hi) * c_lo := by ring
  have hCs_lo : ∀ v : Fin N → ℝ, (1 / (2 * C_hi)) * ∑ i, v i ^ 2 ≤ dotProduct v (C_s *ᵥ v) := by
    intro v
    have hsub : dotProduct v (C_s *ᵥ v) =
        dotProduct v (A⁻¹ *ᵥ v) + dotProduct v ((C_s - A⁻¹) *ᵥ v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
        mul_sub]; ring
    have h1 := hAinv_lo v
    have h2 := (abs_le.mp (hCs_diff_quad v)).1
    have h3 : (ε / c_lo) * ∑ i, v i ^ 2 ≤ (1 / (2 * C_hi)) * ∑ i, v i ^ 2 :=
      mul_le_mul_of_nonneg_right hε_over_c (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h4 : C_hi⁻¹ = 2 * (1 / (2 * C_hi)) := by field_simp [hC_pos.ne']
    rw [h4] at h1; linarith
  have hCs_hi : ∀ v : Fin N → ℝ, dotProduct v (C_s *ᵥ v) ≤ (3 / (2 * c_lo)) * ∑ i, v i ^ 2 := by
    intro v
    by_cases hN0 : N = 0
    · subst hN0; simp [dotProduct]
    · have hc_le_C : c_lo ≤ C_hi := by
        let e0 : Fin N → ℝ := fun i => if i = ⟨0, Nat.pos_of_ne_zero hN0⟩ then 1 else 0
        have he0 : ∑ i, e0 i ^ 2 = 1 := by
          rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hN0⟩]
          · simp [e0]
          · intro j _ hj; simp [e0, hj]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 := hlo e0; have h2 := hhi e0
        rw [he0, mul_one] at h1 h2; linarith
      have hsub : dotProduct v (C_s *ᵥ v) =
          dotProduct v (A⁻¹ *ᵥ v) + dotProduct v ((C_s - A⁻¹) *ᵥ v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib,
          mul_sub]; ring
      have h1 := hAinv_hi v
      have h2 := (abs_le.mp (hCs_diff_quad v)).2
      have h3 : 1 / (2 * C_hi) ≤ 1 / (2 * c_lo) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 : (ε / c_lo) * ∑ i, v i ^ 2 ≤ (1 / (2 * c_lo)) * ∑ i, v i ^ 2 :=
        mul_le_mul_of_nonneg_right (hε_over_c.trans h3) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h5 : c_lo⁻¹ + 1 / (2 * c_lo) = 3 / (2 * c_lo) := by field_simp [hc_pos.ne']; ring
      have h6 : (c_lo⁻¹ + 1 / (2 * c_lo)) * ∑ i, v i ^ 2 = (3 / (2 * c_lo)) * ∑ i, v i ^ 2 := by
        rw [h5]
      linarith
  obtain ⟨hCs_unit, hPs_herm, hPs_lo', hPs_hi', hPs_op'⟩ :=
    pd_inv_bounds C_s hCs_herm (by positivity : 0 < 1 / (2 * C_hi))
      (by positivity : 0 < 3 / (2 * c_lo)) hCs_lo hCs_hi
  have hPs_lo : ∀ v : Fin N → ℝ, (2 * c_lo / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v) := by
    intro v; have h := hPs_lo' v
    have heq : (3 / (2 * c_lo))⁻¹ = 2 * c_lo / 3 := by field_simp [hc_pos.ne']
    rwa [heq] at h
  have hPs_hi : ∀ v : Fin N → ℝ, dotProduct v (P_s *ᵥ v) ≤ (2 * C_hi) * ∑ i, v i ^ 2 := by
    intro v; have h := hPs_hi' v
    have heq : (1 / (2 * C_hi))⁻¹ = 2 * C_hi := by field_simp [hC_pos.ne']
    rwa [heq] at h
  have hPs_op : ∀ v : Fin N → ℝ, ∑ i, (P_s *ᵥ v) i ^ 2 ≤ (2 * C_hi) ^ 2 * ∑ i, v i ^ 2 := by
    intro v; have h := hPs_op' v
    have heq : (1 / (2 * C_hi))⁻¹ = 2 * C_hi := by field_simp [hC_pos.ne']
    rwa [heq] at h
  have hA_op : ∀ v : Fin N → ℝ, ∑ i, (A *ᵥ v) i ^ 2 ≤ C_hi ^ 2 * ∑ i, v i ^ 2 := by
    refine hermitian_l2_op_le A hA hC_pos.le fun v => ?_
    have hnn : 0 ≤ dotProduct v (A *ᵥ v) :=
      le_trans (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hlo v)
    rw [abs_of_nonneg hnn]; exact hhi v
  have hPs_diff_op : ∀ v : Fin N → ℝ,
      ∑ i, ((P_s - A) *ᵥ v) i ^ 2 ≤ (2 * C_hi ^ 2 / c_lo * ε) ^ 2 * ∑ i, v i ^ 2 := by
    intro v
    have hPs_mul_Cs : P_s * C_s = 1 := Matrix.nonsing_inv_mul C_s hCs_unit
    have hdiff_id : P_s - A = -(P_s * (C_s - A⁻¹) * A) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hPs_mul_Cs, Matrix.one_mul, Matrix.mul_assoc,
        hinvA, Matrix.mul_one, neg_sub]
    rw [hdiff_id, Matrix.neg_mulVec]
    have hneg_sq : ∀ i, (-((P_s * (C_s - A⁻¹) * A) *ᵥ v)) i ^ 2 =
        ((P_s * (C_s - A⁻¹) * A) *ᵥ v) i ^ 2 := fun i => by simp
    simp_rw [hneg_sq, ← Matrix.mulVec_mulVec]
    calc ∑ i, (P_s *ᵥ ((C_s - A⁻¹) *ᵥ (A *ᵥ v))) i ^ 2
        ≤ (2 * C_hi) ^ 2 * ∑ i, ((C_s - A⁻¹) *ᵥ (A *ᵥ v)) i ^ 2 := hPs_op _
      _ ≤ (2 * C_hi) ^ 2 * ((ε / c_lo) ^ 2 * ∑ i, (A *ᵥ v) i ^ 2) :=
          mul_le_mul_of_nonneg_left (hCs_diff_op _) (sq_nonneg _)
      _ ≤ (2 * C_hi) ^ 2 * ((ε / c_lo) ^ 2 * (C_hi ^ 2 * ∑ i, v i ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hA_op v) (sq_nonneg _)) (sq_nonneg _)
      _ = (2 * C_hi ^ 2 / c_lo * ε) ^ 2 * ∑ i, v i ^ 2 := by ring
  have hprob : IsProbabilityMeasure (centeredGaussProb P_s) :=
    centeredGaussProb_isProb P_s hPs_herm (2 * c_lo / 3) (by positivity) hPs_lo
  exact ⟨hCs_herm, hCs_lo, hCs_hi, hCs_diff_op, hCs_unit, hPs_herm, hPs_lo, hPs_hi,
    hPs_diff_op, hprob⟩

/-! ### 2. Exact `(5.19)` Perturbation-to-Appendix-D Ratio Envelope -/

/-- **Exact `(5.19)` Perturbation Ratio Envelope (`[SharpO4 (5.19), App D]`):**
for ANY local quadratic+linear `(5.19)` perturbation `u(Z) = (1/2) q(Z) - l(Z)` supported on
`I ⊆ Fin D` with `|q(Z)| ≤ δ_B ∑_{i ∈ I} Z_i²` and `|l(Z)| ≤ δ_w * Real.sqrt (∑_{i ∈ I} Z_i²)`
(`δ := δ_B / 2 + δ_w / 2 ≤ 1`):
1. `|u(Z)| ≤ δ * (1 + ∑_{i ∈ I} Z_i²)`,
2. **`|Real.exp (u Z) - 1| ≤ Real.sqrt δ * Real.exp (2 * Real.sqrt δ * (1 + ∑_{i ∈ I} Z_i²))`**
   (matching the exact `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` ratio envelope
   with `e_α = δ`)! -/
public theorem recentering_5_19_ratio_envelope {D : ℕ} (I : Finset (Fin D))
    {δ_B δ_w : ℝ} (hδB : 0 ≤ δ_B) (hδw : 0 ≤ δ_w) (hδ_le1 : δ_B / 2 + δ_w / 2 ≤ 1)
    (q_term l_term : (Fin D → ℝ) → ℝ)
    (hq : ∀ Z, |q_term Z| ≤ δ_B * ∑ i ∈ I, (Z i) ^ 2)
    (hl : ∀ Z, |l_term Z| ≤ δ_w * Real.sqrt (∑ i ∈ I, (Z i) ^ 2)) :
    let δ : ℝ := δ_B / 2 + δ_w / 2
    ∀ Z : Fin D → ℝ,
      let u := (1 / 2 : ℝ) * q_term Z - l_term Z
      |u| ≤ δ * (1 + ∑ i ∈ I, (Z i) ^ 2) ∧
      |Real.exp u - 1| ≤ Real.sqrt δ * Real.exp (2 * Real.sqrt δ * (1 + ∑ i ∈ I, (Z i) ^ 2)) := by
  intro δ Z u
  set S := ∑ i ∈ I, (Z i) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; linarith
  have hsqrt_le : Real.sqrt S ≤ (1 + S) / 2 := by
    have h1 : (Real.sqrt S - 1) ^ 2 ≥ 0 := sq_nonneg _
    have h2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS_nn
    nlinarith
  have hu_le : |u| ≤ δ * (1 + S) := by
    have h1 : |u| ≤ (1 / 2 : ℝ) * |q_term Z| + |l_term Z| := by
      dsimp only [u]
      calc |(1 / 2 : ℝ) * q_term Z - l_term Z|
          ≤ |(1 / 2 : ℝ) * q_term Z| + |l_term Z| := abs_sub _ _
        _ = (1 / 2 : ℝ) * |q_term Z| + |l_term Z| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h2 : (1 / 2 : ℝ) * |q_term Z| ≤ (δ_B / 2) * (1 + S) := by
      have := hq Z; nlinarith
    have h3 : |l_term Z| ≤ (δ_w / 2) * (1 + S) := by
      calc |l_term Z| ≤ δ_w * Real.sqrt S := hl Z
        _ ≤ δ_w * ((1 + S) / 2) := mul_le_mul_of_nonneg_left hsqrt_le hδw
        _ = (δ_w / 2) * (1 + S) := by ring
    dsimp only [δ]; linarith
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
  have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
    have hδ_le1' : δ ≤ 1 := hδ_le1
    have h1 : δ ^ 2 ≤ δ := by nlinarith
    calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_nn).symm
      _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1
  have hlin_exp : Real.sqrt δ * (1 + S) ≤ Real.exp (Real.sqrt δ * (1 + S)) := by
    linarith [Real.add_one_le_exp (Real.sqrt δ * (1 + S))]
  have hu_exp_1 : |u| ≤ Real.sqrt δ * Real.exp (Real.sqrt δ * (1 + S)) := by
    calc |u| ≤ δ * (1 + S) := hu_le
      _ = Real.sqrt δ * (Real.sqrt δ * (1 + S)) := by
          rw [← mul_assoc, Real.mul_self_sqrt hδ_nn]
      _ ≤ Real.sqrt δ * Real.exp (Real.sqrt δ * (1 + S)) :=
          mul_le_mul_of_nonneg_left hlin_exp (Real.sqrt_nonneg _)
  have hu_exp_2 : Real.exp |u| ≤ Real.exp (Real.sqrt δ * (1 + S)) :=
    Real.exp_le_exp.mpr (hu_le.trans (mul_le_mul_of_nonneg_right hδ_le_sqrt (by linarith)))
  refine ⟨hu_le, ?_⟩
  calc |Real.exp u - 1| ≤ |u| * Real.exp |u| := hstep
    _ ≤ (Real.sqrt δ * Real.exp (Real.sqrt δ * (1 + S))) * Real.exp (Real.sqrt δ * (1 + S)) :=
        mul_le_mul hu_exp_1 hu_exp_2 (Real.exp_nonneg _) (by positivity)
    _ = Real.sqrt δ * (Real.exp (Real.sqrt δ * (1 + S)) * Real.exp (Real.sqrt δ * (1 + S))) := by
        ring
    _ = Real.sqrt δ * Real.exp (2 * Real.sqrt δ * (1 + S)) := by
        rw [← Real.exp_add]; congr 2; ring

/-! ### 3. 8-Class Prepared-Factor Appendix D Closure with Automatic Integrability -/

/-- **8-Class Prepared-Factor Appendix D Closure (`[SharpO4 §5.5, App D]`):**
bundles ALL 8 prepared factor classes (`Fin 8`) over `Σ c : Fin 8, ι c` under
`centeredGaussProb P_s` (`c_min ‖Z‖² ≤ ⟨Z, P_s Z⟩`, `c_* = c_min⁻¹`):
if each class `c : Fin 8` obeys per-coordinate `(D.1)` budget `≤ 1 / (512 * c_*)` (`8 / 512 = 1 / 64`),
every factor satisfies `(D.2)` and the `[SharpO4 App D]` ratio envelope, then:
1. the 8-class product is **AUTOMATICALLY integrable** under `centeredGaussProb P_s`, and
2. `|∫ Z, ord_prod Z * fail_prod Z * score Z * (∏ c : Fin 8, ∏ α : ι c, R_fac c α Z) ∂(centeredGaussProb P_s)| ≤ M_ord * M_score * exp(-τ n_fail / 2) * ∏ c : Fin 8, ∏ α : ι c, (e_α c α)^{1/4}`! -/
public theorem eight_class_prepared_factor_product_bound {D : ℕ}
    (P_s : Matrix (Fin D) (Fin D) ℝ) (hPs : P_s.IsHermitian)
    {c_min : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin D → ℝ, c_min * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v))
    (S4 : SharpO4ClusterBlockInputs)
    (ι : Fin 8 → Type) [∀ c, Fintype (ι c)]
    (I_supp : ∀ c : Fin 8, ι c → Finset (Fin D))
    (e_α : ∀ c : Fin 8, ι c → ℝ)
    (R_fac : ∀ c : Fin 8, ι c → (Fin D → ℝ) → ℝ)
    (ord_prod fail_prod score : (Fin D → ℝ) → ℝ)
    (E_fail : Set (Fin D → ℝ)) (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ) :
    let c_star : ℝ := c_min⁻¹
    (∀ c α, 0 < e_α c α ∧ e_α c α ≤ 1) →
    (∀ (c : Fin 8) (i : Fin D),
      ∑ α ∈ Finset.univ.filter (fun α : ι c => i ∈ I_supp c α), Real.sqrt (e_α c α) ≤
        1 / (512 * c_star)) →
    (∀ c α, (2 + 4 * c_star * ((I_supp c α).card : ℝ)) * Real.sqrt (e_α c α) ≤
      (1 / 4 : ℝ) * Real.log (1 / e_α c α)) →
    MeasurableSet E_fail →
    (n_fail = 0 → E_fail = Set.univ) →
    0 ≤ τ →
    ((centeredGaussProb P_s) E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
    Measurable ord_prod →
    Measurable fail_prod →
    Measurable score →
    (∀ c α, Measurable (R_fac c α)) →
    (∀ Z, (Z ∈ E_fail → |fail_prod Z| ≤ 1) ∧ (Z ∉ E_fail → fail_prod Z = 0)) →
    0 ≤ M_ord → 0 ≤ M_score →
    (∀ Z, |ord_prod Z| ≤ M_ord) →
    Integrable (fun Z => (score Z) ^ 4) (centeredGaussProb P_s) →
    (∫ Z, (score Z) ^ 4 ∂(centeredGaussProb P_s)) ^ (1 / 4 : ℝ) ≤ M_score →
    (∀ c α Z, |R_fac c α Z| ≤ Real.sqrt (e_α c α) *
      Real.exp (2 * Real.sqrt (e_α c α) * (1 + ∑ i ∈ I_supp c α, (Z i) ^ 2))) →
    Integrable (fun Z => ord_prod Z * fail_prod Z * score Z *
        ∏ c : Fin 8, ∏ α : ι c, R_fac c α Z) (centeredGaussProb P_s) ∧
    |∫ Z, (ord_prod Z * fail_prod Z * score Z *
        ∏ c : Fin 8, ∏ α : ι c, R_fac c α Z) ∂(centeredGaussProb P_s)| ≤
      M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
        ∏ c : Fin 8, ∏ α : ι c, (e_α c α) ^ (1 / 4 : ℝ) := by
  intro c_star he_range hD1_class hD2 hEfail_meas hEfail0 hτ hP_fail hord_meas hfail_meas
    hscore_meas hR_meas hfail_bd hMord hMscore hord_bd hscore_int hscore_L4 hR_env
  have hprob : IsProbabilityMeasure (centeredGaussProb P_s) :=
    centeredGaussProb_isProb P_s hPs c_min hc_pos hlo
  have hZ_det : 0 < P_s.det := (gaussZ_exact_formula P_s hPs c_min hc_pos hlo).1
  have hPs_inv : P_s * P_s⁻¹ = 1 := Matrix.mul_nonsing_inv P_s (isUnit_iff_ne_zero.mpr hZ_det.ne')
  have hc_star_pos : 0 < c_star := inv_pos.mpr hc_pos
  -- Pack all 8 classes into the finite sigma type `ι_all := Σ c : Fin 8, ι c`
  let ι_all := Σ c : Fin 8, ι c
  let I_all : ι_all → Finset (Fin D) := fun p => I_supp p.1 p.2
  let e_all : ι_all → ℝ := fun p => e_α p.1 p.2
  let R_all : ι_all → (Fin D → ℝ) → ℝ := fun p Z => R_fac p.1 p.2 Z
  have hD1_all : ∀ i : Fin D,
      ∑ p ∈ Finset.univ.filter (fun p : ι_all => i ∈ I_all p), Real.sqrt (e_all p) ≤
        1 / (64 * c_star) := by
    intro i
    have hsum_eq : (∑ p ∈ Finset.univ.filter (fun p : ι_all => i ∈ I_all p), Real.sqrt (e_all p)) =
        ∑ c : Fin 8, ∑ α ∈ Finset.univ.filter (fun α : ι c => i ∈ I_supp c α), Real.sqrt (e_α c α) := by
      symm
      rw [← Finset.sum_sigma (Finset.univ : Finset (Fin 8))
        (fun c => Finset.univ.filter (fun α : ι c => i ∈ I_supp c α))
        (fun p : ι_all => Real.sqrt (e_all p))]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ⟨c, α⟩; simp [I_all]
    rw [hsum_eq]
    calc ∑ c : Fin 8, ∑ α ∈ Finset.univ.filter (fun α : ι c => i ∈ I_supp c α), Real.sqrt (e_α c α)
        ≤ ∑ _c : Fin 8, (1 / (512 * c_star)) := Finset.sum_le_sum fun c _ => hD1_class c i
      _ = 8 * (1 / (512 * c_star)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
      _ = 1 / (64 * c_star) := by field_simp [hc_star_pos.ne']; ring
  have hfail_all : ∀ Z, |fail_prod Z| ≤ 1 := fun Z => by
    by_cases hZ : Z ∈ E_fail
    · exact (hfail_bd Z).1 hZ
    · rw [(hfail_bd Z).2 hZ, abs_zero]; exact zero_le_one
  have hint_all : Integrable (fun Z => ord_prod Z * fail_prod Z * score Z * ∏ p : ι_all, R_all p Z)
      (centeredGaussProb P_s) :=
    centeredGaussProb_appD_product_integrable P_s hPs c_min hc_pos hlo
      I_all e_all R_all ord_prod fail_prod score M_ord hMord (fun p => (he_range p.1 p.2).1)
      hD1_all hord_meas hfail_meas hscore_meas (fun p => hR_meas p.1 p.2) hord_bd hfail_all
      hscore_int (fun p Z => hR_env p.1 p.2 Z)
  have hlaw : ∀ v : Fin D → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ c_star * ∑ i : Fin D, (v i) ^ 2 ∧
      HasLaw (fun Z => ∑ i, v i * Z i) (gaussianReal 0 σsq) (centeredGaussProb P_s) := by
    intro v
    obtain ⟨σsq, _, hle, hlaw⟩ :=
      centeredGaussProb_linear_hasLaw P_s P_s⁻¹ hPs c_min hc_pos hlo hPs_inv v
    exact ⟨σsq, hle, hlaw⟩
  have hbd_all := S4.sharpO4_appD_gaussian_product D c_star hc_star_pos (Fin D → ℝ)
    (centeredGaussProb P_s) id hlaw ι_all I_all e_all R_all ord_prod fail_prod score E_fail τ n_fail
    M_ord M_score (fun p => he_range p.1 p.2) hD1_all (fun p => hD2 p.1 p.2)
    hEfail_meas hEfail0 hτ hP_fail hord_meas hfail_meas hscore_meas (fun p => hR_meas p.1 p.2)
    hfail_bd hMord hMscore hord_bd hscore_int hscore_L4 (fun p Z => hR_env p.1 p.2 Z) hint_all
  have hprod_R : ∀ Z, (∏ p : ι_all, R_all p Z) = ∏ c : Fin 8, ∏ α : ι c, R_fac c α Z := fun Z =>
    Fintype.prod_sigma (fun p : ι_all => R_all p Z)
  have hprod_e : (∏ p : ι_all, (e_all p) ^ (1 / 4 : ℝ)) =
      ∏ c : Fin 8, ∏ α : ι c, (e_α c α) ^ (1 / 4 : ℝ) :=
    Fintype.prod_sigma (fun p : ι_all => (e_all p) ^ (1 / 4 : ℝ))
  simp_rw [hprod_R] at hint_all hbd_all
  rw [hprod_e] at hbd_all
  exact ⟨hint_all, hbd_all⟩

end PCMMassGap
