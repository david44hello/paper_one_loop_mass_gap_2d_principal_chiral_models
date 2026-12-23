-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Window Resolvent, Combes–Thomas Decay, Neumann/Log-Det Series & Gaussian Transport

Pure Lean deductions (`v1.tex:1014–1130`, `SharpO4 §5.2–5.3 (5.18)–(5.28)`, zero external assumptions):
1. **Positive-definite exterior quadratic forms, marginal covariance lower bounds, & Combes–Thomas decay:**
   - `pd_shift_invertible_and_bounds`: for symmetric `A` with `c_L ‖v‖² ≤ ⟨v, A v⟩ ≤ C_L ‖v‖²`
     and `u ≥ 0`, `A + u • 1` is invertible with symmetric inverse `G_u = (A + u • 1)⁻¹` satisfying
     `‖G_u v‖₂ ≤ (c_L + u)⁻¹ ‖v‖₂` and `(C_L + u)⁻¹ ‖v‖² ≤ ⟨v, G_u v⟩ ≤ (c_L + u)⁻¹ ‖v‖²`.
   - `marginal_cov_lower_bound`: for any read set `R : Finset V` (handling empty and nonempty `R`),
     the principal marginal covariance `Σ_R` satisfies `C_L⁻¹ ‖w‖² ≤ ⟨w, Σ_R w⟩ ≤ c_L⁻¹ ‖w‖²`,
     is invertible, and obeys `‖Σ_R⁻¹ w‖₂ ≤ C_L ‖w‖₂`.
   - `combes_thomas_resolvent_decay`: for any pseudometric `dist` and `α ≥ 0` with weighted Schur
     conjugation sum `≤ c_L / 2`, proves `|(A + u • 1)⁻¹ x y| ≤ (2 / (c_L + u)) exp(-α dist x y)`.
2. **Window truncation `Π_u`, Neumann inverse series, & log-determinant trace series:**
   - `window_truncation_residual_vanishes`: `(A_u * Π_u - 1) y x = 0` inside the window interior.
   - `neumann_inverse_expansion_exact` & `neumann_inverse_remainder_bound`: exact finite Neumann
     series `C_s⁻¹ = ∑_{r < R} (-E)^r A + (-E)^R C_s⁻¹` (`E = A C_s - 1`) with operator-norm
     remainder `≤ ‖E‖^R ‖A‖ / (1 - ‖E‖)`.
   - `log_det_one_sub_trace_series`, `log_det_one_add_trace_series`, and `tensor_Id_det_and_log_det`:
     exact symmetric log-det trace expansion with `ρ^{R+1} / ((R + 1)(1 - ρ))` remainder and
     exact `-d/2` tangent multiplicity multiplier under tensoring with `I_d`.
3. **Unnormalized Gaussian integral & finite-dimensional Gaussian transport / IBP score (`SharpO4 (5.28)`):**
   - `gaussZ_exact_formula`: `∫ exp(-(1/2) ⟨x, Q x⟩) dx = (2π)^{N/2} / √(det Q)` for symmetric
     positive-definite `Q : Matrix (Fin N) (Fin N) ℝ`.
   - `gaussian_transport_ibp_identity`: exact finite-dimensional Gaussian integration by parts
     `∫ (div(v) F + ⟨v, ∇F⟩) dγ_Q = ∫ ⟨Q x, v(x)⟩ F dγ_Q` (both unnormalized and normalized).
   - `gaussian_quad_expect_eq_trace`: exact zero-mean covariance-variation score identity
     `∫ ⟨x, H x⟩ dγ_Q = Tr(Q⁻¹ H) * gaussZ Q`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

/-! ### 1. Positive-Definite Symmetric Matrices, Marginal Covariance, & Combes–Thomas Decay -/

private lemma isHermitian_transpose_eq {V : Type*} (A : Matrix V V ℝ) (hA : A.IsHermitian) :
    Aᵀ = A := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hA i) j

private lemma transpose_eq_isHermitian {V : Type*} (A : Matrix V V ℝ) (hT : Aᵀ = A) :
    A.IsHermitian := by
  ext i j
  simpa [Matrix.IsHermitian, Matrix.conjTranspose] using congrFun (congrFun hT i) j

private lemma dotProduct_mulVec_symm_wr {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (u v : V → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  have hT : Aᵀ = A := isHermitian_transpose_eq A hA
  calc dotProduct u (A *ᵥ v)
      = dotProduct (u ᵥ* A) v := Matrix.dotProduct_mulVec u A v
    _ = dotProduct (Aᵀ *ᵥ u) v := by rw [Matrix.mulVec_transpose]
    _ = dotProduct (A *ᵥ u) v := by rw [hT]
    _ = dotProduct v (A *ᵥ u) := dotProduct_comm _ _

private lemma l2_cauchy_schwarz_wr {V : Type*} [Fintype V] (u v : V → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (∑ x : V, u x ^ 2) * Real.sqrt (∑ x : V, v x ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V) u v
  have h1 : |dotProduct u v| = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
  rw [h1, ← Real.sqrt_mul (Finset.sum_nonneg fun x _ => sq_nonneg (u x))]
  exact Real.sqrt_le_sqrt hcs

/-- Invertibility, symmetry, `ℓ²` operator-norm bound, and quadratic lower/upper bounds for
`(A + u • 1)⁻¹` given symmetric `A` with `c_L ‖v‖² ≤ ⟨v, A v⟩ ≤ C_L ‖v‖²` (`0 < c_L`, `u ≥ 0`). -/
public theorem pd_shift_invertible_and_bounds {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (c_L C_L u : ℝ) (hc_pos : 0 < c_L) (hu : 0 ≤ u)
    (hlo : ∀ v : V → ℝ, c_L * (∑ x : V, v x ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : V → ℝ, dotProduct v (A *ᵥ v) ≤ C_L * (∑ x : V, v x ^ 2)) :
    let Au := A + u • (1 : Matrix V V ℝ)
    let Gu := Au⁻¹
    IsUnit Au.det ∧
    Au * Gu = 1 ∧ Gu * Au = 1 ∧
    Gu.IsHermitian ∧
    (∀ v : V → ℝ, Real.sqrt (∑ x : V, (Gu *ᵥ v) x ^ 2) ≤
      (c_L + u)⁻¹ * Real.sqrt (∑ x : V, v x ^ 2)) ∧
    (∀ v : V → ℝ, dotProduct v (Gu *ᵥ v) ≤ (c_L + u)⁻¹ * (∑ x : V, v x ^ 2)) ∧
    (∀ v : V → ℝ, 0 < C_L + u →
      (C_L + u)⁻¹ * (∑ x : V, v x ^ 2) ≤ dotProduct v (Gu *ᵥ v)) := by
  intro Au Gu
  have hAu_herm : Au.IsHermitian := by
    dsimp only [Au]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, star_trivial, hA.eq]
  have hAu_lo : ∀ v : V → ℝ, (c_L + u) * (∑ x : V, v x ^ 2) ≤ dotProduct v (Au *ᵥ v) := by
    intro v
    have h1 : dotProduct v (Au *ᵥ v) = dotProduct v (A *ᵥ v) + u * (∑ x : V, v x ^ 2) := by
      dsimp only [Au]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 1; unfold dotProduct; congr 1; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1]; linarith [hlo v]
  have hAu_hi : ∀ v : V → ℝ, dotProduct v (Au *ᵥ v) ≤ (C_L + u) * (∑ x : V, v x ^ 2) := by
    intro v
    have h1 : dotProduct v (Au *ᵥ v) = dotProduct v (A *ᵥ v) + u * (∑ x : V, v x ^ 2) := by
      dsimp only [Au]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      congr 1; unfold dotProduct; congr 1; refine Finset.sum_congr rfl fun x _ => by ring
    rw [h1]; linarith [hhi v]
  have hcu_pos : 0 < c_L + u := by linarith
  -- Injectivity of `Au *ᵥ ·` gives `IsUnit Au.det`
  have hinj : Function.Injective (Matrix.mulVecLin Au) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hdot : dotProduct v (Au *ᵥ v) = 0 := by
      have : Au *ᵥ v = 0 := hv
      rw [this, dotProduct_zero]
    have hle : (c_L + u) * (∑ x : V, v x ^ 2) ≤ 0 := by linarith [hAu_lo v]
    have hsum0 : ∑ x : V, v x ^ 2 = 0 := by
      have hnn : 0 ≤ ∑ x : V, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
      nlinarith
    funext x
    have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (v y))).mp hsum0 x (Finset.mem_univ x)
    exact sq_eq_zero_iff.mp hx
  have hunit : IsUnit Au.det := by
    rw [isUnit_iff_ne_zero]
    intro hdet0
    have hker := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    rcases hker with ⟨v, hv_ne, hv0⟩
    exact hv_ne (hinj (by simpa [Matrix.mulVecLin_apply] using hv0))
  have hmulR : Au * Gu = 1 := Matrix.mul_nonsing_inv Au hunit
  have hmulL : Gu * Au = 1 := Matrix.nonsing_inv_mul Au hunit
  have hGu_herm : Gu.IsHermitian := by
    have hT : Auᵀ = Au := isHermitian_transpose_eq Au hAu_herm
    have hGuT : Guᵀ = Gu := by
      dsimp only [Gu]
      rw [Matrix.transpose_nonsing_inv, hT]
    exact transpose_eq_isHermitian Gu hGuT
  have hnorm_bd : ∀ v : V → ℝ,
      Real.sqrt (∑ x : V, (Gu *ᵥ v) x ^ 2) ≤ (c_L + u)⁻¹ * Real.sqrt (∑ x : V, v x ^ 2) := by
    intro v
    let w := Gu *ᵥ v
    have hAw : Au *ᵥ w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
    have h1 : (c_L + u) * (∑ x : V, w x ^ 2) ≤ dotProduct w v := by
      rw [← hAw]; exact hAu_lo w
    have h2 : dotProduct w v ≤ Real.sqrt (∑ x : V, w x ^ 2) * Real.sqrt (∑ x : V, v x ^ 2) :=
      (le_abs_self _).trans (l2_cauchy_schwarz_wr w v)
    have hw_sq : ∑ x : V, w x ^ 2 = Real.sqrt (∑ x : V, w x ^ 2) * Real.sqrt (∑ x : V, w x ^ 2) :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)).symm
    by_cases h0 : Real.sqrt (∑ x : V, w x ^ 2) = 0
    · rw [h0]; positivity
    · have hw_pos : 0 < Real.sqrt (∑ x : V, w x ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have h3 : (c_L + u) * Real.sqrt (∑ x : V, w x ^ 2) ≤ Real.sqrt (∑ x : V, v x ^ 2) := by
        nlinarith [hw_sq, h1, h2]
      rw [inv_mul_eq_div, le_div_iff₀' hcu_pos]; exact h3
  have hquad_hi : ∀ v : V → ℝ, dotProduct v (Gu *ᵥ v) ≤ (c_L + u)⁻¹ * (∑ x : V, v x ^ 2) := by
    intro v
    have hcs := (le_abs_self (dotProduct v (Gu *ᵥ v))).trans (l2_cauchy_schwarz_wr v (Gu *ᵥ v))
    have hnb := hnorm_bd v
    have hsq : Real.sqrt (∑ x : V, v x ^ 2) * Real.sqrt (∑ x : V, v x ^ 2) = ∑ x : V, v x ^ 2 :=
      Real.mul_self_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _)
    calc dotProduct v (Gu *ᵥ v)
        ≤ Real.sqrt (∑ x : V, v x ^ 2) * Real.sqrt (∑ x : V, (Gu *ᵥ v) x ^ 2) := hcs
      _ ≤ Real.sqrt (∑ x : V, v x ^ 2) * ((c_L + u)⁻¹ * Real.sqrt (∑ x : V, v x ^ 2)) :=
          mul_le_mul_of_nonneg_left hnb (Real.sqrt_nonneg _)
      _ = (c_L + u)⁻¹ * (∑ x : V, v x ^ 2) := by rw [← mul_assoc, mul_comm _ (c_L + u)⁻¹, mul_assoc, hsq]
  have hquad_lo : ∀ v : V → ℝ, 0 < C_L + u →
      (C_L + u)⁻¹ * (∑ x : V, v x ^ 2) ≤ dotProduct v (Gu *ᵥ v) := by
    intro v hCu_pos
    let w := Gu *ᵥ v
    have hAw : Au *ᵥ w = v := by dsimp only [w]; rw [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
    -- Cauchy–Schwarz in the `Au`-inner product: `0 ≤ ⟨v + t w, Au (v + t w)⟩` for all `t : ℝ`
    have hcs_Au : (∑ x : V, v x ^ 2) ^ 2 ≤ dotProduct v (Au *ᵥ v) * dotProduct v w := by
      have hvw : dotProduct v (Au *ᵥ w) = ∑ x : V, v x ^ 2 := by
        rw [hAw]; unfold dotProduct; refine Finset.sum_congr rfl fun x _ => by ring
      have hww : dotProduct w (Au *ᵥ w) = dotProduct v w := by rw [hAw, dotProduct_comm]
      have hq : ∀ t : ℝ, 0 ≤ dotProduct v (Au *ᵥ v) + 2 * (∑ x : V, v x ^ 2) * t +
          dotProduct v w * t ^ 2 := by
        intro t
        have hnn : 0 ≤ dotProduct (v + t • w) (Au *ᵥ (v + t • w)) :=
          le_trans (mul_nonneg hcu_pos.le (Finset.sum_nonneg fun x _ => sq_nonneg _)) (hAu_lo _)
        have hexp : dotProduct (v + t • w) (Au *ᵥ (v + t • w)) =
            dotProduct v (Au *ᵥ v) + 2 * (∑ x : V, v x ^ 2) * t + dotProduct v w * t ^ 2 := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
            smul_dotProduct, dotProduct_smul, smul_eq_mul,
            dotProduct_mulVec_symm_wr Au hAu_herm w v, hvw, hww]
          ring
        linarith
      have hvw_nn : 0 ≤ dotProduct v w := by
        rw [← hww]; exact le_trans (mul_nonneg hcu_pos.le (Finset.sum_nonneg fun x _ => sq_nonneg _)) (hAu_lo w)
      by_cases h0 : dotProduct v w = 0
      · have hsum_nn : 0 ≤ ∑ x : V, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
        have hv0 : ∑ x : V, v x ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < ∑ x : V, v x ^ 2 := lt_of_le_of_ne hsum_nn (Ne.symm hne)
          have hq1 := hq (-(dotProduct v (Au *ᵥ v) + 1) / (2 * ∑ x : V, v x ^ 2))
          rw [h0, zero_mul, add_zero] at hq1
          have hsimp : (2 * ∑ x : V, v x ^ 2) * (-(dotProduct v (Au *ᵥ v) + 1) / (2 * ∑ x : V, v x ^ 2)) =
              -(dotProduct v (Au *ᵥ v) + 1) := by field_simp [hpos.ne']
          linarith
        rw [hv0, h0]; simp
      · have hvw_pos : 0 < dotProduct v w := lt_of_le_of_ne hvw_nn (Ne.symm h0)
        have ht := hq (-(∑ x : V, v x ^ 2) / dotProduct v w)
        have halg : dotProduct v (Au *ᵥ v) +
            2 * (∑ x : V, v x ^ 2) * (-(∑ x : V, v x ^ 2) / dotProduct v w) +
            dotProduct v w * (-(∑ x : V, v x ^ 2) / dotProduct v w) ^ 2 =
            (dotProduct v (Au *ᵥ v) * dotProduct v w - (∑ x : V, v x ^ 2) ^ 2) / dotProduct v w := by
          field_simp [hvw_pos.ne']; ring
        rw [halg, div_nonneg_iff] at ht
        rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩
        · linarith
        · linarith
    have hsum_nn : 0 ≤ ∑ x : V, v x ^ 2 := Finset.sum_nonneg fun x _ => sq_nonneg _
    have hvw_nn : 0 ≤ dotProduct v w := by
      have hww : dotProduct w (Au *ᵥ w) = dotProduct v w := by rw [hAw, dotProduct_comm]
      rw [← hww]; exact le_trans (mul_nonneg hcu_pos.le (Finset.sum_nonneg fun x _ => sq_nonneg _)) (hAu_lo w)
    have h1 : (∑ x : V, v x ^ 2) ^ 2 ≤ (C_L + u) * (∑ x : V, v x ^ 2) * dotProduct v w :=
      hcs_Au.trans (mul_le_mul_of_nonneg_right (hAu_hi v) hvw_nn)
    by_cases hv0 : ∑ x : V, v x ^ 2 = 0
    · rw [hv0, mul_zero]; exact hvw_nn
    · have hv_pos : 0 < ∑ x : V, v x ^ 2 := lt_of_le_of_ne hsum_nn (Ne.symm hv0)
      have h2 : ∑ x : V, v x ^ 2 ≤ (C_L + u) * dotProduct v w := by nlinarith
      rw [inv_mul_eq_div, div_le_iff₀' hCu_pos]; exact h2
  exact ⟨hunit, hmulR, hmulL, hGu_herm, hnorm_bd, hquad_hi, hquad_lo⟩

/-- Principal marginal covariance lower bound (`v1.tex:1038–1040`, handling both empty and
nonempty read sets `R : Finset V` before inverting the marginal for transport `(5.28)`). -/
public theorem marginal_cov_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (c_L C_L : ℝ) (hc_pos : 0 < c_L) (hC_pos : 0 < C_L)
    (hlo : ∀ v : V → ℝ, c_L * (∑ x : V, v x ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : V → ℝ, dotProduct v (A *ᵥ v) ≤ C_L * (∑ x : V, v x ^ 2))
    (R : Finset V) :
    let CovR : Matrix R R ℝ := fun i j => A⁻¹ i.1 j.1
    CovR.IsHermitian ∧
    (∀ w : R → ℝ, C_L⁻¹ * (∑ i : R, w i ^ 2) ≤ dotProduct w (CovR *ᵥ w) ∧
      dotProduct w (CovR *ᵥ w) ≤ c_L⁻¹ * (∑ i : R, w i ^ 2)) ∧
    IsUnit CovR.det ∧
    (∀ w : R → ℝ, Real.sqrt (∑ i : R, (CovR⁻¹ *ᵥ w) i ^ 2) ≤
      C_L * Real.sqrt (∑ i : R, w i ^ 2)) := by
  intro CovR
  have h0 := pd_shift_invertible_and_bounds A hA c_L C_L 0 hc_pos le_rfl hlo hhi
  simp only [zero_smul, add_zero] at h0
  rcases h0 with ⟨_, _, _, hAinv_herm, _, hAinv_hi, hAinv_lo⟩
  have hCovR_herm : CovR.IsHermitian := by
    refine transpose_eq_isHermitian CovR ?_
    ext i j
    have hT : (A⁻¹)ᵀ = A⁻¹ := isHermitian_transpose_eq A⁻¹ hAinv_herm
    exact congrFun (congrFun hT i.1) j.1
  have hquad : ∀ w : R → ℝ, C_L⁻¹ * (∑ i : R, w i ^ 2) ≤ dotProduct w (CovR *ᵥ w) ∧
      dotProduct w (CovR *ᵥ w) ≤ c_L⁻¹ * (∑ i : R, w i ^ 2) := by
    intro w
    let wExt : V → ℝ := fun x => if hx : x ∈ R then w ⟨x, hx⟩ else 0
    have hsum_eq : ∑ x : V, wExt x ^ 2 = ∑ i : R, w i ^ 2 := by
      have h1 : ∑ x : V, wExt x ^ 2 = ∑ x ∈ R, wExt x ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ R) fun x _ hx => ?_
        simp [wExt, hx]
      rw [h1, ← Finset.sum_coe_sort R]
      refine Finset.sum_congr rfl fun i _ => by simp [wExt, i.2]
    have hdot_eq : dotProduct wExt (A⁻¹ *ᵥ wExt) = dotProduct w (CovR *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      have houter : ∀ x : V, wExt x * (∑ y : V, A⁻¹ x y * wExt y) =
          if hx : x ∈ R then w ⟨x, hx⟩ * ∑ j : R, A⁻¹ x j.1 * w j else 0 := by
        intro x
        by_cases hx : x ∈ R
        · simp only [wExt, hx, ↓reduceDIte]
          congr 1
          have hinner : ∑ y : V, A⁻¹ x y * (if hy : y ∈ R then w ⟨y, hy⟩ else 0) =
              ∑ y ∈ R, A⁻¹ x y * (if hy : y ∈ R then w ⟨y, hy⟩ else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ R) fun y _ hy => by simp [hy]
          rw [hinner, ← Finset.sum_coe_sort R]
          refine Finset.sum_congr rfl fun j _ => by simp [j.2]
        · simp [wExt, hx]
      simp_rw [houter]
      have h2 : ∑ x : V, (if hx : x ∈ R then w ⟨x, hx⟩ * ∑ j : R, A⁻¹ x j.1 * w j else 0) =
          ∑ x ∈ R, (if hx : x ∈ R then w ⟨x, hx⟩ * ∑ j : R, A⁻¹ x j.1 * w j else 0) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ R) fun x _ hx => by simp [hx]
      rw [h2, ← Finset.sum_coe_sort R]
      refine Finset.sum_congr rfl fun i _ => by simp [CovR, i.2]
    rw [← hsum_eq, ← hdot_eq]
    exact ⟨hAinv_lo wExt hC_pos, hAinv_hi wExt⟩
  have hinv := pd_shift_invertible_and_bounds CovR hCovR_herm C_L⁻¹ c_L⁻¹ 0
    (inv_pos.mpr hC_pos) le_rfl (fun w => (hquad w).1) (fun w => (hquad w).2)
  simp only [zero_smul, add_zero, inv_inv] at hinv
  exact ⟨hCovR_herm, hquad, hinv.1, hinv.2.2.2.2.1⟩

/-- Elementary `ℓ²` Schur-test quadratic bound: if row and column `ℓ¹` sums of `M : Matrix V V ℝ`
are bounded by `δ`, then `|⟨v, M v⟩| ≤ δ * ∑ x, v x ^ 2`. -/
public theorem schur_l2_quad_bound {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (δ : ℝ)
    (hrow : ∀ y : V, ∑ z : V, |M y z| ≤ δ)
    (hcol : ∀ z : V, ∑ y : V, |M y z| ≤ δ)
    (v : V → ℝ) :
    |dotProduct v (M *ᵥ v)| ≤ δ * (∑ x : V, v x ^ 2) := by
  have hexp : dotProduct v (M *ᵥ v) = ∑ y : V, ∑ z : V, v y * M y z * v z := by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
  rw [hexp]
  calc |∑ y : V, ∑ z : V, v y * M y z * v z|
      ≤ ∑ y : V, |∑ z : V, v y * M y z * v z| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : V, ∑ z : V, |v y * M y z * v z| :=
        Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : V, ∑ z : V, |M y z| * ((v y ^ 2 + v z ^ 2) / 2) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        have h1 : |v y * M y z * v z| = |M y z| * (|v y| * |v z|) := by
          rw [abs_mul, abs_mul]; ring
        rw [h1]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h2 := sq_nonneg (|v y| - |v z|)
        rw [sub_sq, sq_abs, sq_abs] at h2
        linarith
    _ = (1 / 2 : ℝ) * (∑ y : V, (∑ z : V, |M y z|) * v y ^ 2) +
        (1 / 2 : ℝ) * (∑ z : V, (∑ y : V, |M y z|) * v z ^ 2) := by
        have hsplit : ∀ y z : V, |M y z| * ((v y ^ 2 + v z ^ 2) / 2) =
            (1 / 2 : ℝ) * (|M y z| * v y ^ 2) + (1 / 2 : ℝ) * (|M y z| * v z ^ 2) :=
          fun y z => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
        · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => (Finset.sum_mul _ _ _).symm
    _ ≤ (1 / 2 : ℝ) * (∑ y : V, δ * v y ^ 2) + (1 / 2 : ℝ) * (∑ z : V, δ * v z ^ 2) := by
        refine add_le_add ?_ ?_
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hrow y) (sq_nonneg _)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (hcol z) (sq_nonneg _)) (by norm_num)
    _ = δ * (∑ x : V, v x ^ 2) := by
        simp_rw [← Finset.mul_sum]; ring

/-- Combes–Thomas exponential resolvent decay (`v1.tex:1022–1030`):
for symmetric `A` with `c_L ‖v‖² ≤ ⟨v, A v⟩` (`0 < c_L`), any pseudometric `dist` on `V`,
and any `α ≥ 0` whose weighted Schur conjugation sum satisfies
`∀ y, ∑ z, |A y z| * (exp(α * dist y z) - 1) ≤ c_L / 2`,
for EVERY `u ≥ 0` and EVERY `x₀, y : V`:
`|(A + u • 1)⁻¹ x₀ y| ≤ (2 / (c_L + u)) * Real.exp (-α * dist x₀ y)`. -/
public theorem combes_thomas_resolvent_decay {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hA : A.IsHermitian) (c_L : ℝ) (hc_pos : 0 < c_L)
    (hlo : ∀ v : V → ℝ, c_L * (∑ x : V, v x ^ 2) ≤ dotProduct v (A *ᵥ v))
    (dist : V → V → ℝ) (hdist_self : ∀ x, dist x x = 0)
    (hdist_symm : ∀ x y, dist x y = dist y x)
    (hdist_tri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (α : ℝ) (hα : 0 ≤ α)
    (hschur : ∀ y : V, ∑ z : V, |A y z| * (Real.exp (α * dist y z) - 1) ≤ c_L / 2)
    (u : ℝ) (hu : 0 ≤ u) (x₀ y : V) :
    |(A + u • (1 : Matrix V V ℝ))⁻¹ x₀ y| ≤ (2 / (c_L + u)) * Real.exp (-α * dist x₀ y) := by
  let Au : Matrix V V ℝ := A + u • (1 : Matrix V V ℝ)
  let Gu : Matrix V V ℝ := Au⁻¹
  -- Bound `C_L` trivially via `∑ x y, |A x y| + 1` to invoke `pd_shift_invertible_and_bounds`
  let C_triv : ℝ := ∑ a : V, ∑ b : V, |A a b| + 1
  have hhi_triv : ∀ v : V → ℝ, dotProduct v (A *ᵥ v) ≤ C_triv * (∑ x : V, v x ^ 2) := by
    intro v
    have hrow : ∀ a : V, ∑ b : V, |A a b| ≤ C_triv := fun a => by
      have h1 : ∑ b : V, |A a b| ≤ ∑ a' : V, ∑ b : V, |A a' b| :=
        Finset.single_le_sum (f := fun a' : V => ∑ b : V, |A a' b|)
          (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
      dsimp only [C_triv]; linarith
    have hcol : ∀ b : V, ∑ a : V, |A a b| ≤ C_triv := fun b => by
      have h1 : ∑ a : V, |A a b| ≤ ∑ b' : V, ∑ a : V, |A a b'| :=
        Finset.single_le_sum (f := fun b' : V => ∑ a : V, |A a b'|)
          (fun b' _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ b)
      rw [Finset.sum_comm] at h1
      dsimp only [C_triv]; linarith
    exact (le_abs_self _).trans (schur_l2_quad_bound A C_triv hrow hcol v)
  have ⟨_, hmulR, _, hGu_herm, _, _, _⟩ :=
    pd_shift_invertible_and_bounds A hA c_L C_triv u hc_pos hu hlo hhi_triv
  -- Conjugation by `D = diag(exp(α * dist x₀ ·))`
  let D : Matrix V V ℝ := Matrix.diagonal (fun z => Real.exp (α * dist x₀ z))
  let Dinv : Matrix V V ℝ := Matrix.diagonal (fun z => Real.exp (-α * dist x₀ z))
  have hDDinv : D * Dinv = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [D, Dinv, ← Real.exp_add]
    · simp [D, Dinv, hab]
  have hDinvD : Dinv * D = 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [D, Dinv, ← Real.exp_add]
    · simp [D, Dinv, hab]
  let A_α : Matrix V V ℝ := D * Au * Dinv
  let M : Matrix V V ℝ := A_α - Au
  -- Key scalar bound: `|exp(α (dist x₀ a - dist x₀ b)) - 1| ≤ exp(α dist a b) - 1`
  have hexp_diff : ∀ a b : V,
      |Real.exp (α * (dist x₀ a - dist x₀ b)) - 1| ≤ Real.exp (α * dist a b) - 1 := by
    intro a b
    have hab : |dist x₀ a - dist x₀ b| ≤ dist a b := by
      rw [abs_le]
      have h1 := hdist_tri x₀ b a
      have h2 := hdist_tri x₀ a b
      rw [hdist_symm b a] at h1
      constructor <;> linarith
    have ht_abs : |α * (dist x₀ a - dist x₀ b)| ≤ α * dist a b := by
      rw [abs_mul, abs_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hab hα
    by_cases hsign : 0 ≤ α * (dist x₀ a - dist x₀ b)
    · have hge1 : 1 ≤ Real.exp (α * (dist x₀ a - dist x₀ b)) := Real.one_le_exp hsign
      rw [abs_of_nonneg (by linarith)]
      have hle : α * (dist x₀ a - dist x₀ b) ≤ α * dist a b := (abs_le.mp ht_abs).2
      linarith [Real.exp_le_exp.mpr hle]
    · push Not at hsign
      have hle1 : Real.exp (α * (dist x₀ a - dist x₀ b)) ≤ 1 := Real.exp_le_one_iff.mpr hsign.le
      rw [abs_of_nonpos (by linarith)]
      have hneg_le : -(α * (dist x₀ a - dist x₀ b)) ≤ α * dist a b := by linarith [(abs_le.mp ht_abs).1]
      have h1 : 1 - Real.exp (α * (dist x₀ a - dist x₀ b)) =
          Real.exp (α * (dist x₀ a - dist x₀ b)) * (Real.exp (-(α * (dist x₀ a - dist x₀ b))) - 1) := by
        symm
        rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hge0 : 0 ≤ Real.exp (-(α * (dist x₀ a - dist x₀ b))) - 1 := by
        linarith [Real.one_le_exp (show 0 ≤ -(α * (dist x₀ a - dist x₀ b)) by linarith)]
      calc -(Real.exp (α * (dist x₀ a - dist x₀ b)) - 1)
          = Real.exp (α * (dist x₀ a - dist x₀ b)) * (Real.exp (-(α * (dist x₀ a - dist x₀ b))) - 1) := by
            linarith [h1]
        _ ≤ 1 * (Real.exp (-(α * (dist x₀ a - dist x₀ b))) - 1) :=
            mul_le_mul_of_nonneg_right hle1 hge0
        _ ≤ Real.exp (α * dist a b) - 1 := by linarith [Real.exp_le_exp.mpr hneg_le]
  have hM_entry : ∀ a b : V, |M a b| ≤ |A a b| * (Real.exp (α * dist a b) - 1) := by
    intro a b
    have hval : M a b = (Real.exp (α * (dist x₀ a - dist x₀ b)) - 1) * A a b := by
      dsimp only [M, A_α, Au, D, Dinv]
      simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab
        have h0 : Real.exp (α * dist x₀ a) * Real.exp (-α * dist x₀ a) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        have hmul : Real.exp (α * dist x₀ a) * (A a a + u) * Real.exp (-α * dist x₀ a) = A a a + u := by
          calc Real.exp (α * dist x₀ a) * (A a a + u) * Real.exp (-α * dist x₀ a)
              = (Real.exp (α * dist x₀ a) * Real.exp (-α * dist x₀ a)) * (A a a + u) := by ring
            _ = A a a + u := by rw [h0, one_mul]
        simp only [↓reduceIte, mul_one, hmul, sub_self, mul_zero, Real.exp_zero, zero_mul]
      · simp only [hab, ↓reduceIte, mul_zero, add_zero]
        have hexp_mul : Real.exp (α * dist x₀ a) * Real.exp (-α * dist x₀ b) =
            Real.exp (α * (dist x₀ a - dist x₀ b)) := by rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (α * dist x₀ a) * A a b * Real.exp (-α * dist x₀ b) - A a b
            = (Real.exp (α * dist x₀ a) * Real.exp (-α * dist x₀ b) - 1) * A a b := by ring
          _ = (Real.exp (α * (dist x₀ a - dist x₀ b)) - 1) * A a b := by rw [hexp_mul]
    rw [hval, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hexp_diff a b) (abs_nonneg _)
  have hM_row : ∀ a : V, ∑ b : V, |M a b| ≤ c_L / 2 := fun a =>
    (Finset.sum_le_sum fun b _ => hM_entry a b).trans (hschur a)
  have hA_symm : ∀ a b : V, A a b = A b a := by
    have hT : Aᵀ = A := isHermitian_transpose_eq A hA
    exact fun a b => congrFun (congrFun hT b) a
  have hM_col : ∀ b : V, ∑ a : V, |M a b| ≤ c_L / 2 := by
    intro b
    calc ∑ a : V, |M a b|
        ≤ ∑ a : V, |A a b| * (Real.exp (α * dist a b) - 1) :=
          Finset.sum_le_sum fun a _ => hM_entry a b
      _ = ∑ a : V, |A b a| * (Real.exp (α * dist b a) - 1) := by
          refine Finset.sum_congr rfl fun a _ => by rw [hA_symm a b, hdist_symm a b]
      _ ≤ c_L / 2 := hschur b
  -- Coercivity of `A_α`: `((c_L + u) / 2) * ‖v‖² ≤ ⟨v, A_α v⟩`
  have hAα_coerc : ∀ v : V → ℝ, ((c_L + u) / 2) * (∑ z : V, v z ^ 2) ≤ dotProduct v (A_α *ᵥ v) := by
    intro v
    have hsplit : A_α = Au + M := by dsimp only [M]; abel
    rw [hsplit, Matrix.add_mulVec, dotProduct_add]
    have hAu_v : (c_L + u) * (∑ z : V, v z ^ 2) ≤ dotProduct v (Au *ᵥ v) := by
      dsimp only [Au]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have hdot : dotProduct v v = ∑ z : V, v z ^ 2 := by
        unfold dotProduct; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hdot]; linarith [hlo v]
    have hM_v : -(c_L / 2) * (∑ z : V, v z ^ 2) ≤ dotProduct v (M *ᵥ v) := by
      have hbd := schur_l2_quad_bound M (c_L / 2) hM_row hM_col v
      have := (abs_le.mp hbd).1
      linarith
    have hnn : 0 ≤ ∑ z : V, v z ^ 2 := Finset.sum_nonneg fun z _ => sq_nonneg _
    nlinarith
  -- Apply coercivity to `v = (D * Gu * Dinv) *ᵥ e_{x₀}`!
  let e0 : V → ℝ := fun z => if z = x₀ then 1 else 0
  let v : V → ℝ := (D * Gu * Dinv) *ᵥ e0
  have hAα_v : A_α *ᵥ v = e0 := by
    dsimp only [v, A_α]
    rw [Matrix.mulVec_mulVec]
    have hprod : (D * Au * Dinv) * (D * Gu * Dinv) = 1 := by
      calc (D * Au * Dinv) * (D * Gu * Dinv)
          = D * Au * (Dinv * D) * Gu * Dinv := by simp only [Matrix.mul_assoc]
        _ = D * (Au * Gu) * Dinv := by rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hmulR, Matrix.mul_one, hDDinv]
    rw [hprod, Matrix.one_mulVec]
  have hdot_e0 : dotProduct v e0 = v x₀ := by
    unfold dotProduct e0
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro z _ hzx; simp [hzx]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  have hv_le_norm : v x₀ ≤ Real.sqrt (∑ z : V, v z ^ 2) := by
    calc v x₀ ≤ |v x₀| := le_abs_self _
      _ = Real.sqrt (v x₀ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ z : V, v z ^ 2) :=
          Real.sqrt_le_sqrt (Finset.single_le_sum (fun z _ => sq_nonneg (v z)) (Finset.mem_univ x₀))
  have hcoerc_v := hAα_coerc v
  rw [hAα_v, hdot_e0] at hcoerc_v
  have hv_norm_bd : Real.sqrt (∑ z : V, v z ^ 2) ≤ 2 / (c_L + u) := by
    have hcu_pos : 0 < c_L + u := by linarith
    have hsq : ∑ z : V, v z ^ 2 = Real.sqrt (∑ z : V, v z ^ 2) * Real.sqrt (∑ z : V, v z ^ 2) :=
      (Real.mul_self_sqrt (Finset.sum_nonneg fun z _ => sq_nonneg _)).symm
    by_cases h0 : Real.sqrt (∑ z : V, v z ^ 2) = 0
    · rw [h0]; positivity
    · have hpos : 0 < Real.sqrt (∑ z : V, v z ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have h1 : ((c_L + u) / 2) * Real.sqrt (∑ z : V, v z ^ 2) ≤ 1 := by nlinarith
      rw [le_div_iff₀ hcu_pos]; linarith
  have hvy_le : |v y| ≤ 2 / (c_L + u) := by
    have h1 : |v y| ≤ Real.sqrt (∑ z : V, v z ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun z _ => sq_nonneg (v z)) (Finset.mem_univ y))
    exact h1.trans hv_norm_bd
  have hvy_eq : v y = Real.exp (α * dist x₀ y) * Gu y x₀ := by
    dsimp only [v, e0, D, Dinv]
    unfold Matrix.mulVec dotProduct
    rw [Finset.sum_eq_single x₀]
    · simp only [↓reduceIte, mul_one, Matrix.mul_diagonal, Matrix.diagonal_mul, hdist_self,
        mul_zero, Real.exp_zero]
    · intro z _ hzx; simp [hzx]
    · intro hx; exact absurd (Finset.mem_univ x₀) hx
  have hGu_symm : Gu x₀ y = Gu y x₀ := by
    have hT : Guᵀ = Gu := isHermitian_transpose_eq Gu hGu_herm
    exact congrFun (congrFun hT y) x₀
  change |Gu x₀ y| ≤ (2 / (c_L + u)) * Real.exp (-α * dist x₀ y)
  rw [hGu_symm]
  rw [hvy_eq, abs_mul, abs_of_pos (Real.exp_pos _)] at hvy_le
  have hmul := mul_le_mul_of_nonneg_right hvy_le (Real.exp_pos (-α * dist x₀ y)).le
  have hcancel : Real.exp (α * dist x₀ y) * |Gu y x₀| * Real.exp (-α * dist x₀ y) = |Gu y x₀| := by
    calc Real.exp (α * dist x₀ y) * |Gu y x₀| * Real.exp (-α * dist x₀ y)
        = (Real.exp (α * dist x₀ y) * Real.exp (-α * dist x₀ y)) * |Gu y x₀| := by ring
      _ = |Gu y x₀| := by
          rw [← Real.exp_add]; have : α * dist x₀ y + -α * dist x₀ y = 0 := by ring
          rw [this, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

/-! ### 2. Window Truncation `Π_u`, Exact Neumann Inverse Series, & Log-Det Trace Series -/

/-- Exact principal-window inverse `Π_u` (`v1.tex:1017–1042`): for each column `x`, inverts
the principal submatrix `(Au)|_{Win x}` on `Win x` and extends by zero outside `Win x`. -/
noncomputable def principalWindowInvMat {V : Type*} [Fintype V] [DecidableEq V]
    (Au : Matrix V V ℝ) (Win : V → Finset V) : Matrix V V ℝ :=
  fun y x =>
    if hy : y ∈ Win x then
      if hx : x ∈ Win x then
        (Matrix.of fun a b : {z // z ∈ Win x} => Au a.1 b.1)⁻¹ ⟨y, hy⟩ ⟨x, hx⟩
      else 0
    else 0

/-- Exact vanishing of the principal-window residual `(Au * Π_u - 1) y x = 0` at **EVERY**
inside site `y ∈ Win x` — INCLUDING on the boundary of `Win x` (no stencil/core restriction,
`v1.tex:1017–1042`)! -/
public theorem principal_window_inv_residual_vanishes {V : Type*} [Fintype V] [DecidableEq V]
    (Au : Matrix V V ℝ) (hAu : Au.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : V → ℝ, c_min * (∑ z : V, v z ^ 2) ≤ dotProduct v (Au *ᵥ v))
    (Win : V → Finset V) (x y : V) (hx : x ∈ Win x) (hy : y ∈ Win x) :
    (Au * principalWindowInvMat Au Win - 1) y x = 0 := by
  let AW : Matrix {z // z ∈ Win x} {z // z ∈ Win x} ℝ :=
    Matrix.of fun a b => Au a.1 b.1
  have hAW_herm : AW.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext a b
    have hT : Auᵀ = Au := isHermitian_transpose_eq Au hAu
    exact congrFun (congrFun hT a.1) b.1
  have hAW_lo : ∀ w : {z // z ∈ Win x} → ℝ,
      c_min * (∑ a : {z // z ∈ Win x}, w a ^ 2) ≤ dotProduct w (AW *ᵥ w) := by
    intro w
    let wExt : V → ℝ := fun z => if hz : z ∈ Win x then w ⟨z, hz⟩ else 0
    have hsq : ∑ z : V, wExt z ^ 2 = ∑ a : {z // z ∈ Win x}, w a ^ 2 := by
      have hsub : ∑ z : V, wExt z ^ 2 = ∑ z ∈ Win x, wExt z ^ 2 := by
        rw [← Finset.sum_subset (Finset.subset_univ (Win x))]
        intro z _ hz; simp [wExt, hz]
      rw [hsub, ← Finset.sum_coe_sort (Win x) (fun z => wExt z ^ 2)]
      refine Finset.sum_congr rfl fun a _ => by simp [wExt, a.2]
    have hquad : dotProduct wExt (Au *ᵥ wExt) = dotProduct w (AW *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec]
      have h1 : ∀ z : V, wExt z * (∑ z' : V, Au z z' * wExt z') =
          if hz : z ∈ Win x then w ⟨z, hz⟩ * ∑ b : {z' // z' ∈ Win x}, AW ⟨z, hz⟩ b * w b else 0 := by
        intro z
        by_cases hz : z ∈ Win x
        · simp only [hz, ↓reduceDIte, wExt]
          congr 1
          have h2 : ∑ z' : V, Au z z' * (if hz' : z' ∈ Win x then w ⟨z', hz'⟩ else 0) =
              ∑ z' ∈ Win x, Au z z' * (if hz' : z' ∈ Win x then w ⟨z', hz'⟩ else 0) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Win x))]
            intro z' _ hz'; simp [hz']
          rw [h2, ← Finset.sum_coe_sort (Win x)]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [b.2, ↓reduceDIte]
          rfl
        · simp only [wExt, hz, ↓reduceDIte, zero_mul]
      rw [Finset.sum_congr rfl fun z _ => h1 z]
      have h3 : ∑ z : V, (if hz : z ∈ Win x then w ⟨z, hz⟩ * ∑ b : {z' // z' ∈ Win x}, AW ⟨z, hz⟩ b * w b else 0) =
          ∑ z ∈ Win x, (if hz : z ∈ Win x then w ⟨z, hz⟩ * ∑ b : {z' // z' ∈ Win x}, AW ⟨z, hz⟩ b * w b else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ (Win x))]
        intro z _ hz; simp [hz]
      rw [h3, ← Finset.sum_coe_sort (Win x)]
      refine Finset.sum_congr rfl fun a _ => by simp [a.2]
    have hmain := hlo wExt
    rw [hsq, hquad] at hmain
    exact hmain
  let C_triv : ℝ := ∑ a : {z // z ∈ Win x}, ∑ b : {z // z ∈ Win x}, |AW a b| + 1
  have hAW_hi : ∀ w : {z // z ∈ Win x} → ℝ,
      dotProduct w (AW *ᵥ w) ≤ C_triv * (∑ a : {z // z ∈ Win x}, w a ^ 2) := by
    intro w
    have hrow : ∀ a, ∑ b, |AW a b| ≤ C_triv := fun a => by
      have h1 := Finset.single_le_sum (f := fun a' => ∑ b, |AW a' b|)
        (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
      dsimp only [C_triv]; linarith
    have hcol : ∀ b, ∑ a, |AW a b| ≤ C_triv := fun b => by
      have h1 := Finset.single_le_sum (f := fun b' => ∑ a, |AW a b'|)
        (fun b' _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ b)
      rw [Finset.sum_comm] at h1; dsimp only [C_triv]; linarith
    exact (le_abs_self _).trans (schur_l2_quad_bound AW C_triv hrow hcol w)
  have hAW_inv : AW * AW⁻¹ = 1 := by
    have h := (pd_shift_invertible_and_bounds AW hAW_herm c_min C_triv 0 hc_pos le_rfl hAW_lo hAW_hi).2.1
    simpa using h
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ z : V, Au y z * principalWindowInvMat Au Win z x =
      (AW * AW⁻¹) ⟨y, hy⟩ ⟨x, hx⟩ := by
    have hsub : ∑ z : V, Au y z * principalWindowInvMat Au Win z x =
        ∑ z ∈ Win x, Au y z * principalWindowInvMat Au Win z x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Win x))]
      intro z _ hz; simp [principalWindowInvMat, hz]
    rw [hsub, ← Finset.sum_coe_sort (Win x), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ => by simp [principalWindowInvMat, AW, hx, b.2]
  rw [hsum, hAW_inv, Matrix.one_apply, Matrix.one_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · have hne : (⟨y, hy⟩ : {z // z ∈ Win x}) ≠ ⟨x, hx⟩ := fun h => hyx (congrArg Subtype.val h)
    simp [hyx, hne]

/-- Window-truncated resolvent `(Π_u) y x = (A_u)⁻¹ y x` if `y ∈ Win x`, else `0` (`v1.tex:1030`). -/
noncomputable def windowTruncMat {V : Type*} [Fintype V] [DecidableEq V]
    (Au : Matrix V V ℝ) (Win : V → Finset V) : Matrix V V ℝ :=
  fun y x => if y ∈ Win x then Au⁻¹ y x else 0

/-- Exact vanishing of the window-truncation residual `(A_u * Π_u - 1) y x = 0` at every site `y`
whose `A_u`-stencil lies inside `Win x` (`v1.tex:1032`). -/
public theorem window_truncation_residual_vanishes {V : Type*} [Fintype V] [DecidableEq V]
    (Au : Matrix V V ℝ) (hinv : Au * Au⁻¹ = 1) (Win : V → Finset V) (x y : V)
    (hcore : ∀ z : V, Au y z ≠ 0 → z ∈ Win x) :
    (Au * windowTruncMat Au Win - 1) y x = 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply]
  have hsum : ∑ z : V, Au y z * windowTruncMat Au Win z x = ∑ z : V, Au y z * Au⁻¹ z x := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : Au y z = 0
    · simp [hz]
    · simp [windowTruncMat, hcore z hz]
  rw [hsum, ← Matrix.mul_apply, hinv, sub_self]

/-- Exact finite-matrix Neumann expansion (`v1.tex:1040`):
if `(1 + E) * S = A` (e.g., `E = A * C_s - 1` and `S = C_s⁻¹`), then for every `R : ℕ`:
`S = (∑ r ∈ Finset.range R, (-E) ^ r * A) + (-E) ^ R * S`. -/
public theorem neumann_inverse_expansion_exact {V : Type*} [Fintype V] [DecidableEq V]
    (A E S : Matrix V V ℝ) (hEq : (1 + E) * S = A) (R : ℕ) :
    S = (∑ r ∈ Finset.range R, (-E) ^ r * A) + (-E) ^ R * S := by
  have hstep : S = A + (-E) * S := by
    rw [Matrix.add_mul, Matrix.one_mul] at hEq
    rw [Matrix.neg_mul]
    calc S = (S + E * S) + -(E * S) := by abel
      _ = A + -(E * S) := by rw [hEq]
  induction R with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc S = (∑ r ∈ Finset.range k, (-E) ^ r * A) + (-E) ^ k * S := ih
      _ = (∑ r ∈ Finset.range k, (-E) ^ r * A) + (-E) ^ k * (A + (-E) * S) := by
          conv_lhs => rw [hstep]
      _ = (∑ r ∈ Finset.range k, (-E) ^ r * A) + (-E) ^ k * A + (-E) ^ k * ((-E) * S) := by
          rw [Matrix.mul_add, add_assoc]
      _ = (∑ r ∈ Finset.range k, (-E) ^ r * A) + (-E) ^ k * A + (-E) ^ k * (-E) * S := by
          rw [← Matrix.mul_assoc]

/-- Operator-norm Neumann remainder bound (`v1.tex:1040`):
if `(1 + E) * S = A` and `‖E‖ < 1` (in `Matrix.linftyOpNormedRing`), then
`‖S‖ ≤ ‖A‖ / (1 - ‖E‖)` and `‖S - ∑ r ∈ Finset.range R, (-E) ^ r * A‖ ≤ ‖E‖ ^ R * ‖A‖ / (1 - ‖E‖)`. -/
public theorem neumann_inverse_remainder_bound {V : Type*} [Fintype V] [DecidableEq V]
    (A E S : Matrix V V ℝ) (hEq : (1 + E) * S = A)
    (hE : @Norm.norm (Matrix V V ℝ) (Matrix.linftyOpNormedRing (n := V) (α := ℝ)).toNorm E < 1)
    (R : ℕ) :
    letI := Matrix.linftyOpNormedRing (n := V) (α := ℝ)
    ‖S‖ ≤ ‖A‖ / (1 - ‖E‖) ∧
    ‖S - ∑ r ∈ Finset.range R, (-E) ^ r * A‖ ≤ ‖E‖ ^ R * ‖A‖ / (1 - ‖E‖) := by
  let _ := Matrix.linftyOpNormedRing (n := V) (α := ℝ)
  have h1E_pos : 0 < 1 - ‖E‖ := by linarith
  have hS_bd : ‖S‖ ≤ ‖A‖ / (1 - ‖E‖) := by
    have hstep : S = A + (-E) * S := by
      rw [Matrix.add_mul, Matrix.one_mul] at hEq
      rw [Matrix.neg_mul]
      calc S = (S + E * S) + -(E * S) := by abel
        _ = A + -(E * S) := by rw [hEq]
    have h1 : ‖S‖ ≤ ‖A‖ + ‖E‖ * ‖S‖ := by
      calc ‖S‖ = ‖A + (-E) * S‖ := by rw [← hstep]
        _ ≤ ‖A‖ + ‖(-E) * S‖ := norm_add_le _ _
        _ ≤ ‖A‖ + ‖-E‖ * ‖S‖ := add_le_add le_rfl (norm_mul_le _ _)
        _ = ‖A‖ + ‖E‖ * ‖S‖ := by rw [norm_neg]
    rw [le_div_iff₀ h1E_pos]; linarith
  refine ⟨hS_bd, ?_⟩
  have hexp := neumann_inverse_expansion_exact A E S hEq R
  have hsub : S - ∑ r ∈ Finset.range R, (-E) ^ r * A = (-E) ^ R * S :=
    sub_eq_of_eq_add' hexp
  rw [hsub]
  cases R with
  | zero =>
    simp only [pow_zero, one_mul]
    exact hS_bd
  | succ k =>
    have hpow : ‖(-E) ^ (k + 1)‖ ≤ ‖E‖ ^ (k + 1) := by
      have := norm_pow_le' (-E) (Nat.succ_pos k)
      rwa [norm_neg] at this
    calc ‖(-E) ^ (k + 1) * S‖
        ≤ ‖(-E) ^ (k + 1)‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ ‖E‖ ^ (k + 1) * (‖A‖ / (1 - ‖E‖)) :=
          mul_le_mul hpow hS_bd (norm_nonneg _) (pow_nonneg (norm_nonneg E) _)
      _ = ‖E‖ ^ (k + 1) * ‖A‖ / (1 - ‖E‖) := by ring

/-- Scalar Taylor remainder for `Real.log (1 - x)` on `|x| ≤ ρ < 1` via Fundamental Theorem of
Calculus (`intervalIntegral`). -/
private lemma log_one_sub_taylor_bound (R : ℕ) (ρ x : ℝ)
    (hρ_lt : ρ < 1) (hx : |x| ≤ ρ) :
    |Real.log (1 - x) - (-(∑ r ∈ Finset.Icc 1 R, x ^ r / (r : ℝ)))| ≤
      ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
  have hρ_nn : 0 ≤ ρ := (abs_nonneg x).trans hx
  have h1ρ_pos : 0 < 1 - ρ := by linarith
  let f : ℝ → ℝ := fun t => Real.log (1 - t) + ∑ r ∈ Finset.Icc 1 R, t ^ r / (r : ℝ)
  have hf_zero : f 0 = 0 := by
    dsimp only [f]
    rw [sub_zero, Real.log_one, zero_add]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    rw [zero_pow (by omega), zero_div]
  have ht_abs_of_mem : ∀ t ∈ Set.uIcc 0 x, |t| ≤ ρ := by
    intro t ht
    rcases le_total 0 x with hx0 | hx0
    · rw [Set.uIcc_of_le hx0] at ht
      rw [abs_of_nonneg ht.1]; exact ht.2.trans ((le_abs_self x).trans hx)
    · rw [Set.uIcc_of_ge hx0] at ht
      rw [abs_of_nonpos ht.2]
      have h1 := (abs_le.mp hx).1
      linarith [ht.1]
  have hf_deriv : ∀ t ∈ Set.uIcc 0 x,
      HasDerivAt f (-(t ^ R / (1 - t))) t := by
    intro t ht
    have ht_abs : |t| ≤ ρ := ht_abs_of_mem t ht
    have h1t_pos : 0 < 1 - t := by linarith [(abs_le.mp ht_abs).2]
    have hlog : HasDerivAt (fun s => Real.log (1 - s)) (-(1 / (1 - t))) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have h2 := h1.log h1t_pos.ne'
      convert h2 using 1; ring
    have hsum : HasDerivAt (fun s => ∑ r ∈ Finset.Icc 1 R, s ^ r / (r : ℝ))
        (∑ r ∈ Finset.Icc 1 R, t ^ (r - 1)) t := by
      have hterm : ∀ r ∈ Finset.Icc 1 R, HasDerivAt (fun s : ℝ => s ^ r / (r : ℝ)) (t ^ (r - 1)) t := by
        intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have h1 := (hasDerivAt_pow r t).div_const (r : ℝ)
        convert h1 using 1; field_simp [hr_ne]
      exact HasDerivAt.fun_sum hterm
    have hgeom : -(1 / (1 - t)) + ∑ r ∈ Finset.Icc 1 R, t ^ (r - 1) = -(t ^ R / (1 - t)) := by
      have hshift : ∀ M : ℕ, ∑ r ∈ Finset.Icc 1 M, t ^ (r - 1) = ∑ k ∈ Finset.range M, t ^ k := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]; simp
      rw [hshift R]
      have hgs : (∑ k ∈ Finset.range R, t ^ k) * (1 - t) = 1 - t ^ R := by
        have := geom_sum_mul t R
        linarith
      field_simp [h1t_pos.ne']
      linarith
    have htot := hlog.add hsum
    rwa [hgeom] at htot
  have hint_f' : IntervalIntegrable (fun t => -(t ^ R / (1 - t))) volume 0 x := by
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    have ht_abs : |t| ≤ ρ := ht_abs_of_mem t ht
    have h1t_pos : 0 < 1 - t := by linarith [(abs_le.mp ht_abs).2]
    exact (((continuousAt_id.pow R).div (continuousAt_const.sub continuousAt_id) h1t_pos.ne').neg).continuousWithinAt
  have hftc : ∫ t in (0 : ℝ)..x, -(t ^ R / (1 - t)) = f x - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint_f'
  have hfx_eq : Real.log (1 - x) - (-(∑ r ∈ Finset.Icc 1 R, x ^ r / (r : ℝ))) = f x := by
    dsimp only [f]; ring
  rw [hfx_eq, ← sub_zero (f x), ← hf_zero, ← hftc]
  -- Bound `|∫_0^x -(t^R / (1 - t)) dt| ≤ ∫_0^|x| t^R / (1 - ρ) dt = |x|^{R+1} / ((R + 1)(1 - ρ))`
  have hbound_int : |∫ t in (0 : ℝ)..x, -(t ^ R / (1 - t))| ≤
      |x| ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
    have hpt : ∀ t ∈ Set.uIoc 0 x, ‖-(t ^ R / (1 - t))‖ ≤ |t| ^ R / (1 - ρ) := by
      intro t ht
      have ht_abs : |t| ≤ ρ := ht_abs_of_mem t (Set.uIoc_subset_uIcc ht)
      have h1t_ge : 1 - ρ ≤ 1 - t := by linarith [(abs_le.mp ht_abs).2]
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos (lt_of_lt_of_le h1ρ_pos h1t_ge)]
      exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) R) h1ρ_pos h1t_ge
    have hval : |∫ t in (0 : ℝ)..x, |t| ^ R / (1 - ρ)| = |x| ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
      rw [intervalIntegral.integral_div]
      rcases le_total 0 x with hx0 | hx0
      · have heq : ∫ t in (0 : ℝ)..x, |t| ^ R = ∫ t in (0 : ℝ)..x, t ^ R :=
          intervalIntegral.integral_congr fun t ht => by
            rw [Set.uIcc_of_le hx0] at ht; rw [abs_of_nonneg ht.1]
        rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero R), sub_zero, abs_of_nonneg hx0,
          abs_of_nonneg (by positivity)]
        have hR1 : ((R : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hR1, h1ρ_pos.ne']
      · have hnx_nn : 0 ≤ -x := by linarith
        have heq : ∫ t in (0 : ℝ)..x, |t| ^ R = -(∫ t in (0 : ℝ)..(-x), t ^ R) := by
          rw [intervalIntegral.integral_symm x 0]
          have hsub : ∫ t in x..(0 : ℝ), |t| ^ R = ∫ t in (0 : ℝ)..(-x), t ^ R := by
            have hcomp := intervalIntegral.integral_comp_neg (f := fun t : ℝ => |t| ^ R) (a := x) (b := 0)
            simp only [neg_zero, abs_neg] at hcomp
            rw [hcomp]
            exact intervalIntegral.integral_congr fun t ht => by
              rw [Set.uIcc_of_le hnx_nn] at ht; rw [abs_of_nonneg ht.1]
          rw [hsub]
        rw [heq, integral_pow, zero_pow (Nat.succ_ne_zero R), sub_zero, neg_div, abs_neg,
          abs_of_nonpos hx0, abs_of_nonneg (by positivity)]
        have hR1 : ((R : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hR1, h1ρ_pos.ne']
    rcases le_total 0 x with hx0 | hx0
    · have hmono' := intervalIntegral.norm_integral_le_of_norm_le (μ := (volume : Measure ℝ))
        (a := 0) (b := x) hx0
        (Filter.Eventually.of_forall fun t ht => hpt t (by rwa [Set.uIoc_of_le hx0]))
        (((continuous_abs.pow R).div_const (1 - ρ)).intervalIntegrable 0 x)
      rw [Real.norm_eq_abs] at hmono'
      have hge0 : 0 ≤ ∫ t in (0 : ℝ)..x, |t| ^ R / (1 - ρ) :=
        intervalIntegral.integral_nonneg hx0 fun t _ => by positivity
      rw [← abs_of_nonneg hge0, hval] at hmono'
      exact hmono'
    · rw [intervalIntegral.integral_symm x 0, abs_neg]
      have hmono' := intervalIntegral.norm_integral_le_of_norm_le (μ := (volume : Measure ℝ))
        (a := x) (b := 0) hx0
        (Filter.Eventually.of_forall fun t ht => hpt t (by rw [Set.uIoc_of_ge hx0]; exact ht))
        (((continuous_abs.pow R).div_const (1 - ρ)).intervalIntegrable x 0)
      rw [Real.norm_eq_abs] at hmono'
      have hge0 : 0 ≤ ∫ t in x..(0 : ℝ), |t| ^ R / (1 - ρ) :=
        intervalIntegral.integral_nonneg hx0 fun t _ => by positivity
      have hsym : ∫ t in x..(0 : ℝ), |t| ^ R / (1 - ρ) = -(∫ t in (0 : ℝ)..x, |t| ^ R / (1 - ρ)) :=
        intervalIntegral.integral_symm 0 x
      rw [← abs_of_nonneg hge0, hsym, abs_neg, hval] at hmono'
      exact hmono'
  exact hbound_int.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg x) hx (R + 1))
    (by positivity))

/-- Exact log-determinant trace series for `1 - E` (`v1.tex:1041`):
for any symmetric `E : Matrix V V ℝ` (`hE : E.IsHermitian`) with spectral radius `≤ ρ < 1`,
`0 < (1 - E).det` and
`|Real.log (1 - E).det - (-∑_{r=1}^R Tr(E^r) / r)| ≤ |V| * ρ^{R+1} / ((R + 1)(1 - ρ))`. -/
public theorem log_det_one_sub_trace_series {V : Type*} [Fintype V] [DecidableEq V]
    (E : Matrix V V ℝ) (hE : E.IsHermitian) (ρ : ℝ) (hρ_lt : ρ < 1)
    (heig : ∀ i : V, |hE.eigenvalues i| ≤ ρ) (R : ℕ) :
    0 < (1 - E).det ∧
    |Real.log (1 - E).det - (-(∑ r ∈ Finset.Icc 1 R, (E ^ r).trace / (r : ℝ)))| ≤
      (Fintype.card V : ℝ) * ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
  let U : Matrix V V ℝ := (hE.eigenvectorUnitary : Matrix V V ℝ)
  let lam : V → ℝ := hE.eigenvalues
  have hU_mul : U * star U = 1 := by simp [U]
  have hstar_U_mul : star U * U = 1 := by simp [U]
  have hspec : E = U * Matrix.diagonal lam * star U := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hE.spectral_theorem
  have h1mE : 1 - E = U * Matrix.diagonal (fun i => 1 - lam i) * star U := by
    have hsub_d : Matrix.diagonal (fun i : V => 1 - lam i) =
        (1 : Matrix V V ℝ) - Matrix.diagonal lam := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsub_d, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul, ← hspec]
  have hdet_eq : (1 - E).det = ∏ i : V, (1 - lam i) := by
    rw [h1mE, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
      ← Matrix.det_mul, hstar_U_mul, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have h1mlam_pos : ∀ i : V, 0 < 1 - lam i := fun i => by
    have := (abs_le.mp (heig i)).2; linarith
  have hdet_pos : 0 < (1 - E).det := by
    rw [hdet_eq]; exact Finset.prod_pos fun i _ => h1mlam_pos i
  -- `Tr(E ^ r) = ∑ i, (lam i) ^ r` for every `r : ℕ`
  have hpow_spec : ∀ r : ℕ, E ^ r = U * Matrix.diagonal (fun i => (lam i) ^ r) * star U := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero]
      have : Matrix.diagonal (fun _ : V => (1 : ℝ)) = 1 := Matrix.diagonal_one
      rw [this, Matrix.mul_one, hU_mul]
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc (U * Matrix.diagonal (fun i => lam i ^ k) * star U) *
              (U * Matrix.diagonal lam * star U)
          = U * Matrix.diagonal (fun i => lam i ^ k) * (star U * U) *
              Matrix.diagonal lam * star U := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i => lam i ^ k) *
              Matrix.diagonal lam) * star U := by
            rw [hstar_U_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => lam i ^ (k + 1)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            simp_rw [pow_succ]
  have htr_pow : ∀ r : ℕ, (E ^ r).trace = ∑ i : V, (lam i) ^ r := by
    intro r
    rw [hpow_spec r, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hstar_U_mul, Matrix.one_mul,
      Matrix.trace_diagonal]
  refine ⟨hdet_pos, ?_⟩
  rw [hdet_eq, Real.log_prod (fun i _ => (h1mlam_pos i).ne')]
  have hsum_tr : -(∑ r ∈ Finset.Icc 1 R, (E ^ r).trace / (r : ℝ)) =
      ∑ i : V, -(∑ r ∈ Finset.Icc 1 R, (lam i) ^ r / (r : ℝ)) := by
    simp_rw [htr_pow, Finset.sum_div]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  rw [hsum_tr, ← Finset.sum_sub_distrib]
  calc |∑ i : V, (Real.log (1 - lam i) -
          -(∑ r ∈ Finset.Icc 1 R, (lam i) ^ r / (r : ℝ)))|
      ≤ ∑ i : V, |Real.log (1 - lam i) -
          -(∑ r ∈ Finset.Icc 1 R, (lam i) ^ r / (r : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : V, ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) :=
        Finset.sum_le_sum fun i _ => log_one_sub_taylor_bound R ρ (lam i) hρ_lt (heig i)
    _ = (Fintype.card V : ℝ) * ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Exact log-determinant trace series for `1 + E` (`v1.tex:1041`, `E = A C_s - I`):
`|Real.log (1 + E).det - ∑_{r=1}^R (-1)^{r+1} Tr(E^r) / r| ≤ |V| * ρ^{R+1} / ((R + 1)(1 - ρ))`. -/
public theorem log_det_one_add_trace_series {V : Type*} [Fintype V] [DecidableEq V]
    (E : Matrix V V ℝ) (hE : E.IsHermitian) (ρ : ℝ) (hρ_lt : ρ < 1)
    (heig : ∀ i : V, |hE.eigenvalues i| ≤ ρ) (R : ℕ) :
    0 < (1 + E).det ∧
    |Real.log (1 + E).det -
        (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E ^ r).trace / (r : ℝ))| ≤
      (Fintype.card V : ℝ) * ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
  have hnegE : (-E).IsHermitian := hE.neg
  -- Relate eigenvalues of `-E` to `E`: `|λ(-E)| ≤ ρ` via quadratic form `|⟨v, (-E) v⟩| ≤ ρ ‖v‖²`
  have hneg_eig : ∀ i : V, |hnegE.eigenvalues i| ≤ ρ := by
    intro i
    let v : V → ℝ := hnegE.eigenvectorBasis i
    have hv_norm : ∑ x : V, v x ^ 2 = 1 := by
      have h1 := hnegE.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : V, ‖v x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hEv_eq : hnegE.eigenvalues i = -dotProduct v (E *ᵥ v) := by
      have hev := hnegE.eigenvalues_eq i
      simp only [RCLike.re_to_real, star_trivial, Matrix.neg_mulVec, dotProduct_neg] at hev
      exact hev
    -- Bound `|dotProduct v (E *ᵥ v)| ≤ ρ * ∑ v² = ρ` using `hE.spectral_theorem`
    let U : Matrix V V ℝ := (hE.eigenvectorUnitary : Matrix V V ℝ)
    let lam : V → ℝ := hE.eigenvalues
    have hspec : E = U * Matrix.diagonal lam * star U := by
      simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hE.spectral_theorem
    have hstarU : star U = Uᵀ := rfl
    let w : V → ℝ := Uᵀ *ᵥ v
    have hw_norm : ∑ x : V, w x ^ 2 = ∑ x : V, v x ^ 2 := by
      have hUU : U * Uᵀ = 1 := by
        have := Unitary.coe_mul_star_self hE.eigenvectorUnitary
        simpa [U, hstarU] using this
      have hdot : dotProduct w w = dotProduct v v := by
        dsimp only [w]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
          hUU, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot
    have hdotE : dotProduct v (E *ᵥ v) = ∑ j : V, lam j * w j ^ 2 := by
      rw [hspec, hstarU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      change dotProduct w (Matrix.diagonal lam *ᵥ w) = _
      unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_diagonal]; ring
    rw [hEv_eq, abs_neg, hdotE]
    calc |∑ j : V, lam j * w j ^ 2|
        ≤ ∑ j : V, |lam j * w j ^ 2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : V, |lam j| * w j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg (w j))]
      _ ≤ ∑ j : V, ρ * w j ^ 2 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (heig j) (sq_nonneg _)
      _ = ρ := by rw [← Finset.mul_sum, hw_norm, hv_norm, mul_one]
  have hmain := log_det_one_sub_trace_series (-E) hnegE ρ hρ_lt hneg_eig R
  have h1pE : (1 : Matrix V V ℝ) - (-E) = 1 + E := sub_neg_eq_add 1 E
  rw [h1pE] at hmain
  refine ⟨hmain.1, ?_⟩
  have hneg_pow : ∀ n : ℕ, (-E) ^ n = ((-1 : ℝ) ^ n) • E ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, Matrix.smul_mul, Matrix.mul_neg, smul_neg, ← neg_smul,
        neg_eq_neg_one_mul, mul_comm (-1 : ℝ) ((-1 : ℝ) ^ k), ← pow_succ, ← pow_succ]
  have hsum_eq : -(∑ r ∈ Finset.Icc 1 R, ((-E) ^ r).trace / (r : ℝ)) =
      ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E ^ r).trace / (r : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hneg_pow r, Matrix.trace_smul, smul_eq_mul, pow_succ]
    ring
  have hmain2 := hmain.2
  rwa [hsum_eq] at hmain2

/-- Non-Hermitian log-determinant trace series for `E = A * C_s - 1` via symmetric similarity
`H = S * C_s * S - 1` (`S = A^{1/2}`, `E * S = S * H`, `v1.tex:1041`):
for ANY symmetric positive-definite `A` and symmetric `C_s` whose (generally non-Hermitian!)
error `E = A * C_s - 1` obeys the small absolute row-sum bound `∀ x, ∑ y, |E x y| ≤ ρ < 1`:
1. `0 < (1 + E).det`, and
2. `|Real.log (1 + E).det - ∑ r ∈ Finset.Icc 1 R, (-1)^(r+1) * Tr(E^r) / r| ≤ |V| * ρ^{R+1} / ((R + 1)(1 - ρ))`
(NO Hermitian assumption on `E`, and NO norm bound on `S = A^{1/2}` needed!). -/
public theorem log_det_one_add_nonhermitian_of_pd_factor {V : Type*} [Fintype V] [DecidableEq V]
    (A C_s : Matrix V V ℝ) (hA : A.IsHermitian) (hCs : C_s.IsHermitian)
    (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : V → ℝ, c_min * (∑ z : V, v z ^ 2) ≤ dotProduct v (A *ᵥ v))
    (ρ : ℝ) (hρ_lt : ρ < 1)
    (hrow : ∀ x : V, ∑ y : V, |(A * C_s - 1) x y| ≤ ρ) (R : ℕ) :
    let E := A * C_s - 1
    0 < (1 + E).det ∧
    |Real.log (1 + E).det -
        (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E ^ r).trace / (r : ℝ))| ≤
      (Fintype.card V : ℝ) * ρ ^ (R + 1) / (((R : ℝ) + 1) * (1 - ρ)) := by
  intro E
  -- Construct exact symmetric positive-definite square root `S` of `A` (`S * S = A`, `S.det > 0`)
  let U : Matrix V V ℝ := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let lamA : V → ℝ := hA.eigenvalues
  have hspecA : A = U * Matrix.diagonal lamA * star U := by
    simpa [U, lamA, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hstarU : star U = Uᵀ := rfl
  have hUU : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    simpa [U, hstarU] using this
  have hUTU : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, hstarU] using this
  have hlamA_pos : ∀ i : V, 0 < lamA i := by
    intro i
    let v : V → ℝ := hA.eigenvectorBasis i
    have hv_norm : ∑ z : V, v z ^ 2 = 1 := by
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ z : V, ‖v z‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun z _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have hev : lamA i = dotProduct v (A *ᵥ v) := by
      have := hA.eigenvalues_eq i
      simpa [lamA, RCLike.re_to_real, star_trivial] using this
    have h1 := hlo v
    rw [hv_norm, mul_one] at h1
    linarith
  let sA : V → ℝ := fun i => Real.sqrt (lamA i)
  let S : Matrix V V ℝ := U * Matrix.diagonal sA * Uᵀ
  have hS_symm : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hS_sq : S * S = A := by
    dsimp only [S]
    have hd : Matrix.diagonal sA * Matrix.diagonal sA = Matrix.diagonal lamA := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hlamA_pos i).le
    calc (U * Matrix.diagonal sA * Uᵀ) * (U * Matrix.diagonal sA * Uᵀ)
        = U * Matrix.diagonal sA * (Uᵀ * U) * Matrix.diagonal sA * Uᵀ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sA * Matrix.diagonal sA) * Uᵀ := by
          rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal lamA * Uᵀ := by rw [hd]
      _ = A := by rw [hspecA, hstarU]
  let Sinv : Matrix V V ℝ := U * Matrix.diagonal (fun i => (sA i)⁻¹) * Uᵀ
  have hSSinv : S * Sinv = 1 := by
    dsimp only [S, Sinv]
    have hd : Matrix.diagonal sA * Matrix.diagonal (fun i => (sA i)⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlamA_pos i)).ne'
    calc (U * Matrix.diagonal sA * Uᵀ) * (U * Matrix.diagonal (fun i => (sA i)⁻¹) * Uᵀ)
        = U * Matrix.diagonal sA * (Uᵀ * U) * Matrix.diagonal (fun i => (sA i)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal sA * Matrix.diagonal (fun i => (sA i)⁻¹)) * Uᵀ := by
          rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd, Matrix.mul_one, hUU]
  have hSinvS : Sinv * S = 1 := by
    dsimp only [S, Sinv]
    have hd : Matrix.diagonal (fun i => (sA i)⁻¹) * Matrix.diagonal sA = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlamA_pos i)).ne'
    calc (U * Matrix.diagonal (fun i => (sA i)⁻¹) * Uᵀ) * (U * Matrix.diagonal sA * Uᵀ)
        = U * Matrix.diagonal (fun i => (sA i)⁻¹) * (Uᵀ * U) * Matrix.diagonal sA * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (sA i)⁻¹) * Matrix.diagonal sA) * Uᵀ := by
          rw [hUTU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hd, Matrix.mul_one, hUU]
  -- Define Hermitian `H := S * C_s * S - 1` with `E * S = S * H`
  let H : Matrix V V ℝ := S * C_s * S - 1
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hgen : ∀ X Y : Matrix V V ℝ, Xᵀ = X → Yᵀ = Y → (X * Y * X - 1)ᵀ = X * Y * X - 1 := by
      intro X Y hX hY
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_mul,
        hX, hY, Matrix.mul_assoc]
    exact hgen S C_s hS_symm (isHermitian_transpose_eq C_s hCs)
  have hES_eq_SH : E * S = S * H := by
    dsimp only [E, H]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ← hS_sq]
    simp only [Matrix.mul_assoc]
  have hE_conj : E = S * H * Sinv := by
    calc E = E * 1 := (Matrix.mul_one _).symm
      _ = E * (S * Sinv) := by rw [hSSinv]
      _ = (E * S) * Sinv := (Matrix.mul_assoc _ _ _).symm
      _ = S * H * Sinv := by rw [hES_eq_SH]
  -- Eigenvalue bound `|λ(H)| ≤ ρ` via max coordinate of `w = S *ᵥ v ≠ 0` and `E *ᵥ w = λ • w`
  have hHeig : ∀ i : V, |hH_herm.eigenvalues i| ≤ ρ := by
    intro i
    let v : V → ℝ := hH_herm.eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro hz
      have h1 := hH_herm.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have h0 : ∑ z : V, ‖v z‖ ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun z _ => ?_
        have hzv : v z = 0 := congrFun hz z
        simp [hzv]
      rw [h0, Real.sqrt_zero] at h1
      norm_num at h1
    let w : V → ℝ := S *ᵥ v
    have hw_ne : w ≠ 0 := by
      intro h0
      apply hv_ne
      calc v = 1 *ᵥ v := (Matrix.one_mulVec v).symm
        _ = (Sinv * S) *ᵥ v := by rw [hSinvS]
        _ = Sinv *ᵥ w := by rw [Matrix.mulVec_mulVec]
        _ = Sinv *ᵥ 0 := by rw [h0]
        _ = 0 := Matrix.mulVec_zero Sinv
    have hV_ne : (Finset.univ : Finset V).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hw_ne; ext z; exact (Finset.notMem_empty z (hempty ▸ Finset.mem_univ z)).elim
    obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image Finset.univ (fun z : V => |w z|) hV_ne
    have hw_x₀_pos : 0 < |w x₀| := by
      by_contra hle
      push Not at hle
      have h0 : |w x₀| = 0 := le_antisymm hle (abs_nonneg _)
      apply hw_ne; ext z
      have hz := hx₀_max z (Finset.mem_univ z)
      exact abs_eq_zero.mp (le_antisymm (hz.trans h0.le) (abs_nonneg _))
    have hHv : H *ᵥ v = (hH_herm.eigenvalues i) • v := by
      have := hH_herm.mulVec_eigenvectorBasis i
      simpa [v, RCLike.ofReal_real_eq_id] using this
    have hEw : E *ᵥ w = (hH_herm.eigenvalues i) • w := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, hES_eq_SH, ← Matrix.mulVec_mulVec, hHv, Matrix.mulVec_smul]
    have hcoord : (hH_herm.eigenvalues i) * w x₀ = ∑ y : V, E x₀ y * w y := by
      have h1 := congrFun hEw x₀
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h1.symm
    have habs_le : |hH_herm.eigenvalues i| * |w x₀| ≤ ρ * |w x₀| := by
      rw [← abs_mul, hcoord]
      calc |∑ y : V, E x₀ y * w y|
          ≤ ∑ y : V, |E x₀ y * w y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : V, |E x₀ y| * |w y| := Finset.sum_congr rfl fun y _ => abs_mul _ _
        _ ≤ ∑ y : V, |E x₀ y| * |w x₀| :=
            Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hx₀_max y (Finset.mem_univ y)) (abs_nonneg _)
        _ = (∑ y : V, |E x₀ y|) * |w x₀| := (Finset.sum_mul _ _ _).symm
        _ ≤ ρ * |w x₀| := mul_le_mul_of_nonneg_right (hrow x₀) hw_x₀_pos.le
    exact le_of_mul_le_mul_right habs_le hw_x₀_pos
  -- Transfer determinant and power traces from `H` to `E` by similarity `E = S * H * Sinv`
  have h1pE_eq : (1 : Matrix V V ℝ) + E = S * (1 + H) * Sinv := by
    rw [hE_conj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hSSinv]
  have hdet_eq : (1 + E).det = (1 + H).det := by
    have hdetS : S.det * Sinv.det = 1 := by rw [← Matrix.det_mul, hSSinv, Matrix.det_one]
    rw [h1pE_eq, Matrix.det_mul, Matrix.det_mul]
    calc S.det * (1 + H).det * Sinv.det = (S.det * Sinv.det) * (1 + H).det := by ring
      _ = (1 + H).det := by rw [hdetS, one_mul]
  have hpow_conj : ∀ r : ℕ, E ^ r = S * H ^ r * Sinv := by
    intro r
    induction r with
    | zero => simp [hSSinv]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, hE_conj]
      calc S * H ^ k * Sinv * (S * H * Sinv)
          = S * H ^ k * (Sinv * S) * H * Sinv := by simp only [Matrix.mul_assoc]
        _ = S * (H ^ k * H) * Sinv := by rw [hSinvS, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr_eq : ∀ r : ℕ, (E ^ r).trace = (H ^ r).trace := by
    intro r
    rw [hpow_conj r, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hSinvS, Matrix.one_mul]
  have hmain := log_det_one_add_trace_series H hH_herm ρ hρ_lt hHeig R
  rw [← hdet_eq] at hmain
  have hsum_eq :
      (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E ^ r).trace / (r : ℝ)) =
      ∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (H ^ r).trace / (r : ℝ) :=
    Finset.sum_congr rfl fun r _ => by rw [htr_eq r]
  rw [hsum_eq]
  exact hmain

/-- Block-diagonal `d`-copy tensoring `M ⊗ I_d` on `V × Fin d` (`v1.tex:1046–1048`). -/
def tensorIdMat {V : Type*} [DecidableEq V] (M : Matrix V V ℝ) (d : ℕ) :
    Matrix (V × Fin d) (V × Fin d) ℝ :=
  fun p q => if p.2 = q.2 then M p.1 q.1 else 0

/-- Exact determinant and `-d/2` log-determinant multiplicity under tensoring with `I_d`
(`v1.tex:1046–1048`). -/
public theorem tensor_Id_det_and_log_det {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (d : ℕ) :
    (tensorIdMat M d).det = M.det ^ d ∧
    -(1 / 2 : ℝ) * Real.log (tensorIdMat M d).det = -((d : ℝ) / 2) * Real.log M.det := by
  have hdet : (tensorIdMat M d).det = M.det ^ d := by
    have hbd : tensorIdMat M d = Matrix.blockDiagonal (fun _ : Fin d => M) := by
      ext ⟨x, a⟩ ⟨y, b⟩
      simp [tensorIdMat, Matrix.blockDiagonal_apply]
    rw [hbd, Matrix.det_blockDiagonal]
    simp
  refine ⟨hdet, ?_⟩
  rw [hdet, Real.log_pow]
  ring

/-! ### 3. Unnormalized Gaussian Normalization & Finite-Dimensional Transport / IBP Score (`SharpO4 (5.28)`) -/

/-- Unnormalized centered Gaussian density `exp(-(1/2) ⟨x, Q x⟩)` on `Fin N → ℝ`. -/
noncomputable def gaussDensity {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * dotProduct x (Q *ᵥ x))

/-- Unnormalized centered Gaussian partition function `Z(Q) = ∫_{ℝ^N} exp(-(1/2) ⟨x, Q x⟩) dx`. -/
noncomputable def gaussZ {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, gaussDensity Q x

private lemma integral_pi_prod_real {N : ℕ} (f : Fin N → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i)) :
    ∫ x : Fin N → ℝ, (∏ i : Fin N, f i (x i)) = ∏ i : Fin N, ∫ t : ℝ, f i t := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    simp [Measure.real, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hrew : ∀ x : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), f i (x i)) =
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (e x) := by
      intro x
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
      rfl
    simp_rw [hrew]
    rw [hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))]
    rw [MeasureTheory.integral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)),
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Exact unnormalized Gaussian partition function formula (`v1.tex:1046–1048`, `SharpO4 (5.28)`):
for every symmetric positive-definite precision `Q : Matrix (Fin N) (Fin N) ℝ`,
`0 < gaussZ Q` and `gaussZ Q = (2 * Real.pi) ^ ((N : ℝ) / 2) / Real.sqrt Q.det`. -/
public theorem gaussZ_exact_formula {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v)) :
    0 < Q.det ∧ 0 < gaussZ Q ∧
    gaussZ Q = (2 * Real.pi) ^ ((N : ℝ) / 2) / Real.sqrt Q.det := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lamQ : Fin N → ℝ := hQ.eigenvalues
  have hspec : Q = U * Matrix.diagonal lamQ * star U := by
    simpa [U, lamQ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hQ.spectral_theorem
  have hstarU : star U = Uᵀ := rfl
  have hU_mul : U * Uᵀ = 1 := by
    have := Unitary.coe_mul_star_self hQ.eigenvectorUnitary
    simpa [U, hstarU] using this
  have hUT_mul : Uᵀ * U = 1 := by
    have := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
    simpa [U, hstarU] using this
  -- Every eigenvalue is `≥ c_min > 0`
  have heig_pos : ∀ i : Fin N, 0 < lamQ i := by
    intro i
    let v : Fin N → ℝ := hQ.eigenvectorBasis i
    have hv_norm : ∑ x : Fin N, v x ^ 2 = 1 := by
      have h1 := hQ.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin N, ‖v x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun x _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have heq : lamQ i = dotProduct v (Q *ᵥ v) := by
      have := hQ.eigenvalues_eq i
      simpa [lamQ, RCLike.re_to_real, star_trivial] using this
    have hlo_v := hlo v
    rw [hv_norm, mul_one] at hlo_v
    linarith
  have hdet_eq : Q.det = ∏ i : Fin N, lamQ i := by
    simpa [lamQ] using hQ.det_eq_prod_eigenvalues
  have hdet_pos : 0 < Q.det := by
    rw [hdet_eq]; exact Finset.prod_pos fun i _ => heig_pos i
  -- Orthogonal change of variables `x = U *ᵥ y` preserves Lebesgue measure (`|det U| = 1`)
  let L : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      left_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hUT_mul, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] }
  let eL : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet_U_abs : |LinearMap.det L.symm.toLinearMap| = 1 := by
    have hdetL : LinearMap.det L.symm.toLinearMap = Uᵀ.det := by
      change LinearMap.det (Matrix.mulVecLin Uᵀ) = Uᵀ.det
      exact LinearMap.det_toLin' Uᵀ
    rw [hdetL, Matrix.det_transpose]
    have hsq : U.det ^ 2 = 1 := by
      have h1 : U.det * U.det = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
      rw [sq, h1, ← Matrix.det_mul, hU_mul, Matrix.det_one]
    have habs_sq : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
    nlinarith [abs_nonneg U.det]
  have hmp_L : MeasurePreserving eL volume volume := by
    refine ⟨eL.measurable, ?_⟩
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply eL.measurable hs]
    have hpre : (eL ⁻¹' s : Set (Fin N → ℝ)) = (L ⁻¹' s : Set (Fin N → ℝ)) := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume L s]
    have hdet_inv : ENNReal.ofReal |LinearMap.det L.symm.toLinearMap| = 1 := by
      rw [hdet_U_abs, ENNReal.ofReal_one]
    rw [hdet_inv, one_mul]
  -- Rewrite `gaussZ Q` via `eL` into a product of 1D Gaussians
  have hZ_eq : gaussZ Q = (2 * Real.pi) ^ ((N : ℝ) / 2) / Real.sqrt Q.det := by
    unfold gaussZ gaussDensity
    rw [← hmp_L.integral_comp' (g := fun x => Real.exp (-(1 / 2 : ℝ) * dotProduct x (Q *ᵥ x)))]
    have hquad_L : ∀ y : Fin N → ℝ,
        Real.exp (-(1 / 2 : ℝ) * dotProduct (eL y) (Q *ᵥ eL y)) =
          ∏ i : Fin N, Real.exp (-(lamQ i / 2) * y i ^ 2) := by
      intro y
      have heLy : eL y = U *ᵥ y := rfl
      have hdot : dotProduct (eL y) (Q *ᵥ eL y) = ∑ i : Fin N, lamQ i * y i ^ 2 := by
        rw [heLy, hspec, hstarU, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec y Uᵀ U, hUT_mul, Matrix.one_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
          hUT_mul, Matrix.one_mulVec]
        unfold dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mulVec_diagonal]; ring
      rw [hdot, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by congr 1; ring
    simp_rw [hquad_L]
    have hint_1d : ∀ i : Fin N, Integrable (fun t : ℝ => Real.exp (-(lamQ i / 2) * t ^ 2)) :=
      fun i => integrable_exp_neg_mul_sq (by linarith [heig_pos i])
    rw [integral_pi_prod_real _ hint_1d]
    have h1d_val : ∀ i : Fin N,
        ∫ t : ℝ, Real.exp (-(lamQ i / 2) * t ^ 2) =
          Real.sqrt (2 * Real.pi) / Real.sqrt (lamQ i) := by
      intro i
      rw [integral_gaussian (lamQ i / 2)]
      have hdiv : Real.pi / (lamQ i / 2) = (2 * Real.pi) / lamQ i := by
        field_simp [(heig_pos i).ne']
      rw [hdiv, Real.sqrt_div (by positivity)]
    simp_rw [h1d_val, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnum : Real.sqrt (2 * Real.pi) ^ N = (2 * Real.pi) ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hden : ∏ i : Fin N, Real.sqrt (lamQ i) = Real.sqrt Q.det := by
      rw [hdet_eq, Real.sqrt_prod _ (fun i _ => (heig_pos i).le)]
    rw [hnum, hden]
  have hZ_pos : 0 < gaussZ Q := by rw [hZ_eq]; positivity
  exact ⟨hdet_pos, hZ_pos, hZ_eq⟩

/-- Exact finite-dimensional Gaussian integration by parts / transport score identity
(`SharpO4 (5.28)`, p. 48): for symmetric `Q : Matrix (Fin N) (Fin N) ℝ`, vector field `v`,
scalar test `F`, and coordinate partial derivatives `dv, dF` satisfying 1D `HasDerivAt` along
each coordinate with vanishing boundary values at `±∞` and joint integrability:
`∫ ((∑ i, dv i x) * F x + ∑ i, v x i * dF i x) * gaussDensity Q x dx = ∫ (⟨Q x, v x⟩ * F x) * gaussDensity Q x dx`. -/
public theorem gaussian_transport_ibp_identity {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    (v : (Fin N → ℝ) → (Fin N → ℝ)) (dv : Fin N → (Fin N → ℝ) → ℝ)
    (F : (Fin N → ℝ) → ℝ) (dF : Fin N → (Fin N → ℝ) → ℝ)
    (hderiv_v : ∀ (i : Fin N) (x : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => v (Function.update x i t) i) (dv i x) (x i))
    (hderiv_F : ∀ (i : Fin N) (x : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => F (Function.update x i t)) (dF i x) (x i))
    (htop : ∀ (i : Fin N) (x : Fin N → ℝ),
      Tendsto (fun t : ℝ => v (Function.update x i t) i * F (Function.update x i t) *
        gaussDensity Q (Function.update x i t)) atTop (𝓝 0))
    (hbot : ∀ (i : Fin N) (x : Fin N → ℝ),
      Tendsto (fun t : ℝ => v (Function.update x i t) i * F (Function.update x i t) *
        gaussDensity Q (Function.update x i t)) atBot (𝓝 0))
    (hint_div : ∀ i : Fin N, Integrable (fun x => dv i x * F x * gaussDensity Q x))
    (hint_grad : ∀ i : Fin N, Integrable (fun x => v x i * dF i x * gaussDensity Q x))
    (hint_score : ∀ i : Fin N, Integrable (fun x => (Q *ᵥ x) i * v x i * F x * gaussDensity Q x)) :
    ∫ x : Fin N → ℝ, ((∑ i : Fin N, dv i x) * F x + ∑ i : Fin N, v x i * dF i x) * gaussDensity Q x =
      ∫ x : Fin N → ℝ, (dotProduct (Q *ᵥ x) (v x) * F x) * gaussDensity Q x := by
  have hQ_symm : ∀ a b : Fin N, Q a b = Q b a := by
    have hT : Qᵀ = Q := isHermitian_transpose_eq Q hQ
    exact fun a b => congrFun (congrFun hT b) a
  -- Coordinate derivative of `gaussDensity Q (update x i t)` at `t = x i`
  have hderiv_gauss : ∀ (i : Fin N) (x : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => gaussDensity Q (Function.update x i t))
        (-(Q *ᵥ x) i * gaussDensity Q x) (x i) := by
    intro i x
    -- Expand `dotProduct (update x i t) (Q *ᵥ update x i t)` as a quadratic polynomial in `t`
    have hquad_poly : ∀ t : ℝ,
        dotProduct (Function.update x i t) (Q *ᵥ Function.update x i t) =
          Q i i * t ^ 2 +
          2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j) * t +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * Q a b * x b := by
      intro t
      have hexp0 : dotProduct (Function.update x i t) (Q *ᵥ Function.update x i t) =
          ∑ a : Fin N, Function.update x i t a * ∑ b : Fin N, Q a b * Function.update x i t b := by
        simp only [dotProduct, Matrix.mulVec]
      rw [hexp0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hterm_i : Function.update x i t i * ∑ b : Fin N, Q i b * Function.update x i t b =
          Q i i * t ^ 2 + (∑ j ∈ Finset.univ.erase i, Q i j * x j) * t := by
        rw [Function.update_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
        have hsum_er : ∑ j ∈ Finset.univ.erase i, Q i j * Function.update x i t j =
            ∑ j ∈ Finset.univ.erase i, Q i j * x j :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsum_er]; ring
      have hterm_rest : ∑ a ∈ Finset.univ.erase i,
            Function.update x i t a * ∑ b : Fin N, Q a b * Function.update x i t b =
          (∑ j ∈ Finset.univ.erase i, Q i j * x j) * t +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * Q a b * x b := by
        have hpt : ∀ a ∈ Finset.univ.erase i,
            Function.update x i t a * ∑ b : Fin N, Q a b * Function.update x i t b =
              (Q i a * x a) * t + ∑ b ∈ Finset.univ.erase i, x a * Q a b * x b := by
          intro a ha
          have hai : a ≠ i := Finset.ne_of_mem_erase ha
          rw [Function.update_of_ne hai, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Function.update_self, mul_add, Finset.mul_sum]
          congr 1
          · rw [hQ_symm a i]; ring
          · refine Finset.sum_congr rfl fun b hb => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hterm_i, hterm_rest]; ring
    have hderiv_q : HasDerivAt
        (fun t : ℝ => -(1 / 2 : ℝ) * dotProduct (Function.update x i t) (Q *ᵥ Function.update x i t))
        (-(Q *ᵥ x) i) (x i) := by
      simp_rw [hquad_poly]
      have h1 : HasDerivAt (fun t : ℝ => Q i i * t ^ 2 +
          2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j) * t +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * Q a b * x b)
          (2 * Q i i * x i + 2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j)) (x i) := by
        have ha : HasDerivAt (fun t : ℝ => Q i i * t ^ 2) (Q i i * (2 * x i ^ 1)) (x i) :=
          (hasDerivAt_pow 2 (x i)).const_mul (Q i i)
        have hb : HasDerivAt (fun t : ℝ => 2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j) * t)
            (2 * (∑ j ∈ Finset.univ.erase i, Q i j * x j) * 1) (x i) :=
          (hasDerivAt_id (x i)).const_mul _
        have hc := hasDerivAt_const (x i)
          (∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, x a * Q a b * x b)
        convert (ha.add hb).add hc using 1; ring
      have h2 := h1.const_mul (-(1 / 2 : ℝ))
      have hQx : (Q *ᵥ x) i = Q i i * x i + ∑ j ∈ Finset.univ.erase i, Q i j * x j := by
        unfold Matrix.mulVec dotProduct
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      convert h2 using 1; rw [hQx]; ring
    have hexp := hderiv_q.exp
    have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
    unfold gaussDensity
    convert hexp using 1
    rw [hupd]; ring
  -- Coordinatewise IBP identity for each `i : Fin N`
  have hcoord : ∀ i : Fin N,
      ∫ x : Fin N → ℝ, (dv i x * F x + v x i * dF i x - (Q *ᵥ x) i * v x i * F x) * gaussDensity Q x = 0 := by
    intro i
    let g : (Fin N → ℝ) → ℝ := fun x =>
      (dv i x * F x + v x i * dF i x - (Q *ᵥ x) i * v x i * F x) * gaussDensity Q x
    have hg_int : Integrable g := by
      have heq : g = fun x => dv i x * F x * gaussDensity Q x +
          v x i * dF i x * gaussDensity Q x - (Q *ᵥ x) i * v x i * F x * gaussDensity Q x := by
        funext x; dsimp only [g]; ring
      rw [heq]
      exact ((hint_div i).add (hint_grad i)).sub (hint_score i)
    -- Split off coordinate `i` via `volume_preserving_piFinSuccAbove`
    cases N with
    | zero => exact Fin.elim0 i
    | succ m =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
      have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i
      have hg_prod_int : Integrable (fun p : ℝ × (Fin m → ℝ) => g (e.symm p))
          ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
        hmp.symm.integrable_comp_of_integrable hg_int
      rw [← hmp.symm.integral_comp' (g := g), MeasureTheory.integral_prod_symm _ hg_prod_int]
      have hae_int : ∀ᵐ y : Fin m → ℝ ∂volume,
          Integrable (fun t : ℝ => g (e.symm (t, y))) volume :=
        hg_prod_int.prod_left_ae
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      filter_upwards [hae_int] with y hy_int
      let x₀ : Fin (m + 1) → ℝ := e.symm (0, y)
      have hupd_eq : ∀ t : ℝ, e.symm (t, y) = Function.update x₀ i t := by
        intro t
        funext j
        refine Fin.succAboveCases i ?_ ?_ j
        · simp [e, x₀, MeasurableEquiv.piFinSuccAbove_symm_apply]
        · intro k
          have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
          simp [e, x₀, hne, MeasurableEquiv.piFinSuccAbove_symm_apply, Function.update_of_ne]
      let h : ℝ → ℝ := fun t => v (Function.update x₀ i t) i * F (Function.update x₀ i t) *
        gaussDensity Q (Function.update x₀ i t)
      have hh_deriv : ∀ t : ℝ, HasDerivAt h (g (e.symm (t, y))) t := by
        intro t
        have hv_t := hderiv_v i (Function.update x₀ i t)
        have hF_t := hderiv_F i (Function.update x₀ i t)
        have hG_t := hderiv_gauss i (Function.update x₀ i t)
        simp only [Function.update_idem, Function.update_self] at hv_t hF_t hG_t
        have hprod := (hv_t.fun_mul hF_t).fun_mul hG_t
        rw [hupd_eq t]
        convert hprod using 1
        dsimp only [g]; ring
      have hzero := MeasureTheory.integral_of_hasDerivAt_of_tendsto hh_deriv hy_int
        (hbot i x₀) (htop i x₀)
      simpa using hzero
  -- Sum the `N` coordinatewise IBP identities
  have hsum0 : ∫ x : Fin N → ℝ,
      ∑ i : Fin N, (dv i x * F x + v x i * dF i x - (Q *ᵥ x) i * v x i * F x) * gaussDensity Q x = 0 := by
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun i _ => hcoord i
    · intro i _
      have heq : (fun x => (dv i x * F x + v x i * dF i x - (Q *ᵥ x) i * v x i * F x) * gaussDensity Q x) =
          fun x => dv i x * F x * gaussDensity Q x + v x i * dF i x * gaussDensity Q x -
            (Q *ᵥ x) i * v x i * F x * gaussDensity Q x := funext fun x => by ring
      rw [heq]; exact ((hint_div i).add (hint_grad i)).sub (hint_score i)
  have hsplit_all :
      (fun x : Fin N → ℝ =>
        ∑ i : Fin N, (dv i x * F x + v x i * dF i x - (Q *ᵥ x) i * v x i * F x) * gaussDensity Q x) =
      fun x : Fin N → ℝ =>
        ((∑ i : Fin N, dv i x) * F x + ∑ i : Fin N, v x i * dF i x) * gaussDensity Q x -
        (dotProduct (Q *ᵥ x) (v x) * F x) * gaussDensity Q x := by
    funext x
    unfold dotProduct
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
  have hint_L : Integrable (fun x : Fin N → ℝ =>
      ((∑ i : Fin N, dv i x) * F x + ∑ i : Fin N, v x i * dF i x) * gaussDensity Q x) := by
    have heq : (fun x : Fin N → ℝ =>
        ((∑ i : Fin N, dv i x) * F x + ∑ i : Fin N, v x i * dF i x) * gaussDensity Q x) =
        fun x => (∑ i : Fin N, dv i x * F x * gaussDensity Q x) +
          (∑ i : Fin N, v x i * dF i x * gaussDensity Q x) := by
      funext x; simp_rw [add_mul, Finset.sum_mul]
    rw [heq]
    exact (integrable_finsetSum _ fun i _ => hint_div i).add
      (integrable_finsetSum _ fun i _ => hint_grad i)
  have hint_R : Integrable (fun x : Fin N → ℝ =>
      (dotProduct (Q *ᵥ x) (v x) * F x) * gaussDensity Q x) := by
    have heq : (fun x : Fin N → ℝ => (dotProduct (Q *ᵥ x) (v x) * F x) * gaussDensity Q x) =
        fun x => ∑ i : Fin N, (Q *ᵥ x) i * v x i * F x * gaussDensity Q x := by
      funext x; unfold dotProduct; simp_rw [Finset.sum_mul]
    rw [heq]
    exact integrable_finsetSum _ fun i _ => hint_score i
  rw [hsplit_all, integral_sub hint_L hint_R] at hsum0
  linarith

/-- Normalized Gaussian expectation identity for quadratic forms (`SharpO4 (5.28)` covariance-variation
score zero-mean check): `∫ ⟨x, H x⟩ dγ_Q = Tr(Q⁻¹ H) * gaussZ Q`. -/
public theorem gaussian_quad_expect_eq_trace {N : ℕ}
    (Q H : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hint_g : Integrable (gaussDensity Q))
    (hint_q : ∀ i : Fin N, Integrable (fun x => (Q *ᵥ x) i * ((Q⁻¹ * H) *ᵥ x) i * gaussDensity Q x)) :
    ∫ x : Fin N → ℝ, dotProduct x (H *ᵥ x) * gaussDensity Q x =
      (Q⁻¹ * H).trace * gaussZ Q := by
  let M : Matrix (Fin N) (Fin N) ℝ := Q⁻¹ * H
  let v : (Fin N → ℝ) → (Fin N → ℝ) := fun x => M *ᵥ x
  -- Coercivity gives `Q * Q⁻¹ = 1`, hence `⟨Q x, M x⟩ = ⟨x, H x⟩`
  let C_triv : ℝ := ∑ a : Fin N, ∑ b : Fin N, |Q a b| + 1
  have hhi_triv : ∀ w : Fin N → ℝ, dotProduct w (Q *ᵥ w) ≤ C_triv * (∑ x : Fin N, w x ^ 2) := by
    intro w
    have hrow : ∀ a : Fin N, ∑ b : Fin N, |Q a b| ≤ C_triv := fun a => by
      have h1 : ∑ b : Fin N, |Q a b| ≤ ∑ a' : Fin N, ∑ b : Fin N, |Q a' b| :=
        Finset.single_le_sum (f := fun a' : Fin N => ∑ b : Fin N, |Q a' b|)
          (fun a' _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
      dsimp only [C_triv]; linarith
    have hcol : ∀ b : Fin N, ∑ a : Fin N, |Q a b| ≤ C_triv := fun b => by
      have h1 : ∑ a : Fin N, |Q a b| ≤ ∑ b' : Fin N, ∑ a : Fin N, |Q a b'| :=
        Finset.single_le_sum (f := fun b' : Fin N => ∑ a : Fin N, |Q a b'|)
          (fun b' _ => Finset.sum_nonneg fun a _ => abs_nonneg _) (Finset.mem_univ b)
      rw [Finset.sum_comm] at h1
      dsimp only [C_triv]; linarith
    exact (le_abs_self _).trans (schur_l2_quad_bound Q C_triv hrow hcol w)
  have ⟨_, hQQinv, _, _, _, _, _⟩ :=
    pd_shift_invertible_and_bounds Q hQ c_min C_triv 0 hc_pos le_rfl hlo hhi_triv
  simp only [zero_smul, add_zero] at hQQinv
  have hQ_symm : Qᵀ = Q := isHermitian_transpose_eq Q hQ
  have hdot_eq : ∀ x : Fin N → ℝ, dotProduct (Q *ᵥ x) (v x) = dotProduct x (H *ᵥ x) := by
    intro x
    dsimp only [v, M]
    calc dotProduct (Q *ᵥ x) ((Q⁻¹ * H) *ᵥ x)
        = dotProduct ((Q⁻¹ * H) *ᵥ x) (Q *ᵥ x) := dotProduct_comm _ _
      _ = dotProduct (((Q⁻¹ * H) *ᵥ x) ᵥ* Q) x := Matrix.dotProduct_mulVec _ Q x
      _ = dotProduct (Qᵀ *ᵥ ((Q⁻¹ * H) *ᵥ x)) x := by rw [Matrix.mulVec_transpose]
      _ = dotProduct ((Q * (Q⁻¹ * H)) *ᵥ x) x := by rw [hQ_symm, Matrix.mulVec_mulVec]
      _ = dotProduct (H *ᵥ x) x := by rw [← Matrix.mul_assoc, hQQinv, Matrix.one_mul]
      _ = dotProduct x (H *ᵥ x) := dotProduct_comm _ _
  -- Coordinatewise derivative of `v (update x i t) i` is `M i i`
  have hderiv_v : ∀ (i : Fin N) (x : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => v (Function.update x i t) i) (M i i) (x i) := by
    intro i x
    have hlin : ∀ t : ℝ, v (Function.update x i t) i =
        M i i * t + ∑ j ∈ Finset.univ.erase i, M i j * x j := by
      intro t
      dsimp only [v]; unfold Matrix.mulVec dotProduct
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp_rw [hlin]
    have h1 := ((hasDerivAt_id (x i)).const_mul (M i i)).fun_add
      (hasDerivAt_const (x i) (∑ j ∈ Finset.univ.erase i, M i j * x j))
    simpa using h1
  -- Gaussian decay of `t ↦ (a t + b) * exp(-(c_min / 2) t²)` at `±∞`
  have htail : ∀ (i : Fin N) (x : Fin N → ℝ),
      Tendsto (fun t : ℝ => v (Function.update x i t) i * 1 *
        gaussDensity Q (Function.update x i t)) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ => v (Function.update x i t) i * 1 *
        gaussDensity Q (Function.update x i t)) atBot (𝓝 0) := by
    intro i x
    have hlin : ∀ t : ℝ, v (Function.update x i t) i =
        M i i * t + ∑ j ∈ Finset.univ.erase i, M i j * x j := by
      intro t
      dsimp only [v]; unfold Matrix.mulVec dotProduct
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hdecay : ∀ t : ℝ, |v (Function.update x i t) i * 1 *
        gaussDensity Q (Function.update x i t)| ≤
        (|M i i| * |t| + |∑ j ∈ Finset.univ.erase i, M i j * x j|) *
          Real.exp (-(c_min / 2) * t ^ 2) := by
      intro t
      have hg_pos : 0 < gaussDensity Q (Function.update x i t) := by
        unfold gaussDensity; exact Real.exp_pos _
      rw [mul_one, abs_mul, abs_of_pos hg_pos]
      have hv_bd : |v (Function.update x i t) i| ≤
          |M i i| * |t| + |∑ j ∈ Finset.univ.erase i, M i j * x j| := by
        rw [hlin t]
        exact (abs_add_le _ _).trans (by rw [abs_mul])
      have hg_bd : gaussDensity Q (Function.update x i t) ≤ Real.exp (-(c_min / 2) * t ^ 2) := by
        unfold gaussDensity
        refine Real.exp_le_exp.mpr ?_
        have hq := hlo (Function.update x i t)
        have ht2 : t ^ 2 ≤ ∑ j : Fin N, (Function.update x i t j) ^ 2 := by
          have := Finset.single_le_sum (f := fun j : Fin N => (Function.update x i t j) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
          simpa [Function.update_self] using this
        nlinarith
      exact mul_le_mul hv_bd hg_bd hg_pos.le (by positivity)
    have hlim_abs : Tendsto (fun r : ℝ =>
        (|M i i| * r + |∑ j ∈ Finset.univ.erase i, M i j * x j|) *
          Real.exp (-(c_min / 2) * r ^ 2)) atTop (𝓝 0) := by
      have hc2 : 0 < c_min / 2 := half_pos hc_pos
      have h1 : Tendsto (fun r : ℝ => r * Real.exp (-(c_min / 2) * r ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun r : ℝ => (c_min / 2) * r ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hc2
        have h_ez := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hsq
        refine squeeze_zero_norm' (a := fun r => (2 / c_min) * ((c_min / 2) * r ^ 2 *
            Real.exp (-((c_min / 2) * r ^ 2)))) ?_ ?_
        · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith : 0 < r), abs_of_pos (Real.exp_pos _)]
          have hrr : r ≤ r ^ 2 := by nlinarith
          have heq : (2 / c_min) * ((c_min / 2) * r ^ 2 * Real.exp (-((c_min / 2) * r ^ 2))) =
              r ^ 2 * Real.exp (-(c_min / 2) * r ^ 2) := by
            have hneg : -((c_min / 2) * r ^ 2) = -(c_min / 2) * r ^ 2 := by ring
            rw [hneg]; field_simp [hc_pos.ne']
          rw [heq]
          exact mul_le_mul_of_nonneg_right hrr (Real.exp_pos _).le
        · have h0 : Tendsto (fun r : ℝ => (2 / c_min) * ((c_min / 2) * r ^ 2 *
              Real.exp (-((c_min / 2) * r ^ 2)))) atTop (𝓝 ((2 / c_min) * 0)) :=
            (h_ez.congr (fun r => by simp [Function.comp_apply])).const_mul (2 / c_min)
          simpa using h0
      have h2 : Tendsto (fun r : ℝ => Real.exp (-(c_min / 2) * r ^ 2)) atTop (𝓝 0) := by
        have hsq : Tendsto (fun r : ℝ => (c_min / 2) * r ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hc2
        have hcomp : Tendsto (fun r : ℝ => Real.exp (-((c_min / 2) * r ^ 2))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
        exact hcomp.congr fun r => by congr 1; ring
      have hcomb := (h1.const_mul |M i i|).add
        (h2.const_mul |∑ j ∈ Finset.univ.erase i, M i j * x j|)
      have heq : (fun r : ℝ => (|M i i| * r + |∑ j ∈ Finset.univ.erase i, M i j * x j|) *
          Real.exp (-(c_min / 2) * r ^ 2)) =
          fun r => |M i i| * (r * Real.exp (-(c_min / 2) * r ^ 2)) +
            |∑ j ∈ Finset.univ.erase i, M i j * x j| * Real.exp (-(c_min / 2) * r ^ 2) := by
        funext r; ring
      rw [heq]; simpa using hcomb
    constructor
    · refine squeeze_zero_norm (a := fun t => (|M i i| * |t| + |∑ j ∈ Finset.univ.erase i, M i j * x j|) *
          Real.exp (-(c_min / 2) * t ^ 2))
        (fun t => by rw [Real.norm_eq_abs]; exact hdecay t) ?_
      have hcomp := hlim_abs.comp tendsto_abs_atTop_atTop
      exact hcomp.congr fun t => by simp [Function.comp_apply, sq_abs]
    · refine squeeze_zero_norm (a := fun t => (|M i i| * |t| + |∑ j ∈ Finset.univ.erase i, M i j * x j|) *
          Real.exp (-(c_min / 2) * t ^ 2))
        (fun t => by rw [Real.norm_eq_abs]; exact hdecay t) ?_
      have hcomp := hlim_abs.comp tendsto_abs_atBot_atTop
      exact hcomp.congr fun t => by simp [Function.comp_apply, sq_abs]
  have hibp := gaussian_transport_ibp_identity Q hQ v (fun i _ => M i i)
    (fun _ => 1) (fun _ _ => 0) hderiv_v (fun _ x => hasDerivAt_const (x _) (1 : ℝ))
    (fun i x => (htail i x).1) (fun i x => (htail i x).2)
    (fun i => by simpa using hint_g.const_mul (M i i))
    (fun _ => by simp)
    (fun i => by simpa using hint_q i)
  simp only [mul_zero, Finset.sum_const_zero, add_zero, mul_one] at hibp
  have htr : ∑ i : Fin N, M i i = (Q⁻¹ * H).trace := rfl
  rw [htr, integral_const_mul] at hibp
  simp_rw [hdot_eq] at hibp
  exact hibp.symm

end PCMMassGap
