-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.TorusZMatchingBridge
public import PCMMassGap.Proofs.PinnedTorusApplication
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.CovarianceHistoryAndSourceEval30B
public import PCMMassGap.Proofs.PhysicalMatrixSquareSource30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Order-2 Gaussian Expectation, Casimir–Metric Identities,
Bulk Fresh Affine Readout & One-Frame Multi-Layer Calibration Bridge

Formalizes four Section 4 components (`v1.tex §4`):

1. **Lie-Algebra Casimir, Quartic Trace, Chord & Metric Identities
   (`chord_quartic_eq_matrix_square_cubic`, `lieCasimirMat`, `lieCasimirSqNorm`,
   `lieAnticommSqSum`, `lieAnticommBilin`, `lie_casimir_W_J_identities`,
   `lie_metric_identities`):**
   - Exact midpoint chord quartic identity
     `‖X² - Y²‖² / 8 + ⟨X - Y, X³ - Y³⟩ / 6 = -(‖[X, Y]‖² + Re Tr((X - Y)⁴)) / 24`.
   - For any orthonormal skew Lie-algebra frame `T : Fin M.dim → Mat(repDim)` with
     `G = ∑_a T_a²`, `J = ‖G‖²`, `W = ∑_{a,b} ‖{T_a, T_b}‖²`:
     `threePairingQuarticTrace M T = J + W / 2`, `d * c_G = 4 * J - W`,
     and `cRhoConst M (threePairingQuarticTrace M T) = W / 16`.
   - For all `U, V ∈ 𝔤 = span ℝ (range T)`:
     `frobInner ((U * V + V * U) / 2) G = (J / d) * frobInner U V`,
     `lieAnticommBilin T U V = (W / d) * frobInner U V`, and
     `∑_a frobNormSq (matAd U (T a)) = M.cG * frobNormSq U`.

2. **Exact Finite-Layer Gaussian Expectation & Observation Contraction
   (`colorDiagMat`, `gaussLieField`, `gauss_lie_sq_inner_lin`,
   `physical_schur_gaussian_expect_formula`, `obs_B_gaussian_expect_row`,
   `physical_schur_combined_scalar`):**
   - Under the color-independent centered Gaussian law `centeredGaussProb Q_full` with
     precision `A` and covariance `C` (`A * C = 1`), evaluates the exact expectation of
     the noncommutative matrix-square Schur expression plus eliminated Haar quadratic,
     and the exact homogeneous degree-4 / degree-2 / degree-0 expansion of `E[2⟨R², S⟩ - ‖S‖²]`.
   - Verifies exact cancellation of both `Qᵀ Q` double sums in the combined scalar when
     `A = K + Qᵀ Q`.

3. **Bulk Fresh Affine Readout, Uniform `L^{-h}` History Bound & `h = 0` Check
   (`blockCoordSq`, `bulkBlockMomA`, `bulkObsVarU`, `bulkObsMomV2`, `bulkAvgDiagC`,
   `bulkKinWeightedT`, `bulkFreshAlpha`, `bulk_affine_raw_readout_eq_formula4`,
   `bulkFreshAlpha_history_diff_le`, `bulkFreshAlpha_zero_formula`):**
   - Proves the exact bulk raw affine readout `α_fresh = (J/(2d))(a u - 2 c̄) - (W/(16d))(T + 2 v₂)`
     of the fresh quadratic source on `ScalarBlockOperatorFamily smoothL5Profile1D L`,
     its uniform `L^{-h}` history-difference estimate for all `h ≤ h'`, and the
     initial-history identity `T₀ = 1 - u₀/L² - 4 c̄₀`,
     `α₀ = -(c_G/4) c̄₀ + (J/(2d)) a u₀ - (C_ρ/d)(1 - u₀/L² + 2 v₂₀)`.

4. **One-Frame Multi-Layer Calibration Bridge
   (`multilayer_gauss_frame_invariant`, `drift_of_one_frame_multilayer_gauss_winding`):**
   - Proves frame- and enumeration-invariance of the doubled multi-layer Gaussian
     expectation via `FixedTagPartitionIdentity30B.doubled_pinnedTorus_A_val_eq_multilayer_gauss`,
     and reduces `drift_of_direct_multilayer_gauss_winding` to a single fixed orthonormal
     frame `T` and canonical `Fintype.equivFin` enumerations.
-/

namespace PCMMassGap

open MeasureTheory
open scoped Matrix

private lemma frobNormSq_nonneg_pge {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith [mul_self_nonneg (A j i).re, mul_self_nonneg (A j i).im]

/-! ### 0. Matrix Frobenius & Adjoint Algebraic Helpers -/

private lemma frobInner_symm_pge {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h1 : (Aᴴ * B).trace = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h1, Complex.star_def, Complex.conj_re]

private lemma frobInner_add_left_pge {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_pge {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_pge {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A - B) C = frobInner A C - frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sub_right_pge {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_neg_left_pge {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (-A) B = -frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]

private lemma frobInner_neg_right_pge {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (-B) = -frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

private lemma frobInner_smul_left_pge {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((r : ℂ) • A) B = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_right_pge {N : ℕ} (r : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((r : ℂ) • B) = r * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Exact midpoint chord quartic identity (`v1.tex §4`):
for any skew-Hermitian matrices `X, Y`,
`‖X² - Y²‖² / 8 + ⟨X - Y, X³ - Y³⟩ / 6 = -(‖[X, Y]‖² + Re Tr((X - Y)⁴)) / 24`,
linking the half-chord quartic polynomial directly to `physical_quartic_schur_square_identity`. -/
public theorem chord_quartic_eq_matrix_square_cubic {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobNormSq (X ^ 2 - Y ^ 2) / 8 + frobInner (X - Y) (X ^ 3 - Y ^ 3) / 6 =
      -(frobNormSq (matAd X Y) + (((X - Y) ^ 4).trace).re) / 24 := by
  let U : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (X + Y)
  let T : Matrix (Fin N) (Fin N) ℂ := X - Y
  have hU_skew : Uᴴ = -U := by
    dsimp only [U]
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_add, hX, hY, ← neg_add, smul_neg]
  have hT_skew : Tᴴ = -T := by
    dsimp only [T]; rw [Matrix.conjTranspose_sub, hX, hY]; abel
  have hsq_eq : X ^ 2 - Y ^ 2 = U * T + T * U := by
    dsimp only [U, T]
    rw [sq, sq, Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have h2 : (X + Y) * (X - Y) + (X - Y) * (X + Y) = (2 : ℂ) • (X * X - Y * Y) := by
      rw [two_smul]; noncomm_ring
    rw [h2, smul_smul]
    have h1 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
    rw [h1, one_smul]
  have hcube_eq : X ^ 3 - Y ^ 3 =
      (T * U ^ 2 + U * T * U + U ^ 2 * T) + ((1 / 4 : ℝ) : ℂ) • (T ^ 3) := by
    dsimp only [U, T]
    have hX_eq : X = ((1 / 2 : ℝ) : ℂ) • (X + Y) + ((1 / 2 : ℝ) : ℂ) • (X - Y) := by
      rw [← smul_add, show (X + Y) + (X - Y) = (2 : ℂ) • X by rw [two_smul]; abel, smul_smul]
      have h1 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
      rw [h1, one_smul]
    have hY_eq : Y = ((1 / 2 : ℝ) : ℂ) • (X + Y) - ((1 / 2 : ℝ) : ℂ) • (X - Y) := by
      rw [← smul_sub, show (X + Y) - (X - Y) = (2 : ℂ) • Y by rw [two_smul]; abel, smul_smul]
      have h1 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
      rw [h1, one_smul]
    set A := ((1 / 2 : ℝ) : ℂ) • (X + Y)
    set B := ((1 / 2 : ℝ) : ℂ) • (X - Y)
    have hT_eq : X - Y = (2 : ℂ) • B := by
      dsimp only [B]; rw [smul_smul]
      have h1 : ((2 : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
      rw [h1, one_smul]
    have hpow : (A + B) ^ 3 - (A - B) ^ 3 =
        (2 : ℂ) • (B * A ^ 2 + A * B * A + A ^ 2 * B) + (2 : ℂ) • (B ^ 3) := by
      rw [pow_three, pow_three, pow_three, sq, two_smul, two_smul]; noncomm_ring
    have h1 : X ^ 3 - Y ^ 3 = (A + B) ^ 3 - (A - B) ^ 3 := by
      conv_lhs => rw [hX_eq, hY_eq]
    have hterm1 : (2 : ℂ) • (B * A ^ 2 + A * B * A + A ^ 2 * B) =
        ((2 : ℂ) • B) * A ^ 2 + A * ((2 : ℂ) • B) * A + A ^ 2 * ((2 : ℂ) • B) := by
      simp only [smul_add, Matrix.smul_mul, Matrix.mul_smul]
    have hterm2 : (2 : ℂ) • B ^ 3 = ((1 / 4 : ℝ) : ℂ) • ((2 : ℂ) • B) ^ 3 := by
      have h8 : ((1 / 4 : ℝ) : ℂ) * (2 : ℂ) ^ 3 = 2 := by push_cast; norm_num
      conv_rhs => rw [smul_pow, smul_smul, h8]
    rw [h1, hpow, hterm1, hterm2, ← hT_eq]
  have hcomm_eq : matAd U T = -matAd X Y := by
    dsimp only [U, T]; unfold matAd
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    have h2 : (X + Y) * (X - Y) - (X - Y) * (X + Y) = (2 : ℂ) • (-(X * Y - Y * X)) := by
      rw [two_smul]; noncomm_ring
    rw [h2, smul_smul]
    have h1 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
    rw [h1, one_smul]
  have hTT3 : frobInner T (T ^ 3) = -((T ^ 4).trace).re := by
    unfold frobInner
    rw [hT_skew, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
      show T * T ^ 3 = T ^ 4 by rw [← pow_succ']]
  have hcas := casimir_cubic_haar_anticomm_identity U T hU_skew hT_skew
  have hcomm_norm : frobNormSq (matAd U T) = frobNormSq (matAd X Y) := by
    rw [hcomm_eq]; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hlin : frobInner T (X ^ 3 - Y ^ 3) =
      frobInner T (T * U ^ 2 + U * T * U + U ^ 2 * T) + (1 / 4 : ℝ) * frobInner T (T ^ 3) := by
    rw [hcube_eq, frobInner_add_right_pge, frobInner_smul_right_pge]
  have hgoal : frobNormSq (X ^ 2 - Y ^ 2) / 8 + frobInner T (X ^ 3 - Y ^ 3) / 6 =
      -(frobNormSq (matAd X Y) + ((T ^ 4).trace).re) / 24 := by
    rw [hsq_eq, hlin, hTT3]
    linarith [hcas, hcomm_norm]
  exact hgoal

private lemma frobInner_sum_left_pge {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_left_pge, ih]

private lemma frobInner_sum_right_pge {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, f i) = ∑ i ∈ s, frobInner A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold frobInner; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_pge, ih]

private lemma frobInner_matAd_skew_pge {N : ℕ} (X A B : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) :
    frobInner (matAd X A) B = -frobInner A (matAd X B) := by
  unfold frobInner matAd
  have h1 : (X * A - A * X)ᴴ = Aᴴ * (-X) - (-X) * Aᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX]
  rw [h1]
  have h2 : ((Aᴴ * (-X) - (-X) * Aᴴ) * B).trace = -(Aᴴ * (X * B - B * X)).trace := by
    have hmul : (Aᴴ * (-X) - (-X) * Aᴴ) * B = -(Aᴴ * (X * B)) + X * (Aᴴ * B) := by
      noncomm_ring
    have hmul2 : Aᴴ * (X * B - B * X) = Aᴴ * (X * B) - Aᴴ * B * X := by
      noncomm_ring
    rw [hmul, hmul2, Matrix.trace_add, Matrix.trace_neg, Matrix.trace_sub,
      Matrix.trace_mul_comm X (Aᴴ * B)]
    ring
  rw [h2, Complex.neg_re]

private lemma span_skew_pge {N d : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a) :
    ∀ X ∈ Submodule.span ℝ (Set.range T), Xᴴ = -X := by
  intro X hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩; exact hskew a
  · simp
  · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy, neg_add]
  · intro r x _ hx
    change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]

private lemma span_expand_orthonormal_pge {N d : ℕ}
    (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) :
    ∀ X ∈ Submodule.span ℝ (Set.range T),
      X = ∑ a : Fin d, (frobInner (T a) X : ℂ) • T a := by
  intro X hX
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨b, rfl⟩
    symm
    rw [Finset.sum_eq_single b]
    · rw [horth b b]; simp
    · intro a _ hab; rw [horth a b, ite_eq_right_iff.mpr (fun h => absurd h hab)]; simp
    · intro hb; exact absurd (Finset.mem_univ b) hb
  · symm
    refine Finset.sum_eq_zero fun a _ => ?_
    unfold frobInner; simp
  · intro x y _ _ hx hy
    conv_lhs => rw [hx, hy]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_add_right_pge, Complex.ofReal_add, add_smul]
  · intro r x _ hx
    conv_lhs => rw [hx]
    change (r : ℂ) • ∑ a : Fin d, (frobInner (T a) x : ℂ) • T a =
      ∑ a : Fin d, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_right_pge, Complex.ofReal_mul, smul_smul]

private lemma skew_anticomm_frobNormSq_pge {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobNormSq (X * Y + Y * X) =
      2 * ((X * X * Y * Y).trace).re + 2 * ((X * Y * X * Y).trace).re := by
  have hH : (X * Y + Y * X)ᴴ = X * Y + Y * X := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY]
    noncomm_ring
  unfold frobNormSq frobInner
  rw [hH]
  have hexp : (X * Y + Y * X) * (X * Y + Y * X) =
      X * Y * X * Y + X * Y * Y * X + Y * X * X * Y + Y * X * Y * X := by
    noncomm_ring
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
  have ht1 : (X * Y * Y * X).trace = (X * X * Y * Y).trace := by
    rw [show X * Y * Y * X = (X * Y * Y) * X by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht2 : (Y * X * X * Y).trace = (X * X * Y * Y).trace := by
    rw [show Y * X * X * Y = Y * (X * X * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have ht3 : (Y * X * Y * X).trace = (X * Y * X * Y).trace := by
    rw [show Y * X * Y * X = Y * (X * Y * X) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  rw [ht1, ht2, ht3, Complex.add_re, Complex.add_re, Complex.add_re]
  ring

private lemma skew_comm_frobNormSq_pge {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobNormSq (matAd X Y) =
      2 * ((X * X * Y * Y).trace).re - 2 * ((X * Y * X * Y).trace).re := by
  unfold matAd
  have hH : (X * Y - Y * X)ᴴ = -(X * Y - Y * X) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hY]
    noncomm_ring
  unfold frobNormSq frobInner
  rw [hH]
  have hexp : -(X * Y - Y * X) * (X * Y - Y * X) =
      -(X * Y * X * Y) + X * Y * Y * X + Y * X * X * Y - Y * X * Y * X := by
    noncomm_ring
  rw [hexp, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_neg]
  have ht1 : (X * Y * Y * X).trace = (X * X * Y * Y).trace := by
    rw [show X * Y * Y * X = (X * Y * Y) * X by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have ht2 : (Y * X * X * Y).trace = (X * X * Y * Y).trace := by
    rw [show Y * X * X * Y = Y * (X * X * Y) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  have ht3 : (Y * X * Y * X).trace = (X * Y * X * Y).trace := by
    rw [show Y * X * Y * X = Y * (X * Y * X) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
  rw [ht1, ht2, ht3, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.neg_re]
  ring

private lemma skew_anticomm_plus_comm_eq_pge {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    frobNormSq (X * Y + Y * X) + frobNormSq (matAd X Y) = 4 * frobInner (X ^ 2) (Y ^ 2) := by
  rw [skew_anticomm_frobNormSq_pge X Y hX hY, skew_comm_frobNormSq_pge X Y hX hY]
  have hsq : frobInner (X ^ 2) (Y ^ 2) = ((X * X * Y * Y).trace).re := by
    unfold frobInner
    rw [sq, sq, Matrix.conjTranspose_mul, hX]
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [hsq]; ring

/-! ### 1. Lie-Algebra Casimir, Quartic Trace & Metric Identities -/

/-- Ambient quadratic Casimir matrix `G = ∑_a T_a²` for an orthonormal skew frame `T`. -/
@[expose] public noncomputable def lieCasimirMat {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ a : Fin M.dim, (T a) ^ 2

/-- Squared Frobenius norm `J = ‖G‖²` of the Casimir matrix `G = ∑_a T_a²`. -/
@[expose] public noncomputable def lieCasimirSqNorm {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  frobNormSq (lieCasimirMat T)

/-- Total squared anticommutator norm `W = ∑_{a,b} ‖T_a T_b + T_b T_a‖²`. -/
@[expose] public noncomputable def lieAnticommSqSum {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  ∑ a : Fin M.dim, ∑ b : Fin M.dim, frobNormSq (T a * T b + T b * T a)

/-- Symmetric real anticommutator bilinear form `a(U, V) = ∑_a ⟨{U, T_a}, {V, T_a}⟩`. -/
@[expose] public noncomputable def lieAnticommBilin {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  ∑ a : Fin M.dim, frobInner (U * T a + T a * U) (V * T a + T a * V)

private lemma lieCasimirSqNorm_eq_trace_sum_pge {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a) :
    lieCasimirSqNorm T =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T a * T b * T b).trace).re := by
  unfold lieCasimirSqNorm lieCasimirMat frobNormSq
  rw [frobInner_sum_left_pge]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_sum_right_pge]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold frobInner
  rw [sq, sq, Matrix.conjTranspose_mul, hskew a]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- Exact Casimir–quartic–anticommutator identities for any orthonormal skew Lie frame `T`:
1. `threePairingQuarticTrace M T = J + W / 2`,
2. `d * c_G = 4 * J - W`,
3. `cRhoConst M (threePairingQuarticTrace M T) = W / 16`. -/
public theorem lie_casimir_W_J_identities (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) :
    threePairingQuarticTrace M T = lieCasimirSqNorm T + lieAnticommSqSum T / 2 ∧
    (M.dim : ℝ) * M.cG = 4 * lieCasimirSqNorm T - lieAnticommSqSum T ∧
    cRhoConst M (threePairingQuarticTrace M T) = lieAnticommSqSum T / 16 := by
  let S_sq : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T a * T b * T b).trace).re
  let S_int : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T b * T a * T b).trace).re
  have hJ : lieCasimirSqNorm T = S_sq := lieCasimirSqNorm_eq_trace_sum_pge T hskew
  have hW : lieAnticommSqSum T = 2 * S_sq + 2 * S_int := by
    unfold lieAnticommSqSum; dsimp only [S_sq, S_int]
    simp_rw [fun a b => skew_anticomm_frobNormSq_pge (T a) (T b) (hskew a) (hskew b),
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hC : (M.dim : ℝ) * M.cG = 2 * S_sq - 2 * S_int := by
    have h1 : (M.dim : ℝ) * M.cG =
        ∑ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) := by
      simp_rw [hcas]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, Finset.sum_comm]; dsimp only [S_sq, S_int]
    simp_rw [fun a b => skew_comm_frobNormSq_pge (T a) (T b) (hskew a) (hskew b),
      Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h3p : threePairingQuarticTrace M T = 2 * S_sq + S_int := by
    unfold threePairingQuarticTrace
    have hsplit : ∀ a b c d : Fin M.dim,
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
         (if a = c then 1 else 0) * (if b = d then 1 else 0) +
         (if a = d then 1 else 0) * (if b = c then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re =
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re +
        ((if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re +
        ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re := fun _ _ _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hI1 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re) = S_sq := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c]
        · simp
        · intro d _ hdc; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hdc))]; ring
        · intro hc; exact absurd (Finset.mem_univ c) hc
      · intro b _ hba
        refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba))]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hI2 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re) = S_int := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hdb))]; ring
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro c _ hca
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hca))]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hI3 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        ((if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0)) *
          ((T a * T b * T c * T d).trace).re) = S_sq := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one, one_mul]
          congr 1
          rw [show T a * T b * T b * T a = (T a * T b * T b) * T a by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
        · intro d _ hda; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hda))]; ring
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro c _ hcb
        refine Finset.sum_eq_zero fun d _ => ?_
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hcb))]; ring
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hI1, hI2, hI3]; ring
  refine ⟨by linarith, by linarith, ?_⟩
  unfold cRhoConst
  linarith

/-- Metric-factor identities on simple `𝔤 = span ℝ (range T)`:
1. `frobInner ((1/2 : ℂ) • (U * V + V * U)) (lieCasimirMat T) = (J / d) * frobInner U V`
   (in particular `frobInner (U ^ 2) G = (J / d) * frobNormSq U`),
2. `lieAnticommBilin T U V = (W / d) * frobInner U V`,
3. `∑_a frobNormSq (matAd U (T a)) = M.cG * frobNormSq U`. -/
public theorem lie_metric_identities (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG) :
    (∀ U ∈ Submodule.span ℝ (Set.range T), ∀ V ∈ Submodule.span ℝ (Set.range T),
      frobInner (((1 / 2 : ℝ) : ℂ) • (U * V + V * U)) (lieCasimirMat T) =
        (lieCasimirSqNorm T / (M.dim : ℝ)) * frobInner U V) ∧
    (∀ U ∈ Submodule.span ℝ (Set.range T), ∀ V ∈ Submodule.span ℝ (Set.range T),
      lieAnticommBilin T U V = (lieAnticommSqSum T / (M.dim : ℝ)) * frobInner U V) ∧
    (∀ U ∈ Submodule.span ℝ (Set.range T),
      ∑ a : Fin M.dim, frobNormSq (matAd U (T a)) = M.cG * frobNormSq U) := by
  let gAlg := Submodule.span ℝ (Set.range T)
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hmatAd_closed : ∀ X ∈ gAlg, ∀ Y ∈ gAlg, matAd X Y ∈ gAlg := by
    intro X hX Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨b, rfl⟩; exact hclosed a b
      · rw [show matAd (T a) 0 = 0 by unfold matAd; simp]; exact gAlg.zero_mem
      · intro y₁ y₂ _ _ h1 h2
        rw [show matAd (T a) (y₁ + y₂) = matAd (T a) y₁ + matAd (T a) y₂ by
          unfold matAd; noncomm_ring]
        exact gAlg.add_mem h1 h2
      · intro r y _ hy
        change matAd (T a) ((r : ℂ) • y) ∈ gAlg
        rw [show matAd (T a) ((r : ℂ) • y) = (r : ℂ) • matAd (T a) y by
          unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]]
        exact gAlg.smul_mem r hy
    · rw [show matAd 0 Y = 0 by unfold matAd; simp]; exact gAlg.zero_mem
    · intro x₁ x₂ _ _ h1 h2
      rw [show matAd (x₁ + x₂) Y = matAd x₁ Y + matAd x₂ Y by unfold matAd; noncomm_ring]
      exact gAlg.add_mem h1 h2
    · intro r x _ hx
      change matAd ((r : ℂ) • x) Y ∈ gAlg
      rw [show matAd ((r : ℂ) • x) Y = (r : ℂ) • matAd x Y by
        unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]]
      exact gAlg.smul_mem r hx
  -- Step 1: `[X, G] = 0` for all `X ∈ 𝔤`.
  have hG_comm : ∀ X ∈ gAlg, matAd X (lieCasimirMat T) = 0 := by
    intro X hX
    have hXskew : Xᴴ = -X := span_skew_pge T hskew X hX
    let f : Fin M.dim → Fin M.dim → ℝ := fun a b => frobInner (T b) (matAd X (T a))
    have hf_skew : ∀ a b, f b a = -f a b := fun a b => by
      dsimp only [f]
      rw [frobInner_symm_pge (T a) (matAd X (T b)), frobInner_matAd_skew_pge X (T b) (T a) hXskew,
        frobInner_symm_pge (T b) (matAd X (T a))]
    have hexp : ∀ a, matAd X (T a) = ∑ b : Fin M.dim, (f a b : ℂ) • T b := fun a =>
      span_expand_orthonormal_pge T horth (matAd X (T a))
        (hmatAd_closed X hX (T a) (Submodule.subset_span ⟨a, rfl⟩))
    have hsum : matAd X (lieCasimirMat T) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, (f a b : ℂ) • (T b * T a + T a * T b) := by
      unfold lieCasimirMat matAd
      rw [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hderiv : X * (T a) ^ 2 - (T a) ^ 2 * X =
          matAd X (T a) * T a + T a * matAd X (T a) := by
        unfold matAd; rw [sq]; noncomm_ring
      rw [hderiv, hexp a, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add]
    have hswap : (∑ a : Fin M.dim, ∑ b : Fin M.dim, (f a b : ℂ) • (T b * T a + T a * T b)) =
        -(∑ a : Fin M.dim, ∑ b : Fin M.dim, (f a b : ℂ) • (T b * T a + T a * T b)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hf_skew a b, Complex.ofReal_neg, neg_smul, add_comm (T a * T b)]
    rw [hsum]
    set S_comm := ∑ a : Fin M.dim, ∑ b : Fin M.dim, (f a b : ℂ) • (T b * T a + T a * T b)
    have h2 : (2 : ℂ) • S_comm = 0 := by
      rw [two_smul]
      conv_lhs => rhs; rw [hswap]
      exact add_neg_cancel S_comm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  -- Step 2: `B_cas(U, V) = frobInner (((1/2 : ℝ) : ℂ) • (U * V + V * U)) G` is `(J / d) * frobInner`.
  let B_cas : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun U =>
        { toFun := fun V => frobInner (((1 / 2 : ℝ) : ℂ) • (U * V + V * U)) (lieCasimirMat T)
          map_add' := fun V₁ V₂ => by
            rw [show U * (V₁ + V₂) + (V₁ + V₂) * U = (U * V₁ + V₁ * U) + (U * V₂ + V₂ * U) by
              noncomm_ring, smul_add, frobInner_add_left_pge]
          map_smul' := fun r V => by
            change frobInner (((1 / 2 : ℝ) : ℂ) • (U * ((r : ℂ) • V) + ((r : ℂ) • V) * U)) _ =
              r * frobInner _ _
            rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, smul_comm, frobInner_smul_left_pge] }
      map_add' := fun U₁ U₂ => by
        ext V
        change frobInner (((1 / 2 : ℝ) : ℂ) • ((U₁ + U₂) * V + V * (U₁ + U₂))) _ =
          frobInner _ _ + frobInner _ _
        rw [show (U₁ + U₂) * V + V * (U₁ + U₂) = (U₁ * V + V * U₁) + (U₂ * V + V * U₂) by
          noncomm_ring, smul_add, frobInner_add_left_pge]
      map_smul' := fun r U => by
        ext V
        change frobInner (((1 / 2 : ℝ) : ℂ) • (((r : ℂ) • U) * V + V * ((r : ℂ) • U))) _ =
          r * frobInner _ _
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm, frobInner_smul_left_pge] }
  have hBcas_symm : ∀ U ∈ gAlg, ∀ V ∈ gAlg, B_cas U V = B_cas V U := fun U _ V _ => by
    change frobInner (((1 / 2 : ℝ) : ℂ) • (U * V + V * U)) _ =
      frobInner (((1 / 2 : ℝ) : ℂ) • (V * U + U * V)) _
    rw [add_comm (U * V)]
  have hBcas_ad : ∀ X ∈ gAlg, ∀ U ∈ gAlg, ∀ V ∈ gAlg,
      B_cas (matAd X U) V + B_cas U (matAd X V) = 0 := by
    intro X hX U _ V _
    change frobInner (((1 / 2 : ℝ) : ℂ) • (matAd X U * V + V * matAd X U)) (lieCasimirMat T) +
      frobInner (((1 / 2 : ℝ) : ℂ) • (U * matAd X V + matAd X V * U)) (lieCasimirMat T) = 0
    rw [← frobInner_add_left_pge, ← smul_add]
    have hderiv : (matAd X U * V + V * matAd X U) + (U * matAd X V + matAd X V * U) =
        matAd X (U * V + V * U) := by
      unfold matAd; noncomm_ring
    rw [hderiv, frobInner_smul_left_pge,
      frobInner_matAd_skew_pge X (U * V + V * U) (lieCasimirMat T) (span_skew_pge T hskew X hX),
      hG_comm X hX]
    unfold frobInner; simp
  obtain ⟨c₁, hc₁⟩ := ad_invariant_symmetric_bilinear_eq_smul_frobInner M T hskew horth hclosed
    hsimple B_cas hBcas_symm hBcas_ad
  have hc₁_val : c₁ = lieCasimirSqNorm T / (M.dim : ℝ) := by
    have hsum : ∑ a : Fin M.dim, B_cas (T a) (T a) =
        ∑ a : Fin M.dim, c₁ * frobInner (T a) (T a) :=
      Finset.sum_congr rfl fun a _ =>
        hc₁ (T a) (Submodule.subset_span ⟨a, rfl⟩) (T a) (Submodule.subset_span ⟨a, rfl⟩)
    have hLHS : ∑ a : Fin M.dim, B_cas (T a) (T a) = lieCasimirSqNorm T := by
      unfold lieCasimirSqNorm frobNormSq
      conv_rhs => unfold lieCasimirMat
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      change frobInner (((1 / 2 : ℝ) : ℂ) • (T a * T a + T a * T a)) (lieCasimirMat T) =
        frobInner ((T a) ^ 2) (lieCasimirMat T)
      rw [← two_smul ℂ (T a * T a), smul_smul, sq]
      have h1 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
      rw [h1, one_smul]
    have hRHS : ∑ a : Fin M.dim, c₁ * frobInner (T a) (T a) = c₁ * (M.dim : ℝ) := by
      rw [← Finset.mul_sum]
      have horth1 : ∑ a : Fin M.dim, frobInner (T a) (T a) = (M.dim : ℝ) := by
        simp only [horth, ↓reduceIte]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [horth1]
    rw [hLHS, hRHS] at hsum
    exact eq_div_of_mul_eq hd_pos.ne' hsum.symm
  -- Step 3: `B_anti(U, V) = lieAnticommBilin T U V` is `(W / d) * frobInner`.
  let B_anti : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ]
      Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun U =>
        { toFun := fun V => lieAnticommBilin T U V
          map_add' := fun V₁ V₂ => by
            unfold lieAnticommBilin
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show (V₁ + V₂) * T a + T a * (V₁ + V₂) =
              (V₁ * T a + T a * V₁) + (V₂ * T a + T a * V₂) by noncomm_ring,
              frobInner_add_right_pge]
          map_smul' := fun r V => by
            change lieAnticommBilin T U ((r : ℂ) • V) = r * lieAnticommBilin T U V
            unfold lieAnticommBilin
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, frobInner_smul_right_pge] }
      map_add' := fun U₁ U₂ => by
        ext V
        change lieAnticommBilin T (U₁ + U₂) V = lieAnticommBilin T U₁ V + lieAnticommBilin T U₂ V
        unfold lieAnticommBilin
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [show (U₁ + U₂) * T a + T a * (U₁ + U₂) =
          (U₁ * T a + T a * U₁) + (U₂ * T a + T a * U₂) by noncomm_ring,
          frobInner_add_left_pge]
      map_smul' := fun r U => by
        ext V
        change lieAnticommBilin T ((r : ℂ) • U) V = r * lieAnticommBilin T U V
        unfold lieAnticommBilin
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, frobInner_smul_left_pge] }
  have hBanti_symm : ∀ U ∈ gAlg, ∀ V ∈ gAlg, B_anti U V = B_anti V U := fun U _ V _ => by
    change lieAnticommBilin T U V = lieAnticommBilin T V U
    unfold lieAnticommBilin
    exact Finset.sum_congr rfl fun a _ => frobInner_symm_pge _ _
  have hBanti_ad : ∀ X ∈ gAlg, ∀ U ∈ gAlg, ∀ V ∈ gAlg,
      B_anti (matAd X U) V + B_anti U (matAd X V) = 0 := by
    intro X hX U _ V _
    have hXskew : Xᴴ = -X := span_skew_pge T hskew X hX
    let f : Fin M.dim → Fin M.dim → ℝ := fun a b => frobInner (T b) (matAd X (T a))
    have hf_skew : ∀ a b, f b a = -f a b := fun a b => by
      dsimp only [f]
      rw [frobInner_symm_pge (T a) (matAd X (T b)), frobInner_matAd_skew_pge X (T b) (T a) hXskew,
        frobInner_symm_pge (T b) (matAd X (T a))]
    have hexp : ∀ a, matAd X (T a) = ∑ b : Fin M.dim, (f a b : ℂ) • T b := fun a =>
      span_expand_orthonormal_pge T horth (matAd X (T a))
        (hmatAd_closed X hX (T a) (Submodule.subset_span ⟨a, rfl⟩))
    let Mmat : Fin M.dim → Fin M.dim → ℝ := fun a b =>
      frobInner (U * T a + T a * U) (V * T b + T b * V)
    have hstep : B_anti (matAd X U) V + B_anti U (matAd X V) =
        -(∑ a : Fin M.dim, ∑ b : Fin M.dim, f a b * (Mmat b a + Mmat a b)) := by
      change lieAnticommBilin T (matAd X U) V + lieAnticommBilin T U (matAd X V) = _
      unfold lieAnticommBilin
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hU : matAd X U * T a + T a * matAd X U =
          matAd X (U * T a + T a * U) - (U * matAd X (T a) + matAd X (T a) * U) := by
        unfold matAd; noncomm_ring
      have hV : matAd X V * T a + T a * matAd X V =
          matAd X (V * T a + T a * V) - (V * matAd X (T a) + matAd X (T a) * V) := by
        unfold matAd; noncomm_ring
      rw [hU, hV, frobInner_sub_left_pge, frobInner_sub_right_pge,
        frobInner_matAd_skew_pge X (U * T a + T a * U) (V * T a + T a * V) hXskew]
      have hsub1 : frobInner (U * matAd X (T a) + matAd X (T a) * U) (V * T a + T a * V) =
          ∑ b : Fin M.dim, f a b * Mmat b a := by
        rw [hexp a, Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          frobInner_sum_left_pge]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, frobInner_smul_left_pge]
      have hsub2 : frobInner (U * T a + T a * U) (V * matAd X (T a) + matAd X (T a) * V) =
          ∑ b : Fin M.dim, f a b * Mmat a b := by
        rw [hexp a, Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
          frobInner_sum_right_pge]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, frobInner_smul_right_pge]
      rw [hsub1, hsub2]
      have hfac : ∑ b : Fin M.dim, f a b * (Mmat b a + Mmat a b) =
          (∑ b : Fin M.dim, f a b * Mmat b a) + (∑ b : Fin M.dim, f a b * Mmat a b) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ => by ring
      rw [hfac]; ring
    have hzero : ∑ a : Fin M.dim, ∑ b : Fin M.dim, f a b * (Mmat b a + Mmat a b) = 0 := by
      have hswap : (∑ a : Fin M.dim, ∑ b : Fin M.dim, f a b * (Mmat b a + Mmat a b)) =
          -(∑ a : Fin M.dim, ∑ b : Fin M.dim, f a b * (Mmat b a + Mmat a b)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hf_skew a b]; ring
      linarith
    rw [hstep, hzero, neg_zero]
  obtain ⟨c₂, hc₂⟩ := ad_invariant_symmetric_bilinear_eq_smul_frobInner M T hskew horth hclosed
    hsimple B_anti hBanti_symm hBanti_ad
  have hc₂_val : c₂ = lieAnticommSqSum T / (M.dim : ℝ) := by
    have hsum : ∑ a : Fin M.dim, B_anti (T a) (T a) =
        ∑ a : Fin M.dim, c₂ * frobInner (T a) (T a) :=
      Finset.sum_congr rfl fun a _ =>
        hc₂ (T a) (Submodule.subset_span ⟨a, rfl⟩) (T a) (Submodule.subset_span ⟨a, rfl⟩)
    have hLHS : ∑ a : Fin M.dim, B_anti (T a) (T a) = lieAnticommSqSum T := by
      unfold lieAnticommSqSum
      refine Finset.sum_congr rfl fun a _ => ?_
      change lieAnticommBilin T (T a) (T a) = _
      unfold lieAnticommBilin frobNormSq; rfl
    have hRHS : ∑ a : Fin M.dim, c₂ * frobInner (T a) (T a) = c₂ * (M.dim : ℝ) := by
      rw [← Finset.mul_sum]
      have horth1 : ∑ a : Fin M.dim, frobInner (T a) (T a) = (M.dim : ℝ) := by
        simp only [horth, ↓reduceIte]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [horth1]
    rw [hLHS, hRHS] at hsum
    exact eq_div_of_mul_eq hd_pos.ne' hsum.symm
  have h1 : ∀ U ∈ gAlg, ∀ V ∈ gAlg,
      frobInner (((1 / 2 : ℝ) : ℂ) • (U * V + V * U)) (lieCasimirMat T) =
        (lieCasimirSqNorm T / (M.dim : ℝ)) * frobInner U V := by
    intro U hU V hV
    simpa [B_cas, hc₁_val] using hc₁ U hU V hV
  have h2 : ∀ U ∈ gAlg, ∀ V ∈ gAlg,
      lieAnticommBilin T U V = (lieAnticommSqSum T / (M.dim : ℝ)) * frobInner U V := by
    intro U hU V hV
    simpa [B_anti, hc₂_val] using hc₂ U hU V hV
  refine ⟨h1, h2, ?_⟩
  intro U hU
  have hUskew : Uᴴ = -U := span_skew_pge T hskew U hU
  have hsum : lieAnticommBilin T U U + ∑ a : Fin M.dim, frobNormSq (matAd U (T a)) =
      4 * frobInner (U ^ 2) (lieCasimirMat T) := by
    unfold lieAnticommBilin lieCasimirMat
    rw [← Finset.sum_add_distrib, frobInner_sum_right_pge, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact skew_anticomm_plus_comm_eq_pge U (T a) hUskew (hskew a)
  have hUsq : frobInner (U ^ 2) (lieCasimirMat T) =
      (lieCasimirSqNorm T / (M.dim : ℝ)) * frobNormSq U := by
    have h1U := h1 U hU U hU
    have hhalf : (((1 / 2 : ℝ) : ℂ) • (U * U + U * U)) = U ^ 2 := by
      rw [← two_smul ℂ (U * U), smul_smul, sq]
      have h12 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
      rw [h12, one_smul]
    rw [hhalf] at h1U
    exact h1U
  have h2U : lieAnticommBilin T U U = (lieAnticommSqSum T / (M.dim : ℝ)) * frobNormSq U :=
    h2 U hU U hU
  have hWJ := (lie_casimir_W_J_identities M T hskew hcas).2.1
  have hdiv : 4 * (lieCasimirSqNorm T / (M.dim : ℝ)) - lieAnticommSqSum T / (M.dim : ℝ) = M.cG := by
    field_simp [hd_pos.ne']
    linarith
  calc ∑ a : Fin M.dim, frobNormSq (matAd U (T a))
      = 4 * frobInner (U ^ 2) (lieCasimirMat T) - lieAnticommBilin T U U := by linarith
    _ = (4 * (lieCasimirSqNorm T / (M.dim : ℝ)) - lieAnticommSqSum T / (M.dim : ℝ)) *
          frobNormSq U := by rw [hUsq, h2U]; ring
    _ = M.cG * frobNormSq U := by rw [hdiv]

/-! ### 2. Exact Finite-Layer Gaussian Expectation Formulas `(2) + (3)` & `E[B(R, S)]` -/

/-- Color-diagonal precision matrix `Q_full = A ⊗ I_d` indexed via `e : ι_f × Fin d ≃ Fin N`. -/
@[expose] public def colorDiagMat {ι_f : Type*} {d N : ℕ} (e : ι_f × Fin d ≃ Fin N)
    (A : Matrix ι_f ι_f ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun p q => if (e.symm p).2 = (e.symm q).2 then A (e.symm p).1 (e.symm q).1 else 0

private lemma colorDiagMat_apply_eq {ι_f : Type*} {d N : ℕ} (e : ι_f × Fin d ≃ Fin N)
    (A : Matrix ι_f ι_f ℝ) (i j : ι_f) (a b : Fin d) :
    colorDiagMat e A (e (i, a)) (e (j, b)) = if a = b then A i j else 0 := by
  unfold colorDiagMat
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma integrable_add_fun {N : ℕ} {μ : Measure (Fin N → ℝ)} {f g : (Fin N → ℝ) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun z => f z + g z) μ :=
  hf.add hg

private lemma integrable_sub_fun {N : ℕ} {μ : Measure (Fin N → ℝ)} {f g : (Fin N → ℝ) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun z => f z - g z) μ :=
  hf.sub hg

private lemma integral_add_fun {N : ℕ} {μ : Measure (Fin N → ℝ)} {f g : (Fin N → ℝ) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ z, (f z + g z) ∂μ = (∫ z, f z ∂μ) + (∫ z, g z ∂μ) :=
  MeasureTheory.integral_add hf hg

private lemma integral_sub_fun {N : ℕ} {μ : Measure (Fin N → ℝ)} {f g : (Fin N → ℝ) → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ z, (f z - g z) ∂μ = (∫ z, f z ∂μ) - (∫ z, g z ∂μ) :=
  MeasureTheory.integral_sub hf hg

private lemma colorDiagMat_isHermitian {ι_f : Type*} {d N : ℕ} (e : ι_f × Fin d ≃ Fin N)
    (A : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) :
    (colorDiagMat e A).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, star_trivial, colorDiagMat]
  by_cases h : (e.symm q).2 = (e.symm p).2
  · rw [ite_eq_left_iff.mpr (fun hn => absurd h hn),
      ite_eq_left_iff.mpr (fun hn => absurd h.symm hn)]
    have hsym := congrFun (congrFun hA (e.symm p).1) (e.symm q).1
    simpa [Matrix.conjTranspose_apply] using hsym
  · rw [ite_eq_right_iff.mpr (fun hn => absurd hn h),
      ite_eq_right_iff.mpr (fun hn => absurd hn.symm h)]

private lemma colorDiagMat_coercive {ι_f : Type*} [Fintype ι_f] {d N : ℕ}
    (e : ι_f × Fin d ≃ Fin N) (A : Matrix ι_f ι_f ℝ) (c_min : ℝ)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v)) :
    ∀ v : Fin N → ℝ,
      c_min * (∑ p : Fin N, v p ^ 2) ≤ dotProduct v (colorDiagMat e A *ᵥ v) := by
  intro v
  have hLHS : ∑ p : Fin N, v p ^ 2 =
      ∑ a : Fin d, ∑ i : ι_f, v (e (i, a)) ^ 2 := by
    rw [← Equiv.sum_comp e (fun p => v p ^ 2), Fintype.sum_prod_type_right]
  have hRHS : dotProduct v (colorDiagMat e A *ᵥ v) =
      ∑ a : Fin d, dotProduct (fun i => v (e (i, a))) (A *ᵥ (fun i => v (e (i, a)))) := by
    simp only [dotProduct, Matrix.mulVec]
    rw [← Equiv.sum_comp e (fun p => v p * ∑ q : Fin N, colorDiagMat e A p q * v q),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Equiv.sum_comp e (fun q => colorDiagMat e A (e (i, a)) q * v q),
      Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [colorDiagMat]
    · intro b _ hba
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [colorDiagMat, Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hLHS, hRHS, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => hlo (fun i => v (e (i, a)))

private lemma colorDiagMat_mul_eq_one {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {d N : ℕ}
    (e : ι_f × Fin d ≃ Fin N) (A C : Matrix ι_f ι_f ℝ) (hAC : A * C = 1) :
    colorDiagMat e A * colorDiagMat e C = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp e (fun r => colorDiagMat e A p r * colorDiagMat e C r q),
    Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (e.symm p).2]
  · by_cases hcol : (e.symm p).2 = (e.symm q).2
    · have hsum : (∑ i : ι_f, colorDiagMat e A p (e (i, (e.symm p).2)) *
          colorDiagMat e C (e (i, (e.symm p).2)) q) =
          (A * C) (e.symm p).1 (e.symm q).1 := by
        simp only [Matrix.mul_apply, colorDiagMat, Equiv.symm_apply_apply, ↓reduceIte, hcol]
      rw [hsum, hAC, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (e.symm p).1 ≠ (e.symm q).1 := by
          intro h1
          apply hpq
          exact e.symm.injective (Prod.ext h1 hcol)
        simp [hpq, hne]
    · have hpq : p ≠ q := fun h => hcol (congrArg (fun x => (e.symm x).2) h)
      simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [colorDiagMat, hcol]
  · intro b _ hbp
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [colorDiagMat, Ne.symm hbp]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Lie-algebra-valued Gaussian field `Z_i(z) = ∑_a z(e(i, a)) • T_a`. -/
@[expose] public noncomputable def gaussLieField {M : PCMGroupRep} {ι_f : Type*} {N : ℕ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (e : ι_f × Fin M.dim ≃ Fin N) (z : Fin N → ℝ) (i : ι_f) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ a : Fin M.dim, (z (e (i, a)) : ℂ) • T a

private lemma trace_4sum_pairings_pge (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (c1 c2 c3 : ℝ) :
    let S_sq : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T a * T b * T b).trace).re
    let S_int : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T b * T a * T b).trace).re
    (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      ((if a = b then c1 else 0) * (if c = d then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re +
       (if a = c then c2 else 0) * (if b = d then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re +
       (if a = d then c3 else 0) * (if b = c then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re)) =
    c1 * S_sq + c2 * S_sq + c3 * S_int := by
  intro S_sq S_int
  have hpull2 : ∀ (k : ℝ) (g : Fin M.dim → Fin M.dim → ℝ),
      (∑ a : Fin M.dim, ∑ b : Fin M.dim, k * g a b) = k * ∑ a : Fin M.dim, ∑ b : Fin M.dim, g a b := by
    intro k g
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hP1 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      (if a = b then c1 else 0) * (if c = d then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re) = c1 * S_sq := by
    calc _ = ∑ a : Fin M.dim, ∑ c : Fin M.dim,
          c1 * ((T a * T a * T c * T c).trace).re := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro d _ hdc; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hdc))]; ring
            · intro hc; exact absurd (Finset.mem_univ c) hc
          · intro b _ hba
            refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba))]; ring
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = c1 * S_sq := hpull2 c1 _
  have hP2 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      (if a = c then c2 else 0) * (if b = d then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re) = c2 * S_sq := by
    calc _ = ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          c2 * ((T b * T a * T a * T b).trace).re := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single a]
          · simp only [↓reduceIte]
            rw [Finset.sum_eq_single b]
            · simp
            · intro d _ hdb; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hdb))]; ring
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro c _ hca
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hca))]; ring
          · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = c2 * ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T b * T a * T a * T b).trace).re := hpull2 c2 _
      _ = c2 * S_sq := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [show T b * T a * T a * T b = T b * (T a * T a * T b) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
  have hP3 : (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      (if a = d then c3 else 0) * (if b = c then (1 : ℝ) else 0) *
        ((T b * T a * T c * T d).trace).re) = c3 * S_int := by
    calc _ = ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          c3 * ((T b * T a * T b * T a).trace).re := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · simp
            · intro d _ hda; rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hda))]; ring
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro c _ hcb
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hcb))]; ring
          · intro hb; exact absurd (Finset.mem_univ b) hb
      _ = c3 * ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T b * T a * T b * T a).trace).re := hpull2 c3 _
      _ = c3 * S_int := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          congr 1
          rw [show T b * T a * T b * T a = T b * (T a * T b * T a) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
  have hsplit3 : ∀ (f1 f2 f3 : Fin M.dim → Fin M.dim → Fin M.dim → Fin M.dim → ℝ),
      (∑ a, ∑ b, ∑ c, ∑ d, (f1 a b c d + f2 a b c d + f3 a b c d)) =
      (∑ a, ∑ b, ∑ c, ∑ d, f1 a b c d) + (∑ a, ∑ b, ∑ c, ∑ d, f2 a b c d) +
        (∑ a, ∑ b, ∑ c, ∑ d, f3 a b c d) := by
    intro f1 f2 f3
    simp_rw [Finset.sum_add_distrib]
  rw [hsplit3, hP1, hP2, hP3]

private lemma gauss_lie_sq_inner_lin_4sum (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1) (c₁ c₂ : ι_f → ℝ) (i j k l : ι_f) :
    (∫ z, (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
        (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d)))) ∂(centeredGaussProb (colorDiagMat e A))) =
    c₁ i * c₁ j * c₂ k * c₂ l *
      (C i j * C k l * lieCasimirSqNorm T +
       C i k * C j l * lieCasimirSqNorm T +
       C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) := by
  have hQ : (colorDiagMat e A).IsHermitian := colorDiagMat_isHermitian e A hA
  have hQlo := colorDiagMat_coercive e A c_min hlo
  have hCov : colorDiagMat e A * colorDiagMat e C = 1 := colorDiagMat_mul_eq_one e A C hAC
  have hwick := centeredGaussProb_wick_moments (colorDiagMat e A) (colorDiagMat e C) hQ c_min hc_pos hQlo hCov
  have h4int : (∫ z, (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
        (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d)))) ∂(centeredGaussProb (colorDiagMat e A))) =
      ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
        (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
          (colorDiagMat e C (e (i, a)) (e (j, b)) * colorDiagMat e C (e (k, c)) (e (l, d)) +
           colorDiagMat e C (e (i, a)) (e (k, c)) * colorDiagMat e C (e (j, b)) (e (l, d)) +
           colorDiagMat e C (e (i, a)) (e (l, d)) * colorDiagMat e C (e (j, b)) (e (k, c))) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
      (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun c _ =>
      integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [MeasureTheory.integral_const_mul, (hwick.2.2 _ _ _ _).2]
  rw [h4int]
  let S_sq : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T a * T b * T b).trace).re
  let S_int : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((T a * T b * T a * T b).trace).re
  have hJ : lieCasimirSqNorm T = S_sq := lieCasimirSqNorm_eq_trace_sum_pge T hskew
  have hW : lieAnticommSqSum T = 2 * S_sq + 2 * S_int := by
    unfold lieAnticommSqSum; dsimp only [S_sq, S_int]
    simp_rw [fun a b => skew_anticomm_frobNormSq_pge (T a) (T b) (hskew a) (hskew b),
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsplit : ∀ a b c d : Fin M.dim,
      (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
        (colorDiagMat e C (e (i, a)) (e (j, b)) * colorDiagMat e C (e (k, c)) (e (l, d)) +
         colorDiagMat e C (e (i, a)) (e (k, c)) * colorDiagMat e C (e (j, b)) (e (l, d)) +
         colorDiagMat e C (e (i, a)) (e (l, d)) * colorDiagMat e C (e (j, b)) (e (k, c))) =
      (c₁ i * c₁ j * c₂ k * c₂ l) *
        ((if a = b then C i j * C k l else 0) * (if c = d then (1 : ℝ) else 0) *
          ((T b * T a * T c * T d).trace).re +
         (if a = c then C i k * C j l else 0) * (if b = d then (1 : ℝ) else 0) *
          ((T b * T a * T c * T d).trace).re +
         (if a = d then C i l * C j k else 0) * (if b = c then (1 : ℝ) else 0) *
          ((T b * T a * T c * T d).trace).re) := fun a b c d => by
    rw [colorDiagMat_apply_eq, colorDiagMat_apply_eq, colorDiagMat_apply_eq,
      colorDiagMat_apply_eq, colorDiagMat_apply_eq, colorDiagMat_apply_eq]
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.mul_sum]
  rw [trace_4sum_pairings_pge M T (C i j * C k l) (C i k * C j l) (C i l * C j k)]
  change _ = _
  rw [hJ, hW]; ring

/-- Exact bilinear fourth-moment Gaussian identity for arbitrary linear combinations
`X₁(z) = ∑_i c₁ i • Z_i(z)` and `X₂(z) = ∑_j c₂ j • Z_j(z)`:
`E[⟨X₁², X₂²⟩] = (c₁ᵀ C c₁) (c₂ᵀ C c₂) J + (c₁ᵀ C c₂)² (W / 2)`. -/
public theorem gauss_lie_sq_inner_lin (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1) (c₁ c₂ : ι_f → ℝ) :
    let Q_full := colorDiagMat e A
    let μ := centeredGaussProb Q_full
    let X₁ : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z => ∑ i : ι_f, (c₁ i : ℂ) • gaussLieField T e z i
    let X₂ : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z => ∑ j : ι_f, (c₂ j : ℂ) • gaussLieField T e z j
    let v11 : ℝ := ∑ i : ι_f, ∑ j : ι_f, c₁ i * c₁ j * C i j
    let v22 : ℝ := ∑ i : ι_f, ∑ j : ι_f, c₂ i * c₂ j * C i j
    let v12 : ℝ := ∑ i : ι_f, ∑ j : ι_f, c₁ i * c₂ j * C i j
    Integrable (fun z => frobInner (X₁ z ^ 2) (X₂ z ^ 2)) μ ∧
    ∫ z, frobInner (X₁ z ^ 2) (X₂ z ^ 2) ∂μ =
      v11 * v22 * lieCasimirSqNorm T + v12 ^ 2 * (lieAnticommSqSum T / 2) := by
  intro Q_full μ X₁ X₂ v11 v22 v12
  have hQ : Q_full.IsHermitian := colorDiagMat_isHermitian e A hA
  have hQlo := colorDiagMat_coercive e A c_min hlo
  have hCov : Q_full * colorDiagMat e C = 1 := colorDiagMat_mul_eq_one e A C hAC
  have hwick := centeredGaussProb_wick_moments Q_full (colorDiagMat e C) hQ c_min hc_pos hQlo hCov
  have hC_symm : ∀ i j : ι_f, C i j = C j i := by
    have hCT : Cᵀ = C := by
      have hA_symm : Aᵀ = A := by
        ext i j
        have := congrFun (congrFun hA i) j
        simpa [Matrix.conjTranspose_apply] using this
      have hAT_CT : Cᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul, hAC, Matrix.transpose_one]
      rw [hA_symm] at hAT_CT
      calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
        _ = Cᵀ * (A * C) := by rw [hAC]
        _ = (Cᵀ * A) * C := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * C := by rw [hAT_CT]
        _ = C := Matrix.one_mul _
    intro i j; exact (congrFun (congrFun hCT i) j).symm
  -- Rewrite `X₁(z)` as `∑ a, (∑ i, c₁ i * z(e(i,a))) • T_a`.
  have hX_eq : ∀ (c : ι_f → ℝ) (z : Fin N → ℝ),
      (∑ i : ι_f, (c i : ℂ) • gaussLieField T e z i) ^ 2 =
        ∑ i : ι_f, ∑ j : ι_f, ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          ((c i * c j * (z (e (i, a)) * z (e (j, b)))) : ℂ) • (T a * T b) := by
    intro c z
    have hlin : (∑ i : ι_f, (c i : ℂ) • gaussLieField T e z i) =
        ∑ i : ι_f, ∑ a : Fin M.dim, ((c i * z (e (i, a))) : ℂ) • T a := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold gaussLieField
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
    rw [sq, hlin, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
    congr 1; push_cast; ring
  have hinner_eq : ∀ z : Fin N → ℝ,
      frobInner (X₁ z ^ 2) (X₂ z ^ 2) =
        ∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
          ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
            (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
              (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d))) := by
    intro z
    dsimp only [X₁, X₂]
    rw [hX_eq c₁ z, hX_eq c₂ z, frobInner_sum_left_pge]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frobInner_sum_left_pge]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobInner_sum_right_pge]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [frobInner_sum_right_pge]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [frobInner_sum_left_pge]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_sum_left_pge]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [frobInner_sum_right_pge]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [frobInner_sum_right_pge]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [← Complex.ofReal_mul]
    rw [frobInner_smul_left_pge, frobInner_smul_right_pge]
    have htr : frobInner (T a * T b) (T c * T d) = ((T b * T a * T c * T d).trace).re := by
      unfold frobInner
      rw [Matrix.conjTranspose_mul, hskew a, hskew b]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [htr]; ring
  simp_rw [hinner_eq]
  have hint : Integrable (fun z : Fin N → ℝ =>
      ∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
            (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d)))) μ := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => ?_
    exact (hwick.2.2 (e (i, a)) (e (j, b)) (e (k, c)) (e (l, d))).1.const_mul _
  refine ⟨hint, ?_⟩
  -- Evaluate the integral term-by-term using the 4th Wick moment.
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ =>
    integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
      (hwick.2.2 _ _ _ _).1.const_mul _]
  have houter : ∀ i : ι_f,
      (∫ z, (∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
            (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d)))) ∂μ) =
      ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
        c₁ i * c₁ j * c₂ k * c₂ l *
          (C i j * C k l * lieCasimirSqNorm T +
           C i k * C j l * lieCasimirSqNorm T +
           C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) := by
    intro i
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ =>
      integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (hwick.2.2 _ _ _ _).1.const_mul _]
    exact Finset.sum_congr rfl fun l _ =>
      gauss_lie_sq_inner_lin_4sum M T hskew e A C hA c_min hc_pos hlo hAC c₁ c₂ i j k l
  have houter_sum : (∑ i : ι_f, ∫ z, (∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (c₁ i * c₁ j * c₂ k * c₂ l * ((T b * T a * T c * T d).trace).re) *
            (z (e (i, a)) * z (e (j, b)) * z (e (k, c)) * z (e (l, d)))) ∂μ) =
      ∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
        c₁ i * c₁ j * c₂ k * c₂ l *
          (C i j * C k l * lieCasimirSqNorm T +
           C i k * C j l * lieCasimirSqNorm T +
           C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) :=
    Finset.sum_congr rfl fun i _ => houter i
  rw [houter_sum]
  -- Factor the four site sums into `v11 * v22` and `v12 ^ 2`.
  have hS1 : (∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
      c₁ i * c₁ j * c₂ k * c₂ l * (C i j * C k l * lieCasimirSqNorm T)) =
      v11 * v22 * lieCasimirSqNorm T := by
    dsimp only [v11, v22]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS2 : (∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
      c₁ i * c₁ j * c₂ k * c₂ l * (C i k * C j l * lieCasimirSqNorm T)) =
      v12 ^ 2 * lieCasimirSqNorm T := by
    dsimp only [v12]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hS3 : (∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
      c₁ i * c₁ j * c₂ k * c₂ l * (C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T))) =
      v12 ^ 2 * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T) := by
    dsimp only [v12]
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc (∑ j : ι_f, ∑ k : ι_f, ∑ l : ι_f,
            c₁ i * c₁ j * c₂ k * c₂ l *
              (C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)))
        = ∑ j : ι_f, ∑ l : ι_f, ∑ k : ι_f,
            c₁ i * c₁ j * c₂ k * c₂ l *
              (C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ l : ι_f, ∑ j : ι_f, ∑ k : ι_f,
            c₁ i * c₁ j * c₂ k * c₂ l *
              (C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) := Finset.sum_comm
      _ = ∑ l : ι_f, (c₁ i * c₂ l * C i l * (∑ j : ι_f, ∑ k : ι_f, c₁ j * c₂ k * C j k)) *
            (lieAnticommSqSum T / 2 - lieCasimirSqNorm T) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul]
  have hadd : ∀ i j k l : ι_f,
      c₁ i * c₁ j * c₂ k * c₂ l *
        (C i j * C k l * lieCasimirSqNorm T +
         C i k * C j l * lieCasimirSqNorm T +
         C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) =
      c₁ i * c₁ j * c₂ k * c₂ l * (C i j * C k l * lieCasimirSqNorm T) +
      c₁ i * c₁ j * c₂ k * c₂ l * (C i k * C j l * lieCasimirSqNorm T) +
      c₁ i * c₁ j * c₂ k * c₂ l * (C i l * C j k * (lieAnticommSqSum T / 2 - lieCasimirSqNorm T)) :=
    fun _ _ _ _ => by ring
  simp_rw [hadd, Finset.sum_add_distrib]
  rw [hS1, hS2, hS3]; ring

/-- Atomic degree-1, 2, 3, and 4 Gaussian moments for `gaussLieField T e z i` under
`centeredGaussProb (colorDiagMat e A)`. -/
private lemma gauss_lie_atomic_moments (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1) :
    let Q_full := colorDiagMat e A
    let μ := centeredGaussProb Q_full
    let Z := gaussLieField T e
    (∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i)) μ ∧
      ∫ z, frobInner M₀ (Z z i) ∂μ = 0) ∧
    (∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i * Z z j)) μ ∧
      ∫ z, frobInner M₀ (Z z i * Z z j) ∂μ = C i j * frobInner M₀ (lieCasimirMat T)) ∧
    (∀ (U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner (U * Z z i + Z z i * U) (V * Z z j + Z z j * V)) μ ∧
      ∫ z, frobInner (U * Z z i + Z z i * U) (V * Z z j + Z z j * V) ∂μ =
        C i j * lieAnticommBilin T U V) ∧
    (∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j k : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i * Z z j * Z z k)) μ ∧
      ∫ z, frobInner M₀ (Z z i * Z z j * Z z k) ∂μ = 0) ∧
    (∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner (U * Z z i + Z z i * U) (Z z j ^ 2)) μ ∧
      ∫ z, frobInner (U * Z z i + Z z i * U) (Z z j ^ 2) ∂μ = 0) ∧
    (∀ i : ι_f,
      Integrable (fun z => frobNormSq (Z z i)) μ ∧
      ∫ z, frobNormSq (Z z i) ∂μ = (M.dim : ℝ) * C i i) ∧
    (∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U ^ 2 * Z z i + U * Z z i * U + Z z i * U ^ 2)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U ^ 2 * Z z i + U * Z z i * U + Z z i * U ^ 2) ∂μ =
        ∑ a : Fin M.dim, frobInner (T a) (U ^ 2 * T a + U * T a * U + T a * U ^ 2)) ∧
    (∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U * Z z i ^ 2 + Z z i * U * Z z i + Z z i ^ 2 * U)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U * Z z i ^ 2 + Z z i * U * Z z i + Z z i ^ 2 * U) ∂μ = 0) ∧
    (∀ i : ι_f,
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3) ∂μ =
        -C i i * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) := by
  intro Q_full μ Z
  have hQ : Q_full.IsHermitian := colorDiagMat_isHermitian e A hA
  have hQlo := colorDiagMat_coercive e A c_min hlo
  have hCov : Q_full * colorDiagMat e C = 1 := colorDiagMat_mul_eq_one e A C hAC
  have hwick := centeredGaussProb_wick_moments Q_full (colorDiagMat e C) hQ c_min hc_pos hQlo hCov
  have h3 := centeredGaussProb_third_moment Q_full (colorDiagMat e C) hQ c_min hc_pos hQlo hCov
  have hAC_diag : ∀ i : ι_f, ∑ j : ι_f, A i j * C j i = 1 := fun i => by
    have := congrFun (congrFun hAC i) i
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  -- 1. Linear moment
  have h1 : ∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i)) μ ∧ ∫ z, frobInner M₀ (Z z i) ∂μ = 0 := by
    intro M₀ i
    have heq : ∀ z, frobInner M₀ (Z z i) = ∑ a : Fin M.dim, frobInner M₀ (T a) * z (e (i, a)) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_smul_right_pge, mul_comm]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => (hwick.1 (e (i, a))).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => (hwick.1 (e (i, a))).1.const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MeasureTheory.integral_const_mul, (hwick.1 (e (i, a))).2, mul_zero]
  -- 2. Quadratic matrix product moment
  have h2 : ∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i * Z z j)) μ ∧
      ∫ z, frobInner M₀ (Z z i * Z z j) ∂μ = C i j * frobInner M₀ (lieCasimirMat T) := by
    intro M₀ i j
    have heq : ∀ z, frobInner M₀ (Z z i * Z z j) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          frobInner M₀ (T a * T b) * (z (e (i, a)) * z (e (j, b))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [Finset.sum_mul, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        frobInner_smul_right_pge, mul_comm]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hwick.2.1 _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hwick.2.1 _ _).1.const_mul _]
    have hinner : ∀ a : Fin M.dim,
        (∫ z, (∑ b : Fin M.dim, frobInner M₀ (T a * T b) * (z (e (i, a)) * z (e (j, b)))) ∂μ) =
        C i j * frobInner M₀ ((T a) ^ 2) := by
      intro a
      rw [MeasureTheory.integral_finsetSum _ fun b _ => (hwick.2.1 _ _).1.const_mul _]
      rw [Finset.sum_eq_single a]
      · rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2, colorDiagMat_apply_eq]
        simp only [↓reduceIte, sq]; ring
      · intro b _ hba
        rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2]
        unfold colorDiagMat; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        dsimp only []
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba)), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.mul_sum]
    unfold lieCasimirMat; rw [frobInner_sum_right_pge]
  -- 3. Anticommutator covariance
  have h3a : ∀ (U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner (U * Z z i + Z z i * U) (V * Z z j + Z z j * V)) μ ∧
      ∫ z, frobInner (U * Z z i + Z z i * U) (V * Z z j + Z z j * V) ∂μ =
        C i j * lieAnticommBilin T U V := by
    intro U V i j
    have heq : ∀ z, frobInner (U * Z z i + Z z i * U) (V * Z z j + Z z j * V) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          frobInner (U * T a + T a * U) (V * T b + T b * V) * (z (e (i, a)) * z (e (j, b))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul,
        ← smul_add, frobInner_smul_left_pge, frobInner_smul_right_pge]
      ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hwick.2.1 _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hwick.2.1 _ _).1.const_mul _]
    have hinner : ∀ a : Fin M.dim,
        (∫ z, (∑ b : Fin M.dim,
          frobInner (U * T a + T a * U) (V * T b + T b * V) * (z (e (i, a)) * z (e (j, b)))) ∂μ) =
        C i j * frobInner (U * T a + T a * U) (V * T a + T a * V) := by
      intro a
      rw [MeasureTheory.integral_finsetSum _ fun b _ => (hwick.2.1 _ _).1.const_mul _]
      rw [Finset.sum_eq_single a]
      · rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2, colorDiagMat_apply_eq]
        simp only [↓reduceIte]; ring
      · intro b _ hba
        rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2]
        unfold colorDiagMat; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        dsimp only []
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba)), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.mul_sum]
    rfl
  -- 4. Degree-3 matrix product vanishes
  have h4 : ∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j k : ι_f),
      Integrable (fun z => frobInner M₀ (Z z i * Z z j * Z z k)) μ ∧
      ∫ z, frobInner M₀ (Z z i * Z z j * Z z k) ∂μ = 0 := by
    intro M₀ i j k
    have heq : ∀ z, frobInner M₀ (Z z i * Z z j * Z z k) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim,
          frobInner M₀ (T a * T b * T c) * (z (e (i, a)) * z (e (j, b)) * z (e (k, c))) := by
      intro z; dsimp only [Z, gaussLieField]
      have hprod : (∑ a : Fin M.dim, (z (e (i, a)) : ℂ) • T a) *
          (∑ b : Fin M.dim, (z (e (j, b)) : ℂ) • T b) *
          (∑ c : Fin M.dim, (z (e (k, c)) : ℂ) • T c) =
          ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim,
            ((z (e (i, a)) * z (e (j, b)) * z (e (k, c))) : ℂ) • (T a * T b * T c) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hstep : (((z (e (i, a)) : ℂ) • T a) * ∑ b : Fin M.dim, (z (e (j, b)) : ℂ) • T b) =
            ∑ b : Fin M.dim, (((z (e (i, a)) : ℂ) • T a) * ((z (e (j, b)) : ℂ) • T b)) :=
          Finset.mul_sum _ _ _
        rw [hstep, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
        congr 1; push_cast; ring
      rw [hprod, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [← Complex.ofReal_mul]
      rw [frobInner_smul_right_pge]; ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MeasureTheory.integral_const_mul, (h3 _ _ _).2, mul_zero]
  -- 5. Cross degree-3 `{U, Z_i}` against `Z_j²` vanishes
  have h5 : ∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j : ι_f),
      Integrable (fun z => frobInner (U * Z z i + Z z i * U) (Z z j ^ 2)) μ ∧
      ∫ z, frobInner (U * Z z i + Z z i * U) (Z z j ^ 2) ∂μ = 0 := by
    intro U i j
    have heq : ∀ z, frobInner (U * Z z i + Z z i * U) (Z z j ^ 2) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim,
          frobInner (U * T a + T a * U) (T b * T c) *
            (z (e (i, a)) * z (e (j, b)) * z (e (j, c))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [sq, Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, ← Complex.ofReal_mul, frobInner_smul_left_pge, frobInner_smul_right_pge]
      ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MeasureTheory.integral_const_mul, (h3 _ _ _).2, mul_zero]
  -- 6. Haar quadratic `E[‖Z_i‖²] = d * C_ii`
  have h6 : ∀ i : ι_f,
      Integrable (fun z => frobNormSq (Z z i)) μ ∧
      ∫ z, frobNormSq (Z z i) ∂μ = (M.dim : ℝ) * C i i := by
    intro i
    have heq : ∀ z, frobNormSq (Z z i) = ∑ a : Fin M.dim, z (e (i, a)) * z (e (i, a)) := by
      intro z; unfold frobNormSq; dsimp only [Z, gaussLieField]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [frobInner_sum_right_pge, Finset.sum_eq_single a]
      · rw [frobInner_smul_left_pge, frobInner_smul_right_pge, horth a a]; simp
      · intro b _ hba
        rw [frobInner_smul_left_pge, frobInner_smul_right_pge, horth a b,
          ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba))]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun a _ => (hwick.2.1 _ _).1, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun a _ => (hwick.2.1 _ _).1]
    have hterm : ∀ a : Fin M.dim, (∫ z, z (e (i, a)) * z (e (i, a)) ∂μ) = C i i := fun a => by
      rw [(hwick.2.1 _ _).2, colorDiagMat_apply_eq]; simp
    rw [Finset.sum_congr rfl fun a _ => hterm a]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- 7. Cubic linear-in-`Z` pairing `E[⟨(AZ)_i, U² Z_i + U Z_i U + Z_i U²⟩]`
  have h7 : ∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U ^ 2 * Z z i + U * Z z i * U + Z z i * U ^ 2)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U ^ 2 * Z z i + U * Z z i * U + Z z i * U ^ 2) ∂μ =
        ∑ a : Fin M.dim, frobInner (T a) (U ^ 2 * T a + U * T a * U + T a * U ^ 2) := by
    intro U i
    have heq : ∀ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U ^ 2 * Z z i + U * Z z i * U + Z z i * U ^ 2) =
        ∑ j : ι_f, ∑ a : Fin M.dim, ∑ b : Fin M.dim,
          (A i j * frobInner (T a) (U ^ 2 * T b + U * T b * U + T b * U ^ 2)) *
            (z (e (j, a)) * z (e (i, b))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_sum_left_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, frobInner_sum_right_pge,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← smul_add,
        ← smul_add, frobInner_smul_left_pge, frobInner_smul_right_pge]
      ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hwick.2.1 _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => (hwick.2.1 _ _).1.const_mul _]
    have hinner : ∀ j : ι_f,
        (∫ z, (∑ a : Fin M.dim, ∑ b : Fin M.dim,
          (A i j * frobInner (T a) (U ^ 2 * T b + U * T b * U + T b * U ^ 2)) *
            (z (e (j, a)) * z (e (i, b)))) ∂μ) =
        (A i j * C j i) *
          ∑ a : Fin M.dim, frobInner (T a) (U ^ 2 * T a + U * T a * U + T a * U ^ 2) := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        (hwick.2.1 _ _).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun b _ => (hwick.2.1 _ _).1.const_mul _]
      rw [Finset.sum_eq_single a]
      · rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2, colorDiagMat_apply_eq]
        simp only [↓reduceIte]; ring
      · intro b _ hba
        rw [MeasureTheory.integral_const_mul, (hwick.2.1 _ _).2]
        unfold colorDiagMat; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        dsimp only []
        rw [ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hba)), mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [Finset.sum_congr rfl fun j _ => hinner j, ← Finset.sum_mul, hAC_diag i, one_mul]
  -- 8. Cubic degree-3 in `Z` vanishes
  have h8 : ∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i : ι_f),
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U * Z z i ^ 2 + Z z i * U * Z z i + Z z i ^ 2 * U)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U * Z z i ^ 2 + Z z i * U * Z z i + Z z i ^ 2 * U) ∂μ = 0 := by
    intro U i
    have heq : ∀ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
        (U * Z z i ^ 2 + Z z i * U * Z z i + Z z i ^ 2 * U) =
        ∑ j : ι_f, ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim,
          (A i j * frobInner (T a) (U * T b * T c + T b * U * T c + T b * T c * U)) *
            (z (e (j, a)) * z (e (i, b)) * z (e (i, c))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_sum_left_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsq : U * (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) ^ 2 +
          (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) * U *
            (∑ c : Fin M.dim, (z (e (i, c)) : ℂ) • T c) +
          (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) ^ 2 * U =
          ∑ b : Fin M.dim, ∑ c : Fin M.dim,
            ((z (e (i, b)) * z (e (i, c))) : ℂ) • (U * T b * T c + T b * U * T c + T b * T c * U) := by
        have ht1 : U * (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) ^ 2 =
            ∑ b : Fin M.dim, ∑ c : Fin M.dim,
              ((z (e (i, b)) * z (e (i, c))) : ℂ) • (U * T b * T c) := by
          rw [sq, Finset.sum_mul, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul,
            ← Complex.ofReal_mul, Matrix.mul_assoc]
        have ht2 : (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) * U *
            (∑ c : Fin M.dim, (z (e (i, c)) : ℂ) • T c) =
            ∑ b : Fin M.dim, ∑ c : Fin M.dim,
              ((z (e (i, b)) * z (e (i, c))) : ℂ) • (T b * U * T c) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
        have ht3 : (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) ^ 2 * U =
            ∑ b : Fin M.dim, ∑ c : Fin M.dim,
              ((z (e (i, b)) * z (e (i, c))) : ℂ) • (T b * T c * U) := by
          rw [sq, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, smul_smul,
            ← Complex.ofReal_mul]
        rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => by rw [smul_add, smul_add]
      rw [hsq, frobInner_sum_right_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_sum_right_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [frobInner_smul_left_pge, ← Complex.ofReal_mul, frobInner_smul_right_pge]; ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        (h3 _ _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      integrable_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun c _ => (h3 _ _ _).1.const_mul _]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [MeasureTheory.integral_const_mul, (h3 _ _ _).2, mul_zero]
  -- 9. Cubic `E[⟨(AZ)_i, Z_i³⟩] = -C_ii (J + W / 2)`
  have h9 : ∀ i : ι_f,
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3) ∂μ =
        -C i i * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := by
    intro i
    have heq : ∀ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3) =
        ∑ j : ι_f, ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (-A i j * ((T a * T b * T c * T d).trace).re) *
            (z (e (j, a)) * z (e (i, b)) * z (e (i, c)) * z (e (i, d))) := by
      intro z; dsimp only [Z, gaussLieField]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_sum_left_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hcube : (∑ b : Fin M.dim, (z (e (i, b)) : ℂ) • T b) ^ 3 =
          ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
            ((z (e (i, b)) * z (e (i, c)) * z (e (i, d))) : ℂ) • (T b * T c * T d) := by
        rw [pow_three, ← Matrix.mul_assoc, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hstep : (((z (e (i, b)) : ℂ) • T b) * ∑ c : Fin M.dim, (z (e (i, c)) : ℂ) • T c) =
            ∑ c : Fin M.dim, (((z (e (i, b)) : ℂ) • T b) * ((z (e (i, c)) : ℂ) • T c)) :=
          Finset.mul_sum _ _ _
        rw [hstep, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
        congr 1; push_cast; ring
      rw [hcube, frobInner_sum_right_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_sum_right_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [frobInner_sum_right_pge, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [← Complex.ofReal_mul]
      rw [frobInner_smul_left_pge, frobInner_smul_right_pge]
      have htr : frobInner (T a) (T b * T c * T d) = -((T a * T b * T c * T d).trace).re := by
        unfold frobInner
        rw [hskew a]
        simp only [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, Matrix.mul_assoc]
      rw [htr]; ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun a _ =>
      integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _]
    have hinner : ∀ j : ι_f,
        (∫ z, (∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
          (-A i j * ((T a * T b * T c * T d).trace).re) *
            (z (e (j, a)) * z (e (i, b)) * z (e (i, c)) * z (e (i, d)))) ∂μ) =
        -(A i j * C j i) * C i i * threePairingQuarticTrace M T := by
      intro j
      rw [MeasureTheory.integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
        integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
          (hwick.2.2 _ _ _ _).1.const_mul _]
      unfold threePairingQuarticTrace
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
        integrable_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
        (hwick.2.2 _ _ _ _).1.const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun d _ => (hwick.2.2 _ _ _ _).1.const_mul _,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [MeasureTheory.integral_const_mul, (hwick.2.2 _ _ _ _).2,
        colorDiagMat_apply_eq, colorDiagMat_apply_eq, colorDiagMat_apply_eq,
        colorDiagMat_apply_eq, colorDiagMat_apply_eq, colorDiagMat_apply_eq]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun j _ => hinner j]
    have hpull : (∑ j : ι_f, -(A i j * C j i) * C i i * threePairingQuarticTrace M T) =
        -(∑ j : ι_f, A i j * C j i) * C i i * threePairingQuarticTrace M T := by
      rw [neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hpull, hAC_diag i, (lie_casimir_W_J_identities M T hskew hcas).1]; ring
  exact ⟨h1, h2, h3a, h4, h5, h6, h7, h8, h9⟩

private lemma physical_schur_Y_comb_pge (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f]
    (A C : Matrix ι_f ι_f ℝ)
    (hA_symm : ∀ i j : ι_f, A i j = A j i)
    (hC_symm : ∀ i j : ι_f, C i j = C j i)
    (hAC : A * C = 1)
    (Y : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hY_skew : ∀ i : ι_f, (Y i)ᴴ = -Y i)
    (hcasY : ∀ i : ι_f, ∑ a : Fin M.dim, frobNormSq (matAd (Y i) (T a)) = M.cG * frobNormSq (Y i)) :
    (∑ i : ι_f, ∑ j : ι_f, A i j * C i j * lieAnticommBilin T (Y i) (Y j)) / 8 +
    (∑ i : ι_f, ∑ a : Fin M.dim,
      frobInner (T a) (Y i ^ 2 * T a + Y i * T a * Y i + T a * Y i ^ 2)) / 6 +
    (M.cG / 24) * (∑ i : ι_f, frobNormSq (Y i)) =
    -(1 / 16 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
      A i j * C i j * lieAnticommBilin T (Y i - Y j) (Y i - Y j) := by
  have hM_symm : ∀ i j : ι_f, A i j * C i j = A j i * C j i := fun i j => by
    rw [hA_symm i j, hC_symm i j]
  have hM_row : ∀ i : ι_f, ∑ j : ι_f, A i j * C i j = 1 := fun i => by
    have hdiag := congrFun (congrFun hAC i) i
    simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at hdiag
    convert hdiag using 1
    exact Finset.sum_congr rfl fun j _ => by rw [hC_symm i j]
  have hper_a : ∀ a : Fin M.dim,
      (∑ i : ι_f,
        (frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a) / 6 +
         frobNormSq (matAd (Y i) (T a)) / 24)) +
      (1 / 8 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
        (A i j * C i j) * frobInner (Y i * T a + T a * Y i) (Y j * T a + T a * Y j) =
      -(1 / 16 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
        (A i j * C i j) * frobNormSq ((Y i - Y j) * T a + T a * (Y i - Y j)) := by
    intro a
    have hcas_sum : (∑ i : ι_f,
          (frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a) / 6 +
           frobNormSq (matAd (Y i) (T a)) / 24)) =
        -(1 / 8 : ℝ) * ∑ i : ι_f, frobNormSq (Y i * T a + T a * Y i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ =>
        casimir_cubic_haar_anticomm_identity (Y i) (T a) (hY_skew i) (hskew a)
    rw [hcas_sum]
    exact haar_cubic_quad_anticomm_diff_identity (fun i j => A i j * C i j) hM_symm hM_row (T a) Y
  have hsum_a := Finset.sum_congr (s₁ := Finset.univ) rfl fun a _ => hper_a a
  have hLHS_a : (∑ a : Fin M.dim,
      ((∑ i : ι_f,
        (frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a) / 6 +
         frobNormSq (matAd (Y i) (T a)) / 24)) +
       (1 / 8 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
         (A i j * C i j) * frobInner (Y i * T a + T a * Y i) (Y j * T a + T a * Y j))) =
      (∑ i : ι_f, ∑ j : ι_f, A i j * C i j * lieAnticommBilin T (Y i) (Y j)) / 8 +
      (∑ i : ι_f, ∑ a : Fin M.dim,
        frobInner (T a) (Y i ^ 2 * T a + Y i * T a * Y i + T a * Y i ^ 2)) / 6 +
      (M.cG / 24) * (∑ i : ι_f, frobNormSq (Y i)) := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ a : Fin M.dim, ∑ i : ι_f,
          (frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a) / 6 +
           frobNormSq (matAd (Y i) (T a)) / 24)) =
        (∑ i : ι_f, ∑ a : Fin M.dim,
          frobInner (T a) (Y i ^ 2 * T a + Y i * T a * Y i + T a * Y i ^ 2)) / 6 +
        (M.cG / 24) * (∑ i : ι_f, frobNormSq (Y i)) := by
      rw [Finset.sum_comm]
      have hsplit : (∑ i : ι_f, ∑ a : Fin M.dim,
            (frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a) / 6 +
             frobNormSq (matAd (Y i) (T a)) / 24)) =
          (∑ i : ι_f, ∑ a : Fin M.dim,
            frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a)) / 6 +
          (∑ i : ι_f, ∑ a : Fin M.dim, frobNormSq (matAd (Y i) (T a))) / 24 := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hsplit]
      have h1a : (∑ i : ι_f, ∑ a : Fin M.dim,
            frobInner (T a) (T a * Y i ^ 2 + Y i * T a * Y i + Y i ^ 2 * T a)) =
          ∑ i : ι_f, ∑ a : Fin M.dim,
            frobInner (T a) (Y i ^ 2 * T a + Y i * T a * Y i + T a * Y i ^ 2) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by congr 1; abel
      have h1b : (∑ i : ι_f, ∑ a : Fin M.dim, frobNormSq (matAd (Y i) (T a))) / 24 =
          (M.cG / 24) * (∑ i : ι_f, frobNormSq (Y i)) := by
        rw [Finset.sum_congr rfl fun i _ => hcasY i, ← Finset.mul_sum]; ring
      rw [h1a, h1b]
    have h2 : (∑ a : Fin M.dim, (1 / 8 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
          (A i j * C i j) * frobInner (Y i * T a + T a * Y i) (Y j * T a + T a * Y j)) =
        (∑ i : ι_f, ∑ j : ι_f, A i j * C i j * lieAnticommBilin T (Y i) (Y j)) / 8 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hswap : (∑ i : ι_f, ∑ a : Fin M.dim, ∑ j : ι_f,
            (A i j * C i j) * frobInner (Y i * T a + T a * Y i) (Y j * T a + T a * Y j)) =
          ∑ i : ι_f, ∑ j : ι_f, A i j * C i j * lieAnticommBilin T (Y i) (Y j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]; rfl
      rw [hswap]; ring
    rw [h1, h2]; ring
  have hRHS_a : (∑ a : Fin M.dim, -(1 / 16 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
        (A i j * C i j) * frobNormSq ((Y i - Y j) * T a + T a * (Y i - Y j))) =
      -(1 / 16 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
        A i j * C i j * lieAnticommBilin T (Y i - Y j) (Y i - Y j) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum]; rfl
  rw [← hLHS_a, hsum_a, hRHS_a]

/-- Exact Gaussian expectation of the noncommutative matrix-square Schur kinetic/cubic/Haar
expression (`v1.tex §4`, formulas `(2) + (3)`):
`E[⟨D, A D⟩/8 + ⟨A Z, X³ - PV³⟩/6 + (c_G/24) ∑_i ‖X_i‖²]`
`= ⟨D₀, A D₀⟩/8 + ⟨D₀, A H⟩/4 - (1/16) ∑_{i,j} A_{ij} C_{ij} a(Y_i - Y_j, Y_i - Y_j)`
`  + ⟨H, A H⟩/8 + (W/16) ∑_{i,j} A_{ij} C_{ij}² - (W/8) ∑_i C_{ii}`. -/
public theorem physical_schur_gaussian_expect_formula (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1)
    (Y PV2 PV3 : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hY_mem : ∀ i : ι_f, Y i ∈ Submodule.span ℝ (Set.range T)) :
    let Q_full := colorDiagMat e A
    let μ := centeredGaussProb Q_full
    let Z := gaussLieField T e
    let X : (Fin N → ℝ) → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z i => Y i + Z z i
    let D : (Fin N → ℝ) → ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z i => (X z i) ^ 2 - PV2 i
    let D0 : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun i => (Y i) ^ 2 - PV2 i
    let H : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i => (C i i : ℂ) • lieCasimirMat T
    ∫ z, ((∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D z i) (D z j)) / 8 +
          (∑ i : ι_f, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((X z i) ^ 3 - PV3 i)) / 6 +
          (M.cG / 24) * ∑ i : ι_f, frobNormSq (X z i)) ∂μ =
      (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D0 i) (D0 j)) / 8 +
      (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D0 i) (H j)) / 4 -
      (1 / 16 : ℝ) * ∑ i : ι_f, ∑ j : ι_f,
        A i j * C i j * lieAnticommBilin T (Y i - Y j) (Y i - Y j) +
      (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (H i) (H j)) / 8 +
      (lieAnticommSqSum T / 16) * ∑ i : ι_f, ∑ j : ι_f, A i j * (C i j) ^ 2 -
      (lieAnticommSqSum T / 8) * ∑ i : ι_f, C i i := by
  intro Q_full μ Z X D D0 H
  have hQ : Q_full.IsHermitian := colorDiagMat_isHermitian e A hA
  have hQlo := colorDiagMat_coercive e A c_min hlo
  have hCov : Q_full * colorDiagMat e C = 1 := colorDiagMat_mul_eq_one e A C hAC
  have hmom := gauss_lie_atomic_moments M T hskew horth hcas e A C hA c_min hc_pos hlo hAC
  have hmet := lie_metric_identities M T hskew horth hclosed hsimple hcas
  have hWJ := lie_casimir_W_J_identities M T hskew hcas
  have hA_symm : ∀ i j : ι_f, A i j = A j i := fun i j => by
    have := congrFun (congrFun hA j) i
    simpa [Matrix.conjTranspose_apply] using this
  have hC_symm : ∀ i j : ι_f, C i j = C j i := by
    have hA_T : Aᵀ = A := by ext i j; exact hA_symm j i
    have hCT : Cᵀ = C := by
      have hAT_CT : Cᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul, hAC, Matrix.transpose_one]
      rw [hA_T] at hAT_CT
      calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
        _ = Cᵀ * (A * C) := by rw [hAC]
        _ = (Cᵀ * A) * C := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * C := by rw [hAT_CT]
        _ = C := Matrix.one_mul _
    intro i j; exact (congrFun (congrFun hCT i) j).symm
  have hY_skew : ∀ i, (Y i)ᴴ = -Y i := fun i => span_skew_pge T hskew (Y i) (hY_mem i)
  have hprob : IsProbabilityMeasure μ :=
    centeredGaussProb_isProb Q_full hQ c_min hc_pos hQlo
  have hconst_int : ∀ c : ℝ, Integrable (fun _ : Fin N → ℝ => c) μ := fun c =>
    MeasureTheory.integrable_const c
  have hconst_eval : ∀ c : ℝ, ∫ _ : Fin N → ℝ, c ∂μ = c := fun c => by
    simp [MeasureTheory.integral_const]
  -- Part A: `E[⟨D_i, D_j⟩]`
  have hDD : ∀ i j : ι_f,
      Integrable (fun z => frobInner (D z i) (D z j)) μ ∧
      ∫ z, frobInner (D z i) (D z j) ∂μ =
        frobInner (D0 i) (D0 j) + frobInner (D0 i) (H j) + frobInner (H i) (D0 j) +
        C i j * lieAnticommBilin T (Y i) (Y j) +
        frobInner (H i) (H j) + (C i j) ^ 2 * (lieAnticommSqSum T / 2) := by
    intro i j
    have hD_split : ∀ (z : Fin N → ℝ) (k : ι_f),
        D z k = D0 k + (Y k * Z z k + Z z k * Y k) + Z z k ^ 2 := fun z k => by
      dsimp only [D, D0, X]; rw [sq, sq, sq]; noncomm_ring
    have hexp : ∀ z, frobInner (D z i) (D z j) =
        frobInner (D0 i) (D0 j) +
        frobInner (D0 i) (Y j * Z z j + Z z j * Y j) +
        frobInner (D0 i) (Z z j ^ 2) +
        frobInner (Y i * Z z i + Z z i * Y i) (D0 j) +
        frobInner (Y i * Z z i + Z z i * Y i) (Y j * Z z j + Z z j * Y j) +
        frobInner (Y i * Z z i + Z z i * Y i) (Z z j ^ 2) +
        frobInner (Z z i ^ 2) (D0 j) +
        frobInner (Z z i ^ 2) (Y j * Z z j + Z z j * Y j) +
        frobInner (Z z i ^ 2) (Z z j ^ 2) := fun z => by
      rw [hD_split z i, hD_split z j]
      simp only [frobInner_add_left_pge, frobInner_add_right_pge]
      ring
    -- Linear terms vanish
    have hlin_r : ∀ (M₀ U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (k : ι_f),
        Integrable (fun z => frobInner M₀ (U * Z z k + Z z k * U)) μ ∧
        ∫ z, frobInner M₀ (U * Z z k + Z z k * U) ∂μ = 0 := by
      intro M₀ U k
      have heq : ∀ z, frobInner M₀ (U * Z z k + Z z k * U) =
          frobInner (Uᴴ * M₀ + M₀ * Uᴴ) (Z z k) := fun z => by
        unfold frobInner
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
          Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        congr 1
        · simp only [Matrix.mul_assoc]
        · congr 1
          rw [show M₀ᴴ * (Z z k * U) = (M₀ᴴ * Z z k) * U by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      simp_rw [heq]; exact hmom.1 _ k
    have h4ij : Integrable (fun z => frobInner (Z z i ^ 2) (Z z j ^ 2)) μ ∧
        ∫ z, frobInner (Z z i ^ 2) (Z z j ^ 2) ∂μ =
          frobInner (H i) (H j) + (C i j) ^ 2 * (lieAnticommSqSum T / 2) := by
      let δi : ι_f → ℝ := fun k => if k = i then 1 else 0
      let δj : ι_f → ℝ := fun k => if k = j then 1 else 0
      have hgl := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC δi δj
      have hXi : ∀ z, (∑ k : ι_f, (δi k : ℂ) • gaussLieField T e z k) = Z z i := fun z => by
        rw [Finset.sum_eq_single i]
        · simp [δi, Z]
        · intro k _ hki; simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hXj : ∀ z, (∑ k : ι_f, (δj k : ℂ) • gaussLieField T e z k) = Z z j := fun z => by
        rw [Finset.sum_eq_single j]
        · simp [δj, Z]
        · intro k _ hkj; simp [δj, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hv11 : (∑ k : ι_f, ∑ l : ι_f, δi k * δi l * C k l) = C i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [δi]
          · intro l _ hli; simp [δi, hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hv22 : (∑ k : ι_f, ∑ l : ι_f, δj k * δj l * C k l) = C j j := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · simp [δj]
          · intro l _ hlj; simp [δj, hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; refine Finset.sum_eq_zero fun l _ => by simp [δj, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hv12 : (∑ k : ι_f, ∑ l : ι_f, δi k * δj l * C k l) = C i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [δi, δj]
          · intro l _ hlj; simp [δj, hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hHH : frobInner (H i) (H j) = C i i * C j j * lieCasimirSqNorm T := by
        dsimp only [H]; rw [frobInner_smul_left_pge, frobInner_smul_right_pge]
        unfold lieCasimirSqNorm frobNormSq; ring
      dsimp only [] at hgl
      simp_rw [hXi, hXj] at hgl
      rw [hv11, hv22, hv12, ← hHH] at hgl
      exact hgl
    have hZsq_r : ∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (k : ι_f),
        Integrable (fun z => frobInner M₀ (Z z k ^ 2)) μ ∧
        ∫ z, frobInner M₀ (Z z k ^ 2) ∂μ = frobInner M₀ (H k) := fun M₀ k => by
      have h2k := hmom.2.1 M₀ k k
      simp_rw [← sq] at h2k
      dsimp only [H]; rw [frobInner_smul_right_pge]; exact h2k
    have hZsq_l : ∀ (M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (k : ι_f),
        Integrable (fun z => frobInner (Z z k ^ 2) M₀) μ ∧
        ∫ z, frobInner (Z z k ^ 2) M₀ ∂μ = frobInner (H k) M₀ := fun M₀ k => by
      simp_rw [frobInner_symm_pge _ M₀]
      simpa [frobInner_symm_pge (H k) M₀] using hZsq_r M₀ k
    have hlin_l : ∀ (M₀ U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (k : ι_f),
        Integrable (fun z => frobInner (U * Z z k + Z z k * U) M₀) μ ∧
        ∫ z, frobInner (U * Z z k + Z z k * U) M₀ ∂μ = 0 := fun M₀ U k => by
      simp_rw [frobInner_symm_pge _ M₀]; exact hlin_r M₀ U k
    have hdeg3_l : Integrable (fun z => frobInner (Z z i ^ 2) (Y j * Z z j + Z z j * Y j)) μ ∧
        ∫ z, frobInner (Z z i ^ 2) (Y j * Z z j + Z z j * Y j) ∂μ = 0 := by
      simp_rw [frobInner_symm_pge (Z _ i ^ 2)]
      exact hmom.2.2.2.2.1 (Y j) j i
    simp_rw [hexp]
    have hi1 := hconst_int (frobInner (D0 i) (D0 j))
    have hi2 := (hlin_r (D0 i) (Y j) j).1
    have hi3 := (hZsq_r (D0 i) j).1
    have hi4 := (hlin_l (D0 j) (Y i) i).1
    have hi5 := (hmom.2.2.1 (Y i) (Y j) i j).1
    have hi6 := (hmom.2.2.2.2.1 (Y i) i j).1
    have hi7 := (hZsq_l (D0 j) i).1
    have hi8 := hdeg3_l.1
    have hi9 := h4ij.1
    have hi12 := integrable_add_fun hi1 hi2
    have hi123 := integrable_add_fun hi12 hi3
    have hi1234 := integrable_add_fun hi123 hi4
    have hi12345 := integrable_add_fun hi1234 hi5
    have hi123456 := integrable_add_fun hi12345 hi6
    have hi1234567 := integrable_add_fun hi123456 hi7
    have hi12345678 := integrable_add_fun hi1234567 hi8
    refine ⟨integrable_add_fun hi12345678 hi9, ?_⟩
    rw [integral_add_fun hi12345678 hi9,
      integral_add_fun hi1234567 hi8,
      integral_add_fun hi123456 hi7,
      integral_add_fun hi12345 hi6,
      integral_add_fun hi1234 hi5,
      integral_add_fun hi123 hi4,
      integral_add_fun hi12 hi3,
      integral_add_fun hi1 hi2,
      hconst_eval, (hlin_r (D0 i) (Y j) j).2, (hZsq_r (D0 i) j).2, (hlin_l (D0 j) (Y i) i).2,
      (hmom.2.2.1 (Y i) (Y j) i j).2, (hmom.2.2.2.2.1 (Y i) i j).2,
      (hZsq_l (D0 j) i).2, hdeg3_l.2, h4ij.2]
    ring
  -- Part B: `E[⟨(AZ)_i, X_i³ - PV3_i⟩]`
  have hCub : ∀ i : ι_f,
      Integrable (fun z => frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((X z i) ^ 3 - PV3 i)) μ ∧
      ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((X z i) ^ 3 - PV3 i) ∂μ =
        (∑ a : Fin M.dim, frobInner (T a) (Y i ^ 2 * T a + Y i * T a * Y i + T a * Y i ^ 2)) -
        C i i * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := by
    intro i
    have hcube : ∀ z, (X z i) ^ 3 - PV3 i =
        ((Y i) ^ 3 - PV3 i) +
        (Y i ^ 2 * Z z i + Y i * Z z i * Y i + Z z i * Y i ^ 2) +
        (Y i * Z z i ^ 2 + Z z i * Y i * Z z i + Z z i ^ 2 * Y i) +
        Z z i ^ 3 := fun z => by
      dsimp only [X]; rw [pow_three, pow_three, pow_three, sq, sq]; noncomm_ring
    have hexp : ∀ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((X z i) ^ 3 - PV3 i) =
        frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((Y i) ^ 3 - PV3 i) +
        frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
          (Y i ^ 2 * Z z i + Y i * Z z i * Y i + Z z i * Y i ^ 2) +
        frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j)
          (Y i * Z z i ^ 2 + Z z i * Y i * Z z i + Z z i ^ 2 * Y i) +
        frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) (Z z i ^ 3) := fun z => by
      rw [hcube z]; simp only [frobInner_add_right_pge]
    have hlin0 : Integrable (fun z =>
          frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((Y i) ^ 3 - PV3 i)) μ ∧
        ∫ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((Y i) ^ 3 - PV3 i) ∂μ = 0 := by
      have heq : ∀ z, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((Y i) ^ 3 - PV3 i) =
          ∑ j : ι_f, A i j * frobInner ((Y i) ^ 3 - PV3 i) (Z z j) := fun z => by
        rw [frobInner_sum_left_pge]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [frobInner_smul_left_pge, frobInner_symm_pge]
      simp_rw [heq]
      refine ⟨integrable_finsetSum _ fun j _ => (hmom.1 _ j).1.const_mul _, ?_⟩
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hmom.1 _ j).1.const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, (hmom.1 _ j).2, mul_zero]
    simp_rw [hexp]
    have hi1 := hlin0.1
    have hi2 := (hmom.2.2.2.2.2.2.1 (Y i) i).1
    have hi3 := (hmom.2.2.2.2.2.2.2.1 (Y i) i).1
    have hi4 := (hmom.2.2.2.2.2.2.2.2 i).1
    have hi12 := integrable_add_fun hi1 hi2
    have hi123 := integrable_add_fun hi12 hi3
    refine ⟨integrable_add_fun hi123 hi4, ?_⟩
    rw [integral_add_fun hi123 hi4,
      integral_add_fun hi12 hi3,
      integral_add_fun hi1 hi2,
      hlin0.2, (hmom.2.2.2.2.2.2.1 (Y i) i).2, (hmom.2.2.2.2.2.2.2.1 (Y i) i).2,
      (hmom.2.2.2.2.2.2.2.2 i).2]
    ring
  -- Part C: `E[‖X_i‖²] = ‖Y_i‖² + d * C_ii`
  have hHaar : ∀ i : ι_f,
      Integrable (fun z => frobNormSq (X z i)) μ ∧
      ∫ z, frobNormSq (X z i) ∂μ = frobNormSq (Y i) + (M.dim : ℝ) * C i i := by
    intro i
    have hexp : ∀ z, frobNormSq (X z i) =
        frobNormSq (Y i) + 2 * frobInner (Y i) (Z z i) + frobNormSq (Z z i) := fun z => by
      dsimp only [X]; unfold frobNormSq
      rw [frobInner_add_left_pge, frobInner_add_right_pge, frobInner_add_right_pge,
        frobInner_symm_pge (Z z i) (Y i)]
      ring
    simp_rw [hexp]
    have hi1 := hconst_int (frobNormSq (Y i))
    have hi2 := (hmom.1 (Y i) i).1.const_mul 2
    have hi3 := (hmom.2.2.2.2.2.1 i).1
    have hi12 := integrable_add_fun hi1 hi2
    refine ⟨integrable_add_fun hi12 hi3, ?_⟩
    rw [integral_add_fun hi12 hi3, integral_add_fun hi1 hi2,
      hconst_eval, MeasureTheory.integral_const_mul, (hmom.1 (Y i) i).2,
      (hmom.2.2.2.2.2.1 i).2]
    ring
  -- Assemble all three parts!
  have hI1 : Integrable (fun z => (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D z i) (D z j)) / 8) μ :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hDD i j).1.const_mul _).div_const 8
  have hI2 : Integrable (fun z =>
      (∑ i : ι_f, frobInner (∑ j : ι_f, (A i j : ℂ) • Z z j) ((X z i) ^ 3 - PV3 i)) / 6) μ :=
    (integrable_finsetSum _ fun i _ => (hCub i).1).div_const 6
  have hI3 : Integrable (fun z => (M.cG / 24) * ∑ i : ι_f, frobNormSq (X z i)) μ :=
    (integrable_finsetSum _ fun i _ => (hHaar i).1).const_mul _
  have hI12 := integrable_add_fun hI1 hI2
  rw [integral_add_fun hI12 hI3, integral_add_fun hI1 hI2,
    MeasureTheory.integral_div, MeasureTheory.integral_div, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ (f := fun i z => ∑ j : ι_f, A i j * frobInner (D z i) (D z j))
      (fun i _ => integrable_finsetSum Finset.univ fun j _ => (hDD i j).1.const_mul (A i j)),
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ => (hCub i).1),
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ => (hHaar i).1)]
  have hE1 : (∑ i : ι_f, ∫ z, (∑ j : ι_f, A i j * frobInner (D z i) (D z j)) ∂μ) =
      (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D0 i) (D0 j)) +
      2 * (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D0 i) (H j)) +
      (∑ i : ι_f, ∑ j : ι_f, A i j * C i j * lieAnticommBilin T (Y i) (Y j)) +
      (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (H i) (H j)) +
      (lieAnticommSqSum T / 2) * (∑ i : ι_f, ∑ j : ι_f, A i j * (C i j) ^ 2) := by
    have hstep : ∀ i : ι_f,
        (∫ z, (∑ j : ι_f, A i j * frobInner (D z i) (D z j)) ∂μ) =
        ∑ j : ι_f,
          (A i j * frobInner (D0 i) (D0 j) + A i j * frobInner (D0 i) (H j) +
           A i j * frobInner (H i) (D0 j) +
           A i j * C i j * lieAnticommBilin T (Y i) (Y j) +
           A i j * frobInner (H i) (H j) +
           (lieAnticommSqSum T / 2) * (A i j * (C i j) ^ 2)) := by
      intro i
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hDD i j).1.const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, (hDD i j).2]; ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym_DH : (∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (H i) (D0 j)) =
        ∑ i : ι_f, ∑ j : ι_f, A i j * frobInner (D0 i) (H j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hA_symm j i, frobInner_symm_pge]
    rw [hsym_DH]; ring
  rw [hE1]
  simp_rw [fun i => (hCub i).2, fun i => (hHaar i).2]
  -- Apply `haar_cubic_quad_anticomm_diff_identity` summed over `a : Fin M.dim`!
  have hY_comb := physical_schur_Y_comb_pge M T hskew A C hA_symm hC_symm hAC Y hY_skew
    (fun i => hmet.2.2 (Y i) (hY_mem i))
  -- Simplify scalar `C_ii` terms using `d * c_G = 4 J - W`.
  have hScal : -(∑ i : ι_f, C i i * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) / 6 +
      (M.cG / 24) * (∑ i : ι_f, (M.dim : ℝ) * C i i) =
      -(lieAnticommSqSum T / 8) * ∑ i : ι_f, C i i := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hd_cG : (M.dim : ℝ) * M.cG = 4 * lieCasimirSqNorm T - lieAnticommSqSum T := hWJ.2.1
    have hre : M.cG / 24 * ((M.dim : ℝ) * ∑ i : ι_f, C i i) =
        ((M.dim : ℝ) * M.cG) / 24 * ∑ i : ι_f, C i i := by ring
    rw [hre, hd_cG]; ring
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- Exact Gaussian expectation of a single observation row `B(R, S) = 2⟨R², S⟩ - ‖S‖²`
split into homogeneous degrees 4, 2, and 0 in `(r, y)` (`v1.tex §4`):
with `η = ∑_i q_i Z_i`, `R = r - η`, `S₀ = ∑_i q_i y_i²`, `S₁ = ∑_i q_i {y_i, Z_i}`,
`S₂ = ∑_i q_i Z_i² - η²`, `S = S₀ + S₁ + S₂`, `p_i = ∑_j C_{ij} q_j`, `u = ∑_i q_i p_i`,
`t = ∑_i q_i C_{ii}`, `v = ∑_i q_i p_i²`, `w = ∑_{i,j} q_i q_j C_{ij}²`:
`E[B] = (2⟨r², S₀⟩ - ‖S₀‖²)`
`     + (2(t - u)⟨r², G⟩ + 2(2u - t)⟨S₀, G⟩ - 2 ∑_i q_i p_i a(r, y_i) - ∑_{i,j} q_i q_j C_{ij} a(y_i, y_j))`
`     + (J(4 u t - 3 u² - t²) + (W / 2)(4 v - 3 u² - w))`. -/
public theorem obs_B_gaussian_expect_row (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1)
    (q : ι_f → ℝ)
    (r : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (y : ι_f → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    let Q_full := colorDiagMat e A
    let μ := centeredGaussProb Q_full
    let Z := gaussLieField T e
    let η : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z => ∑ i : ι_f, (q i : ℂ) • Z z i
    let R : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun z => r - η z
    let S0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ i : ι_f, (q i : ℂ) • (y i) ^ 2
    let S1 : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z => ∑ i : ι_f, (q i : ℂ) • (y i * Z z i + Z z i * y i)
    let S2 : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z => (∑ i : ι_f, (q i : ℂ) • (Z z i) ^ 2) - (η z) ^ 2
    let S : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun z => S0 + S1 z + S2 z
    let p : ι_f → ℝ := fun i => ∑ j : ι_f, C i j * q j
    let u : ℝ := ∑ i : ι_f, q i * p i
    let t : ℝ := ∑ i : ι_f, q i * C i i
    let v : ℝ := ∑ i : ι_f, q i * (p i) ^ 2
    let w : ℝ := ∑ i : ι_f, ∑ j : ι_f, q i * q j * (C i j) ^ 2
    Integrable (fun z => 2 * frobInner ((R z) ^ 2) (S z) - frobNormSq (S z)) μ ∧
    ∫ z, (2 * frobInner ((R z) ^ 2) (S z) - frobNormSq (S z)) ∂μ =
      (2 * frobInner (r ^ 2) S0 - frobNormSq S0) +
      (2 * (t - u) * frobInner (r ^ 2) (lieCasimirMat T) +
       2 * (2 * u - t) * frobInner S0 (lieCasimirMat T) -
       2 * ∑ i : ι_f, q i * p i * lieAnticommBilin T r (y i) -
       ∑ i : ι_f, ∑ j : ι_f, q i * q j * C i j * lieAnticommBilin T (y i) (y j)) +
      (lieCasimirSqNorm T * (4 * u * t - 3 * u ^ 2 - t ^ 2) +
       (lieAnticommSqSum T / 2) * (4 * v - 3 * u ^ 2 - w)) := by
  intro Q_full μ Z η R S0 S1 S2 S p u t v w
  have hQ : Q_full.IsHermitian := colorDiagMat_isHermitian e A hA
  have hQlo := colorDiagMat_coercive e A c_min hlo
  have hmom := gauss_lie_atomic_moments M T hskew horth hcas e A C hA c_min hc_pos hlo hAC
  have hprob : IsProbabilityMeasure μ :=
    centeredGaussProb_isProb Q_full hQ c_min hc_pos hQlo
  have hconst_int : ∀ c : ℝ, Integrable (fun _ : Fin N → ℝ => c) μ := fun c =>
    MeasureTheory.integrable_const c
  have hconst_eval : ∀ c : ℝ, ∫ _ : Fin N → ℝ, c ∂μ = c := fun c => by
    simp [MeasureTheory.integral_const]
  have hC_symm : ∀ i j : ι_f, C i j = C j i := by
    have hA_T : Aᵀ = A := by
      ext i j
      have := congrFun (congrFun hA i) j
      simpa [Matrix.conjTranspose_apply] using this
    have hCT : Cᵀ = C := by
      have hAT_CT : Cᵀ * Aᵀ = 1 := by
        rw [← Matrix.transpose_mul, hAC, Matrix.transpose_one]
      rw [hA_T] at hAT_CT
      calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
        _ = Cᵀ * (A * C) := by rw [hAC]
        _ = (Cᵀ * A) * C := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * C := by rw [hAT_CT]
        _ = C := Matrix.one_mul _
    intro i j; exact (congrFun (congrFun hCT i) j).symm
  -- Helper: linear in `Z` expectation vanishes
  have hlin_zero : ∀ (M₀ U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (k : ι_f),
      Integrable (fun z => frobInner M₀ (U * Z z k + Z z k * U)) μ ∧
      ∫ z, frobInner M₀ (U * Z z k + Z z k * U) ∂μ = 0 := by
    intro M₀ U k
    have heq : ∀ z, frobInner M₀ (U * Z z k + Z z k * U) =
        frobInner (Uᴴ * M₀ + M₀ * Uᴴ) (Z z k) := fun z => by
      unfold frobInner
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re,
        Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      congr 1
      · simp only [Matrix.mul_assoc]
      · congr 1
        rw [show M₀ᴴ * (Z z k * U) = (M₀ᴴ * Z z k) * U by simp only [Matrix.mul_assoc],
          Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    simp_rw [heq]; exact hmom.1 _ k
  -- Helper: `E[⟨M₀, η²⟩] = u ⟨M₀, G⟩`
  have hE_etaSq : ∀ M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Integrable (fun z => frobInner M₀ ((η z) ^ 2)) μ ∧
      ∫ z, frobInner M₀ ((η z) ^ 2) ∂μ = u * frobInner M₀ (lieCasimirMat T) := by
    intro M₀
    have heq : ∀ z, frobInner M₀ ((η z) ^ 2) =
        ∑ i : ι_f, ∑ j : ι_f, (q i * q j) * frobInner M₀ (Z z i * Z z j) := fun z => by
      dsimp only [η]
      rw [sq, Finset.sum_mul, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        frobInner_smul_right_pge]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.1 M₀ i j).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.1 M₀ i j).1.const_mul _]
    have hstep : ∀ i : ι_f,
        (∫ z, (∑ j : ι_f, (q i * q j) * frobInner M₀ (Z z i * Z z j)) ∂μ) =
        (q i * p i) * frobInner M₀ (lieCasimirMat T) := fun i => by
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hmom.2.1 M₀ i j).1.const_mul _]
      dsimp only [p]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, (hmom.2.1 M₀ i j).2]; ring
    rw [Finset.sum_congr rfl fun i _ => hstep i, ← Finset.sum_mul]
  -- Helper: `E[⟨M₀, S₂⟩] = (t - u) ⟨M₀, G⟩`
  have hE_S2 : ∀ M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Integrable (fun z => frobInner M₀ (S2 z)) μ ∧
      ∫ z, frobInner M₀ (S2 z) ∂μ = (t - u) * frobInner M₀ (lieCasimirMat T) := by
    intro M₀
    have heq : ∀ z, frobInner M₀ (S2 z) =
        (∑ i : ι_f, q i * frobInner M₀ (Z z i * Z z i)) - frobInner M₀ ((η z) ^ 2) := fun z => by
      dsimp only [S2]
      rw [frobInner_sub_right_pge, frobInner_sum_right_pge]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_smul_right_pge, sq]
    simp_rw [heq]
    have hi1 : Integrable (fun z => ∑ i : ι_f, q i * frobInner M₀ (Z z i * Z z i)) μ :=
      integrable_finsetSum _ fun i _ => (hmom.2.1 M₀ i i).1.const_mul _
    refine ⟨hi1.sub (hE_etaSq M₀).1, ?_⟩
    rw [MeasureTheory.integral_sub hi1 (hE_etaSq M₀).1,
      MeasureTheory.integral_finsetSum _ fun i _ => (hmom.2.1 M₀ i i).1.const_mul _,
      (hE_etaSq M₀).2]
    have hMsum : (∑ i : ι_f, ∫ z, q i * frobInner M₀ (Z z i * Z z i) ∂μ) =
        t * frobInner M₀ (lieCasimirMat T) := by
      dsimp only [t]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_const_mul, (hmom.2.1 M₀ i i).2]; ring
    rw [hMsum]; ring
  -- Helper: `E[⟨M₀, S₁⟩] = 0`, `E[⟨r*η + η*r, M₀⟩] = 0`
  have hE_S1 : ∀ M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Integrable (fun z => frobInner M₀ (S1 z)) μ ∧ ∫ z, frobInner M₀ (S1 z) ∂μ = 0 := by
    intro M₀
    have heq : ∀ z, frobInner M₀ (S1 z) =
        ∑ i : ι_f, q i * frobInner M₀ (y i * Z z i + Z z i * y i) := fun z => by
      dsimp only [S1]; rw [frobInner_sum_right_pge]
      exact Finset.sum_congr rfl fun i _ => frobInner_smul_right_pge _ _ _
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (hlin_zero M₀ (y i) i).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hlin_zero M₀ (y i) i).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, (hlin_zero M₀ (y i) i).2, mul_zero]
  have hE_rEta : ∀ M₀ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Integrable (fun z => frobInner (r * η z + η z * r) M₀) μ ∧
      ∫ z, frobInner (r * η z + η z * r) M₀ ∂μ = 0 := by
    intro M₀
    have heq : ∀ z, frobInner (r * η z + η z * r) M₀ =
        ∑ i : ι_f, q i * frobInner M₀ (r * Z z i + Z z i * r) := fun z => by
      dsimp only [η]
      rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, frobInner_smul_left_pge, frobInner_symm_pge]
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (hlin_zero M₀ r i).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hlin_zero M₀ r i).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, (hlin_zero M₀ r i).2, mul_zero]
  -- Helper: `E[⟨{r, η}, S₁⟩] = ∑_i q_i p_i a(r, y_i)`
  have hE_rEta_S1 : Integrable (fun z => frobInner (r * η z + η z * r) (S1 z)) μ ∧
      ∫ z, frobInner (r * η z + η z * r) (S1 z) ∂μ =
        ∑ i : ι_f, q i * p i * lieAnticommBilin T r (y i) := by
    have heq : ∀ z, frobInner (r * η z + η z * r) (S1 z) =
        ∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
          frobInner (r * Z z j + Z z j * r) (y i * Z z i + Z z i * y i) := fun z => by
      dsimp only [η, S1]
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, frobInner_smul_left_pge,
        frobInner_smul_right_pge]
      ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.2.1 r (y i) j i).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.2.1 r (y i) j i).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hmom.2.2.1 r (y i) j i).1.const_mul _]
    dsimp only [p]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, (hmom.2.2.1 r (y i) j i).2, hC_symm j i]; ring
  -- Helper: `E[‖S₁‖²] = ∑_{i,j} q_i q_j C_{ij} a(y_i, y_j)`
  have hE_S1_sq : Integrable (fun z => frobNormSq (S1 z)) μ ∧
      ∫ z, frobNormSq (S1 z) ∂μ =
        ∑ i : ι_f, ∑ j : ι_f, q i * q j * C i j * lieAnticommBilin T (y i) (y j) := by
    have heq : ∀ z, frobNormSq (S1 z) =
        ∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
          frobInner (y i * Z z i + Z z i * y i) (y j * Z z j + Z z j * y j) := fun z => by
      unfold frobNormSq; dsimp only [S1]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_smul_right_pge]; ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.2.1 (y i) (y j) i j).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hmom.2.2.1 (y i) (y j) i j).1.const_mul _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hmom.2.2.1 (y i) (y j) i j).1.const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, (hmom.2.2.1 (y i) (y j) i j).2]; ring
  -- Helper: degree-3 cross terms vanish: `E[⟨{r, η}, S₂⟩] = 0`, `E[⟨η², S₁⟩] = 0`, `E[⟨S₁, S₂⟩] = 0`
  have hdeg3_gen : ∀ (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (i j k : ι_f),
      Integrable (fun z => frobInner (U * Z z i + Z z i * U) (Z z j * Z z k)) μ ∧
      ∫ z, frobInner (U * Z z i + Z z i * U) (Z z j * Z z k) ∂μ = 0 := by
    intro U i j k
    have heq : ∀ z, frobInner (U * Z z i + Z z i * U) (Z z j * Z z k) =
        frobInner U (Z z j * Z z k * (Z z i)ᴴ) + frobInner U ((Z z i)ᴴ * Z z j * Z z k) := fun z => by
      have hZskew : (Z z i)ᴴ = -Z z i := by
        dsimp only [Z, gaussLieField]
        rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
      unfold frobInner
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      congr 1
      · congr 1
        rw [show (Z z i)ᴴ * Uᴴ * (Z z j * Z z k) = (Z z i)ᴴ * (Uᴴ * (Z z j * Z z k)) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      · simp only [Matrix.mul_assoc]
    have heq2 : ∀ z, frobInner (U * Z z i + Z z i * U) (Z z j * Z z k) =
        -frobInner U (Z z j * Z z k * Z z i) - frobInner U (Z z i * Z z j * Z z k) := fun z => by
      have hZskew : (Z z i)ᴴ = -Z z i := by
        dsimp only [Z, gaussLieField]
        rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
      rw [heq z, hZskew]
      simp only [Matrix.mul_neg, Matrix.neg_mul, frobInner_neg_right_pge]
      ring
    simp_rw [heq2]
    have hneg1 : Integrable (fun z => -frobInner U (Z z j * Z z k * Z z i)) μ :=
      (hmom.2.2.2.1 U j k i).1.neg
    refine ⟨integrable_sub_fun hneg1 (hmom.2.2.2.1 U i j k).1, ?_⟩
    rw [integral_sub_fun hneg1 (hmom.2.2.2.1 U i j k).1,
      MeasureTheory.integral_neg, (hmom.2.2.2.1 U j k i).2, (hmom.2.2.2.1 U i j k).2]
    ring
  have hE_rEta_S2 : Integrable (fun z => frobInner (r * η z + η z * r) (S2 z)) μ ∧
      ∫ z, frobInner (r * η z + η z * r) (S2 z) ∂μ = 0 := by
    have heq : ∀ z, frobInner (r * η z + η z * r) (S2 z) =
        (∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
          frobInner (r * Z z i + Z z i * r) (Z z j * Z z j)) -
        (∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, (q i * q j * q k) *
          frobInner (r * Z z i + Z z i * r) (Z z j * Z z k)) := fun z => by
      dsimp only [η, S2]
      rw [frobInner_sub_right_pge]
      congr 1
      · rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [frobInner_sum_right_pge]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, frobInner_smul_left_pge,
          frobInner_smul_right_pge, sq]; ring
      · rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, frobInner_sum_left_pge]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [sq, Finset.sum_mul, frobInner_sum_right_pge]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, frobInner_sum_right_pge]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, ← Complex.ofReal_mul, frobInner_smul_left_pge, frobInner_smul_right_pge]; ring
    simp_rw [heq]
    have hi1 : Integrable (fun z => ∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
        frobInner (r * Z z i + Z z i * r) (Z z j * Z z j)) μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hdeg3_gen r i j j).1.const_mul _
    have hi2 : Integrable (fun z => ∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, (q i * q j * q k) *
        frobInner (r * Z z i + Z z i * r) (Z z j * Z z k)) μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => (hdeg3_gen r i j k).1.const_mul _
    refine ⟨hi1.sub hi2, ?_⟩
    rw [MeasureTheory.integral_sub hi1 hi2,
      MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hdeg3_gen r i j j).1.const_mul _,
      MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => (hdeg3_gen r i j k).1.const_mul _]
    have hz1 : (∑ i : ι_f, ∫ z, (∑ j : ι_f, (q i * q j) *
          frobInner (r * Z z i + Z z i * r) (Z z j * Z z j)) ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hdeg3_gen r i j j).1.const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, (hdeg3_gen r i j j).2, mul_zero]
    have hz2 : (∑ i : ι_f, ∫ z, (∑ j : ι_f, ∑ k : ι_f, (q i * q j * q k) *
          frobInner (r * Z z i + Z z i * r) (Z z j * Z z k)) ∂μ) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
        (hdeg3_gen r i j k).1.const_mul _]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun k _ => (hdeg3_gen r i j k).1.const_mul _]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [MeasureTheory.integral_const_mul, (hdeg3_gen r i j k).2, mul_zero]
    rw [hz1, hz2, sub_zero]
  have hE_etaSq_S1 : Integrable (fun z => frobInner ((η z) ^ 2) (S1 z)) μ ∧
      ∫ z, frobInner ((η z) ^ 2) (S1 z) ∂μ = 0 := by
    have heq : ∀ z, frobInner ((η z) ^ 2) (S1 z) =
        ∑ i : ι_f, ∑ j : ι_f, ∑ k : ι_f, (q i * q j * q k) *
          frobInner (y i * Z z i + Z z i * y i) (Z z j * Z z k) := fun z => by
      rw [frobInner_symm_pge]
      dsimp only [η, S1]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [sq, Finset.sum_mul, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
        frobInner_smul_left_pge, frobInner_smul_right_pge]; ring
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hdeg3_gen (y i) i j k).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => (hdeg3_gen (y i) i j k).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      (hdeg3_gen (y i) i j k).1.const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun k _ => (hdeg3_gen (y i) i j k).1.const_mul _]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [MeasureTheory.integral_const_mul, (hdeg3_gen (y i) i j k).2, mul_zero]
  have hE_S1_S2 : Integrable (fun z => frobInner (S1 z) (S2 z)) μ ∧
      ∫ z, frobInner (S1 z) (S2 z) ∂μ = 0 := by
    have heq : ∀ z, frobInner (S1 z) (S2 z) =
        (∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
          frobInner (y i * Z z i + Z z i * y i) (Z z j * Z z j)) -
        frobInner ((η z) ^ 2) (S1 z) := fun z => by
      dsimp only [S2]
      rw [frobInner_sub_right_pge, frobInner_symm_pge (S1 z) ((η z) ^ 2)]
      congr 1
      dsimp only [S1]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_smul_right_pge, sq]; ring
    simp_rw [heq]
    have hi1 : Integrable (fun z => ∑ i : ι_f, ∑ j : ι_f, (q i * q j) *
        frobInner (y i * Z z i + Z z i * y i) (Z z j * Z z j)) μ :=
      integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hdeg3_gen (y i) i j j).1.const_mul _
    refine ⟨hi1.sub hE_etaSq_S1.1, ?_⟩
    rw [MeasureTheory.integral_sub hi1 hE_etaSq_S1.1, hE_etaSq_S1.2, sub_zero,
      MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (hdeg3_gen (y i) i j j).1.const_mul _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [MeasureTheory.integral_finsetSum _ fun j _ => (hdeg3_gen (y i) i j j).1.const_mul _]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [MeasureTheory.integral_const_mul, (hdeg3_gen (y i) i j j).2, mul_zero]
  -- Degree-4 terms: `E[⟨η², M⟩]`, `E[‖η²‖²]`, `E[‖M‖²]` via `gauss_lie_sq_inner_lin`!
  let Mmat : (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun z => ∑ i : ι_f, (q i : ℂ) • (Z z i) ^ 2
  have hE_eta_M : Integrable (fun z => frobInner ((η z) ^ 2) (Mmat z)) μ ∧
      ∫ z, frobInner ((η z) ^ 2) (Mmat z) ∂μ =
        u * t * lieCasimirSqNorm T + v * (lieAnticommSqSum T / 2) := by
    have heq : ∀ z, frobInner ((η z) ^ 2) (Mmat z) =
        ∑ i : ι_f, q i * frobInner ((η z) ^ 2) ((Z z i) ^ 2) := fun z => by
      dsimp only [Mmat]; rw [frobInner_sum_right_pge]
      exact Finset.sum_congr rfl fun i _ => frobInner_smul_right_pge _ _ _
    have hper_i : ∀ i : ι_f,
        Integrable (fun z => frobInner ((η z) ^ 2) ((Z z i) ^ 2)) μ ∧
        ∫ z, frobInner ((η z) ^ 2) ((Z z i) ^ 2) ∂μ =
          u * C i i * lieCasimirSqNorm T + (p i) ^ 2 * (lieAnticommSqSum T / 2) := by
      intro i
      let δi : ι_f → ℝ := fun k => if k = i then 1 else 0
      have hgl := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC q δi
      have hXi : ∀ z, (∑ k : ι_f, (δi k : ℂ) • gaussLieField T e z k) = Z z i := fun z => by
        rw [Finset.sum_eq_single i]
        · simp [δi, Z]
        · intro k _ hki; simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hv11 : (∑ k : ι_f, ∑ l : ι_f, q k * q l * C k l) = u := by
        dsimp only [u, p]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      have hv22 : (∑ k : ι_f, ∑ l : ι_f, δi k * δi l * C k l) = C i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [δi]
          · intro l _ hli; simp [δi, hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hv12 : (∑ k : ι_f, ∑ l : ι_f, q k * δi l * C k l) = p i := by
        dsimp only [p]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [δi, hC_symm k i, mul_comm]
        · intro l _ hli; simp [δi, hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      dsimp only [] at hgl
      simp_rw [hXi] at hgl
      rw [hv11, hv22, hv12] at hgl
      exact hgl
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => (hper_i i).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hper_i i).1.const_mul _]
    have hsum : (∑ i : ι_f, ∫ z, q i * frobInner ((η z) ^ 2) ((Z z i) ^ 2) ∂μ) =
        ∑ i : ι_f, ((q i * C i i) * (u * lieCasimirSqNorm T) +
          (q i * (p i) ^ 2) * (lieAnticommSqSum T / 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_const_mul, (hper_i i).2]; ring
    rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    dsimp only [t, v]; ring
  have hE_eta_sq : Integrable (fun z => frobNormSq ((η z) ^ 2)) μ ∧
      ∫ z, frobNormSq ((η z) ^ 2) ∂μ =
        u ^ 2 * lieCasimirSqNorm T + u ^ 2 * (lieAnticommSqSum T / 2) := by
    have hgl := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC q q
    have hv11 : (∑ k : ι_f, ∑ l : ι_f, q k * q l * C k l) = u := by
      dsimp only [u, p]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
    dsimp only [] at hgl
    rw [hv11] at hgl
    have heq_fn : (fun z => frobNormSq ((η z) ^ 2)) =
        fun z => frobInner ((∑ i : ι_f, (q i : ℂ) • gaussLieField T e z i) ^ 2)
          ((∑ j : ι_f, (q j : ℂ) • gaussLieField T e z j) ^ 2) := by
      ext z; unfold frobNormSq; rfl
    rw [heq_fn]
    exact ⟨hgl.1, hgl.2.trans (by ring)⟩
  have hE_M_sq : Integrable (fun z => frobNormSq (Mmat z)) μ ∧
      ∫ z, frobNormSq (Mmat z) ∂μ =
        t ^ 2 * lieCasimirSqNorm T + w * (lieAnticommSqSum T / 2) := by
    have heq : ∀ z, frobNormSq (Mmat z) =
        ∑ i : ι_f, ∑ j : ι_f, (q i * q j) * frobInner ((Z z i) ^ 2) ((Z z j) ^ 2) := fun z => by
      unfold frobNormSq; dsimp only [Mmat]
      rw [frobInner_sum_left_pge]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frobInner_sum_right_pge]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [frobInner_smul_left_pge, frobInner_smul_right_pge]; ring
    have hper_ij : ∀ i j : ι_f,
        Integrable (fun z => frobInner ((Z z i) ^ 2) ((Z z j) ^ 2)) μ ∧
        ∫ z, frobInner ((Z z i) ^ 2) ((Z z j) ^ 2) ∂μ =
          C i i * C j j * lieCasimirSqNorm T + (C i j) ^ 2 * (lieAnticommSqSum T / 2) := by
      intro i j
      let δi : ι_f → ℝ := fun k => if k = i then 1 else 0
      let δj : ι_f → ℝ := fun k => if k = j then 1 else 0
      have hgl := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC δi δj
      have hXi : ∀ z, (∑ k : ι_f, (δi k : ℂ) • gaussLieField T e z k) = Z z i := fun z => by
        rw [Finset.sum_eq_single i]
        · simp [δi, Z]
        · intro k _ hki; simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hXj : ∀ z, (∑ k : ι_f, (δj k : ℂ) • gaussLieField T e z k) = Z z j := fun z => by
        rw [Finset.sum_eq_single j]
        · simp [δj, Z]
        · intro k _ hkj; simp [δj, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hv11 : (∑ k : ι_f, ∑ l : ι_f, δi k * δi l * C k l) = C i i := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [δi]
          · intro l _ hli; simp [δi, hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hv22 : (∑ k : ι_f, ∑ l : ι_f, δj k * δj l * C k l) = C j j := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single j]
          · simp [δj]
          · intro l _ hlj; simp [δj, hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hkj; refine Finset.sum_eq_zero fun l _ => by simp [δj, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hv12 : (∑ k : ι_f, ∑ l : ι_f, δi k * δj l * C k l) = C i j := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single j]
          · simp [δi, δj]
          · intro l _ hlj; simp [δj, hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro k _ hki; refine Finset.sum_eq_zero fun l _ => by simp [δi, hki]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      dsimp only [] at hgl
      simp_rw [hXi, hXj] at hgl
      rw [hv11, hv22, hv12] at hgl
      exact hgl
    simp_rw [heq]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hper_ij i j).1.const_mul _, ?_⟩
    rw [MeasureTheory.integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hper_ij i j).1.const_mul _]
    have hsum : (∑ i : ι_f, ∫ z, (∑ j : ι_f, (q i * q j) *
          frobInner ((Z z i) ^ 2) ((Z z j) ^ 2)) ∂μ) =
        ∑ i : ι_f, ∑ j : ι_f,
          (((q i * C i i) * (q j * C j j)) * lieCasimirSqNorm T +
           (q i * q j * (C i j) ^ 2) * (lieAnticommSqSum T / 2)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MeasureTheory.integral_finsetSum _ fun j _ => (hper_ij i j).1.const_mul _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MeasureTheory.integral_const_mul, (hper_ij i j).2]; ring
    rw [hsum]
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have ht2 : (∑ i : ι_f, ∑ j : ι_f, (q i * C i i) * (q j * C j j)) = t ^ 2 := by
      dsimp only [t]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    have hw_eq : (∑ i : ι_f, ∑ j : ι_f, q i * q j * (C i j) ^ 2) = w := rfl
    rw [ht2, hw_eq]
  -- Expand `2 ⟨R², S⟩ - ‖S‖²` algebraically into all pieces!
  have hB_exp : ∀ z : Fin N → ℝ,
      2 * frobInner ((R z) ^ 2) (S z) - frobNormSq (S z) =
        (2 * frobInner (r ^ 2) S0 - frobNormSq S0) +
        (2 * frobInner (r ^ 2) (S1 z) - 2 * frobInner S0 (S1 z) - 2 * frobInner (r * η z + η z * r) S0) +
        (2 * frobInner (r ^ 2) (S2 z) + 2 * frobInner S0 ((η z) ^ 2) - 2 * frobInner S0 (S2 z) -
          2 * frobInner (r * η z + η z * r) (S1 z) - frobNormSq (S1 z)) +
        (-2 * frobInner (r * η z + η z * r) (S2 z) + 2 * frobInner ((η z) ^ 2) (S1 z) -
          2 * frobInner (S1 z) (S2 z)) +
        (4 * frobInner ((η z) ^ 2) (Mmat z) - 3 * frobNormSq ((η z) ^ 2) - frobNormSq (Mmat z)) := by
    intro z
    have hR2 : (R z) ^ 2 = r ^ 2 - (r * η z + η z * r) + (η z) ^ 2 := by
      dsimp only [R]; rw [sq, sq, sq]; noncomm_ring
    have hS2_eq : S2 z = Mmat z - (η z) ^ 2 := rfl
    have hnormS : frobNormSq (S z) =
        frobNormSq S0 + frobNormSq (S1 z) + frobNormSq (S2 z) +
        2 * frobInner S0 (S1 z) + 2 * frobInner S0 (S2 z) + 2 * frobInner (S1 z) (S2 z) := by
      dsimp only [S]; unfold frobNormSq
      simp only [frobInner_add_left_pge, frobInner_add_right_pge]
      rw [frobInner_symm_pge (S1 z) S0, frobInner_symm_pge (S2 z) S0, frobInner_symm_pge (S2 z) (S1 z)]
      ring
    have hnormS2 : frobNormSq (S2 z) =
        frobNormSq (Mmat z) - 2 * frobInner ((η z) ^ 2) (Mmat z) + frobNormSq ((η z) ^ 2) := by
      rw [hS2_eq]; unfold frobNormSq
      simp only [frobInner_sub_left_pge, frobInner_sub_right_pge]
      rw [frobInner_symm_pge (Mmat z) ((η z) ^ 2)]
      ring
    have hRS : frobInner ((R z) ^ 2) (S z) =
        frobInner (r ^ 2) S0 + frobInner (r ^ 2) (S1 z) + frobInner (r ^ 2) (S2 z) -
        frobInner (r * η z + η z * r) S0 - frobInner (r * η z + η z * r) (S1 z) -
        frobInner (r * η z + η z * r) (S2 z) +
        frobInner ((η z) ^ 2) S0 + frobInner ((η z) ^ 2) (S1 z) + frobInner ((η z) ^ 2) (S2 z) := by
      rw [hR2]; dsimp only [S]
      simp only [frobInner_add_left_pge, frobInner_sub_left_pge, frobInner_add_right_pge]
      ring
    have hetaS2 : frobInner ((η z) ^ 2) (S2 z) =
        frobInner ((η z) ^ 2) (Mmat z) - frobNormSq ((η z) ^ 2) := by
      rw [hS2_eq, frobInner_sub_right_pge]; rfl
    rw [hRS, hnormS, hnormS2, hetaS2, frobInner_symm_pge ((η z) ^ 2) S0]
    ring
  simp_rw [hB_exp]
  have hi0 := hconst_int (2 * frobInner (r ^ 2) S0 - frobNormSq S0)
  have hi1a := integrable_sub_fun ((hE_S1 (r ^ 2)).1.const_mul 2) ((hE_S1 S0).1.const_mul 2)
  have hi1 := integrable_sub_fun hi1a ((hE_rEta S0).1.const_mul 2)
  have hi2a := integrable_add_fun ((hE_S2 (r ^ 2)).1.const_mul 2) ((hE_etaSq S0).1.const_mul 2)
  have hi2b := integrable_sub_fun hi2a ((hE_S2 S0).1.const_mul 2)
  have hi2c := integrable_sub_fun hi2b (hE_rEta_S1.1.const_mul 2)
  have hi2 := integrable_sub_fun hi2c hE_S1_sq.1
  have hi3a := integrable_add_fun (hE_rEta_S2.1.const_mul (-2)) (hE_etaSq_S1.1.const_mul 2)
  have hi3 := integrable_sub_fun hi3a (hE_S1_S2.1.const_mul 2)
  have hi4a := integrable_sub_fun (hE_eta_M.1.const_mul 4) (hE_eta_sq.1.const_mul 3)
  have hi4 := integrable_sub_fun hi4a hE_M_sq.1
  have hi01 := integrable_add_fun hi0 hi1
  have hi012 := integrable_add_fun hi01 hi2
  have hi0123 := integrable_add_fun hi012 hi3
  refine ⟨integrable_add_fun hi0123 hi4, ?_⟩
  rw [integral_add_fun hi0123 hi4,
    integral_add_fun hi012 hi3,
    integral_add_fun hi01 hi2,
    integral_add_fun hi0 hi1,
    hconst_eval]
  have hI1 : (∫ z, (2 * frobInner (r ^ 2) (S1 z) - 2 * frobInner S0 (S1 z) -
      2 * frobInner (r * η z + η z * r) S0) ∂μ) = 0 := by
    rw [integral_sub_fun hi1a ((hE_rEta S0).1.const_mul 2),
      integral_sub_fun ((hE_S1 (r ^ 2)).1.const_mul 2) ((hE_S1 S0).1.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, (hE_S1 (r ^ 2)).2, (hE_S1 S0).2, (hE_rEta S0).2]
    ring
  have hI2 : (∫ z, (2 * frobInner (r ^ 2) (S2 z) + 2 * frobInner S0 ((η z) ^ 2) -
      2 * frobInner S0 (S2 z) - 2 * frobInner (r * η z + η z * r) (S1 z) -
      frobNormSq (S1 z)) ∂μ) =
      2 * (t - u) * frobInner (r ^ 2) (lieCasimirMat T) +
      2 * (2 * u - t) * frobInner S0 (lieCasimirMat T) -
      2 * ∑ i : ι_f, q i * p i * lieAnticommBilin T r (y i) -
      ∑ i : ι_f, ∑ j : ι_f, q i * q j * C i j * lieAnticommBilin T (y i) (y j) := by
    rw [integral_sub_fun hi2c hE_S1_sq.1,
      integral_sub_fun hi2b (hE_rEta_S1.1.const_mul 2),
      integral_sub_fun hi2a ((hE_S2 S0).1.const_mul 2),
      integral_add_fun ((hE_S2 (r ^ 2)).1.const_mul 2) ((hE_etaSq S0).1.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      (hE_S2 (r ^ 2)).2, (hE_etaSq S0).2, (hE_S2 S0).2, hE_rEta_S1.2, hE_S1_sq.2]
    ring
  have hI3 : (∫ z, (-2 * frobInner (r * η z + η z * r) (S2 z) +
      2 * frobInner ((η z) ^ 2) (S1 z) - 2 * frobInner (S1 z) (S2 z)) ∂μ) = 0 := by
    rw [integral_sub_fun hi3a (hE_S1_S2.1.const_mul 2),
      integral_add_fun (hE_rEta_S2.1.const_mul (-2)) (hE_etaSq_S1.1.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hE_rEta_S2.2, hE_etaSq_S1.2, hE_S1_S2.2]
    ring
  have hI4 : (∫ z, (4 * frobInner ((η z) ^ 2) (Mmat z) -
      3 * frobNormSq ((η z) ^ 2) - frobNormSq (Mmat z)) ∂μ) =
      lieCasimirSqNorm T * (4 * u * t - 3 * u ^ 2 - t ^ 2) +
      (lieAnticommSqSum T / 2) * (4 * v - 3 * u ^ 2 - w) := by
    rw [integral_sub_fun hi4a hE_M_sq.1,
      integral_sub_fun (hE_eta_M.1.const_mul 4) (hE_eta_sq.1.const_mul 3),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hE_eta_M.2, hE_eta_sq.2, hE_M_sq.2]
    ring
  rw [hI1, hI2, hI3, hI4]; ring

/-- Exact cancellation of both `Qᵀ Q` double sums (`J t² / 8` and `W w / 16`) when combining
the degree-zero scalar of `physical_schur_gaussian_expect_formula` with the summed observation
row degree-zero scalars `(1/8) ∑_y E[B_y]_0` for `A = K + Qᵀ Q` (`v1.tex §4`). -/
public theorem physical_schur_combined_scalar
    {ι_f ι_c : Type*} [Fintype ι_f] [Fintype ι_c]
    (J W : ℝ) (K A C : ι_f → ι_f → ℝ) (Q : ι_c → ι_f → ℝ)
    (hA : ∀ i j : ι_f, A i j = K i j + ∑ y : ι_c, Q y i * Q y j) :
    let p : ι_c → ι_f → ℝ := fun y i => ∑ j : ι_f, C i j * Q y j
    let u : ι_c → ℝ := fun y => ∑ i : ι_f, Q y i * p y i
    let t : ι_c → ℝ := fun y => ∑ i : ι_f, Q y i * C i i
    let v : ι_c → ℝ := fun y => ∑ i : ι_f, Q y i * (p y i) ^ 2
    let w : ι_c → ℝ := fun y => ∑ i : ι_f, ∑ j : ι_f, Q y i * Q y j * (C i j) ^ 2
    ((J / 8) * ∑ i : ι_f, ∑ j : ι_f, A i j * C i i * C j j +
     (W / 16) * ∑ i : ι_f, ∑ j : ι_f, A i j * (C i j) ^ 2 -
     (W / 8) * ∑ i : ι_f, C i i) +
    (1 / 8 : ℝ) * ∑ y : ι_c,
      (J * (4 * u y * t y - 3 * (u y) ^ 2 - (t y) ^ 2) +
       (W / 2) * (4 * v y - 3 * (u y) ^ 2 - w y)) =
    (J / 8) * ∑ i : ι_f, ∑ j : ι_f, K i j * C i i * C j j +
    (W / 16) * ∑ i : ι_f, ∑ j : ι_f, K i j * (C i j) ^ 2 -
    (W / 8) * ∑ i : ι_f, C i i +
    ∑ y : ι_c, ((J / 8) * (4 * u y * t y - 3 * (u y) ^ 2) +
                (W / 16) * (4 * v y - 3 * (u y) ^ 2)) := by
  intro p u t v w
  have h1 : (∑ i : ι_f, ∑ j : ι_f, A i j * C i i * C j j) =
      (∑ i : ι_f, ∑ j : ι_f, K i j * C i i * C j j) + ∑ y : ι_c, (t y) ^ 2 := by
    have hexp : ∀ i j : ι_f, A i j * C i i * C j j =
        K i j * C i i * C j j + ∑ y : ι_c, (Q y i * C i i) * (Q y j * C j j) := fun i j => by
      rw [hA i j, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1; refine Finset.sum_congr rfl fun y _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    calc (∑ j : ι_f, ∑ i : ι_f, ∑ y : ι_c, (Q y i * C i i) * (Q y j * C j j))
        = ∑ j : ι_f, ∑ y : ι_c, ∑ i : ι_f, (Q y i * C i i) * (Q y j * C j j) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ y : ι_c, ∑ j : ι_f, ∑ i : ι_f, (Q y i * C i i) * (Q y j * C j j) := Finset.sum_comm
      _ = ∑ y : ι_c, (t y) ^ 2 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp only [t]; rw [sq, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have h2 : (∑ i : ι_f, ∑ j : ι_f, A i j * (C i j) ^ 2) =
      (∑ i : ι_f, ∑ j : ι_f, K i j * (C i j) ^ 2) + ∑ y : ι_c, w y := by
    have hexp : ∀ i j : ι_f, A i j * (C i j) ^ 2 =
        K i j * (C i j) ^ 2 + ∑ y : ι_c, Q y i * Q y j * (C i j) ^ 2 := fun i j => by
      rw [hA i j, add_mul, Finset.sum_mul]
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    calc (∑ i : ι_f, ∑ j : ι_f, ∑ y : ι_c, Q y i * Q y j * (C i j) ^ 2)
        = ∑ i : ι_f, ∑ y : ι_c, ∑ j : ι_f, Q y i * Q y j * (C i j) ^ 2 :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ y : ι_c, ∑ i : ι_f, ∑ j : ι_f, Q y i * Q y j * (C i j) ^ 2 := Finset.sum_comm
      _ = ∑ y : ι_c, w y := rfl
  have h3 : (1 / 8 : ℝ) * ∑ y : ι_c,
        (J * (4 * u y * t y - 3 * (u y) ^ 2 - (t y) ^ 2) +
         (W / 2) * (4 * v y - 3 * (u y) ^ 2 - w y)) =
      (∑ y : ι_c, ((J / 8) * (4 * u y * t y - 3 * (u y) ^ 2) +
                   (W / 16) * (4 * v y - 3 * (u y) ^ 2))) -
      (J / 8) * (∑ y : ι_c, (t y) ^ 2) - (W / 16) * (∑ y : ι_c, w y) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [h1, h2, h3]; ring

/-! ### 3. Bulk Fresh Affine Readout `(4)`, Uniform `L^{-h}` History Bound & `h = 0` Formula -/

/-- Centered Euclidean squared block coordinate `|b_i|² = ((i₁ - c_L)/L)² + ((i₂ - c_L)/L)²`. -/
@[expose] public noncomputable def blockCoordSq (L : ℕ) (i : LatticeSite) : ℝ :=
  (((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2 +
  (((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2

/-- Block second moment `a = ∑_{i ∈ I₀} q_i |b_i|²` on the unit fine block `I₀ = fineBlockFinset L (0, 0)`. -/
@[expose] public noncomputable def bulkBlockMomA (L : ℕ) : ℝ :=
  ∑ i ∈ fineBlockFinset L (0, 0),
    blockAvgKernel smoothL5Profile1D L (0, 0) i * blockCoordSq L i

/-- Bulk observation diagonal variance `u_h = ∑_{i ∈ I₀} q_i P_h(i, 0)`. -/
@[expose] public noncomputable def bulkObsVarU {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  ∑ i ∈ fineBlockFinset L (0, 0),
    blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0)

/-- Bulk observation weighted moment `v₂,h = ∑_{i ∈ I₀} q_i P_h(i, 0) |b_i|²`. -/
@[expose] public noncomputable def bulkObsMomV2 {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  ∑ i ∈ fineBlockFinset L (0, 0),
    blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0) * blockCoordSq L i

/-- Bulk spatial average of diagonal covariance `c̄_h = L⁻² ∑_{i ∈ I₀} C_h(i, i)`. -/
@[expose] public noncomputable def bulkAvgDiagC {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  (1 / (L : ℝ) ^ 2) * ∑ i ∈ fineBlockFinset L (0, 0), fam.C_ker h i i

/-- Bulk kinetic distance-weighted covariance sum
`T_h = L⁻² ∑_{i ∈ I₀} ∑'_{j ∈ ℤ²} K_h(i, j) C_h(i, j) |i - j|²`. -/
@[expose] public noncomputable def bulkKinWeightedT {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  (1 / (L : ℝ) ^ 2) * ∑ i ∈ fineBlockFinset L (0, 0),
    ∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j *
      ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2))

/-- Fresh bulk raw affine readout per coarse anchor (`v1.tex §4`, formula `(4)`):
`α_fresh(h) = (J / (2 d)) (a u_h - 2 c̄_h) - (W / (16 d)) (T_h + 2 v₂,h)`. -/
@[expose] public noncomputable def bulkFreshAlpha (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) : ℝ :=
  (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) *
    (bulkBlockMomA L * bulkObsVarU fam h - 2 * bulkAvgDiagC fam h) -
  (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
    (bulkKinWeightedT fam h + 2 * bulkObsMomV2 fam h)

private lemma blockAvgKernel_nonneg_pge (prof : SmoothL5Profile1D) (L : ℕ) (w x : LatticeSite) :
    0 ≤ blockAvgKernel prof L w x := by
  unfold blockAvgKernel
  split_ifs with h
  · unfold blockAvgWeight
    have hnum : 0 ≤ blockWeight1D prof L (Int.toNat (x.1 - (L : ℤ) * w.1)) *
        blockWeight1D prof L (Int.toNat (x.2 - (L : ℤ) * w.2)) :=
      mul_nonneg (prof.nonneg _) (prof.nonneg _)
    have hden : 0 ≤ ∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L,
        blockWeight1D prof L s₁ * blockWeight1D prof L s₂ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (prof.nonneg _) (prof.nonneg _)
    exact div_nonneg hnum hden
  · exact le_rfl

private lemma blockAvgKernel_eq_zero_of_not_mem_pge (prof : SmoothL5Profile1D) (L : ℕ)
    (w x : LatticeSite) (hx : x ∉ fineBlockFinset L w) :
    blockAvgKernel prof L w x = 0 := by
  unfold blockAvgKernel
  refine ite_eq_right_iff.mpr fun hc => False.elim ?_
  apply hx
  simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
  exact ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩

private lemma blockAvgKernel_sum_eq_one_pge {L : ℕ} (hL : 6 ≤ L) (w : LatticeSite) :
    ∑ x ∈ fineBlockFinset L w, blockAvgKernel smoothL5Profile1D L w x = 1 := by
  let e : Fin L × Fin L ≃ { x : LatticeSite // x ∈ fineBlockFinset L w } :=
    { toFun := fun p => ⟨((L : ℤ) * w.1 + (p.1.val : ℤ), (L : ℤ) * w.2 + (p.2.val : ℤ)), by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨by omega, by have := p.1.isLt; omega⟩, ⟨by omega, by have := p.2.isLt; omega⟩⟩⟩
      invFun := fun x =>
        (⟨Int.toNat (x.1.1 - (L : ℤ) * w.1), by
            have hx := x.2; simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩,
         ⟨Int.toNat (x.1.2 - (L : ℤ) * w.2), by
            have hx := x.2; simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx; omega⟩)
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
        apply Prod.ext <;> apply Fin.ext <;> simp only [add_sub_cancel_left, Int.toNat_natCast]
      right_inv := fun ⟨⟨x1, x2⟩, hx⟩ => by
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hx
        apply Subtype.ext; apply Prod.ext <;> dsimp only [] <;> omega }
  rw [← Finset.sum_attach (fineBlockFinset L w) (fun x => blockAvgKernel smoothL5Profile1D L w x)]
  change (∑ x : { x : LatticeSite // x ∈ fineBlockFinset L w },
    blockAvgKernel smoothL5Profile1D L w x.1) = 1
  rw [← Fintype.sum_equiv e (fun p => smoothL5BumpWeight L p)
    (fun x => blockAvgKernel smoothL5Profile1D L w x.1)]
  · exact smoothL5BumpWeight_sum L hL
  · intro p
    have hcond : (L : ℤ) * w.1 ≤ (L : ℤ) * w.1 + (p.1.val : ℤ) ∧
        (L : ℤ) * w.1 + (p.1.val : ℤ) < (L : ℤ) * w.1 + (L : ℤ) ∧
        (L : ℤ) * w.2 ≤ (L : ℤ) * w.2 + (p.2.val : ℤ) ∧
        (L : ℤ) * w.2 + (p.2.val : ℤ) < (L : ℤ) * w.2 + (L : ℤ) :=
      ⟨by omega, by have := p.1.isLt; omega, by omega, by have := p.2.isLt; omega⟩
    change smoothL5BumpWeight L p =
      if (L : ℤ) * w.1 ≤ (L : ℤ) * w.1 + (p.1.val : ℤ) ∧
         (L : ℤ) * w.1 + (p.1.val : ℤ) < (L : ℤ) * w.1 + (L : ℤ) ∧
         (L : ℤ) * w.2 ≤ (L : ℤ) * w.2 + (p.2.val : ℤ) ∧
         (L : ℤ) * w.2 + (p.2.val : ℤ) < (L : ℤ) * w.2 + (L : ℤ) then
        blockAvgWeight smoothL5Profile1D L
          (Int.toNat (((L : ℤ) * w.1 + (p.1.val : ℤ)) - (L : ℤ) * w.1))
          (Int.toNat (((L : ℤ) * w.2 + (p.2.val : ℤ)) - (L : ℤ) * w.2))
      else 0
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h),
      add_sub_cancel_left, add_sub_cancel_left, Int.toNat_natCast, Int.toNat_natCast]
    exact (blockAvgWeight_smoothL5Profile1D_eq hL p).symm

private lemma blockAvgKernel_first_moment_zero_pge {L : ℕ} (hL : 6 ≤ L) :
    (∑ i ∈ fineBlockFinset L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) i * (((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) = 0) ∧
    (∑ i ∈ fineBlockFinset L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) i * (((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) = 0) := by
  have h1d : ∀ r : ℕ, r < L →
      blockWeight1D smoothL5Profile1D L (L - 1 - r) = blockWeight1D smoothL5Profile1D L r := by
    intro r hr
    unfold blockWeight1D blockCenterOffset
    have heq : ((((L - 1 - r : ℕ) : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ)) =
        -(((r : ℝ) - ((L : ℝ) - 1) / 2) / (L : ℝ)) := by
      have hcast : ((L - 1 - r : ℕ) : ℝ) = (L : ℝ) - 1 - (r : ℝ) := by
        have : r ≤ L - 1 := by omega
        have : 1 ≤ L := by omega
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; ring
    rw [heq, smoothL5Profile1D.even]
  have href : ∀ (r₁ r₂ : ℕ), r₁ < L → r₂ < L →
      blockAvgWeight smoothL5Profile1D L (L - 1 - r₁) (L - 1 - r₂) =
        blockAvgWeight smoothL5Profile1D L r₁ r₂ := fun r₁ r₂ h1 h2 => by
    unfold blockAvgWeight; rw [h1d r₁ h1, h1d r₂ h2]
  have hswap_sum : ∀ (f : LatticeSite → ℝ),
      (∀ i ∈ fineBlockFinset L (0, 0), f ((L : ℤ) - 1 - i.1, (L : ℤ) - 1 - i.2) = -f i) →
      ∑ i ∈ fineBlockFinset L (0, 0), f i = 0 := by
    intro f hf
    have hbij : ∑ i ∈ fineBlockFinset L (0, 0), f ((L : ℤ) - 1 - i.1, (L : ℤ) - 1 - i.2) =
        ∑ i ∈ fineBlockFinset L (0, 0), f i := by
      refine Finset.sum_nbij (fun i : LatticeSite => ((L : ℤ) - 1 - i.1, (L : ℤ) - 1 - i.2))
        ?_ ?_ ?_ (fun _ _ => rfl)
      · intro ⟨a, b⟩ h
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at h ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · intro ⟨a, b⟩ h
        simp only [Finset.mem_coe, fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at h
        refine ⟨((L : ℤ) - 1 - a, (L : ℤ) - 1 - b), ?_, by ext <;> dsimp only [] <;> omega⟩
        simp only [Finset.mem_coe, fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hneg : ∑ i ∈ fineBlockFinset L (0, 0), f ((L : ℤ) - 1 - i.1, (L : ℤ) - 1 - i.2) =
        -(∑ i ∈ fineBlockFinset L (0, 0), f i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i hi => hf i hi
    linarith
  have hq_ref : ∀ i ∈ fineBlockFinset L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) ((L : ℤ) - 1 - i.1, (L : ℤ) - 1 - i.2) =
        blockAvgKernel smoothL5Profile1D L (0, 0) i := by
    intro ⟨a, b⟩ hi
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hi
    unfold blockAvgKernel
    have hc1 : (L : ℤ) * 0 ≤ a ∧ a < (L : ℤ) * 0 + (L : ℤ) ∧
        (L : ℤ) * 0 ≤ b ∧ b < (L : ℤ) * 0 + (L : ℤ) :=
      ⟨by omega, by omega, by omega, by omega⟩
    have hc2 : (L : ℤ) * 0 ≤ (L : ℤ) - 1 - a ∧ (L : ℤ) - 1 - a < (L : ℤ) * 0 + (L : ℤ) ∧
        (L : ℤ) * 0 ≤ (L : ℤ) - 1 - b ∧ (L : ℤ) - 1 - b < (L : ℤ) * 0 + (L : ℤ) :=
      ⟨by omega, by omega, by omega, by omega⟩
    simp only [hc1, hc2]
    have ha : Int.toNat ((L : ℤ) - 1 - a - (L : ℤ) * 0) = L - 1 - Int.toNat (a - (L : ℤ) * 0) := by
      omega
    have hb : Int.toNat ((L : ℤ) - 1 - b - (L : ℤ) * 0) = L - 1 - Int.toNat (b - (L : ℤ) * 0) := by
      omega
    rw [ha, hb]
    exact href _ _ (by omega) (by omega)
  constructor
  · refine hswap_sum _ fun i hi => ?_
    rw [hq_ref i hi]
    unfold blockCenterOffset
    push_cast; ring
  · refine hswap_sum _ fun i hi => ?_
    rw [hq_ref i hi]
    unfold blockCenterOffset
    push_cast; ring

private lemma fam_K_sq_dist_summable_pge {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.K h x y| * (latDist x y) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun y => ?_)
    ((fam_K_exp_tsum fam h x).1.mul_left (2 / fam.m_op ^ 2))
  have hd : 0 ≤ latDist x y := by unfold latDist; positivity
  have ht : 0 ≤ fam.m_op * latDist x y := mul_nonneg fam.hm_op.le hd
  have hexp : (fam.m_op * latDist x y) ^ 2 / 2 ≤ Real.exp (fam.m_op * latDist x y) := by
    have hq := Real.sum_le_exp_of_nonneg ht 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
      pow_zero, pow_one, div_one, zero_add] at hq
    linarith
  have hsq : (latDist x y) ^ 2 ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist x y) := by
    have hm2 : 0 < fam.m_op ^ 2 := sq_pos_of_pos fam.hm_op
    rw [div_mul_eq_mul_div, le_div_iff₀ hm2]
    nlinarith
  calc |fam.K h x y| * (latDist x y) ^ 2
      ≤ |fam.K h x y| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist x y)) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = (2 / fam.m_op ^ 2) * (|fam.K h x y| * Real.exp (fam.m_op * latDist x y)) := by ring

private lemma fam_K_first_moment_zero_pge {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    (∑' z : LatticeSite, fam.K h (0, 0) z * (z.1 : ℝ) = 0) ∧
    (∑' z : LatticeSite, fam.K h (0, 0) z * (z.2 : ℝ) = 0) := by
  have htrans := (fam_trans_inv hL fam h).1
  have hneg_K : ∀ z : LatticeSite, fam.K h (0, 0) (-z.1, -z.2) = fam.K h (0, 0) z := fun z => by
    have h1 := htrans z (0, 0) (-z.1, -z.2)
    have h2 : latAdd (0, 0) z = z := by simp [latAdd]
    have h3 : latAdd (-z.1, -z.2) z = (0, 0) := by simp [latAdd]
    rw [h2, h3, fam.K_symm] at h1
    exact h1.symm
  let negEquiv : LatticeSite ≃ LatticeSite :=
    { toFun := fun z => (-z.1, -z.2)
      invFun := fun z => (-z.1, -z.2)
      left_inv := fun ⟨a, b⟩ => by simp
      right_inv := fun ⟨a, b⟩ => by simp }
  constructor
  · have h1 : (∑' z : LatticeSite, fam.K h (0, 0) z * (z.1 : ℝ)) =
        ∑' z : LatticeSite, -(fam.K h (0, 0) z * (z.1 : ℝ)) := by
      rw [← Equiv.tsum_eq negEquiv (fun z => fam.K h (0, 0) z * (z.1 : ℝ))]
      refine tsum_congr fun z => ?_
      change fam.K h (0, 0) (-z.1, -z.2) * ((-z.1 : ℤ) : ℝ) = _
      rw [hneg_K z]; push_cast; ring
    rw [tsum_neg] at h1; linarith
  · have h1 : (∑' z : LatticeSite, fam.K h (0, 0) z * (z.2 : ℝ)) =
        ∑' z : LatticeSite, -(fam.K h (0, 0) z * (z.2 : ℝ)) := by
      rw [← Equiv.tsum_eq negEquiv (fun z => fam.K h (0, 0) z * (z.2 : ℝ))]
      refine tsum_congr fun z => ?_
      change fam.K h (0, 0) (-z.1, -z.2) * ((-z.2 : ℤ) : ℝ) = _
      rw [hneg_K z]; push_cast; ring
    rw [tsum_neg] at h1; linarith

private lemma bulk_Q_Pzsq_eq_pge {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (w0 : LatticeSite)
    (hP_zsq_row : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)|)) :
    (∑ j ∈ fineBlockFinset L w0,
      blockAvgKernel smoothL5Profile1D L w0 j *
        ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
      ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) -
        ∑' z : LatticeSite, fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
  have hswap : (∑ j ∈ fineBlockFinset L w0,
      blockAvgKernel smoothL5Profile1D L w0 j *
        ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
      ∑' z : LatticeSite,
        (∑ j ∈ fineBlockFinset L w0,
          blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z) *
          ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
    have h1 : ∀ j ∈ fineBlockFinset L w0,
        blockAvgKernel smoothL5Profile1D L w0 j *
          ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) =
        ∑' z : LatticeSite,
          (blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z) *
            ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := fun j _ => by
      rw [← tsum_mul_left]; refine tsum_congr fun z => by ring
    rw [Finset.sum_congr rfl h1, ← Summable.tsum_finsetSum (fun j _ => by
      have hs := (Summable.of_abs (hP_zsq_row j)).mul_left
        (blockAvgKernel smoothL5Profile1D L w0 j)
      exact hs.congr fun z => by ring)]
    refine tsum_congr fun z => by rw [Finset.sum_mul]
  rw [hswap]
  have hterm : ∀ z : LatticeSite,
      (∑ j ∈ fineBlockFinset L w0, blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z) *
        ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) =
      (if w0 = z then ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) else 0) -
        fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
    intro z
    have hfin : (∑ j ∈ fineBlockFinset L w0,
        blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z) =
        ∑' j : LatticeSite, blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z :=
      (tsum_eq_sum fun j hj => by
        rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w0 j hj, zero_mul]).symm
    rw [hfin]
    have hIQP := fam.I_sub_QP_eq_Knext h w0 z
    have hQP : (∑' j : LatticeSite, blockAvgKernel smoothL5Profile1D L w0 j * fam.P h j z) =
        (if w0 = z then (1 : ℝ) else 0) - fam.K (h + 1) w0 z := by linarith
    rw [hQP]; split_ifs with hwz
    · subst hwz; ring
    · ring
  have hKnext_zsq : Summable (fun z : LatticeSite =>
      fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    refine Summable.of_abs ?_
    have hK1_abs : Summable (fun z => |fam.K (h + 1) w0 z|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        (fam_K_exp_tsum fam (h + 1) w0).1
      exact le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))
    have hK1_sq := fam_K_sq_dist_summable_pge fam (h + 1) w0
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((hK1_abs.mul_left (2 * ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2))).add (hK1_sq.mul_left 2))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
    have htri : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤
        2 * ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) + 2 * (latDist w0 z) ^ 2 := by
      have h1 : (z.1 : ℝ) ^ 2 ≤ 2 * (w0.1 : ℝ) ^ 2 + 2 * ((w0.1 : ℝ) - (z.1 : ℝ)) ^ 2 := by
        have : (z.1 : ℝ) = (w0.1 : ℝ) - ((w0.1 : ℝ) - (z.1 : ℝ)) := by ring
        rw [this]; nlinarith [sq_nonneg ((w0.1 : ℝ) + ((w0.1 : ℝ) - (z.1 : ℝ)))]
      have h2 : (z.2 : ℝ) ^ 2 ≤ 2 * (w0.2 : ℝ) ^ 2 + 2 * ((w0.2 : ℝ) - (z.2 : ℝ)) ^ 2 := by
        have : (z.2 : ℝ) = (w0.2 : ℝ) - ((w0.2 : ℝ) - (z.2 : ℝ)) := by ring
        rw [this]; nlinarith [sq_nonneg ((w0.2 : ℝ) + ((w0.2 : ℝ) - (z.2 : ℝ)))]
      have h3 : ((w0.1 : ℝ) - (z.1 : ℝ)) ^ 2 + ((w0.2 : ℝ) - (z.2 : ℝ)) ^ 2 ≤ (latDist w0 z) ^ 2 := by
        unfold latDist
        have hcast : ((|w0.1 - z.1| + |w0.2 - z.2| : ℤ) : ℝ) =
            |(w0.1 : ℝ) - (z.1 : ℝ)| + |(w0.2 : ℝ) - (z.2 : ℝ)| := by
          rw [Int.cast_add, Int.cast_abs, Int.cast_abs, Int.cast_sub, Int.cast_sub]
        rw [hcast, ← sq_abs ((w0.1 : ℝ) - (z.1 : ℝ)), ← sq_abs ((w0.2 : ℝ) - (z.2 : ℝ))]
        nlinarith [abs_nonneg ((w0.1 : ℝ) - (z.1 : ℝ)), abs_nonneg ((w0.2 : ℝ) - (z.2 : ℝ))]
      linarith
    calc |fam.K (h + 1) w0 z| * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
        ≤ |fam.K (h + 1) w0 z| * (2 * ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) + 2 * (latDist w0 z) ^ 2) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 2 * ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) * |fam.K (h + 1) w0 z| +
          2 * (|fam.K (h + 1) w0 z| * (latDist w0 z) ^ 2) := by ring
  simp_rw [hterm]
  rw [Summable.tsum_sub (summable_of_ne_finset_zero (s := {w0}) fun z hz => by
      rw [Finset.mem_singleton] at hz
      exact ite_eq_right_iff.mpr (fun h => absurd h (Ne.symm hz))) hKnext_zsq,
    tsum_ite_eq' w0 _]

private lemma bulk_K_Pzsq_eq_pge {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (i : LatticeSite)
    (hnot_mem_other : ∀ w : LatticeSite, w ≠ coarseOfFine L i → i ∉ fineBlockFinset L w)
    (hP_zsq_row : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)|) ∧
      ∑' z : LatticeSite, |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)| ≤
        2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0)
    (hdom_j : Summable (fun j : LatticeSite =>
      |fam.K h i j| * (2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0))) :
    Summable (fun j : LatticeSite =>
      fam.K h i j * ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) ∧
    (∑' j : LatticeSite, fam.K h i j *
      ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
      blockAvgKernel smoothL5Profile1D L (coarseOfFine L i) i *
        ∑' z : LatticeSite, fam.K (h + 1) (coarseOfFine L i) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
  let w0 := coarseOfFine L i
  let g : LatticeSite → LatticeSite → ℝ := fun j z =>
    fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
  have hFub_KP : Summable (fun p : LatticeSite × LatticeSite => fam.K h i p.1 * g p.1 p.2) := by
    refine Summable.of_abs ?_
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun j => ?_, ?_⟩
    · have h1 : (fun z => |fam.K h i j * g j z|) = fun z => |fam.K h i j| * |g j z| := by
        ext z; exact abs_mul _ _
      rw [h1]; exact (hP_zsq_row j).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun j => ?_) hdom_j
      have hpull : (∑' z : LatticeSite, |fam.K h i j * g j z|) =
          |fam.K h i j| * ∑' z : LatticeSite, |g j z| := by
        rw [← tsum_mul_left]; exact tsum_congr fun z => abs_mul _ _
      rw [hpull]
      exact mul_le_mul_of_nonneg_left (hP_zsq_row j).2 (abs_nonneg _)
  have hK_Pzsq_summ : Summable (fun j : LatticeSite => fam.K h i j * ∑' z : LatticeSite, g j z) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_) hdom_j)
    rw [abs_mul]
    have hns : Summable (fun z : LatticeSite => ‖g j z‖) :=
      (hP_zsq_row j).1.congr fun z => (Real.norm_eq_abs _).symm
    have hnorm : |∑' z : LatticeSite, g j z| ≤ ∑' z : LatticeSite, |g j z| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
    exact mul_le_mul_of_nonneg_left (hnorm.trans (hP_zsq_row j).2) (abs_nonneg _)
  refine ⟨hK_Pzsq_summ, ?_⟩
  have hlhs : (∑' j : LatticeSite, fam.K h i j * ∑' z : LatticeSite, g j z) =
      ∑' j : LatticeSite, ∑' z : LatticeSite, fam.K h i j * g j z :=
    tsum_congr fun j => (tsum_mul_left).symm
  have hrow_s : ∀ j : LatticeSite, Summable (fun z : LatticeSite => fam.K h i j * g j z) := fun j =>
    (Summable.of_abs (hP_zsq_row j).1).mul_left _
  have hcol_s : ∀ z : LatticeSite, Summable (fun j : LatticeSite => fam.K h i j * g j z) := fun z =>
    (hFub_KP.prod_symm).prod_factor z
  rw [hlhs, ← Summable.tsum_comm' hFub_KP hrow_s hcol_s]
  have hinner_z : ∀ z : LatticeSite,
      (∑' j : LatticeSite, fam.K h i j * g j z) =
      blockAvgKernel smoothL5Profile1D L w0 i *
        (fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    intro z
    have hmul : (fun j : LatticeSite => fam.K h i j * g j z) =
        fun j => (fam.K h i j * fam.P h j z) * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
      ext j; dsimp only [g]; ring
    rw [hmul, tsum_mul_right, fam.KP_eq_Qstar_Knext h i z]
    have hsingle : (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i * fam.K (h + 1) w z) =
        blockAvgKernel smoothL5Profile1D L w0 i * fam.K (h + 1) w0 z := by
      rw [tsum_eq_single w0]
      intro w hw
      rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w i (hnot_mem_other w hw), zero_mul]
    rw [hsingle]; ring
  simp_rw [hinner_z, tsum_mul_left]
  rfl

/-- Exact affine-square action of `A_h = K_h + Qᵀ Q` on the bounded `L ℤ²`-periodic defect
`f_h(i) = |b_i|² - (P_h(|z|²))(i)`:
`(A_h f_h)(i) = -4 / L² + a * q_{coarse(i), i}` (`v1.tex §4`). -/
public theorem bulk_A_affine_defect_eq {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (i : LatticeSite) :
    let f : LatticeSite → ℝ := fun x =>
      blockCoordSq L x - ∑' z : LatticeSite, fam.P h x z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
    (∑' j : LatticeSite, fam.K h i j * f j) +
      (∑' j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) * f j) =
      -4 / (L : ℝ) ^ 2 +
        bulkBlockMomA L * blockAvgKernel smoothL5Profile1D L (coarseOfFine L i) i := by
  intro f
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have htrans := fam_trans_inv hL fam h
  have hK_summ : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.K h x y|) := fun x => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (fam_K_exp_tsum fam h x).1
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))
  have hK_sq := fam_K_sq_dist_summable_pge fam h i
  -- Step 1: `∑' j, K_h i j * |b_j|² = -4 / L²`
  have hb_nn : ∀ x : LatticeSite, 0 ≤ blockCoordSq L x := fun x =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hK_bsq_summ : Summable (fun j : LatticeSite => fam.K h i j * blockCoordSq L j) := by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
      ((hK_summ i).mul_left (2 * blockCoordSq L i) |>.add (hK_sq.mul_left (2 / (L : ℝ) ^ 2))))
    rw [abs_mul, abs_of_nonneg (hb_nn j)]
    have htri : blockCoordSq L j ≤ 2 * blockCoordSq L i + (2 / (L : ℝ) ^ 2) * (latDist i j) ^ 2 := by
      unfold blockCoordSq latDist
      have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := sq_pos_of_pos hLr
      have h1 : (((j.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2 ≤
          2 * (((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2 +
            2 * (((j.1 : ℝ) - (i.1 : ℝ)) / (L : ℝ)) ^ 2 := by
        have hdiff : ((j.1 : ℝ) - blockCenterOffset L) / (L : ℝ) =
            ((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ) + ((j.1 : ℝ) - (i.1 : ℝ)) / (L : ℝ) := by ring
        rw [hdiff]; nlinarith [sq_nonneg (((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ) -
          ((j.1 : ℝ) - (i.1 : ℝ)) / (L : ℝ))]
      have h2 : (((j.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2 ≤
          2 * (((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2 +
            2 * (((j.2 : ℝ) - (i.2 : ℝ)) / (L : ℝ)) ^ 2 := by
        have hdiff : ((j.2 : ℝ) - blockCenterOffset L) / (L : ℝ) =
            ((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ) + ((j.2 : ℝ) - (i.2 : ℝ)) / (L : ℝ) := by ring
        rw [hdiff]; nlinarith [sq_nonneg (((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ) -
          ((j.2 : ℝ) - (i.2 : ℝ)) / (L : ℝ))]
      have h3 : (((j.1 : ℝ) - (i.1 : ℝ)) / (L : ℝ)) ^ 2 + (((j.2 : ℝ) - (i.2 : ℝ)) / (L : ℝ)) ^ 2 ≤
          (1 / (L : ℝ) ^ 2) * (|((i.1 : ℝ) - (j.1 : ℝ))| + |((i.2 : ℝ) - (j.2 : ℝ))|) ^ 2 := by
        have hab1 : ((j.1 : ℝ) - (i.1 : ℝ)) ^ 2 = |((i.1 : ℝ) - (j.1 : ℝ))| ^ 2 := by
          rw [sq_abs]; ring
        have hab2 : ((j.2 : ℝ) - (i.2 : ℝ)) ^ 2 = |((i.2 : ℝ) - (j.2 : ℝ))| ^ 2 := by
          rw [sq_abs]; ring
        rw [div_pow, div_pow, ← add_div, hab1, hab2, one_div_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hL2.le
        nlinarith [abs_nonneg ((i.1 : ℝ) - (j.1 : ℝ)), abs_nonneg ((i.2 : ℝ) - (j.2 : ℝ))]
      have hcast : ((|i.1 - j.1| + |i.2 - j.2| : ℤ) : ℝ) =
          |((i.1 : ℝ) - (j.1 : ℝ))| + |((i.2 : ℝ) - (j.2 : ℝ))| := by
        rw [Int.cast_add, Int.cast_abs, Int.cast_abs, Int.cast_sub, Int.cast_sub]
      rw [hcast]
      have h23 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 2)
      have hmul2 : 2 * ((1 / (L : ℝ) ^ 2) *
          (|((i.1 : ℝ) - (j.1 : ℝ))| + |((i.2 : ℝ) - (j.2 : ℝ))|) ^ 2) =
          (2 / (L : ℝ) ^ 2) * (|((i.1 : ℝ) - (j.1 : ℝ))| + |((i.2 : ℝ) - (j.2 : ℝ))|) ^ 2 := by ring
      linarith
    calc |fam.K h i j| * blockCoordSq L j
        ≤ |fam.K h i j| * (2 * blockCoordSq L i + (2 / (L : ℝ) ^ 2) * (latDist i j) ^ 2) :=
          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = 2 * blockCoordSq L i * |fam.K h i j| +
          (2 / (L : ℝ) ^ 2) * (|fam.K h i j| * (latDist i j) ^ 2) := by ring
  have hK_bsq_val : ∑' j : LatticeSite, fam.K h i j * blockCoordSq L j = -4 / (L : ℝ) ^ 2 := by
    let shiftI : LatticeSite ≃ LatticeSite :=
      { toFun := fun z => latAdd i z
        invFun := fun j => (j.1 - i.1, j.2 - i.2)
        left_inv := fun ⟨a, b⟩ => by simp [latAdd]
        right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
    rw [← Equiv.tsum_eq shiftI (fun j => fam.K h i j * blockCoordSq L j)]
    have hK_shift : ∀ z : LatticeSite, fam.K h i (shiftI z) = fam.K h (0, 0) z := fun z => by
      dsimp only [shiftI]
      have h1 := htrans.1 i (0, 0) z
      have hlat1 : latAdd (0, 0) i = i := by ext <;> simp [latAdd]
      have hlat2 : latAdd z i = latAdd i z := by ext <;> simp [latAdd, add_comm]
      rw [hlat1, hlat2] at h1
      exact h1
    have hexp : ∀ z : LatticeSite, fam.K h i (shiftI z) * blockCoordSq L (shiftI z) =
        blockCoordSq L i * fam.K h (0, 0) z +
        (2 * (((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ) ^ 2)) * (fam.K h (0, 0) z * (z.1 : ℝ)) +
        (2 * (((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ) ^ 2)) * (fam.K h (0, 0) z * (z.2 : ℝ)) +
        (1 / (L : ℝ) ^ 2) * (fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := fun z => by
      rw [hK_shift z]
      change fam.K h (0, 0) z * blockCoordSq L (latAdd i z) = _
      unfold blockCoordSq latAdd
      push_cast; ring
    have hs0 : Summable (fun z : LatticeSite => fam.K h (0, 0) z) := Summable.of_abs (hK_summ (0, 0))
    have hK_sq0 := fam_K_sq_dist_summable_pge fam h (0, 0)
    have hs1 : Summable (fun z : LatticeSite => fam.K h (0, 0) z * (z.1 : ℝ)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        ((hK_summ (0, 0)).add hK_sq0))
      rw [abs_mul]
      have hle : |(z.1 : ℝ)| ≤ 1 + (latDist (0, 0) z) ^ 2 := by
        have h1 : |(z.1 : ℝ)| ≤ latDist (0, 0) z := by unfold latDist; simp [abs_neg]
        nlinarith [sq_nonneg (latDist (0, 0) z - 1)]
      calc |fam.K h (0, 0) z| * |(z.1 : ℝ)|
          ≤ |fam.K h (0, 0) z| * (1 + (latDist (0, 0) z) ^ 2) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |fam.K h (0, 0) z| + |fam.K h (0, 0) z| * (latDist (0, 0) z) ^ 2 := by ring
    have hs2 : Summable (fun z : LatticeSite => fam.K h (0, 0) z * (z.2 : ℝ)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
        ((hK_summ (0, 0)).add hK_sq0))
      rw [abs_mul]
      have hle : |(z.2 : ℝ)| ≤ 1 + (latDist (0, 0) z) ^ 2 := by
        have h1 : |(z.2 : ℝ)| ≤ latDist (0, 0) z := by unfold latDist; simp [abs_neg]
        nlinarith [sq_nonneg (latDist (0, 0) z - 1)]
      calc |fam.K h (0, 0) z| * |(z.2 : ℝ)|
          ≤ |fam.K h (0, 0) z| * (1 + (latDist (0, 0) z) ^ 2) :=
            mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |fam.K h (0, 0) z| + |fam.K h (0, 0) z| * (latDist (0, 0) z) ^ 2 := by ring
    have hs3 : Summable (fun z : LatticeSite => fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) hK_sq0)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold latDist; simp only [zero_sub, abs_neg, Int.cast_add, Int.cast_abs]
      nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
    simp_rw [hexp]
    rw [(((hs0.mul_left _).add (hs1.mul_left _)).add (hs2.mul_left _)).tsum_add (hs3.mul_left _),
      ((hs0.mul_left _).add (hs1.mul_left _)).tsum_add (hs2.mul_left _),
      (hs0.mul_left _).tsum_add (hs1.mul_left _),
      tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      fam_K_row_sum_zero hL fam h (0, 0),
      (fam_K_first_moment_zero_pge hL fam h).1,
      (fam_K_first_moment_zero_pge hL fam h).2,
      (fam_K_second_moment_tensor hL fam h).2.2.2]
    ring
  -- Step 2: `∑_{j ∈ I_w} q_{w,j} |b_j|² = |w|² + a`
  let w0 := coarseOfFine L i
  have hQ_bsq : ∑ j ∈ fineBlockFinset L w0,
      blockAvgKernel smoothL5Profile1D L w0 j * blockCoordSq L j =
      ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) + bulkBlockMomA L := by
    have hshift : ∑ j ∈ fineBlockFinset L w0,
        blockAvgKernel smoothL5Profile1D L w0 j * blockCoordSq L j =
        ∑ r ∈ fineBlockFinset L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) r *
            blockCoordSq L (latAdd r (latScale (L : ℤ) w0)) := by
      refine (Finset.sum_nbij (fun r : LatticeSite => latAdd r (latScale (L : ℤ) w0))
        ?_ ?_ ?_ ?_).symm
      · intro r hr
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, latAdd, latScale] at hr ⊢
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro r₁ _ r₂ _ heq
        simp only [latAdd, latScale, Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · intro j hj
        simp only [Finset.mem_coe, fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hj
        refine ⟨(j.1 - (L : ℤ) * w0.1, j.2 - (L : ℤ) * w0.2), ?_, by
          ext <;> simp [latAdd, latScale]⟩
        simp only [Finset.mem_coe, fineBlockFinset, Finset.mem_product, Finset.mem_Ico]
        exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · intro r hr
        congr 1
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hr
        rw [show latAdd r (latScale (L : ℤ) w0) = (r.1 + (L : ℤ) * w0.1, r.2 + (L : ℤ) * w0.2) from rfl]
        unfold blockAvgKernel
        have hc1 : (L : ℤ) * 0 ≤ r.1 ∧ r.1 < (L : ℤ) * 0 + (L : ℤ) ∧
            (L : ℤ) * 0 ≤ r.2 ∧ r.2 < (L : ℤ) * 0 + (L : ℤ) :=
          ⟨by omega, by omega, by omega, by omega⟩
        have hc2 : (L : ℤ) * w0.1 ≤ r.1 + (L : ℤ) * w0.1 ∧
            r.1 + (L : ℤ) * w0.1 < (L : ℤ) * w0.1 + (L : ℤ) ∧
            (L : ℤ) * w0.2 ≤ r.2 + (L : ℤ) * w0.2 ∧
            r.2 + (L : ℤ) * w0.2 < (L : ℤ) * w0.2 + (L : ℤ) :=
          ⟨by omega, by omega, by omega, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h => absurd hc1 h), ite_eq_left_iff.mpr (fun h => absurd hc2 h)]
        simp only [mul_zero, sub_zero, add_sub_cancel_right]
    rw [hshift]
    have hexp : ∀ r : LatticeSite,
        blockAvgKernel smoothL5Profile1D L (0, 0) r *
          blockCoordSq L (latAdd r (latScale (L : ℤ) w0)) =
        ((w0.1 : ℝ) ^ 2 + (w0.2 : ℝ) ^ 2) * blockAvgKernel smoothL5Profile1D L (0, 0) r +
        (2 * (w0.1 : ℝ)) * (blockAvgKernel smoothL5Profile1D L (0, 0) r *
          (((r.1 : ℝ) - blockCenterOffset L) / (L : ℝ))) +
        (2 * (w0.2 : ℝ)) * (blockAvgKernel smoothL5Profile1D L (0, 0) r *
          (((r.2 : ℝ) - blockCenterOffset L) / (L : ℝ))) +
        blockAvgKernel smoothL5Profile1D L (0, 0) r * blockCoordSq L r := fun r => by
      dsimp only [blockCoordSq, latAdd, latScale]
      have h1 : (((r.1 + (L : ℤ) * w0.1 : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) =
          (w0.1 : ℝ) + ((r.1 : ℝ) - blockCenterOffset L) / (L : ℝ) := by
        push_cast; field_simp [hLr.ne']; ring
      have h2 : (((r.2 + (L : ℤ) * w0.2 : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) =
          (w0.2 : ℝ) + ((r.2 : ℝ) - blockCenterOffset L) / (L : ℝ) := by
        push_cast; field_simp [hLr.ne']; ring
      rw [h1, h2]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [blockAvgKernel_sum_eq_one_pge hL (0, 0),
      (blockAvgKernel_first_moment_zero_pge hL).1,
      (blockAvgKernel_first_moment_zero_pge hL).2]
    unfold bulkBlockMomA; ring
  -- Step 3: `(A_h (P_h |z|²))(i) = q_{w0, i} |w0|²` via Fubini on `K_h P_h = Qᵀ K_{h+1}` & `Q P_h = I - K_{h+1}`.
  have hnot_mem_other : ∀ w : LatticeSite, w ≠ w0 → i ∉ fineBlockFinset L w := by
    intro w hw hmem
    simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hmem
    apply hw
    dsimp only [w0, coarseOfFine]
    ext <;> dsimp only []
    · have h1 : i.1 = (L : ℤ) * w.1 + (i.1 - (L : ℤ) * w.1) := by omega
      rw [h1, Int.mul_add_ediv_left w.1 (i.1 - (L : ℤ) * w.1) (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
    · have h2 : i.2 = (L : ℤ) * w.2 + (i.2 - (L : ℤ) * w.2) := by omega
      rw [h2, Int.mul_add_ediv_left w.2 (i.2 - (L : ℤ) * w.2) (by omega),
        Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
  have hQ_inner : ∀ u : LatticeSite,
      (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
        blockAvgKernel smoothL5Profile1D L w u) =
      blockAvgKernel smoothL5Profile1D L w0 i * blockAvgKernel smoothL5Profile1D L w0 u := fun u => by
    rw [tsum_eq_single w0]
    intro w hw
    rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w i (hnot_mem_other w hw), zero_mul]
  have hP_exp : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z)) ∧
      ∑' z : LatticeSite, |fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z) ≤ fam.C0 :=
    fun j => ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 j),
      Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 j)⟩
  have hP_abs_row : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z|) ∧ ∑' z : LatticeSite, |fam.P h j z| ≤ fam.C0 := by
    intro j
    have hle : ∀ z : LatticeSite,
        |fam.P h j z| ≤ |fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z) := fun z =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))
    have hs : Summable (fun z => |fam.P h j z|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle (hP_exp j).1
    exact ⟨hs, (hs.tsum_le_tsum hle (hP_exp j).1).trans (hP_exp j).2⟩
  have hP_sq_row : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z| * (siteDistToCoarse L j z) ^ 2) ∧
      ∑' z : LatticeSite, |fam.P h j z| * (siteDistToCoarse L j z) ^ 2 ≤
        (2 / fam.m_op ^ 2) * fam.C0 := by
    intro j
    have hle : ∀ z : LatticeSite,
        |fam.P h j z| * (siteDistToCoarse L j z) ^ 2 ≤
          (2 / fam.m_op ^ 2) * (|fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z)) := by
      intro z
      have hd : 0 ≤ siteDistToCoarse L j z := by unfold siteDistToCoarse; positivity
      have ht : 0 ≤ fam.m_op * siteDistToCoarse L j z := mul_nonneg fam.hm_op.le hd
      have hexp : (fam.m_op * siteDistToCoarse L j z) ^ 2 / 2 ≤
          Real.exp (fam.m_op * siteDistToCoarse L j z) := by
        have hq := Real.sum_le_exp_of_nonneg ht 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
          pow_zero, pow_one, div_one, zero_add] at hq
        linarith
      have hsq : (siteDistToCoarse L j z) ^ 2 ≤
          (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * siteDistToCoarse L j z) := by
        have hm2 : 0 < fam.m_op ^ 2 := sq_pos_of_pos fam.hm_op
        rw [div_mul_eq_mul_div, le_div_iff₀ hm2]; nlinarith
      calc |fam.P h j z| * (siteDistToCoarse L j z) ^ 2
          ≤ |fam.P h j z| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * siteDistToCoarse L j z)) :=
            mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
        _ = (2 / fam.m_op ^ 2) * (|fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z)) := by ring
    have hs : Summable (fun z => |fam.P h j z| * (siteDistToCoarse L j z) ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hle ((hP_exp j).1.mul_left _)
    refine ⟨hs, ?_⟩
    calc ∑' z, |fam.P h j z| * (siteDistToCoarse L j z) ^ 2
        ≤ ∑' z, (2 / fam.m_op ^ 2) * (|fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z)) :=
          hs.tsum_le_tsum hle ((hP_exp j).1.mul_left _)
      _ = (2 / fam.m_op ^ 2) * ∑' z, |fam.P h j z| * Real.exp (fam.m_op * siteDistToCoarse L j z) :=
          tsum_mul_left
      _ ≤ (2 / fam.m_op ^ 2) * fam.C0 := mul_le_mul_of_nonneg_left (hP_exp j).2 (by positivity)
  have hz_sq_le : ∀ j z : LatticeSite,
      (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ 2 * blockCoordSq L j + 2 * (siteDistToCoarse L j z) ^ 2 := by
    intro j z
    unfold blockCoordSq siteDistToCoarse
    set b1 := ((j.1 : ℝ) - blockCenterOffset L) / (L : ℝ)
    set b2 := ((j.2 : ℝ) - blockCenterOffset L) / (L : ℝ)
    have h1 : (z.1 : ℝ) ^ 2 ≤ 2 * b1 ^ 2 + 2 * (b1 - (z.1 : ℝ)) ^ 2 := by
      have : (z.1 : ℝ) = b1 - (b1 - (z.1 : ℝ)) := by ring
      rw [this]; nlinarith [sq_nonneg (b1 + (b1 - (z.1 : ℝ)))]
    have h2 : (z.2 : ℝ) ^ 2 ≤ 2 * b2 ^ 2 + 2 * (b2 - (z.2 : ℝ)) ^ 2 := by
      have : (z.2 : ℝ) = b2 - (b2 - (z.2 : ℝ)) := by ring
      rw [this]; nlinarith [sq_nonneg (b2 + (b2 - (z.2 : ℝ)))]
    have h3 : (b1 - (z.1 : ℝ)) ^ 2 + (b2 - (z.2 : ℝ)) ^ 2 ≤ (|b1 - (z.1 : ℝ)| + |b2 - (z.2 : ℝ)|) ^ 2 := by
      rw [← sq_abs (b1 - (z.1 : ℝ)), ← sq_abs (b2 - (z.2 : ℝ))]
      nlinarith [abs_nonneg (b1 - (z.1 : ℝ)), abs_nonneg (b2 - (z.2 : ℝ))]
    linarith
  have hP_zsq_row : ∀ j : LatticeSite,
      Summable (fun z : LatticeSite => |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)|) ∧
      ∑' z : LatticeSite, |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)| ≤
        2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0 := by
    intro j
    have hle : ∀ z : LatticeSite,
        |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)| ≤
          (2 * blockCoordSq L j) * |fam.P h j z| + 2 * (|fam.P h j z| * (siteDistToCoarse L j z) ^ 2) := by
      intro z
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 from
      add_nonneg (sq_nonneg _) (sq_nonneg _))]
      calc |fam.P h j z| * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
          ≤ |fam.P h j z| * (2 * blockCoordSq L j + 2 * (siteDistToCoarse L j z) ^ 2) :=
            mul_le_mul_of_nonneg_left (hz_sq_le j z) (abs_nonneg _)
        _ = (2 * blockCoordSq L j) * |fam.P h j z| +
            2 * (|fam.P h j z| * (siteDistToCoarse L j z) ^ 2) := by ring
    have hdom := ((hP_abs_row j).1.mul_left (2 * blockCoordSq L j)).add ((hP_sq_row j).1.mul_left 2)
    have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hdom
    refine ⟨hs, ?_⟩
    calc ∑' z, |fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)|
        ≤ ∑' z, ((2 * blockCoordSq L j) * |fam.P h j z| +
            2 * (|fam.P h j z| * (siteDistToCoarse L j z) ^ 2)) := hs.tsum_le_tsum hle hdom
      _ = (2 * blockCoordSq L j) * (∑' z, |fam.P h j z|) +
            2 * (∑' z, |fam.P h j z| * (siteDistToCoarse L j z) ^ 2) := by
          rw [((hP_abs_row j).1.mul_left _).tsum_add ((hP_sq_row j).1.mul_left _),
            tsum_mul_left, tsum_mul_left]
      _ ≤ (2 * blockCoordSq L j) * fam.C0 + 2 * ((2 / fam.m_op ^ 2) * fam.C0) :=
          add_le_add (mul_le_mul_of_nonneg_left (hP_abs_row j).2 (mul_nonneg (by norm_num) (hb_nn j)))
            (mul_le_mul_of_nonneg_left (hP_sq_row j).2 (by norm_num))
      _ = 2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0 := by ring
  have hdom_j : Summable (fun j : LatticeSite =>
      |fam.K h i j| * (2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0)) := by
    have h1 : Summable (fun j : LatticeSite => |fam.K h i j| * blockCoordSq L j) := by
      refine hK_bsq_summ.abs.congr fun j => ?_
      rw [abs_mul, abs_of_nonneg (hb_nn j)]
    have h2 : (fun j : LatticeSite =>
        |fam.K h i j| * (2 * fam.C0 * blockCoordSq L j + (4 / fam.m_op ^ 2) * fam.C0)) =
        fun j => (2 * fam.C0) * (|fam.K h i j| * blockCoordSq L j) +
          ((4 / fam.m_op ^ 2) * fam.C0) * |fam.K h i j| := by ext j; ring
    rw [h2]; exact (h1.mul_left _).add ((hK_summ i).mul_left _)
  obtain ⟨hK_Pzsq_summ, hK_Pzsq_eq⟩ := bulk_K_Pzsq_eq_pge fam h i hnot_mem_other hP_zsq_row hdom_j
  -- Step 4: `Qᵀ Q` term on `f`
  have hQ_Pzsq_eq := bulk_Q_Pzsq_eq_pge fam h w0 (fun j => (hP_zsq_row j).1)
  -- Combine `K f` and `Qᵀ Q f`!
  have hKf : (∑' j : LatticeSite, fam.K h i j * f j) =
      -4 / (L : ℝ) ^ 2 -
        blockAvgKernel smoothL5Profile1D L w0 i *
          ∑' z : LatticeSite, fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
    have hsub : (fun j : LatticeSite => fam.K h i j * f j) =
        fun j => fam.K h i j * blockCoordSq L j -
          fam.K h i j * ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
      ext j; dsimp only [f]; ring
    rw [hsub, hK_bsq_summ.tsum_sub hK_Pzsq_summ, hK_bsq_val, hK_Pzsq_eq]
  have hQQf : (∑' j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) * f j) =
      blockAvgKernel smoothL5Profile1D L w0 i *
        (bulkBlockMomA L +
          ∑' z : LatticeSite, fam.K (h + 1) w0 z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) := by
    simp_rw [hQ_inner]
    rw [tsum_eq_sum (s := fineBlockFinset L w0) fun j hj => by
      rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w0 j hj, mul_zero, zero_mul]]
    have hpull : (∑ j ∈ fineBlockFinset L w0,
        (blockAvgKernel smoothL5Profile1D L w0 i * blockAvgKernel smoothL5Profile1D L w0 j) * f j) =
        blockAvgKernel smoothL5Profile1D L w0 i *
          ((∑ j ∈ fineBlockFinset L w0, blockAvgKernel smoothL5Profile1D L w0 j * blockCoordSq L j) -
           (∑ j ∈ fineBlockFinset L w0, blockAvgKernel smoothL5Profile1D L w0 j *
              ∑' z : LatticeSite, fam.P h j z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2))) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [f]; ring
    rw [hpull, hQ_bsq, hQ_Pzsq_eq]; ring
  rw [hKf, hQQf]; ring

/-- Exact bulk raw affine readout of the fresh quadratic source on the unit coarse block
`I₀ = fineBlockFinset L (0, 0)` (`v1.tex §4`, formula `(4)`):
summing the `2⟨D₀, A H⟩/8`, `-(1/16) ∑ A_{ij} C_{ij} a(Y_i - Y_j, Y_i - Y_j)`, and
`E[B]/8` quadratic terms evaluated on the two unit affine slopes `V_z = z_k U` (`k = 1, 2`)
gives `bulkFreshAlpha M T fam h = (J / (2 d)) (a u - 2 c̄) - (W / (16 d)) (T + 2 v₂)`. -/
public theorem bulk_affine_raw_readout_eq_formula4 (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsimple : ∀ I : Submodule ℝ (Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      I ≤ Submodule.span ℝ (Set.range T) →
      (∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ I, matAd X Y ∈ I) →
      I = ⊥ ∨ I = Submodule.span ℝ (Set.range T))
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hU_mem : U ∈ Submodule.span ℝ (Set.range T)) (hU_unit : frobNormSq U = 1) :
    let I0 := fineBlockFinset L (0, 0)
    let q : LatticeSite → ℝ := fun i => blockAvgKernel smoothL5Profile1D L (0, 0) i
    let b1 : LatticeSite → ℝ := fun i => ((i.1 : ℝ) - blockCenterOffset L) / (L : ℝ)
    let b2 : LatticeSite → ℝ := fun i => ((i.2 : ℝ) - blockCenterOffset L) / (L : ℝ)
    let f : LatticeSite → ℝ := fun x =>
      blockCoordSq L x - ∑' z : LatticeSite, fam.P h x z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
    let t0 : ℝ := ∑ i ∈ I0, q i * fam.C_ker h i i
    let D0_AH_term : ℝ :=
      (1 / 4 : ℝ) * ∑ i ∈ I0,
        f i * ((∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) +
               (∑' j : LatticeSite,
                 (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
                   blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j)) *
        frobInner (U ^ 2) (lieCasimirMat T)
    let kin_anti_term : ℝ :=
      -(1 / 16 : ℝ) * ∑ i ∈ I0, ∑' j : LatticeSite,
        fam.K h i j * fam.C_ker h i j *
          (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
           lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))
    let obs_anti_term : ℝ :=
      -(1 / 16 : ℝ) * ∑ i ∈ I0, ∑ j ∈ I0,
        q i * q j * fam.C_ker h i j *
          (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
           lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))
    let B_quad_term : ℝ :=
      (1 / 8 : ℝ) * (2 * (2 * bulkObsVarU fam h - t0) *
          (bulkBlockMomA L * frobInner (U ^ 2) (lieCasimirMat T)) -
        ∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j *
          (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
           lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U)))
    D0_AH_term + kin_anti_term + obs_anti_term + B_quad_term =
      bulkFreshAlpha M T fam h := by
  intro I0 q b1 b2 f t0 D0_AH_term kin_anti_term obs_anti_term B_quad_term
  have hLpos : 0 < L := by omega
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  have hmet := lie_metric_identities M T hskew horth hclosed hsimple hcas
  have htrans := fam_trans_inv hL fam h
  have hU_cas : frobInner (U ^ 2) (lieCasimirMat T) = lieCasimirSqNorm T / (M.dim : ℝ) := by
    have h1 := hmet.1 U hU_mem U hU_mem
    have hhalf : (((1 / 2 : ℝ) : ℂ) • (U * U + U * U)) = U ^ 2 := by
      rw [← two_smul ℂ (U * U), smul_smul, sq]
      have h12 : (((1 / 2 : ℝ) : ℂ) * 2) = 1 := by push_cast; ring
      rw [h12, one_smul]
    rw [hhalf] at h1
    change frobInner (U ^ 2) (lieCasimirMat T) = (lieCasimirSqNorm T / (M.dim : ℝ)) * frobNormSq U at h1
    rw [h1, hU_unit, mul_one]
  have hU_anti : ∀ s t : ℝ,
      lieAnticommBilin T ((s : ℂ) • U) ((t : ℂ) • U) =
        s * t * (lieAnticommSqSum T / (M.dim : ℝ)) := by
    intro s t
    have h2 := hmet.2.1 U hU_mem U hU_mem
    change lieAnticommBilin T U U = (lieAnticommSqSum T / (M.dim : ℝ)) * frobNormSq U at h2
    rw [hU_unit, mul_one] at h2
    unfold lieAnticommBilin at h2 ⊢
    have hterm : ∀ a : Fin M.dim,
        frobInner (((s : ℂ) • U) * T a + T a * ((s : ℂ) • U))
          (((t : ℂ) • U) * T a + T a * ((t : ℂ) • U)) =
        (s * t) * frobInner (U * T a + T a * U) (U * T a + T a * U) := fun a => by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.smul_mul, Matrix.mul_smul,
        ← smul_add, frobInner_smul_left_pge, frobInner_smul_right_pge]; ring
    simp_rw [hterm, ← Finset.mul_sum, h2]
  -- Step 1: `L`-periodic transpose of `A` from `C_jj` onto `f`:
  -- `∑_{i ∈ I0} f i (A C_diag)_i = ∑_{i ∈ I0} C_ii (A f)_i`
  have hd1 := fam_P_affine_sq_decomp hL fam h (1, 0)
  have hd2 := fam_P_affine_sq_decomp hL fam h (0, 1)
  have hf_per : ∀ x b : LatticeSite, f (latAdd x (latScale (L : ℤ) b)) = f x := by
    intro x b
    have hsplit : ∀ y : LatticeSite,
        f y = -(∑' z : LatticeSite, fam.P h y z *
            ((z.1 : ℝ) - ((y.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2) -
          (∑' z : LatticeSite, fam.P h y z *
            ((z.2 : ℝ) - ((y.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2) := by
      intro y
      have h1 := (hd1.1 y).2
      have h2 := (hd2.1 y).2
      have hs1 : Summable (fun z : LatticeSite => fam.P h y z * (z.1 : ℝ) ^ 2) := by
        refine Summable.of_abs ?_; simpa using (hd1.1 y).1
      have hs2 : Summable (fun z : LatticeSite => fam.P h y z * (z.2 : ℝ) ^ 2) := by
        refine Summable.of_abs ?_; simpa using (hd2.1 y).1
      have hadd : (∑' z : LatticeSite, fam.P h y z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
          (∑' z : LatticeSite, fam.P h y z * (z.1 : ℝ) ^ 2) +
          (∑' z : LatticeSite, fam.P h y z * (z.2 : ℝ) ^ 2) := by
        have : (fun z : LatticeSite => fam.P h y z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
            fun z => fam.P h y z * (z.1 : ℝ) ^ 2 + fam.P h y z * (z.2 : ℝ) ^ 2 := by ext z; ring
        rw [this, hs1.tsum_add hs2]
      dsimp only [f, blockCoordSq]
      rw [hadd]; simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
      rw [h1, h2]; ring
    rw [hsplit (latAdd x (latScale (L : ℤ) b)), hsplit x]
    have hp1 := hd1.2.1 x b
    have hp2 := hd2.2.1 x b
    simp only [one_mul, zero_mul, add_zero, zero_add] at hp1 hp2
    rw [hp1, hp2]
  have hC_per : ∀ x b : LatticeSite,
      fam.C_ker h (latAdd x (latScale (L : ℤ) b)) (latAdd x (latScale (L : ℤ) b)) =
        fam.C_ker h x x := fun x b => htrans.2.1 b x x
  have hf_bdd : ∃ B_f : ℝ, ∀ x : LatticeSite, |f x| ≤ B_f := by
    refine ⟨2 * ((2 / fam.m_op ^ 2) * fam.C0), fun x => ?_⟩
    have hsplit : f x = -(∑' z : LatticeSite, fam.P h x z *
          ((z.1 : ℝ) - ((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2) -
        (∑' z : LatticeSite, fam.P h x z *
          ((z.2 : ℝ) - ((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2) := by
      have h1 := (hd1.1 x).2
      have h2 := (hd2.1 x).2
      have hs1 : Summable (fun z : LatticeSite => fam.P h x z * (z.1 : ℝ) ^ 2) := by
        refine Summable.of_abs ?_; simpa using (hd1.1 x).1
      have hs2 : Summable (fun z : LatticeSite => fam.P h x z * (z.2 : ℝ) ^ 2) := by
        refine Summable.of_abs ?_; simpa using (hd2.1 x).1
      have hadd : (∑' z : LatticeSite, fam.P h x z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
          (∑' z : LatticeSite, fam.P h x z * (z.1 : ℝ) ^ 2) +
          (∑' z : LatticeSite, fam.P h x z * (z.2 : ℝ) ^ 2) := by
        have : (fun z : LatticeSite => fam.P h x z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) =
            fun z => fam.P h x z * (z.1 : ℝ) ^ 2 + fam.P h x z * (z.2 : ℝ) ^ 2 := by ext z; ring
        rw [this, hs1.tsum_add hs2]
      dsimp only [f, blockCoordSq]
      rw [hadd]; simp only [one_mul, zero_mul, add_zero, zero_add] at h1 h2
      rw [h1, h2]; ring
    have hb1 := hd1.2.2 x
    have hb2 := hd2.2.2 x
    simp only [one_mul, zero_mul, add_zero, zero_add, abs_one, abs_zero, one_pow] at hb1 hb2
    rw [hsplit]
    have htri := abs_sub
      (-(∑' z : LatticeSite, fam.P h x z *
          ((z.1 : ℝ) - ((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2))
      (∑' z : LatticeSite, fam.P h x z *
          ((z.2 : ℝ) - ((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) ^ 2)
    rw [abs_neg] at htri
    linarith
  obtain ⟨B_f, hBf⟩ := hf_bdd
  have hK_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.K h x y|) := fun x => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) (fam_K_exp_tsum fam h x).1
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))
  have hK_trans_sum : (∑ i ∈ I0, f i * ∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) =
      ∑ i ∈ I0, fam.C_ker h i i * ∑' j : LatticeSite, fam.K h i j * f j := by
    let eLat : { r : LatticeSite // r ∈ I0 } × LatticeSite ≃ LatticeSite :=
      { toFun := fun p => latAdd p.1.1 (latScale (L : ℤ) p.2)
        invFun := fun j =>
          (⟨(j.1 - (L : ℤ) * (coarseOfFine L j).1, j.2 - (L : ℤ) * (coarseOfFine L j).2), by
            simp only [I0, fineBlockFinset, Finset.mem_product, Finset.mem_Ico, coarseOfFine]
            exact ⟨⟨by have := Int.emod_nonneg j.1 (by omega : (L : ℤ) ≠ 0);
                       have := Int.mul_ediv_add_emod j.1 (L : ℤ); omega,
                    by have := Int.emod_lt_of_pos j.1 (by omega : (0 : ℤ) < (L : ℤ));
                       have := Int.mul_ediv_add_emod j.1 (L : ℤ); omega⟩,
                   ⟨by have := Int.emod_nonneg j.2 (by omega : (L : ℤ) ≠ 0);
                       have := Int.mul_ediv_add_emod j.2 (L : ℤ); omega,
                    by have := Int.emod_lt_of_pos j.2 (by omega : (0 : ℤ) < (L : ℤ));
                       have := Int.mul_ediv_add_emod j.2 (L : ℤ); omega⟩⟩⟩,
           coarseOfFine L j)
        left_inv := fun ⟨⟨⟨r1, r2⟩, hr⟩, ⟨w1, w2⟩⟩ => by
          simp only [I0, fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hr
          have hc1 : (r1 + (L : ℤ) * w1) / (L : ℤ) = w1 := by
            rw [add_comm, Int.mul_add_ediv_left w1 r1 (by omega),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
          have hc2 : (r2 + (L : ℤ) * w2) / (L : ℤ) = w2 := by
            rw [add_comm, Int.mul_add_ediv_left w2 r2 (by omega),
              Int.ediv_eq_zero_of_lt (by omega) (by omega), add_zero]
          apply Prod.ext
          · apply Subtype.ext; apply Prod.ext <;> simp [latAdd, latScale, coarseOfFine, hc1, hc2]
          · apply Prod.ext <;> simp [latAdd, latScale, coarseOfFine, hc1, hc2]
        right_inv := fun ⟨j1, j2⟩ => by
          apply Prod.ext <;> simp [latAdd, latScale, coarseOfFine] }
    have hsplit_g : ∀ (i : LatticeSite) (g : LatticeSite → ℝ) (Bg : ℝ),
        (∀ x, |g x| ≤ Bg) → (∀ x b, g (latAdd x (latScale (L : ℤ) b)) = g x) →
        (∑' j : LatticeSite, fam.K h i j * g j) =
          ∑ r ∈ I0, g r * ∑' w : LatticeSite, fam.K h i (latAdd r (latScale (L : ℤ) w)) := by
      intro i g Bg hg_bdd hg_per
      have hs : Summable (fun j : LatticeSite => fam.K h i j * g j) := by
        refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
          ((hK_abs i).mul_left Bg))
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hg_bdd j) (abs_nonneg _)
      rw [← Equiv.tsum_eq eLat (fun j => fam.K h i j * g j)]
      have hs_prod : Summable (fun p : { r : LatticeSite // r ∈ I0 } × LatticeSite =>
          fam.K h i (eLat p) * g (eLat p)) := (Equiv.summable_iff eLat).mpr hs
      rw [Summable.tsum_prod' hs_prod (fun r => hs_prod.prod_factor r), tsum_fintype,
        ← Finset.sum_attach I0 (fun r => g r * ∑' w : LatticeSite, fam.K h i (latAdd r (latScale (L : ℤ) w)))]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (fun w : LatticeSite => fam.K h i (eLat (r, w)) * g (eLat (r, w))) =
          fun w => g r.1 * fam.K h i (latAdd r.1 (latScale (L : ℤ) w)) := by
        ext w
        change fam.K h i (latAdd r.1 (latScale (L : ℤ) w)) * g (latAdd r.1 (latScale (L : ℤ) w)) = _
        rw [hg_per r.1 w, mul_comm]
      rw [heq, tsum_mul_left]
    have hC_bdd : ∀ x : LatticeSite, |fam.C_ker h x x| ≤ fam.C_cov := fun x => by
      have := fam.C_decay h x x
      simpa using this
    have hLHS : (∑ i ∈ I0, f i * ∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) =
        ∑ i ∈ I0, ∑ r ∈ I0,
          f i * fam.C_ker h r r * ∑' w : LatticeSite, fam.K h i (latAdd r (latScale (L : ℤ) w)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit_g i (fun j => fam.C_ker h j j) fam.C_cov hC_bdd hC_per, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hRHS : (∑ i ∈ I0, fam.C_ker h i i * ∑' j : LatticeSite, fam.K h i j * f j) =
        ∑ i ∈ I0, ∑ r ∈ I0,
          fam.C_ker h i i * f r * ∑' w : LatticeSite, fam.K h i (latAdd r (latScale (L : ℤ) w)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit_g i f B_f hBf hf_per, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hLHS, hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => ?_
    have hK_inv_w : (∑' w : LatticeSite, fam.K h i (latAdd r (latScale (L : ℤ) w))) =
        ∑' w : LatticeSite, fam.K h r (latAdd i (latScale (L : ℤ) w)) := by
      let negW : LatticeSite ≃ LatticeSite :=
        { toFun := fun w => (-w.1, -w.2)
          invFun := fun w => (-w.1, -w.2)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun ⟨a, b⟩ => by simp }
      rw [← Equiv.tsum_eq negW (fun w => fam.K h r (latAdd i (latScale (L : ℤ) w)))]
      refine tsum_congr fun w => ?_
      dsimp only [negW]
      have h1 := htrans.1 (latScale (L : ℤ) (-w.1, -w.2)) i (latAdd r (latScale (L : ℤ) w))
      have h2 : latAdd (latAdd r (latScale (L : ℤ) w)) (latScale (L : ℤ) (-w.1, -w.2)) = r := by
        ext <;> simp [latAdd, latScale]
      rw [h2, fam.K_symm] at h1
      exact h1.symm
    rw [hK_inv_w]; ring
  have hQQ_trans_sum : (∑ i ∈ I0, f i * ∑' j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j) =
      ∑ i ∈ I0, fam.C_ker h i i * ∑' j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) * f j := by
    have hQ0 : ∀ i ∈ I0, ∀ j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) = q i * q j := by
      intro i hi j
      rw [tsum_eq_single (0, 0)]
      intro w hw
      have hnot : i ∉ fineBlockFinset L w := by
        intro hmem
        simp only [I0, fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hi hmem
        apply hw
        have hw1 : w.1 = 0 := by nlinarith
        have hw2 : w.2 = 0 := by nlinarith
        exact Prod.ext hw1 hw2
      rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w i hnot, zero_mul]
    have hLHS : (∑ i ∈ I0, f i * ∑' j : LatticeSite,
          (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
            blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j) =
        ∑ i ∈ I0, ∑ j ∈ I0, f i * q i * q j * fam.C_ker h j j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp_rw [hQ0 i hi]
      rw [tsum_eq_sum (s := I0) fun j hj => by
        dsimp only [q]; rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L (0, 0) j hj, mul_zero, zero_mul],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hRHS : (∑ i ∈ I0, fam.C_ker h i i * ∑' j : LatticeSite,
          (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
            blockAvgKernel smoothL5Profile1D L w j) * f j) =
        ∑ i ∈ I0, ∑ j ∈ I0, fam.C_ker h i i * q i * q j * f j := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp_rw [hQ0 i hi]
      rw [tsum_eq_sum (s := I0) fun j hj => by
        dsimp only [q]; rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L (0, 0) j hj, mul_zero, zero_mul],
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hLHS, hRHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hD0_val : D0_AH_term =
      (lieCasimirSqNorm T / (4 * (M.dim : ℝ))) *
        (-4 * bulkAvgDiagC fam h + bulkBlockMomA L * t0) := by
    dsimp only [D0_AH_term]
    rw [hU_cas]
    have hsum : (∑ i ∈ I0,
        f i * ((∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) +
               (∑' j : LatticeSite,
                 (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
                   blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j))) =
        -4 * bulkAvgDiagC fam h + bulkBlockMomA L * t0 := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [hK_trans_sum, hQQ_trans_sum, ← Finset.sum_add_distrib]
      have hterm : ∀ i ∈ I0,
          fam.C_ker h i i * (∑' j : LatticeSite, fam.K h i j * f j) +
          fam.C_ker h i i * (∑' j : LatticeSite,
            (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
              blockAvgKernel smoothL5Profile1D L w j) * f j) =
          (-4 / (L : ℝ) ^ 2) * fam.C_ker h i i + bulkBlockMomA L * (q i * fam.C_ker h i i) := by
        intro i hi
        rw [← mul_add, bulk_A_affine_defect_eq hL fam h i]
        have hci : coarseOfFine L i = (0, 0) := by
          simp only [I0, fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hi
          unfold coarseOfFine
          ext <;> dsimp only []
          · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
          · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
        rw [hci]; dsimp only [q]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp only [bulkAvgDiagC, t0]; ring
    have hpull : (∑ i ∈ I0,
        f i * ((∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) +
               (∑' j : LatticeSite,
                 (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
                   blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j)) *
        (lieCasimirSqNorm T / (M.dim : ℝ))) =
        (∑ i ∈ I0,
          f i * ((∑' j : LatticeSite, fam.K h i j * fam.C_ker h j j) +
                 (∑' j : LatticeSite,
                   (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
                     blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker h j j))) *
        (lieCasimirSqNorm T / (M.dim : ℝ)) := (Finset.sum_mul _ _ _).symm
    rw [hpull, hsum]; ring
  -- Step 2: `kin_anti_term = -(W / (16 d)) * T_h`
  have hkin_val : kin_anti_term =
      -(lieAnticommSqSum T / (16 * (M.dim : ℝ))) * bulkKinWeightedT fam h := by
    dsimp only [kin_anti_term, bulkKinWeightedT]
    have hterm : ∀ i j : LatticeSite,
        fam.K h i j * fam.C_ker h i j *
          (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
           lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U)) =
        (lieAnticommSqSum T / (M.dim : ℝ)) * (1 / (L : ℝ) ^ 2) *
          (fam.K h i j * fam.C_ker h i j *
            ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2))) := fun i j => by
      have h1 := hU_anti (b1 i - b1 j) (b1 i - b1 j)
      have h2 := hU_anti (b2 i - b2 j) (b2 i - b2 j)
      simp only [Complex.ofReal_sub] at h1 h2
      rw [h1, h2]
      dsimp only [b1, b2]
      push_cast; field_simp [hLr.ne']; ring
    simp_rw [hterm, tsum_mul_left, ← Finset.mul_sum]
    ring
  -- Step 3: `obs_anti_term + B_quad_term` combines `|b_i - b_j|² + 2 b_i · b_j = |b_i|² + |b_j|² → 2 v₂`!
  have hobs_B_val : obs_anti_term + B_quad_term =
      (lieCasimirSqNorm T / (4 * (M.dim : ℝ))) * (2 * bulkObsVarU fam h - t0) * bulkBlockMomA L -
      (lieAnticommSqSum T / (16 * (M.dim : ℝ))) * (2 * bulkObsMomV2 fam h) := by
    dsimp only [obs_anti_term, B_quad_term]
    rw [hU_cas]
    have hanti_comb :
        -(1 / 16 : ℝ) * (∑ i ∈ I0, ∑ j ∈ I0,
          q i * q j * fam.C_ker h i j *
            (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
             lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))) -
        (1 / 8 : ℝ) * (∑ i ∈ I0, ∑ j ∈ I0,
          q i * q j * fam.C_ker h i j *
            (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
             lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U))) =
        -(lieAnticommSqSum T / (16 * (M.dim : ℝ))) * (2 * bulkObsMomV2 fam h) := by
      have hinner : ∀ i j : LatticeSite,
          -(1 / 16 : ℝ) * (q i * q j * fam.C_ker h i j *
            (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
             lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))) -
          (1 / 8 : ℝ) * (q i * q j * fam.C_ker h i j *
            (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
             lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U))) =
          -(lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
            (q i * q j * fam.C_ker h i j * blockCoordSq L i +
             q i * q j * fam.C_ker h i j * blockCoordSq L j) := fun i j => by
        have h1 := hU_anti (b1 i - b1 j) (b1 i - b1 j)
        have h2 := hU_anti (b2 i - b2 j) (b2 i - b2 j)
        simp only [Complex.ofReal_sub] at h1 h2
        rw [h1, h2, hU_anti (b1 i) (b1 j), hU_anti (b2 i) (b2 j)]
        dsimp only [b1, b2, blockCoordSq]; ring
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hstep : (∑ i ∈ I0, (-(1 / 16 : ℝ) * ∑ j ∈ I0,
            q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U)) -
            (1 / 8 : ℝ) * ∑ j ∈ I0,
            q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U)))) =
          -(lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
            ((∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L i) +
             (∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L j)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => hinner i j
      rw [hstep]
      have hP_eq_CQ : ∀ i : LatticeSite,
          ∑ j ∈ I0, q j * fam.C_ker h i j = fam.P h i (0, 0) := fun i => by
        rw [fam_P_eq_C_Qstar hL fam h i (0, 0),
          tsum_eq_sum (s := I0) fun j hj => by
            rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L (0, 0) j hj, mul_zero]]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [q]; ring
      have hS1 : (∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L i) =
          bulkObsMomV2 fam h := by
        unfold bulkObsMomV2
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfac : (∑ j ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L i) =
            q i * (∑ j ∈ I0, q j * fam.C_ker h i j) * blockCoordSq L i := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, hP_eq_CQ i]
      have hS2 : (∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L j) =
          bulkObsMomV2 fam h := by
        rw [Finset.sum_comm]
        unfold bulkObsMomV2
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfac : (∑ i ∈ I0, q i * q j * fam.C_ker h i j * blockCoordSq L j) =
            q j * (∑ i ∈ I0, q i * fam.C_ker h j i) * blockCoordSq L j := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [fam.C_symm h i j]; ring
        rw [hfac, hP_eq_CQ j]
      rw [hS1, hS2]; ring
    calc -(1 / 16 : ℝ) * (∑ i ∈ I0, ∑ j ∈ I0,
            q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))) +
          (1 / 8 : ℝ) * (2 * (2 * bulkObsVarU fam h - t0) *
              (bulkBlockMomA L * (lieCasimirSqNorm T / (M.dim : ℝ))) -
            ∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U)))
        = (lieCasimirSqNorm T / (4 * (M.dim : ℝ))) * (2 * bulkObsVarU fam h - t0) * bulkBlockMomA L +
          (-(1 / 16 : ℝ) * (∑ i ∈ I0, ∑ j ∈ I0,
            q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i - b1 j : ℂ) • U) ((b1 i - b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i - b2 j : ℂ) • U) ((b2 i - b2 j : ℂ) • U))) -
           (1 / 8 : ℝ) * (∑ i ∈ I0, ∑ j ∈ I0, q i * q j * fam.C_ker h i j *
              (lieAnticommBilin T ((b1 i : ℂ) • U) ((b1 j : ℂ) • U) +
               lieAnticommBilin T ((b2 i : ℂ) • U) ((b2 j : ℂ) • U)))) := by ring
      _ = _ := by rw [hanti_comb]; ring
  rw [add_assoc (D0_AH_term + kin_anti_term), hD0_val, hkin_val, hobs_B_val]
  unfold bulkFreshAlpha; ring

private def latDistSq (i j : LatticeSite) : ℝ :=
  (((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2)

private lemma bulkKinWeightedT_history_diff_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h h' : ℕ) (hh : h ≤ h')
    (hC_bound : ∀ (k : ℕ) (i j : LatticeSite), |fam.C_ker k i j| ≤ covEnvConst fam)
    (hC_diff : ∀ i j : LatticeSite,
      |fam.C_ker h' i j - fam.C_ker h i j| ≤
        (covEnvConst fam) ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :
    |bulkKinWeightedT fam h' - bulkKinWeightedT fam h| ≤
      (2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hH_nn : 0 ≤ covEnvConst fam := by
    unfold covEnvConst; exact mul_nonneg fam.hC_cov (sq_nonneg _)
  have hB : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) :=
    mul_nonneg fam.hC_hist (zpow_nonneg hLpos.le _)
  have hcard_I0 : ((fineBlockFinset L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
    unfold fineBlockFinset; rw [Finset.card_product]
    have hIco : (Finset.Ico ((L : ℤ) * 0) ((L : ℤ) * 0 + (L : ℤ))).card = L := by simp
    rw [hIco]; push_cast; ring
  have hsq_nn : ∀ i j : LatticeSite, 0 ≤ latDistSq i j := fun _ _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq_exp : ∀ i j : LatticeSite,
      latDistSq i j ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist i j) := by
    intro i j
    have hd : 0 ≤ latDist i j := by unfold latDist; positivity
    have h1 : latDistSq i j ≤ (latDist i j) ^ 2 := by
      unfold latDistSq latDist
      have hcast : ((|i.1 - j.1| + |i.2 - j.2| : ℤ) : ℝ) =
          |((i.1 - j.1 : ℤ) : ℝ)| + |((i.2 - j.2 : ℤ) : ℝ)| := by
        rw [Int.cast_add, Int.cast_abs, Int.cast_abs]
      rw [hcast, ← sq_abs ((i.1 - j.1 : ℤ) : ℝ), ← sq_abs ((i.2 - j.2 : ℤ) : ℝ)]
      nlinarith [abs_nonneg ((i.1 - j.1 : ℤ) : ℝ), abs_nonneg ((i.2 - j.2 : ℤ) : ℝ)]
    have ht : 0 ≤ fam.m_op * latDist i j := mul_nonneg fam.hm_op.le hd
    have hexp : (fam.m_op * latDist i j) ^ 2 / 2 ≤ Real.exp (fam.m_op * latDist i j) := by
      have hq := Real.sum_le_exp_of_nonneg ht 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
        pow_zero, pow_one, div_one, zero_add] at hq
      linarith
    have h2 : (latDist i j) ^ 2 ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist i j) := by
      have hm2 : 0 < fam.m_op ^ 2 := sq_pos_of_pos fam.hm_op
      rw [div_mul_eq_mul_div, le_div_iff₀ hm2]; nlinarith
    exact h1.trans h2
  have hK_diff_exp : ∀ i : LatticeSite,
      Summable (fun j : LatticeSite => |fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) ∧
      ∑' j : LatticeSite, |fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j) ≤
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := fun i =>
    ⟨summable_of_sum_le (fun _ => by positivity) (fun S => by
        simpa [latDist] using (fam.history_diff_bounds h h' hh).2 i S),
     Real.tsum_le_of_sum_le (fun _ => by positivity) (fun S => by
        simpa [latDist] using (fam.history_diff_bounds h h' hh).2 i S)⟩
  have hKC_summ : ∀ (k : ℕ) (i : LatticeSite),
      Summable (fun j : LatticeSite => fam.K k i j * fam.C_ker k i j * latDistSq i j) := fun k i => by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
      ((fam_K_exp_tsum fam k i).1.mul_left (covEnvConst fam * (2 / fam.m_op ^ 2))))
    rw [abs_mul, abs_mul, abs_of_nonneg (hsq_nn i j)]
    calc |fam.K k i j| * |fam.C_ker k i j| * latDistSq i j
        ≤ |fam.K k i j| * covEnvConst fam * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist i j)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hC_bound k i j) (abs_nonneg _))
            (hsq_exp i j) (hsq_nn i j) (mul_nonneg (abs_nonneg _) hH_nn)
      _ = (covEnvConst fam * (2 / fam.m_op ^ 2)) *
            (|fam.K k i j| * Real.exp (fam.m_op * latDist i j)) := by ring
  have hrow_diff : ∀ i : LatticeSite,
      |(∑' j : LatticeSite, fam.K h' i j * fam.C_ker h' i j * latDistSq i j) -
       (∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j * latDistSq i j)| ≤
      (2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
    intro i
    rw [← (hKC_summ h' i).tsum_sub (hKC_summ h i)]
    let c1 : ℝ := 2 * covEnvConst fam / fam.m_op ^ 2
    let c2 : ℝ := (2 / fam.m_op ^ 2) * ((covEnvConst fam) ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))))
    have hc1 : 0 ≤ c1 := div_nonneg (mul_nonneg (by norm_num) hH_nn) (sq_nonneg _)
    have hc2 : 0 ≤ c2 := mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hB)
    have hdom : Summable (fun j : LatticeSite =>
        c1 * (|fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) +
        c2 * (|fam.K h i j| * Real.exp (fam.m_op * latDist i j))) :=
      ((hK_diff_exp i).1.mul_left c1).add ((fam_K_exp_tsum fam h i).1.mul_left c2)
    have hpt : ∀ j : LatticeSite,
        |fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
         fam.K h i j * fam.C_ker h i j * latDistSq i j| ≤
        c1 * (|fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) +
        c2 * (|fam.K h i j| * Real.exp (fam.m_op * latDist i j)) := by
      intro j
      have hsplit : fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
          fam.K h i j * fam.C_ker h i j * latDistSq i j =
          ((fam.K h' i j - fam.K h i j) * fam.C_ker h' i j +
           fam.K h i j * (fam.C_ker h' i j - fam.C_ker h i j)) * latDistSq i j := by ring
      rw [hsplit, abs_mul, abs_of_nonneg (hsq_nn i j)]
      have h1 : |(fam.K h' i j - fam.K h i j) * fam.C_ker h' i j +
            fam.K h i j * (fam.C_ker h' i j - fam.C_ker h i j)| ≤
          |fam.K h' i j - fam.K h i j| * covEnvConst fam +
            |fam.K h i j| * ((covEnvConst fam) ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hC_bound h' i j) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hC_diff i j) (abs_nonneg _))
      have h1_nn : 0 ≤ |fam.K h' i j - fam.K h i j| * covEnvConst fam +
          |fam.K h i j| * ((covEnvConst fam) ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :=
        add_nonneg (mul_nonneg (abs_nonneg _) hH_nn)
          (mul_nonneg (abs_nonneg _) (mul_nonneg (sq_nonneg _) hB))
      calc |(fam.K h' i j - fam.K h i j) * fam.C_ker h' i j +
              fam.K h i j * (fam.C_ker h' i j - fam.C_ker h i j)| * latDistSq i j
          ≤ (|fam.K h' i j - fam.K h i j| * covEnvConst fam +
              |fam.K h i j| * ((covEnvConst fam) ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))))) *
              ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist i j)) :=
            mul_le_mul h1 (hsq_exp i j) (hsq_nn i j) h1_nn
        _ = c1 * (|fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) +
            c2 * (|fam.K h i j| * Real.exp (fam.m_op * latDist i j)) := by
          dsimp only [c1, c2]; ring
    have habs_s : Summable (fun j : LatticeSite =>
        |fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
         fam.K h i j * fam.C_ker h i j * latDistSq i j|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt hdom
    have hns : Summable (fun j : LatticeSite =>
        ‖fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
         fam.K h i j * fam.C_ker h i j * latDistSq i j‖) :=
      habs_s.congr fun j => (Real.norm_eq_abs _).symm
    have hnorm : |∑' j : LatticeSite,
            (fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
             fam.K h i j * fam.C_ker h i j * latDistSq i j)| ≤
        ∑' j : LatticeSite,
            |fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
             fam.K h i j * fam.C_ker h i j * latDistSq i j| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hns
    calc |∑' j : LatticeSite,
            (fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
             fam.K h i j * fam.C_ker h i j * latDistSq i j)|
        ≤ ∑' j : LatticeSite,
            |fam.K h' i j * fam.C_ker h' i j * latDistSq i j -
             fam.K h i j * fam.C_ker h i j * latDistSq i j| := hnorm
      _ ≤ ∑' j : LatticeSite,
            (c1 * (|fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) +
             c2 * (|fam.K h i j| * Real.exp (fam.m_op * latDist i j))) :=
          habs_s.tsum_le_tsum hpt hdom
      _ = c1 * (∑' j, |fam.K h' i j - fam.K h i j| * Real.exp (fam.m_op * latDist i j)) +
          c2 * (∑' j, |fam.K h i j| * Real.exp (fam.m_op * latDist i j)) := by
          rw [((hK_diff_exp i).1.mul_left c1).tsum_add ((fam_K_exp_tsum fam h i).1.mul_left c2),
            tsum_mul_left, tsum_mul_left]
      _ ≤ c1 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) + c2 * famKExpConst fam :=
          add_le_add (mul_le_mul_of_nonneg_left (hK_diff_exp i).2 hc1)
            (mul_le_mul_of_nonneg_left (fam_K_exp_tsum fam h i).2 hc2)
      _ = (2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
            (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by dsimp only [c1, c2]; ring
  unfold bulkKinWeightedT
  change |(1 / (L : ℝ) ^ 2) * (∑ i ∈ fineBlockFinset L (0, 0),
      ∑' j : LatticeSite, fam.K h' i j * fam.C_ker h' i j * latDistSq i j) -
    (1 / (L : ℝ) ^ 2) * (∑ i ∈ fineBlockFinset L (0, 0),
      ∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j * latDistSq i j)| ≤ _
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  calc (1 / (L : ℝ) ^ 2) * |∑ i ∈ fineBlockFinset L (0, 0),
          ((∑' j : LatticeSite, fam.K h' i j * fam.C_ker h' i j * latDistSq i j) -
           (∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j * latDistSq i j))|
      ≤ (1 / (L : ℝ) ^ 2) * ∑ i ∈ fineBlockFinset L (0, 0),
          |(∑' j : LatticeSite, fam.K h' i j * fam.C_ker h' i j * latDistSq i j) -
           (∑' j : LatticeSite, fam.K h i j * fam.C_ker h i j * latDistSq i j)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (L : ℝ) ^ 2) * ∑ _i ∈ fineBlockFinset L (0, 0),
          ((2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
            (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow_diff i) (by positivity)
    _ = (1 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 *
          ((2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
            (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_I0]
    _ = (2 * (covEnvConst fam + famKExpConst fam * (covEnvConst fam) ^ 2) / fam.m_op ^ 2) *
          (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by field_simp [hLpos.ne']

/-- Uniform `L^{-h}` history-difference bound on the fresh bulk raw affine readout
`bulkFreshAlpha M T fam h` for all `h ≤ h'` (`v1.tex §4`):
`|α_fresh(h') - α_fresh(h)| ≤ ((J/(2d))(a + 2 H²) + (W/(16d))(2(H + K₀ H²)/λ² + 2 a)) C_hist L^{-h}`. -/
public theorem bulkFreshAlpha_history_diff_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h h' : ℕ) (hh : h ≤ h') :
    let H := covEnvConst fam
    let K0 := famKExpConst fam
    let lam := fam.m_op
    let a := bulkBlockMomA L
    |bulkFreshAlpha M T fam h' - bulkFreshAlpha M T fam h| ≤
      ((lieCasimirSqNorm T / (2 * (M.dim : ℝ))) * (a + 2 * H ^ 2) +
       (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
         (2 * (H + K0 * H ^ 2) / lam ^ 2 + 2 * a)) *
      (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
  intro H K0 lam a
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hJ_nn : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pge _
  have hW_nn : 0 ≤ lieAnticommSqSum T :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => frobNormSq_nonneg_pge _
  have ha_nn : 0 ≤ a := Finset.sum_nonneg fun i _ =>
    mul_nonneg (blockAvgKernel_nonneg_pge _ L (0, 0) i) (by unfold blockCoordSq; positivity)
  have hB : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) :=
    mul_nonneg fam.hC_hist (zpow_nonneg hLpos.le _)
  -- 1. `|P_{h'}(i, 0) - P_h(i, 0)| ≤ C_hist L^{-h}`
  have hP_diff : ∀ i : LatticeSite,
      |fam.P h' i (0, 0) - fam.P h i (0, 0)| ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := fun i => by
    have h1 := (fam.history_diff_bounds h h' hh).1 i {(0, 0)}
    simp only [Finset.sum_singleton] at h1
    have hexp : 1 ≤ Real.exp (fam.m_op * siteDistToCoarse L i (0, 0)) :=
      Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))
    exact (le_mul_of_one_le_right (abs_nonneg _) hexp).trans h1
  -- 2. `|u_{h'} - u_h| ≤ C_hist L^{-h}`
  have hu_diff : |bulkObsVarU fam h' - bulkObsVarU fam h| ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
    unfold bulkObsVarU
    rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ fineBlockFinset L (0, 0),
            (blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h' i (0, 0) -
             blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0))|
        ≤ ∑ i ∈ fineBlockFinset L (0, 0),
            |blockAvgKernel smoothL5Profile1D L (0, 0) i * (fam.P h' i (0, 0) - fam.P h i (0, 0))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => by ring_nf
      _ ≤ ∑ i ∈ fineBlockFinset L (0, 0),
            blockAvgKernel smoothL5Profile1D L (0, 0) i * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (blockAvgKernel_nonneg_pge _ L (0, 0) i)]
          exact mul_le_mul_of_nonneg_left (hP_diff i) (blockAvgKernel_nonneg_pge _ L (0, 0) i)
      _ = (∑ i ∈ fineBlockFinset L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i) *
            (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := (Finset.sum_mul _ _ _).symm
      _ = fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by rw [blockAvgKernel_sum_eq_one_pge hL (0, 0), one_mul]
  -- 3. `|v₂,h' - v₂,h| ≤ a * C_hist L^{-h}`
  have hv2_diff : |bulkObsMomV2 fam h' - bulkObsMomV2 fam h| ≤
      a * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
    unfold bulkObsMomV2
    rw [← Finset.sum_sub_distrib]
    calc |∑ i ∈ fineBlockFinset L (0, 0),
            (blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h' i (0, 0) * blockCoordSq L i -
             blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P h i (0, 0) * blockCoordSq L i)|
        ≤ ∑ i ∈ fineBlockFinset L (0, 0),
            |(blockAvgKernel smoothL5Profile1D L (0, 0) i * blockCoordSq L i) *
              (fam.P h' i (0, 0) - fam.P h i (0, 0))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun i _ => by ring_nf
      _ ≤ ∑ i ∈ fineBlockFinset L (0, 0),
            (blockAvgKernel smoothL5Profile1D L (0, 0) i * blockCoordSq L i) *
              (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hnn : 0 ≤ blockAvgKernel smoothL5Profile1D L (0, 0) i * blockCoordSq L i :=
            mul_nonneg (blockAvgKernel_nonneg_pge _ L (0, 0) i) (by unfold blockCoordSq; positivity)
          rw [abs_mul, abs_of_nonneg hnn]
          exact mul_le_mul_of_nonneg_left (hP_diff i) hnn
      _ = a * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := (Finset.sum_mul _ _ _).symm
  -- 4. `|C_{h'}(i, j) - C_h(i, j)| ≤ H² C_hist L^{-h}` and `|C_{h'}(i, j)| ≤ H`
  have hlam_min : 0 < min fam.m_op (fam.m_C / 2) := lt_min fam.hm_op (half_pos fam.hm_C)
  have hC_diff : ∀ i j : LatticeSite,
      |fam.C_ker h' i j - fam.C_ker h i j| ≤ H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := fun i j => by
    have h1 := fam_C_history_entry_le hL fam h h' hh hlam_min (min_le_left _ _) (min_le_right _ _) i j
    have hexp : Real.exp (-(min fam.m_op (fam.m_C / 2)) * latDist i j) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hd : 0 ≤ latDist i j := by unfold latDist; positivity
        nlinarith [hlam_min.le])
    have hH2_nn : 0 ≤ H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := by
      have : 0 ≤ H ^ 2 := sq_nonneg H
      exact mul_nonneg (mul_nonneg this fam.hC_hist) (zpow_nonneg hLpos.le _)
    have h2 : H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) *
        Real.exp (-(min fam.m_op (fam.m_C / 2)) * latDist i j) ≤
        H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
      calc _ ≤ H ^ 2 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left hexp hH2_nn
        _ = _ := by ring
    exact h1.trans h2
  have hC_bound : ∀ (k : ℕ) (i j : LatticeSite), |fam.C_ker k i j| ≤ H := fun k i j => by
    have h1 := fam.C_decay k i j
    have hexp : Real.exp (-fam.m_C * ((|i.1 - j.1| + |i.2 - j.2| : ℤ) : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hd : 0 ≤ ((|i.1 - j.1| + |i.2 - j.2| : ℤ) : ℝ) := by positivity
        nlinarith [fam.hm_C.le])
    have hC_le_H : fam.C_cov ≤ H := by
      dsimp only [H, covEnvConst]
      have h1_le : (1 : ℝ) ≤ (1 + 4 / fam.m_C) ^ 2 := by
        have hpos : 0 ≤ 4 / fam.m_C := div_nonneg (by norm_num) fam.hm_C.le
        nlinarith
      exact le_mul_of_one_le_right fam.hC_cov h1_le
    calc |fam.C_ker k i j|
        ≤ fam.C_cov * Real.exp (-fam.m_C * ((|i.1 - j.1| + |i.2 - j.2| : ℤ) : ℝ)) := h1
      _ ≤ fam.C_cov * 1 := mul_le_mul_of_nonneg_left hexp fam.hC_cov
      _ = fam.C_cov := mul_one _
      _ ≤ H := hC_le_H
  have hcard_I0 : ((fineBlockFinset L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
    unfold fineBlockFinset; rw [Finset.card_product]
    have hIco : (Finset.Ico ((L : ℤ) * 0) ((L : ℤ) * 0 + (L : ℤ))).card = L := by simp
    rw [hIco]; push_cast; ring
  -- 5. `|c̄_{h'} - c̄_h| ≤ H² C_hist L^{-h}`
  have hcbar_diff : |bulkAvgDiagC fam h' - bulkAvgDiagC fam h| ≤
      H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
    unfold bulkAvgDiagC
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / (L : ℝ) ^ 2) * |∑ i ∈ fineBlockFinset L (0, 0), (fam.C_ker h' i i - fam.C_ker h i i)|
        ≤ (1 / (L : ℝ) ^ 2) * ∑ i ∈ fineBlockFinset L (0, 0), |fam.C_ker h' i i - fam.C_ker h i i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (L : ℝ) ^ 2) * ∑ _i ∈ fineBlockFinset L (0, 0),
            (H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hC_diff i i) (by positivity)
      _ = (1 / (L : ℝ) ^ 2) * ((L : ℝ) ^ 2 * (H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_I0]
      _ = H ^ 2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by field_simp [hLpos.ne']
  -- 6. `|T_{h'} - T_h| ≤ (2 (H + K₀ H²) / λ²) C_hist L^{-h}`
  have hT_diff : |bulkKinWeightedT fam h' - bulkKinWeightedT fam h| ≤
      (2 * (H + K0 * H ^ 2) / lam ^ 2) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) :=
    bulkKinWeightedT_history_diff_le hL fam h h' hh hC_bound hC_diff
  -- Combine all four differences!
  have hsplit : bulkFreshAlpha M T fam h' - bulkFreshAlpha M T fam h =
      (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) *
        (a * (bulkObsVarU fam h' - bulkObsVarU fam h) -
         2 * (bulkAvgDiagC fam h' - bulkAvgDiagC fam h)) -
      (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
        ((bulkKinWeightedT fam h' - bulkKinWeightedT fam h) +
         2 * (bulkObsMomV2 fam h' - bulkObsMomV2 fam h)) := by
    unfold bulkFreshAlpha; dsimp only [a]; ring
  rw [hsplit]
  have h1 : |(lieCasimirSqNorm T / (2 * (M.dim : ℝ))) *
        (a * (bulkObsVarU fam h' - bulkObsVarU fam h) -
         2 * (bulkAvgDiagC fam h' - bulkAvgDiagC fam h))| ≤
      (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) * (a + 2 * H ^ 2) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hJ_nn (by positivity))]
    have hinner : |a * (bulkObsVarU fam h' - bulkObsVarU fam h) -
          2 * (bulkAvgDiagC fam h' - bulkAvgDiagC fam h)| ≤
        (a + 2 * H ^ 2) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hu_diff, hcbar_diff]
    calc (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) *
            |a * (bulkObsVarU fam h' - bulkObsVarU fam h) -
             2 * (bulkAvgDiagC fam h' - bulkAvgDiagC fam h)|
        ≤ (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) *
            ((a + 2 * H ^ 2) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg hJ_nn (by positivity))
      _ = _ := by ring
  have h2 : |(lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
        ((bulkKinWeightedT fam h' - bulkKinWeightedT fam h) +
         2 * (bulkObsMomV2 fam h' - bulkObsMomV2 fam h))| ≤
      (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
        (2 * (H + K0 * H ^ 2) / lam ^ 2 + 2 * a) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hW_nn (by positivity))]
    have hinner : |(bulkKinWeightedT fam h' - bulkKinWeightedT fam h) +
          2 * (bulkObsMomV2 fam h' - bulkObsMomV2 fam h)| ≤
        (2 * (H + K0 * H ^ 2) / lam ^ 2 + 2 * a) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [hT_diff, hv2_diff]
    calc (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
            |(bulkKinWeightedT fam h' - bulkKinWeightedT fam h) +
             2 * (bulkObsMomV2 fam h' - bulkObsMomV2 fam h)|
        ≤ (lieAnticommSqSum T / (16 * (M.dim : ℝ))) *
            ((2 * (H + K0 * H ^ 2) / lam ^ 2 + 2 * a) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) :=
          mul_le_mul_of_nonneg_left hinner (div_nonneg hW_nn (by positivity))
      _ = _ := by ring
  refine (abs_sub _ _).trans ?_
  linarith

/-- Initial-history (`h = 0`) specialization of `bulkKinWeightedT` and `bulkFreshAlpha`:
since `fam.K 0 = discreteLaplacian2D` has only unit-distance off-diagonal entries,
`T₀ = 1 - u₀ / L² - 4 c̄₀` and
`α_fresh(0) = -(c_G / 4) c̄₀ + (J / (2 d)) a u₀ - (C_ρ / d)(1 - u₀ / L² + 2 v₂,₀)`. -/
public theorem bulkFreshAlpha_zero_formula (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (hcas : ∀ b : Fin M.dim, ∑ a : Fin M.dim, frobNormSq (matAd (T a) (T b)) = M.cG)
    {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    bulkKinWeightedT fam 0 =
      1 - bulkObsVarU fam 0 / (L : ℝ) ^ 2 - 4 * bulkAvgDiagC fam 0 ∧
    bulkFreshAlpha M T fam 0 =
      -(M.cG / 4) * bulkAvgDiagC fam 0 +
      (lieCasimirSqNorm T / (2 * (M.dim : ℝ))) * (bulkBlockMomA L * bulkObsVarU fam 0) -
      (cRhoConst M (threePairingQuarticTrace M T) / (M.dim : ℝ)) *
        (1 - bulkObsVarU fam 0 / (L : ℝ) ^ 2 + 2 * bulkObsMomV2 fam 0) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hcard_I0 : ((fineBlockFinset L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
    unfold fineBlockFinset; rw [Finset.card_product]
    have hIco : (Finset.Ico ((L : ℤ) * 0) ((L : ℤ) * 0 + (L : ℤ))).card = L := by simp
    rw [hIco]; push_cast; ring
  have hK0_row : ∀ i : LatticeSite,
      (∑' j : LatticeSite, fam.K 0 i j * fam.C_ker 0 i j *
        ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2))) =
      (∑' j : LatticeSite, fam.K 0 i j * fam.C_ker 0 j i) - 4 * fam.C_ker 0 i i := by
    intro i
    let S : Finset LatticeSite :=
      {i, (i.1 + 1, i.2), (i.1 - 1, i.2), (i.1, i.2 + 1), (i.1, i.2 - 1)}
    have hzero : ∀ j : LatticeSite, j ∉ S → fam.K 0 i j = 0 := by
      intro j hj
      rw [fam.K_zero i j]; unfold discreteLaplacian2D
      have hne : i ≠ j := by intro hij; subst hij; apply hj; simp [S]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hne)]
      refine ite_eq_right_iff.mpr fun hdist => False.elim (hj ?_)
      have hcases : (j.1 = i.1 + 1 ∧ j.2 = i.2) ∨ (j.1 = i.1 - 1 ∧ j.2 = i.2) ∨
          (j.1 = i.1 ∧ j.2 = i.2 + 1) ∨ (j.1 = i.1 ∧ j.2 = i.2 - 1) := by
        rcases abs_cases (i.1 - j.1) with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
          rcases abs_cases (i.2 - j.2) with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;> omega
      rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hj_eq : j = (i.1 + 1, i.2) := Prod.ext ha hb
        simp [S, hj_eq]
      · have hj_eq : j = (i.1 - 1, i.2) := Prod.ext ha hb
        simp [S, hj_eq]
      · have hj_eq : j = (i.1, i.2 + 1) := Prod.ext ha hb
        simp [S, hj_eq]
      · have hj_eq : j = (i.1, i.2 - 1) := Prod.ext ha hb
        simp [S, hj_eq]
    rw [tsum_eq_sum (s := S) (fun j hj => by rw [hzero j hj, zero_mul, zero_mul]),
      tsum_eq_sum (s := S) (fun j hj => by rw [hzero j hj, zero_mul])]
    have hterm : ∀ j ∈ S,
        fam.K 0 i j * fam.C_ker 0 i j *
          ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2)) =
        fam.K 0 i j * fam.C_ker 0 j i - (if j = i then 4 * fam.C_ker 0 i i else 0) := by
      intro j hj
      rw [fam.C_symm 0 i j]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, fam.K_zero, discreteLaplacian2D]; simp
      · simp only [hji, ↓reduceIte, sub_zero]
        have hunit : (((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2) = 1 := by
          simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl hji
          · push_cast; ring
          · push_cast; ring
          · push_cast; ring
          · push_cast; ring
        rw [hunit, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' S i]
    simp [S]
  have hKC_sum : ∀ i ∈ fineBlockFinset L (0, 0),
      (∑' j : LatticeSite, fam.K 0 i j * fam.C_ker 0 j i) =
        1 - blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P 0 i (0, 0) := by
    intro i hi
    have hinv := fam.KC_plus_QstarQC_eq_I 0 i i
    simp only [↓reduceIte] at hinv
    have hQQ : (∑' j : LatticeSite,
        (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
          blockAvgKernel smoothL5Profile1D L w j) * fam.C_ker 0 j i) =
        blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P 0 i (0, 0) := by
      have hQ0 : ∀ j : LatticeSite,
          (∑' w : LatticeSite, blockAvgKernel smoothL5Profile1D L w i *
            blockAvgKernel smoothL5Profile1D L w j) =
          blockAvgKernel smoothL5Profile1D L (0, 0) i *
            blockAvgKernel smoothL5Profile1D L (0, 0) j := fun j => by
        rw [tsum_eq_single (0, 0)]
        intro w hw
        have hnot : i ∉ fineBlockFinset L w := by
          intro hmem
          simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico] at hi hmem
          apply hw
          have hw1 : w.1 = 0 := by nlinarith
          have hw2 : w.2 = 0 := by nlinarith
          exact Prod.ext hw1 hw2
        rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L w i hnot, zero_mul]
      simp_rw [hQ0]
      rw [tsum_eq_sum (s := fineBlockFinset L (0, 0)) fun j hj => by
        rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L (0, 0) j hj, mul_zero, zero_mul],
        fam_P_eq_C_Qstar hL fam 0 i (0, 0),
        tsum_eq_sum (s := fineBlockFinset L (0, 0)) fun j hj => by
          rw [blockAvgKernel_eq_zero_of_not_mem_pge _ L (0, 0) j hj, mul_zero],
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [fam.C_symm 0 j i]; ring
    linarith
  have hT0 : bulkKinWeightedT fam 0 =
      1 - bulkObsVarU fam 0 / (L : ℝ) ^ 2 - 4 * bulkAvgDiagC fam 0 := by
    unfold bulkKinWeightedT bulkObsVarU bulkAvgDiagC
    have hsum : (∑ i ∈ fineBlockFinset L (0, 0),
        ∑' j : LatticeSite, fam.K 0 i j * fam.C_ker 0 i j *
          ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2))) =
        (L : ℝ) ^ 2 -
        (∑ i ∈ fineBlockFinset L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P 0 i (0, 0)) -
        4 * (∑ i ∈ fineBlockFinset L (0, 0), fam.C_ker 0 i i) := by
      have hterm : ∀ i ∈ fineBlockFinset L (0, 0),
          (∑' j : LatticeSite, fam.K 0 i j * fam.C_ker 0 i j *
            ((((i.1 - j.1 : ℤ) : ℝ) ^ 2) + (((i.2 - j.2 : ℤ) : ℝ) ^ 2))) =
          1 - blockAvgKernel smoothL5Profile1D L (0, 0) i * fam.P 0 i (0, 0) -
            4 * fam.C_ker 0 i i := fun i hi => by
        rw [hK0_row i, hKC_sum i hi]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_one, hcard_I0, ← Finset.mul_sum]
    rw [hsum]; field_simp [hLpos.ne']
  refine ⟨hT0, ?_⟩
  have hWJ := lie_casimir_W_J_identities M T hskew hcas
  unfold bulkFreshAlpha
  rw [hT0, hWJ.2.2]
  have hcG_eq : M.cG = (4 * lieCasimirSqNorm T - lieAnticommSqSum T) / (M.dim : ℝ) := by
    field_simp [hd_pos.ne']; linarith [hWJ.2.1]
  rw [hcG_eq]; field_simp [hd_pos.ne', hLpos.ne']; ring

/-! ### 4. One-Frame Multi-Layer Calibration Bridge -/

/-- Exact frame- and enumeration-invariance of the doubled multi-layer Gaussian expectation
(`FixedTagPartitionIdentity30B.doubled_pinnedTorus_A_val_eq_multilayer_gauss`):
any two eligible orthonormal Lie frames `T₁, T₂` and any two index equivalences yield the exact
same doubled Gaussian expectation, equal to `4 * PT.A_val (m * L^s) - PT.A_val (2 * m * L^s)`. -/
public theorem multilayer_gauss_frame_invariant
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (PT : PinnedTorusSystem M) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (hm : 4 ≤ m) (s : ℕ)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (T₁ T₂ : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew₁ : ∀ a, (T₁ a)ᴴ = -T₁ a)
    (horth₁ : ∀ a b, frobInner (T₁ a) (T₁ b) = if a = b then 1 else 0)
    (hexp₁ : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T₁ a))
    (hspan₁ : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T₁))
    (hclosed₁ : ∀ a b, matAd (T₁ a) (T₁ b) ∈ Submodule.span ℝ (Set.range T₁))
    (hskew₂ : ∀ a, (T₂ a)ᴴ = -T₂ a)
    (horth₂ : ∀ a b, frobInner (T₂ a) (T₂ b) = if a = b then 1 else 0)
    (hexp₂ : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T₂ a))
    (hspan₂ : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T₂))
    (hclosed₂ : ∀ a b, matAd (T₂ a) (T₂ b) ∈ Submodule.span ℝ (Set.range T₂))
    {Dm₁ D2m₁ Dm₂ D2m₂ : ℕ}
    (eIdx_m₁ : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm₁)
    (eIdx_2m₁ : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m₁)
    (eIdx_m₂ : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm₂)
    (eIdx_2m₂ : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m₂) :
    let Qm₁ := multiLayerFullMatrix spec m s eIdx_m₁
    let Q2m₁ := multiLayerFullMatrix spec (2 * m) s eIdx_2m₁
    let Xm₁ : (Fin Dm₁ → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m₁ (p, a))) r x : ℂ) • T₁ a
    let X2m₁ : (Fin D2m₁ → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m₁ (p, a))) r x : ℂ) • T₁ a
    let J2m₁ : (Fin Dm₁ → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm₁, z i ^ 2
    let J22m₁ : (Fin D2m₁ → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m₁, z i ^ 2
    let V4m₁ : (Fin Dm₁ → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm₁ z)
    let V42m₁ : (Fin D2m₁ → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m₁ z)
    let Qm₂ := multiLayerFullMatrix spec m s eIdx_m₂
    let Q2m₂ := multiLayerFullMatrix spec (2 * m) s eIdx_2m₂
    let Xm₂ : (Fin Dm₂ → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim m L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m₂ (p, a))) r x : ℂ) • T₂ a
    let X2m₂ : (Fin D2m₂ → ℝ) → ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) L r.val) →
        Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m₂ (p, a))) r x : ℂ) • T₂ a
    let J2m₂ : (Fin Dm₂ → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin Dm₂, z i ^ 2
    let J22m₂ : (Fin D2m₂ → ℝ) → ℝ := fun z => -(M.cG / 24) * ∑ i : Fin D2m₂, z i ^ 2
    let V4m₂ : (Fin Dm₂ → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec m s (Xm₂ z)
    let V42m₂ : (Fin D2m₂ → ℝ) → ℝ := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m₂ z)
    (4 * ((∫ z, J2m₁ z ∂(centeredGaussProb Qm₁)) - (1 / 2 : ℝ) * (∫ z, V4m₁ z ∂(centeredGaussProb Qm₁))) -
      ((∫ z, J22m₁ z ∂(centeredGaussProb Q2m₁)) - (1 / 2 : ℝ) * (∫ z, V42m₁ z ∂(centeredGaussProb Q2m₁)))) =
    (4 * ((∫ z, J2m₂ z ∂(centeredGaussProb Qm₂)) - (1 / 2 : ℝ) * (∫ z, V4m₂ z ∂(centeredGaussProb Qm₂))) -
      ((∫ z, J22m₂ z ∂(centeredGaussProb Q2m₂)) - (1 / 2 : ℝ) * (∫ z, V42m₂ z ∂(centeredGaussProb Q2m₂)))) := by
  have h1 := doubled_pinnedTorus_A_val_eq_multilayer_gauss M hM PT spec m hm s hproj_meas
    T₁ hskew₁ horth₁ hexp₁ hspan₁ hclosed₁ eIdx_m₁ eIdx_2m₁
  have h2 := doubled_pinnedTorus_A_val_eq_multilayer_gauss M hM PT spec m hm s hproj_meas
    T₂ hskew₂ horth₂ hexp₂ hspan₂ hclosed₂ eIdx_m₂ eIdx_2m₂
  exact h1.symm.trans h2

/-- **One-Frame Section 4 Calibration & Drift Bridge:**
requires the doubled multi-layer Gaussian comparison ONLY for a single fixed eligible orthonormal
Lie frame `T` and the canonical `Fintype.equivFin` enumerations, proving BOTH
`B.alpha_lim = -blockGamma M B.L` AND `∃ PT, Nonempty (DriftExternalInputs M B PT)`. -/
public theorem drift_of_one_frame_multilayer_gauss_winding
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (B : BlockClosureExternalInputs M)
    (spec : GroupObsSpec M B.L)
    (hproj_meas : Measurable (fun cfg : (Fin B.L × Fin B.L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (m : ℕ) [NeZero m] (hm : 4 ≤ m)
    (C_last C_prop c_wind C_w : ℝ)
    (hCprop : 0 ≤ C_prop) (hc_wind : 0 < c_wind) (hCw : 1 ≤ C_w)
    (hgauss_cmp :
      ∀ (s : ℕ),
        let eIdx_m := Fintype.equivFin (MultiLayerUnpinnedSite m B.L s × Fin M.dim)
        let eIdx_2m := Fintype.equivFin (MultiLayerUnpinnedSite (2 * m) B.L s × Fin M.dim)
        let Qm := multiLayerFullMatrix spec m s eIdx_m
        let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
        let Xm : (Fin (Fintype.card (MultiLayerUnpinnedSite m B.L s × Fin M.dim)) → ℝ) →
            ∀ r : Fin (s + 1), TorusSite (torusDim m B.L r.val) →
              Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_m (p, a))) r x : ℂ) • T a
        let X2m : (Fin (Fintype.card (MultiLayerUnpinnedSite (2 * m) B.L s × Fin M.dim)) → ℝ) →
            ∀ r : Fin (s + 1), TorusSite (torusDim (2 * m) B.L r.val) →
              Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun z r x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (eIdx_2m (p, a))) r x : ℂ) • T a
        let J2m := fun z : Fin (Fintype.card (MultiLayerUnpinnedSite m B.L s × Fin M.dim)) → ℝ =>
          -(M.cG / 24) * ∑ i, z i ^ 2
        let J22m := fun z : Fin (Fintype.card (MultiLayerUnpinnedSite (2 * m) B.L s × Fin M.dim)) → ℝ =>
          -(M.cG / 24) * ∑ i, z i ^ 2
        let V4m := fun z => multiLayerQuarticPoly M spec m s (Xm z)
        let V42m := fun z => multiLayerQuarticPoly M spec (2 * m) s (X2m z)
        |(4 * ((∫ z, J2m z ∂(centeredGaussProb Qm)) - (1 / 2 : ℝ) * (∫ z, V4m z ∂(centeredGaussProb Qm))) -
          ((∫ z, J22m z ∂(centeredGaussProb Q2m)) - (1 / 2 : ℝ) * (∫ z, V42m z ∂(centeredGaussProb Q2m)))) -
          (3 * (M.dim : ℝ) / 2) * (∑ h ∈ Finset.range s, B.alpha h)| ≤
        C_last +
          C_prop * (∑ j ∈ Finset.range s,
            (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
              Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j))) :
    B.alpha_lim = -blockGamma M B.L ∧
    ∃ PT : PinnedTorusSystem M, Nonempty (DriftExternalInputs M B PT) := by
  obtain ⟨PT, CG, hCG, hgreen⟩ := exists_pinnedTorusSystem_with_green_asymp M hM G_lap
  obtain ⟨K_ser, _, hser⟩ := double_exp_winding_series_summable_and_le B.hL hc_wind hCw
  obtain ⟨hser_summ, hser_le⟩ := hser m (by omega)
  let C_tot : ℝ := C_last + C_prop * (K_ser * Real.exp (-(c_wind / 4) * (m : ℝ))) +
    |(3 * (M.dim : ℝ) / 2) * blockGamma M m|
  have hcal : SublinearDoubledCalibration B PT := by
    intro ε hε
    refine ⟨C_tot, fun k => ⟨k, le_rfl, m, hm, ?_⟩⟩
    let eIdx_m := Fintype.equivFin (MultiLayerUnpinnedSite m B.L k × Fin M.dim)
    let eIdx_2m := Fintype.equivFin (MultiLayerUnpinnedSite (2 * m) B.L k × Fin M.dim)
    have hA_eq := doubled_pinnedTorus_A_val_eq_multilayer_gauss M hM PT spec m hm k hproj_meas
      T hskew horth hexp hspan hclosed eIdx_m eIdx_2m
    have hcmp := hgauss_cmp k
    dsimp only [] at hA_eq hcmp
    rw [← hA_eq] at hcmp
    have hpart : (∑ j ∈ Finset.range k,
          (1 + (j : ℝ)) ^ 2 * ((m : ℝ) * (B.L : ℝ) ^ j) ^ 2 * C_w ^ (j + 1) *
            Real.exp (-c_wind * (m : ℝ) * (B.L : ℝ) ^ j)) ≤
        K_ser * Real.exp (-(c_wind / 4) * (m : ℝ)) :=
      (hser_summ.sum_le_tsum (Finset.range k) (fun j _ => by positivity)).trans hser_le
    have h2 := mul_le_mul_of_nonneg_left hpart hCprop
    have hεk : 0 ≤ ε * (k : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg k)
    dsimp only [C_tot]; linarith
  exact ⟨(sublinearDoubledCalibration_implies_drift M B PT CG hCG hgreen hcal).1,
    PT, ⟨driftExternalInputs_of_sublinearCalibration M B PT CG hCG hgreen hcal⟩⟩

end PCMMassGap
