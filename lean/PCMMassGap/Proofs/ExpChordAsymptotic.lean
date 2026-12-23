-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Proofs.TorusDrift
public import PCMMassGap.Proofs.AdjointCasimir
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Exact 4th-Order Matrix-Exponential Chord Expansion, Adjoint Trace & Haar Jacobian (§4, Lemma 4.1)

Proves three analytic/algebraic identities of Section 4 (`Lemma 4.1`) directly in Lean:
1. `exp_chord_fourth_order_expansion`: for any skew-Hermitian matrices `X, Y ∈ M_N(ℂ)`
   (`Xᴴ = -X`, `Yᴴ = -Y`), as `t → 0` in `ℝ`,
   `frobNormSq (exp(t X) - exp(t Y)) = t² ‖Y - X‖_HS² - (t⁴ / 12) (‖[X, Y]‖_HS² + Re Tr((Y - X)⁴)) + O(t⁶)`
   (upgraded from `O(|t|⁵)` to `O(t⁶)` matching `v1.tex:1382` via parity `f(-t) = f(t)`).
2. `adjoint_trace_sq_of_basis` & `adjoint_trace_sq_eq`: for any `IsSimpleNonAbelianModel M`,
   any orthonormal tangent Lie-algebra basis `T` (carrying `exp(t T_a) ∈ range(ρ)` and spanning),
   and every `X ∈ 𝔤`,
   `∑_a frobInner (T a) (matAd X (matAd X (T a))) = -M.cG · frobNormSq X`.
3. `haar_jacobian_fourth_order_expansion`: on the tangent Lie algebra `𝔤` in any orthonormal
   tangent frame `T`, the differential-of-exponential operator
   `dexpBasisMat T X t = (1 - exp(-t ad_X)) / (t ad_X)` satisfies
   `(t • adBasisMat T X) * dexpBasisMat T X t = 1 - exp(-t • adBasisMat T X)` and
   `det (dexpBasisMat T X t) = 1 - (M.cG / 24) * t² * frobNormSq X + O(t⁴)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Skew-Hermitian / Hermitian Frobenius orthogonality -/

private lemma frobInner_skew_herm_zero {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = B) :
    frobInner A B = 0 := by
  unfold frobInner
  have h1 : ((Aᴴ * B).trace) = -((A * B).trace) := by
    rw [hA, Matrix.neg_mul, Matrix.trace_neg]
  have h2 : star ((Aᴴ * B).trace) = (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h3 : (Bᴴ * A).trace = (A * B).trace := by
    rw [hB, Matrix.trace_mul_comm]
  have h4 : star ((Aᴴ * B).trace) = -(Aᴴ * B).trace := by
    rw [h2, h3]
    linear_combination h1
  have hre := congrArg Complex.re h4
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma frobInner_add_left_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A + B) C = frobInner A C + frobInner B C := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_add_right_ec {N : ℕ} (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_smul_left_ec {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((t : ℂ) • A) B = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_right_ec {N : ℕ} (t : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((t : ℂ) • B) = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_comm_ec {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = frobInner B A := by
  unfold frobInner
  have h : ((Aᴴ * B).trace) = star ((Bᴴ * A).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [h, Complex.star_def, Complex.conj_re]

/-! ### 2. Exact 4th-Order Matrix-Exponential Remainder Bound -/

/-- Exact 4th-order Taylor polynomial of `exp(t X)` in `M_N(ℂ)`. -/
noncomputable def expPoly4 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) +
  (t : ℂ) • X +
  ((t ^ 2 / 2 : ℝ) : ℂ) • X ^ 2 +
  ((t ^ 3 / 6 : ℝ) : ℂ) • X ^ 3 +
  ((t ^ 4 / 24 : ℝ) : ℂ) • X ^ 4

/-- On `M_N(ℂ)` (with any matrix norm), `NormedSpace.exp ((t : ℂ) • X) - expPoly4 X t` has
norm `O(|t|⁵)` on `|t| ≤ 1`. -/
public lemma exp_sub_expPoly4_bound {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    letI := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp ((t : ℂ) • X) - expPoly4 X t‖ ≤ C * |t| ^ 5 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  refine ⟨Real.exp ‖X‖ * ‖X‖ ^ 5, by positivity, fun t ht => ?_⟩
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) ((t : ℂ) • X)
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • X)
  have hsplit := hsumm.sum_add_tsum_nat_add 5
  have hpoly : ∑ i ∈ Finset.range 5, ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ i = expPoly4 X t := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, smul_pow]
    unfold expPoly4
    simp only [Nat.cast_one, inv_one, one_smul, smul_smul]
    congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1; skip]; skip]; skip]
    all_goals
      try (congr 1; push_cast; ring)
  rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  -- Bound the tail `∑' k, ((k + 5)! )⁻¹ • ((t : ℂ) • X)^(k + 5)`
  have htail_le :
      ‖∑' k : ℕ, (((k + 5).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 5)‖ ≤
        ∑' k : ℕ, ‖(((k + 5).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 5)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 5)).norm
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 5).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 5)‖ ≤
        (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 5 * |t| ^ 5) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖((t : ℂ) • X) ^ (k + 5)‖ ≤ ‖(t : ℂ) • X‖ ^ (k + 5) :=
      norm_pow_le' _ (by omega)
    have hsm : ‖(t : ℂ) • X‖ = |t| * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hpow2 : ‖(t : ℂ) • X‖ ^ (k + 5) = |t| ^ k * |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5) := by
      rw [hsm, mul_pow, pow_add, pow_add]
    have ht_pow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have hfac : (k.factorial : ℝ) ≤ ((k + 5).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 5).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos hfac
    have h1 : (((k + 5).factorial : ℝ))⁻¹ * ‖((t : ℂ) • X) ^ (k + 5)‖ ≤
        ((k.factorial : ℝ))⁻¹ * (1 * |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5)) := by
      refine mul_le_mul hinv_le ?_ (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
      calc ‖((t : ℂ) • X) ^ (k + 5)‖
          ≤ |t| ^ k * |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5) := by rwa [← hpow2]
        _ ≤ 1 * |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5) := by
            have hnn : 0 ≤ |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5) := by positivity
            have := mul_le_mul_of_nonneg_right ht_pow hnn
            linarith
    have hrew : ((k.factorial : ℝ))⁻¹ * (1 * |t| ^ 5 * (‖X‖ ^ k * ‖X‖ ^ 5)) =
        (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 5 * |t| ^ 5) := by
      field_simp [hfac_pos.ne']
    linarith
  have hsumm_exp : Summable (fun k : ℕ => (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 5 * |t| ^ 5)) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 5)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, ‖X‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖X‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖X‖).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  have hrew : Real.exp ‖X‖ * (‖X‖ ^ 5 * |t| ^ 5) = Real.exp ‖X‖ * ‖X‖ ^ 5 * |t| ^ 5 := by ring
  linarith

/-- Exact degree-4 polynomial expansion of `frobNormSq (expPoly4 X t - expPoly4 Y t)` for
skew-Hermitian `X, Y`: the `t³` term vanishes by skew/Hermitian orthogonality, leaving
`t² ‖Y - X‖² - (t⁴ / 12)(‖[X, Y]‖² + Re Tr((Y - X)⁴)) + O(|t|⁵)`. -/
public lemma frobNormSq_expPoly4_sub {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (expPoly4 X t - expPoly4 Y t) -
        (t ^ 2 * frobNormSq (Y - X) -
          (t ^ 4 / 12) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))| ≤
        C * |t| ^ 5 := by
  let A1 := X - Y
  let A2 := X ^ 2 - Y ^ 2
  let A3 := X ^ 3 - Y ^ 3
  let A4 := X ^ 4 - Y ^ 4
  have hdiff : ∀ t : ℝ, expPoly4 X t - expPoly4 Y t =
      (t : ℂ) • A1 + ((t ^ 2 / 2 : ℝ) : ℂ) • A2 +
      ((t ^ 3 / 6 : ℝ) : ℂ) • A3 + ((t ^ 4 / 24 : ℝ) : ℂ) • A4 := by
    intro t
    unfold expPoly4
    dsimp only [A1, A2, A3, A4]
    simp only [smul_sub]
    abel
  have hA1_skew : A1ᴴ = -A1 := by
    dsimp only [A1]; rw [Matrix.conjTranspose_sub, hX, hY]; abel
  have hA2_herm : A2ᴴ = A2 := by
    dsimp only [A2]
    rw [Matrix.conjTranspose_sub, sq, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX, hY, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h12 : frobInner A1 A2 = 0 := frobInner_skew_herm_zero A1 A2 hA1_skew hA2_herm
  have h21 : frobInner A2 A1 = 0 := by rw [frobInner_comm_ec, h12]
  have hfn_symm : frobNormSq A1 = frobNormSq (Y - X) := by
    have hneg : A1 = -(Y - X) := by dsimp only [A1]; abel
    rw [hneg]
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h4coeff :
      (1 / 4 : ℝ) * frobInner A2 A2 + (1 / 6 : ℝ) * frobInner A1 A3 +
        (1 / 6 : ℝ) * frobInner A3 A1 =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) :=
    PCMMassGap.Proofs.bch_fourth_order_chord_identity_proof X Y hX hY
  -- Bound the degree 5, 6, 7, 8 terms directly!
  let C_rem : ℝ :=
    |frobInner A1 A4| / 12 + |frobInner A2 A3| / 6 +
    |frobInner A2 A4| / 24 + |frobInner A3 A3| / 36 +
    |frobInner A3 A4| / 72 + |frobInner A4 A4| / 576
  refine ⟨C_rem, by positivity, fun t ht => ?_⟩
  have hexp :
      frobNormSq (expPoly4 X t - expPoly4 Y t) =
        t ^ 2 * frobNormSq A1 +
        t ^ 4 * ((1 / 4 : ℝ) * frobInner A2 A2 + (1 / 6 : ℝ) * frobInner A1 A3 +
          (1 / 6 : ℝ) * frobInner A3 A1) +
        (t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
         t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) +
         t ^ 7 * (frobInner A3 A4 / 72) +
         t ^ 8 * (frobInner A4 A4 / 576)) := by
    rw [hdiff t]
    unfold frobNormSq
    simp only [frobInner_add_left_ec, frobInner_add_right_ec,
      frobInner_smul_left_ec, frobInner_smul_right_ec, h12, h21]
    have h41 : frobInner A4 A1 = frobInner A1 A4 := frobInner_comm_ec _ _
    have h32 : frobInner A3 A2 = frobInner A2 A3 := frobInner_comm_ec _ _
    have h42 : frobInner A4 A2 = frobInner A2 A4 := frobInner_comm_ec _ _
    have h43 : frobInner A4 A3 = frobInner A3 A4 := frobInner_comm_ec _ _
    rw [h41, h32, h42, h43]
    ring
  rw [hexp, hfn_symm, h4coeff]
  have hcancel :
      t ^ 2 * frobNormSq (Y - X) +
        t ^ 4 * (-(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)) +
        (t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
         t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) +
         t ^ 7 * (frobInner A3 A4 / 72) +
         t ^ 8 * (frobInner A4 A4 / 576)) -
      (t ^ 2 * frobNormSq (Y - X) -
        t ^ 4 / 12 * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)) =
      t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
      t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) +
      t ^ 7 * (frobInner A3 A4 / 72) +
      t ^ 8 * (frobInner A4 A4 / 576) := by ring
  rw [hcancel]
  have ht5 : |t| ^ 5 ≥ 0 := by positivity
  have ht6 : |t| ^ 6 ≤ |t| ^ 5 := by
    have : |t| ^ 6 = |t| ^ 5 * |t| := by ring
    rw [this]; nlinarith
  have ht7 : |t| ^ 7 ≤ |t| ^ 5 := by
    have : |t| ^ 7 = |t| ^ 5 * |t| ^ 2 := by ring
    have h2 : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
    rw [this]; nlinarith
  have ht8 : |t| ^ 8 ≤ |t| ^ 5 := by
    have : |t| ^ 8 = |t| ^ 5 * |t| ^ 3 := by ring
    have h3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    rw [this]; nlinarith
  calc |t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
        t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) +
        t ^ 7 * (frobInner A3 A4 / 72) +
        t ^ 8 * (frobInner A4 A4 / 576)|
      ≤ |t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6)| +
        |t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36)| +
        |t ^ 7 * (frobInner A3 A4 / 72)| +
        |t ^ 8 * (frobInner A4 A4 / 576)| := by
        linarith [abs_add_le
          (t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
           t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) +
           t ^ 7 * (frobInner A3 A4 / 72))
          (t ^ 8 * (frobInner A4 A4 / 576)),
          abs_add_le
            (t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6) +
             t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36))
            (t ^ 7 * (frobInner A3 A4 / 72)),
          abs_add_le
            (t ^ 5 * (frobInner A1 A4 / 12 + frobInner A2 A3 / 6))
            (t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36))]
    _ ≤ |t| ^ 5 * (|frobInner A1 A4| / 12 + |frobInner A2 A3| / 6) +
        |t| ^ 6 * (|frobInner A2 A4| / 24 + |frobInner A3 A3| / 36) +
        |t| ^ 7 * (|frobInner A3 A4| / 72) +
        |t| ^ 8 * (|frobInner A4 A4| / 576) := by
        simp only [abs_mul, abs_pow]
        have h1 : |frobInner A1 A4 / 12 + frobInner A2 A3 / 6| ≤
            |frobInner A1 A4| / 12 + |frobInner A2 A3| / 6 := by
          have := abs_add_le (frobInner A1 A4 / 12) (frobInner A2 A3 / 6)
          rw [abs_div, abs_div] at this; norm_num at this; linarith
        have h2 : |frobInner A2 A4 / 24 + frobInner A3 A3 / 36| ≤
            |frobInner A2 A4| / 24 + |frobInner A3 A3| / 36 := by
          have := abs_add_le (frobInner A2 A4 / 24) (frobInner A3 A3 / 36)
          rw [abs_div, abs_div] at this; norm_num at this; linarith
        have h3 : |frobInner A3 A4 / 72| = |frobInner A3 A4| / 72 := by rw [abs_div]; norm_num
        have h4 : |frobInner A4 A4 / 576| = |frobInner A4 A4| / 576 := by rw [abs_div]; norm_num
        rw [h3, h4]
        nlinarith [pow_nonneg (abs_nonneg t) 5, pow_nonneg (abs_nonneg t) 6]
    _ ≤ C_rem * |t| ^ 5 := by
        dsimp only [C_rem]
        nlinarith [abs_nonneg (frobInner A1 A4), abs_nonneg (frobInner A2 A3),
          abs_nonneg (frobInner A2 A4), abs_nonneg (frobInner A3 A3),
          abs_nonneg (frobInner A3 A4), abs_nonneg (frobInner A4 A4)]

private lemma frobNormSq_le_linfty_sq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    frobNormSq A ≤ ((N : ℝ) ^ 2) * ‖A‖ ^ 2 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  unfold frobNormSq frobInner
  rw [Matrix.trace, Complex.re_sum]
  have hentry : ∀ i k : Fin N, ((Aᴴ i k * A k i).re) ≤ ‖A‖ ^ 2 := by
    intro i k
    have hre : (Aᴴ i k * A k i).re = ‖A k i‖ ^ 2 := by
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
      ring
    rw [hre]
    have hle : ‖A k i‖ ≤ ‖A‖ := by
      have h1 : ‖A k i‖ ≤ ∑ j : Fin N, ‖A k j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (A k j)) (Finset.mem_univ i)
      have h2 : ∑ j : Fin N, ‖A k j‖ ≤ ‖A‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin N, ‖A k c‖₊) ≤
            Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) :=
          Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖A r c‖₊) (Finset.mem_univ k)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc ∑ i : Fin N, ((Aᴴ * A).diag i).re
      = ∑ i : Fin N, ∑ k : Fin N, (Aᴴ i k * A k i).re := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    _ ≤ ∑ _i : Fin N, ∑ _k : Fin N, ‖A‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hentry i k
    _ = ((N : ℝ) ^ 2) * ‖A‖ ^ 2 := by
        simp [Finset.sum_const, Fintype.card_fin]
        ring

private lemma frobInner_cs_ec {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    |frobInner A B| ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hnn : ∀ M : Matrix (Fin N) (Fin N) ℂ, 0 ≤ frobNormSq M := fun M => by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (M k i).re, sq_nonneg (M k i).im]
  have hexp : ∀ t : ℝ,
      frobNormSq ((t : ℂ) • A + B) =
        frobNormSq A * t ^ 2 + 2 * frobInner A B * t + frobNormSq B := by
    intro t; unfold frobNormSq
    rw [frobInner_add_left_ec, frobInner_add_right_ec, frobInner_add_right_ec,
      frobInner_smul_left_ec, frobInner_smul_right_ec, frobInner_smul_left_ec,
      frobInner_smul_right_ec, frobInner_comm_ec B A]
    ring
  have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
    by_cases hA : frobNormSq A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * frobInner A B * t + frobNormSq B := by
        intro t; have := hnn ((t : ℂ) • A + B); rw [hexp t, hA] at this; linarith
      have h0 : frobInner A B = 0 := by
        by_contra hne
        have h1 := hlin (-(frobNormSq B + 1) / (2 * frobInner A B))
        have h2 : 2 * frobInner A B * (-(frobNormSq B + 1) / (2 * frobInner A B)) =
            -(frobNormSq B + 1) := by field_simp [hne]
        linarith
      rw [h0, hA]; norm_num
    · have hApos : 0 < frobNormSq A := lt_of_le_of_ne (hnn A) (Ne.symm hA)
      have hmin := hnn ((-frobInner A B / frobNormSq A : ℝ) • A + B)
      have hmin' : 0 ≤ frobNormSq ((-frobInner A B / frobNormSq A : ℝ) • A + B) := hmin
      have hmin_c : ((-frobInner A B / frobNormSq A : ℝ) : ℂ) • A + B =
          ((-frobInner A B / frobNormSq A : ℝ) • A + B) := rfl
      rw [← hmin_c, hexp] at hmin'
      have hrew : frobNormSq A * (-frobInner A B / frobNormSq A) ^ 2 +
          2 * frobInner A B * (-frobInner A B / frobNormSq A) + frobNormSq B =
          (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
        field_simp [hApos.ne']; ring
      rw [hrew] at hmin'
      have hnum := mul_nonneg hmin' hApos.le
      rw [div_mul_cancel₀ _ hApos.ne'] at hnum
      linarith
  have hsqrt : |frobInner A B| ≤ Real.sqrt (frobNormSq A * frobNormSq B) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (hnn A)] at hsqrt

/-- Exact 5th-order Taylor polynomial of `exp(t X)` in `M_N(ℂ)`. -/
noncomputable def expPoly5 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  expPoly4 X t + ((t ^ 5 / 120 : ℝ) : ℂ) • X ^ 5

/-- On `M_N(ℂ)`, `NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t` has norm `O(t⁶)` on `|t| ≤ 1`. -/
public lemma exp_sub_expPoly5_bound {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    letI := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t‖ ≤ C * |t| ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  refine ⟨Real.exp ‖X‖ * ‖X‖ ^ 6, by positivity, fun t ht => ?_⟩
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) ((t : ℂ) • X)
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • X)
  have hsplit := hsumm.sum_add_tsum_nat_add 6
  have hpoly : ∑ i ∈ Finset.range 6, ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ i = expPoly5 X t := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, smul_pow]
    unfold expPoly5 expPoly4
    simp only [Nat.cast_one, inv_one, one_smul, smul_smul]
    congr 1
    · congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1; skip]; skip]; skip]
      all_goals
        try (congr 1; push_cast; ring)
    · congr 1; push_cast; ring
  rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  have htail_le :
      ‖∑' k : ℕ, (((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ ≤
        ∑' k : ℕ, ‖(((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 6)).norm
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ ≤
        (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 6 * |t| ^ 6) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖((t : ℂ) • X) ^ (k + 6)‖ ≤ ‖(t : ℂ) • X‖ ^ (k + 6) :=
      norm_pow_le' _ (by omega)
    have hsm : ‖(t : ℂ) • X‖ = |t| * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hpow2 : ‖(t : ℂ) • X‖ ^ (k + 6) = |t| ^ k * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by
      rw [hsm, mul_pow, pow_add, pow_add]
    have ht_pow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have hfac : (k.factorial : ℝ) ≤ ((k + 6).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 6).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ :=
      inv_anti₀ hfac_pos hfac
    have h1 : (((k + 6).factorial : ℝ))⁻¹ * ‖((t : ℂ) • X) ^ (k + 6)‖ ≤
        ((k.factorial : ℝ))⁻¹ * (1 * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6)) := by
      refine mul_le_mul hinv_le ?_ (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
      calc ‖((t : ℂ) • X) ^ (k + 6)‖
          ≤ |t| ^ k * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by rwa [← hpow2]
        _ ≤ 1 * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by
            have hnn : 0 ≤ |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by positivity
            have := mul_le_mul_of_nonneg_right ht_pow hnn
            linarith
    have hrew : ((k.factorial : ℝ))⁻¹ * (1 * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6)) =
        (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 6 * |t| ^ 6) := by
      field_simp [hfac_pos.ne']
    linarith
  have hsumm_exp : Summable (fun k : ℕ => (‖X‖ ^ k / (k.factorial : ℝ)) * (‖X‖ ^ 6 * |t| ^ 6)) :=
    (Real.summable_pow_div_factorial ‖X‖).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 6)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, ‖X‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖X‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖X‖).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  have hrew : Real.exp ‖X‖ * (‖X‖ ^ 6 * |t| ^ 6) = Real.exp ‖X‖ * ‖X‖ ^ 6 * |t| ^ 6 := by ring
  linarith

private lemma exp_conjTranspose_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (Aᴴ) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hsumA : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hsumAH : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) (NormedSpace.exp (Aᴴ)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) (Aᴴ)).hasSum
  have heval_cont : ∀ i j : Fin N, Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun M ε hε => ⟨ε, hε, fun M' hM' => ?_⟩
    rw [dist_eq_norm] at hM' ⊢
    have hle : ‖(M' - M) i j‖ ≤ ‖M' - M‖ := by
      have h1 : ‖(M' - M) i j‖ ≤ ∑ c : Fin N, ‖(M' - M) i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ c : Fin N, ‖(M' - M) i c‖ ≤ ‖M' - M‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin N, ‖(M' - M) i c‖₊) ≤
            Finset.univ.sup (fun r : Fin N => ∑ c : Fin N, ‖(M' - M) r c‖₊) :=
          Finset.le_sup (f := fun r : Fin N => ∑ c : Fin N, ‖(M' - M) r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    simpa [Matrix.sub_apply] using lt_of_le_of_lt hle hM'
  ext i j
  have h1 : HasSum (fun n : ℕ => star ((((n.factorial : ℂ)⁻¹) • A ^ n) j i))
      (star ((NormedSpace.exp A) j i)) := by
    let φ : Matrix (Fin N) (Fin N) ℂ →+ ℂ :=
      { toFun := fun M => star (M j i)
        map_zero' := by simp
        map_add' := fun M₁ M₂ => by simp [Matrix.add_apply] }
    exact hsumA.map φ (continuous_star.comp (heval_cont j i))
  have h2 : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) i j))
      ((NormedSpace.exp (Aᴴ)) i j) := by
    let ψ : Matrix (Fin N) (Fin N) ℂ →+ ℂ :=
      { toFun := fun M => M i j
        map_zero' := by simp
        map_add' := fun M₁ M₂ => by simp [Matrix.add_apply] }
    exact hsumAH.map ψ (heval_cont i j)
  have hterm : ∀ n : ℕ,
      star ((((n.factorial : ℂ)⁻¹) • A ^ n) j i) = ((((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) i j) := by
    intro n
    have hpow : (A ^ n)ᴴ = (Aᴴ) ^ n := by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Matrix.conjTranspose_mul, ih, pow_succ]
    have hsm : (((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ = ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n := by
      rw [Matrix.conjTranspose_smul, hpow]
      congr 1
      simp
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hsm i) j
  simp_rw [hterm] at h1
  simpa [Matrix.conjTranspose_apply] using h1.unique h2

/-- Evenness of `t ↦ frobNormSq (exp(t X) - exp(t Y))` for skew-Hermitian `X, Y`. -/
public lemma frobNormSq_exp_sub_even {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) (t : ℝ) :
    frobNormSq (NormedSpace.exp (((-t : ℝ) : ℂ) • X) - NormedSpace.exp (((-t : ℝ) : ℂ) • Y)) =
      frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) := by
  have hX' : ((t : ℂ) • X)ᴴ = ((-t : ℝ) : ℂ) • X := by
    rw [Matrix.conjTranspose_smul, hX, Complex.star_def, Complex.conj_ofReal, smul_neg,
      Complex.ofReal_neg, neg_smul]
  have hY' : ((t : ℂ) • Y)ᴴ = ((-t : ℝ) : ℂ) • Y := by
    rw [Matrix.conjTranspose_smul, hY, Complex.star_def, Complex.conj_ofReal, smul_neg,
      Complex.ofReal_neg, neg_smul]
  have hct : (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y))ᴴ =
      NormedSpace.exp (((-t : ℝ) : ℂ) • X) - NormedSpace.exp (((-t : ℝ) : ℂ) • Y) := by
    rw [Matrix.conjTranspose_sub, exp_conjTranspose_eq, exp_conjTranspose_eq, hX', hY']
  rw [← hct]
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Exact 4th-order analytic chord expansion of `NormedSpace.exp` (`§4`, Lemma 4.1, `v1.tex:1382`):
for any skew-Hermitian matrices `X, Y ∈ M_N(ℂ)` (`Xᴴ = -X`, `Yᴴ = -Y`),
`‖exp(t X) - exp(t Y)‖_HS² = t² ‖Y - X‖_HS² - (t⁴ / 12)(‖[X, Y]‖_HS² + Re Tr((Y - X)⁴)) + O(t⁶)`
for all `|t| ≤ 1` (using `expPoly5` and evenness `f(-t) = f(t)`). -/
public theorem exp_chord_fourth_order_expansion {N : ℕ}
    (X Y : Matrix (Fin N) (Fin N) ℂ) (hX : Xᴴ = -X) (hY : Yᴴ = -Y) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (t ^ 2 * frobNormSq (Y - X) -
          (t ^ 4 / 12) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))| ≤
        C * t ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  rcases exp_sub_expPoly5_bound X with ⟨CX, hCX, hEX⟩
  rcases exp_sub_expPoly5_bound Y with ⟨CY, hCY, hEY⟩
  let A1 := X - Y
  let A2 := X ^ 2 - Y ^ 2
  let A3 := X ^ 3 - Y ^ 3
  let A4 := X ^ 4 - Y ^ 4
  let A5 := X ^ 5 - Y ^ 5
  have hA1_skew : A1ᴴ = -A1 := by
    dsimp only [A1]; rw [Matrix.conjTranspose_sub, hX, hY]; abel
  have hA2_herm : A2ᴴ = A2 := by
    dsimp only [A2]
    rw [Matrix.conjTranspose_sub, sq, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX, hY, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h12 : frobInner A1 A2 = 0 := frobInner_skew_herm_zero A1 A2 hA1_skew hA2_herm
  have h21 : frobInner A2 A1 = 0 := by rw [frobInner_comm_ec, h12]
  have hfn_symm : frobNormSq A1 = frobNormSq (Y - X) := by
    have hneg : A1 = -(Y - X) := by dsimp only [A1]; abel
    rw [hneg]
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h4coeff :
      (1 / 4 : ℝ) * frobInner A2 A2 + (1 / 6 : ℝ) * frobInner A1 A3 +
        (1 / 6 : ℝ) * frobInner A3 A1 =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) :=
    PCMMassGap.Proofs.bch_fourth_order_chord_identity_proof X Y hX hY
  let c2 : ℝ := frobNormSq (Y - X)
  let c4 : ℝ := -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)
  let c5 : ℝ := frobInner A1 A4 / 12 + frobInner A2 A3 / 6
  let C_rem5 : ℝ :=
    |frobInner A2 A4| / 24 + |frobInner A3 A3| / 36 + |frobInner A1 A5| / 60 +
    |frobInner A3 A4| / 72 + |frobInner A2 A5| / 120 +
    |frobInner A4 A4| / 576 + |frobInner A3 A5| / 360 +
    |frobInner A4 A5| / 1440 + |frobInner A5 A5| / 14400
  have hC_rem5 : 0 ≤ C_rem5 := by positivity
  have hPoly5 : ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (expPoly5 X t - expPoly5 Y t) - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)| ≤
        C_rem5 * |t| ^ 6 := by
    intro t ht
    have hdiff5 : expPoly5 X t - expPoly5 Y t =
        (t : ℂ) • A1 + ((t ^ 2 / 2 : ℝ) : ℂ) • A2 +
        ((t ^ 3 / 6 : ℝ) : ℂ) • A3 + ((t ^ 4 / 24 : ℝ) : ℂ) • A4 +
        ((t ^ 5 / 120 : ℝ) : ℂ) • A5 := by
      unfold expPoly5 expPoly4
      dsimp only [A1, A2, A3, A4, A5]
      simp only [smul_sub]
      abel
    have hexp5 :
        frobNormSq (expPoly5 X t - expPoly5 Y t) - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5) =
          t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60) +
          t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120) +
          t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360) +
          t ^ 9 * (frobInner A4 A5 / 1440) +
          t ^ 10 * (frobInner A5 A5 / 14400) := by
      rw [hdiff5]
      dsimp only [c2, c4, c5]
      rw [← hfn_symm, ← h4coeff]
      unfold frobNormSq
      simp only [frobInner_add_left_ec, frobInner_add_right_ec,
        frobInner_smul_left_ec, frobInner_smul_right_ec, h12, h21]
      have h41 : frobInner A4 A1 = frobInner A1 A4 := frobInner_comm_ec _ _
      have h32 : frobInner A3 A2 = frobInner A2 A3 := frobInner_comm_ec _ _
      have h42 : frobInner A4 A2 = frobInner A2 A4 := frobInner_comm_ec _ _
      have h43 : frobInner A4 A3 = frobInner A3 A4 := frobInner_comm_ec _ _
      have h51 : frobInner A5 A1 = frobInner A1 A5 := frobInner_comm_ec _ _
      have h52 : frobInner A5 A2 = frobInner A2 A5 := frobInner_comm_ec _ _
      have h53 : frobInner A5 A3 = frobInner A3 A5 := frobInner_comm_ec _ _
      have h54 : frobInner A5 A4 = frobInner A4 A5 := frobInner_comm_ec _ _
      rw [h41, h32, h42, h43, h51, h52, h53, h54]
      ring
    rw [hexp5]
    have ht6_nn : 0 ≤ |t| ^ 6 := by positivity
    have hpow_le : ∀ k : ℕ, 6 ≤ k → |t| ^ k ≤ |t| ^ 6 := by
      intro k hk
      have h1 : |t| ^ (k - 6) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hsplit : |t| ^ k = |t| ^ 6 * |t| ^ (k - 6) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hsplit]
      nlinarith
    have h7 := hpow_le 7 (by omega)
    have h8 := hpow_le 8 (by omega)
    have h9 := hpow_le 9 (by omega)
    have h10 := hpow_le 10 (by omega)
    have habs_add5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
        abs_add_le (a + b) c, abs_add_le a b]
    calc |t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60) +
          t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120) +
          t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360) +
          t ^ 9 * (frobInner A4 A5 / 1440) +
          t ^ 10 * (frobInner A5 A5 / 14400)|
        ≤ |t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60)| +
          |t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120)| +
          |t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360)| +
          |t ^ 9 * (frobInner A4 A5 / 1440)| +
          |t ^ 10 * (frobInner A5 A5 / 14400)| := habs_add5 _ _ _ _ _
      _ ≤ |t| ^ 6 * (|frobInner A2 A4| / 24 + |frobInner A3 A3| / 36 + |frobInner A1 A5| / 60) +
          |t| ^ 7 * (|frobInner A3 A4| / 72 + |frobInner A2 A5| / 120) +
          |t| ^ 8 * (|frobInner A4 A4| / 576 + |frobInner A3 A5| / 360) +
          |t| ^ 9 * (|frobInner A4 A5| / 1440) +
          |t| ^ 10 * (|frobInner A5 A5| / 14400) := by
          simp only [abs_mul, abs_pow]
          have h1 : |frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60| ≤
              |frobInner A2 A4| / 24 + |frobInner A3 A3| / 36 + |frobInner A1 A5| / 60 := by
            have ha := abs_add_le (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) (frobInner A1 A5 / 60)
            have hb := abs_add_le (frobInner A2 A4 / 24) (frobInner A3 A3 / 36)
            simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
              abs_of_pos (by norm_num : (0 : ℝ) < 36),
              abs_of_pos (by norm_num : (0 : ℝ) < 60)] at ha hb
            linarith
          have h2 : |frobInner A3 A4 / 72 + frobInner A2 A5 / 120| ≤
              |frobInner A3 A4| / 72 + |frobInner A2 A5| / 120 := by
            have ha := abs_add_le (frobInner A3 A4 / 72) (frobInner A2 A5 / 120)
            simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 72),
              abs_of_pos (by norm_num : (0 : ℝ) < 120)] at ha
            linarith
          have h3 : |frobInner A4 A4 / 576 + frobInner A3 A5 / 360| ≤
              |frobInner A4 A4| / 576 + |frobInner A3 A5| / 360 := by
            have ha := abs_add_le (frobInner A4 A4 / 576) (frobInner A3 A5 / 360)
            simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 576),
              abs_of_pos (by norm_num : (0 : ℝ) < 360)] at ha
            linarith
          have h4 : |frobInner A4 A5 / 1440| = |frobInner A4 A5| / 1440 := by
            rw [abs_div]; norm_num
          have h5 : |frobInner A5 A5 / 14400| = |frobInner A5 A5| / 14400 := by
            rw [abs_div]; norm_num
          rw [h4, h5]
          have hm1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg t) 6)
          have hm2 := mul_le_mul_of_nonneg_left h2 (pow_nonneg (abs_nonneg t) 7)
          have hm3 := mul_le_mul_of_nonneg_left h3 (pow_nonneg (abs_nonneg t) 8)
          linarith
      _ ≤ C_rem5 * |t| ^ 6 := by
          dsimp only [C_rem5]
          have hq7 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ |frobInner A3 A4| / 72 + |frobInner A2 A5| / 120)
          have hq8 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ |frobInner A4 A4| / 576 + |frobInner A3 A5| / 360)
          have hq9 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ |frobInner A4 A5| / 1440)
          have hq10 := mul_le_mul_of_nonneg_right h10 (by positivity : 0 ≤ |frobInner A5 A5| / 14400)
          linarith
  let M0 : ℝ := |c2| + |c4| + |c5| + C_rem5
  have hM0 : 0 ≤ M0 := by positivity
  let CE : ℝ := (N : ℝ) * (CX + CY)
  have hCE : 0 ≤ CE := by positivity
  let C_tot : ℝ := C_rem5 + 2 * Real.sqrt M0 * CE + CE ^ 2
  have hC_tot : 0 ≤ C_tot := by positivity
  have hbound_odd : ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)| ≤ C_tot * |t| ^ 6 := by
    intro t ht
    let P := expPoly5 X t - expPoly5 Y t
    let E := (NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t) -
      (NormedSpace.exp ((t : ℂ) • Y) - expPoly5 Y t)
    have hsplit : NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y) = P + E := by
      dsimp only [P, E]; abel
    have hfrob_split : frobNormSq (P + E) = frobNormSq P + 2 * frobInner P E + frobNormSq E := by
      unfold frobNormSq
      rw [frobInner_add_left_ec, frobInner_add_right_ec, frobInner_add_right_ec, frobInner_comm_ec E P]
      ring
    have hEnorm : ‖E‖ ≤ (CX + CY) * |t| ^ 6 := by
      calc ‖E‖
          ≤ ‖NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t‖ +
            ‖NormedSpace.exp ((t : ℂ) • Y) - expPoly5 Y t‖ := norm_sub_le _ _
        _ ≤ CX * |t| ^ 6 + CY * |t| ^ 6 := add_le_add (hEX t ht) (hEY t ht)
        _ = (CX + CY) * |t| ^ 6 := by ring
    have hEfrob : frobNormSq E ≤ (CE * |t| ^ 6) ^ 2 := by
      have h1 := frobNormSq_le_linfty_sq E
      have h2 : ‖E‖ ^ 2 ≤ ((CX + CY) * |t| ^ 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hEnorm 2
      have h3 : ((N : ℝ) ^ 2) * ‖E‖ ^ 2 ≤ ((N : ℝ) ^ 2) * ((CX + CY) * |t| ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h4 : ((N : ℝ) ^ 2) * ((CX + CY) * |t| ^ 6) ^ 2 = (CE * |t| ^ 6) ^ 2 := by
        dsimp only [CE]; ring
      linarith
    have hEfrob_t6 : frobNormSq E ≤ CE ^ 2 * |t| ^ 6 := by
      have ht6_le1 : |t| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hpow : (|t| ^ 6) ^ 2 ≤ |t| ^ 6 := by
        rw [sq]
        exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 6) ht6_le1
      have hrew : (CE * |t| ^ 6) ^ 2 = CE ^ 2 * (|t| ^ 6) ^ 2 := by ring
      rw [hrew] at hEfrob
      have := mul_le_mul_of_nonneg_left hpow (sq_nonneg CE)
      linarith
    have hPfrob : frobNormSq P ≤ M0 := by
      have hp := hPoly5 t ht
      have h1 := (abs_sub_le_iff.mp hp).1
      have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht5 : |t| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht6 : |t| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hb2 : c2 * t ^ 2 ≤ |c2| := by
        calc c2 * t ^ 2 ≤ |c2 * t ^ 2| := le_abs_self _
          _ = |c2| * |t| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ |c2| * 1 := mul_le_mul_of_nonneg_left ht2 (abs_nonneg _)
          _ = |c2| := mul_one _
      have hb4 : c4 * t ^ 4 ≤ |c4| := by
        calc c4 * t ^ 4 ≤ |c4 * t ^ 4| := le_abs_self _
          _ = |c4| * |t| ^ 4 := by rw [abs_mul, abs_pow]
          _ ≤ |c4| * 1 := mul_le_mul_of_nonneg_left ht4 (abs_nonneg _)
          _ = |c4| := mul_one _
      have hb5 : c5 * t ^ 5 ≤ |c5| := by
        calc c5 * t ^ 5 ≤ |c5 * t ^ 5| := le_abs_self _
          _ = |c5| * |t| ^ 5 := by rw [abs_mul, abs_pow]
          _ ≤ |c5| * 1 := mul_le_mul_of_nonneg_left ht5 (abs_nonneg _)
          _ = |c5| := mul_one _
      have hbr : C_rem5 * |t| ^ 6 ≤ C_rem5 := mul_le_of_le_one_right hC_rem5 ht6
      dsimp only [M0]
      linarith
    have hcross : |2 * frobInner P E| ≤ 2 * Real.sqrt M0 * CE * |t| ^ 6 := by
      have hcs := frobInner_cs_ec P E
      have hsP : Real.sqrt (frobNormSq P) ≤ Real.sqrt M0 := Real.sqrt_le_sqrt hPfrob
      have hsE : Real.sqrt (frobNormSq E) ≤ CE * |t| ^ 6 := by
        have := Real.sqrt_le_sqrt hEfrob
        rwa [Real.sqrt_sq (mul_nonneg hCE (pow_nonneg (abs_nonneg t) 6))] at this
      have hmul : Real.sqrt (frobNormSq P) * Real.sqrt (frobNormSq E) ≤
          Real.sqrt M0 * (CE * |t| ^ 6) :=
        mul_le_mul hsP hsE (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hEfrob_nn : 0 ≤ frobNormSq E := by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (E k i).re, sq_nonneg (E k i).im]
    rw [hsplit, hfrob_split]
    have hrew :
        frobNormSq P + 2 * frobInner P E + frobNormSq E - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5) =
        (frobNormSq P - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)) +
        (2 * frobInner P E + frobNormSq E) := by ring
    rw [hrew]
    have htri1 := abs_add_le
      (frobNormSq P - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5))
      (2 * frobInner P E + frobNormSq E)
    have htri2 := abs_add_le (2 * frobInner P E) (frobNormSq E)
    rw [abs_of_nonneg hEfrob_nn] at htri2
    have hp := hPoly5 t ht
    dsimp only [C_tot]
    linarith
  -- Cancel the odd `c5 * t ^ 5` term using evenness `f(-t) = f(t)`!
  refine ⟨C_tot, hC_tot, fun t ht => ?_⟩
  have hpos := hbound_odd t ht
  have hneg_ht : |-t| ≤ 1 := by rwa [abs_neg]
  have hneg := hbound_odd (-t) hneg_ht
  rw [frobNormSq_exp_sub_even X Y hX hY t, abs_neg] at hneg
  have havg :
      frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (t ^ 2 * frobNormSq (Y - X) -
          t ^ 4 / 12 * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)) =
      ((frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
          (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)) +
       (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
          (c2 * (-t) ^ 2 + c4 * (-t) ^ 4 + c5 * (-t) ^ 5))) / 2 := by
    dsimp only [c2, c4, c5]; ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
      (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5))
    (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
      (c2 * (-t) ^ 2 + c4 * (-t) ^ 4 + c5 * (-t) ^ 5))
  have ht6_eq : |t| ^ 6 = t ^ 6 := by
    have : |t| ^ 6 = (|t| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  rw [ht6_eq] at hpos hneg
  linarith

/-! ### 3. Exact Adjoint Trace Identity `Tr_𝔤(ad_X²) = -c_G |X|²` (§4 Haar Jacobian) -/

/-- Explicit tangent-frame version of `adjoint_trace_sq_eq`: for ANY orthonormal real Lie-algebra
basis `T` of `M` carrying the full `IsSimpleNonAbelianModel` tangent-membership and spanning
predicates (`exp(t T_a) ∈ range(ρ)` and every skew-Hermitian `X` with `exp(t X) ∈ range(ρ)` lies
in `span ℝ (range T)`), we have
`∑_a frobInner (T a) (matAd X (matAd X (T a))) = -M.cG · frobNormSq X` for every `X ∈ 𝔤`. -/
public theorem adjoint_trace_sq_of_basis (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) :
    ∀ X ∈ Submodule.span ℝ (Set.range T),
      ∑ a : Fin M.dim, frobInner (T a) (matAd X (matAd X (T a))) = -M.cG * frobNormSq X := by
  rcases adjoint_casimir_general M hM with ⟨T', hskew', horth', hspan', hcas'⟩
  -- Both `T` and `T'` span the exact same real Lie algebra `𝔤`.
  have hT_in_T' : ∀ a : Fin M.dim, T a ∈ Submodule.span ℝ (Set.range T') :=
    fun a => hspan' (T a) (hskew a) (hexp a)
  have hle : Submodule.span ℝ (Set.range T) ≤ Submodule.span ℝ (Set.range T') := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact hT_in_T' a
  have hskew_g : ∀ X ∈ Submodule.span ℝ (Set.range T), Xᴴ = -X := by
    intro X hX
    refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩; exact hskew a
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  have hclosed_g : ∀ X ∈ Submodule.span ℝ (Set.range T), ∀ Y ∈ Submodule.span ℝ (Set.range T),
      matAd X Y ∈ Submodule.span ℝ (Set.range T) := by
    intro X hX
    refine Submodule.span_induction
      (p := fun A _ => ∀ Y ∈ Submodule.span ℝ (Set.range T), matAd A Y ∈ Submodule.span ℝ (Set.range T))
      ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩ Y hY
      refine Submodule.span_induction
        (p := fun B _ => matAd (T a) B ∈ Submodule.span ℝ (Set.range T)) ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨b, rfl⟩; exact hclosed a b
      · unfold matAd; simp
      · intro x y _ _ hx hy
        have : matAd (T a) (x + y) = matAd (T a) x + matAd (T a) y := by
          unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel
        rw [this]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        have : matAd (T a) (r • x) = r • matAd (T a) x := by
          change matAd (T a) ((r : ℂ) • x) = (r : ℂ) • matAd (T a) x
          unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        rw [this]; exact Submodule.smul_mem _ r hx
    · intro Y _; unfold matAd; simp
    · intro x y _ _ hx hy Y hY
      have : matAd (x + y) Y = matAd x Y + matAd y Y := by
        unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel
      rw [this]; exact Submodule.add_mem _ (hx Y hY) (hy Y hY)
    · intro r x _ hx Y hY
      have : matAd (r • x) Y = r • matAd x Y := by
        change matAd ((r : ℂ) • x) Y = (r : ℂ) • matAd x Y
        unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [this]; exact Submodule.smul_mem _ r (hx Y hY)
  have hT'_in_T : ∀ b : Fin M.dim, T' b ∈ Submodule.span ℝ (Set.range T) := by
    -- `T` and `T'` are both orthonormal families of cardinality `M.dim` with `span T ≤ span T'`,
    -- hence `span T = span T'` by finite-dimensional linear independence / cardinality.
    have hexpand_T' : ∀ Y ∈ Submodule.span ℝ (Set.range T'),
        Y = ∑ b : Fin M.dim, (frobInner (T' b) Y : ℂ) • T' b := by
      intro Y hY
      refine Submodule.span_induction
        (p := fun Z _ => Z = ∑ b : Fin M.dim, (frobInner (T' b) Z : ℂ) • T' b) ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨c, rfl⟩
        rw [Finset.sum_eq_single c]
        · rw [horth' c c]; simp
        · intro b _ hbc; rw [horth' b c]; simp [hbc]
        · intro hc; exact (hc (Finset.mem_univ c)).elim
      · simp [frobInner]
      · intro x y _ _ hx hy
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [frobInner_add_right_ec, Complex.ofReal_add, add_smul]
      · intro r x _ hx
        have hrx : r • x = (r : ℂ) • x := rfl
        rw [hrx]
        conv_lhs => rw [hx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [frobInner_smul_right_ec, Complex.ofReal_mul, mul_smul]
    have hli_T : LinearIndependent ℝ T := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have h0 : frobInner (T a) (∑ i : Fin M.dim, (c i : ℂ) • T i) = 0 := by
        have hc' : (∑ i : Fin M.dim, (c i : ℂ) • T i) = 0 := hc
        rw [hc']; unfold frobInner; simp
      have hsum : frobInner (T a) (∑ i : Fin M.dim, (c i : ℂ) • T i) = c a := by
        have hlin : ∀ (s : Finset (Fin M.dim)),
            frobInner (T a) (∑ i ∈ s, (c i : ℂ) • T i) = ∑ i ∈ s, c i * frobInner (T a) (T i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => unfold frobInner; simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, frobInner_add_right_ec, frobInner_smul_right_ec, ih,
              Finset.sum_insert hx]
        rw [hlin, Finset.sum_eq_single a]
        · rw [horth a a]; simp
        · intro i _ hia; rw [horth a i]; simp [Ne.symm hia]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      linarith
    have hli_T' : LinearIndependent ℝ T' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc a
      have h0 : frobInner (T' a) (∑ i : Fin M.dim, (c i : ℂ) • T' i) = 0 := by
        have hc' : (∑ i : Fin M.dim, (c i : ℂ) • T' i) = 0 := hc
        rw [hc']; unfold frobInner; simp
      have hsum : frobInner (T' a) (∑ i : Fin M.dim, (c i : ℂ) • T' i) = c a := by
        have hlin : ∀ (s : Finset (Fin M.dim)),
            frobInner (T' a) (∑ i ∈ s, (c i : ℂ) • T' i) =
              ∑ i ∈ s, c i * frobInner (T' a) (T' i) := by
          intro s
          induction s using Finset.induction_on with
          | empty => unfold frobInner; simp
          | insert x s hx ih =>
            rw [Finset.sum_insert hx, frobInner_add_right_ec, frobInner_smul_right_ec, ih,
              Finset.sum_insert hx]
        rw [hlin, Finset.sum_eq_single a]
        · rw [horth' a a]; simp
        · intro i _ hia; rw [horth' a i]; simp [Ne.symm hia]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      linarith
    have hfin_T : Module.finrank ℝ (Submodule.span ℝ (Set.range T)) = M.dim := by
      rw [finrank_span_eq_card hli_T, Fintype.card_fin]
    have hfin_T' : Module.finrank ℝ (Submodule.span ℝ (Set.range T')) = M.dim := by
      rw [finrank_span_eq_card hli_T', Fintype.card_fin]
    have heq_span : Submodule.span ℝ (Set.range T) = Submodule.span ℝ (Set.range T') :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_T, hfin_T'])
    intro b
    rw [heq_span]
    exact Submodule.subset_span ⟨b, rfl⟩
  -- Helper: Parseval identity for any orthonormal basis spanning `Y`.
  have hparseval : ∀ (U : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ a b, frobInner (U a) (U b) = if a = b then 1 else 0) →
      ∀ Y ∈ Submodule.span ℝ (Set.range U),
        frobNormSq Y = ∑ a : Fin M.dim, frobInner (U a) Y ^ 2 := by
    intro U hU Y hY
    have hexpU : Y = ∑ a : Fin M.dim, (frobInner (U a) Y : ℂ) • U a := by
      refine Submodule.span_induction
        (p := fun Z _ => Z = ∑ a : Fin M.dim, (frobInner (U a) Z : ℂ) • U a) ?_ ?_ ?_ ?_ hY
      · rintro _ ⟨b, rfl⟩
        rw [Finset.sum_eq_single b]
        · rw [hU b b]; simp
        · intro a _ hab; rw [hU a b]; simp [hab]
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      · simp [frobInner]
      · intro x y _ _ hx hy
        conv_lhs => rw [hx, hy]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [frobInner_add_right_ec, Complex.ofReal_add, add_smul]
      · intro r x _ hx
        have hrx : r • x = (r : ℂ) • x := rfl
        rw [hrx]
        conv_lhs => rw [hx]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [frobInner_smul_right_ec, Complex.ofReal_mul, mul_smul]
    have hsum_left : ∀ (s : Finset (Fin M.dim)) (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner (∑ i ∈ s, f i) B = ∑ i ∈ s, frobInner (f i) B := by
      intro s f B
      induction s using Finset.induction_on with
      | empty => unfold frobInner; simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, frobInner_add_left_ec, ih, Finset.sum_insert hx]
    unfold frobNormSq
    conv_lhs => arg 1; rw [hexpU]
    rw [hsum_left]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [frobInner_smul_left_ec, sq]
  have hskew_ad : ∀ (A X B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), Xᴴ = -X →
      frobInner A (matAd X B) = -frobInner (matAd X A) B := by
    intro A X B hX
    unfold frobInner matAd
    have h1 : (X * A - A * X)ᴴ * B = (X * Aᴴ - Aᴴ * X) * B := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX,
        Matrix.mul_neg, Matrix.neg_mul]
      abel_nf
    have htr : (Aᴴ * (X * B - B * X)).trace = -((X * Aᴴ - Aᴴ * X) * B).trace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
      have ht1 : (Aᴴ * (X * B)).trace = (Aᴴ * X * B).trace := by rw [Matrix.mul_assoc]
      have ht2 : (Aᴴ * (B * X)).trace = (X * Aᴴ * B).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᴴ * B) X, ← Matrix.mul_assoc]
      rw [ht1, ht2]; ring
    rw [h1, htr, Complex.neg_re]
  -- Now prove the trace identity for every `X ∈ span ℝ (range T)`.
  intro X hX
  have hXskew : Xᴴ = -X := hskew_g X hX
  have hX' : X ∈ Submodule.span ℝ (Set.range T') := hle hX
  have hterm : ∀ a : Fin M.dim,
      frobInner (T a) (matAd X (matAd X (T a))) = -frobNormSq (matAd X (T a)) := by
    intro a
    rw [hskew_ad (T a) X (matAd X (T a)) hXskew]
    rfl
  simp_rw [hterm]
  rw [Finset.sum_neg_distrib]
  have hbasis_inv :
      ∑ a : Fin M.dim, frobNormSq (matAd X (T a)) =
        ∑ b : Fin M.dim, frobNormSq (matAd X (T' b)) := by
    calc ∑ a : Fin M.dim, frobNormSq (matAd X (T a))
        = ∑ a : Fin M.dim, ∑ b : Fin M.dim, frobInner (T' b) (matAd X (T a)) ^ 2 := by
          refine Finset.sum_congr rfl fun a _ =>
            hparseval T' horth' (matAd X (T a))
              (hle (hclosed_g X hX (T a) (Submodule.subset_span ⟨a, rfl⟩)))
      _ = ∑ b : Fin M.dim, ∑ a : Fin M.dim, frobInner (T' b) (matAd X (T a)) ^ 2 :=
          Finset.sum_comm
      _ = ∑ b : Fin M.dim, ∑ a : Fin M.dim, frobInner (T a) (matAd X (T' b)) ^ 2 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          rw [hskew_ad (T' b) X (T a) hXskew, frobInner_comm_ec (matAd X (T' b)) (T a), neg_sq]
      _ = ∑ b : Fin M.dim, frobNormSq (matAd X (T' b)) := by
          refine Finset.sum_congr rfl fun b _ =>
            (hparseval T horth (matAd X (T' b)) (hclosed_g X hX (T' b) (hT'_in_T b))).symm
  rw [hbasis_inv, hcas' X hX']
  ring

/-- Exact Section 4 adjoint trace identity `∑_a ⟨T_a, ad_X²(T_a)⟩ = -M.cG · ‖X‖_HS²`
for every `X ∈ 𝔤` of an eligible `IsSimpleNonAbelianModel M` (`§4`, Lemma 4.1 Haar Jacobian). -/
public theorem adjoint_trace_sq_eq (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, (T a)ᴴ = -T a) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X ∈ Submodule.span ℝ (Set.range T),
        ∑ a : Fin M.dim, frobInner (T a) (matAd X (matAd X (T a))) = -M.cG * frobNormSq X) := by
  rcases hM.has_orthonormal_lie_basis with ⟨T, hskew, horth, hexp, hspan, hclosed, _, _⟩
  exact ⟨T, hskew, horth, adjoint_trace_sq_of_basis M hM T hskew horth hexp hspan hclosed⟩

/-! ### 4. Section 4 Algebraic Haar Jacobian Expansion `det((1 - exp(-t ad_X))/(t ad_X))` -/

/-- Matrix of the adjoint operator `ad_X : 𝔤 → 𝔤` in an orthonormal real Lie-algebra frame `T`:
`(adBasisMat T X) a b = ⟨T_a, [X, T_b]⟩_HS`. -/
noncomputable def adBasisMat {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  fun a b => frobInner (T a) (matAd X (T b))

/-- Power series of the differential of exponential `(1 - exp(-t A)) / (t A)` on real matrices:
`dexpSeries d A t = ∑_{k=0}^∞ ((-t)^k / (k+1)!) • A^k`. -/
noncomputable def dexpSeries (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  ∑' k : ℕ, ((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k

/-- Differential-of-exponential operator on the tangent Lie algebra `𝔤` in frame `T`. -/
noncomputable def dexpBasisMat {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ) : Matrix (Fin M.dim) (Fin M.dim) ℝ :=
  dexpSeries M.dim (adBasisMat T X) t

/-- Degree-3 Taylor polynomial of `dexpSeries d A t`. -/
noncomputable def dexpPoly3 (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ) +
  (-(t / 2 : ℝ)) • A +
  (t ^ 2 / 6 : ℝ) • A ^ 2 +
  (-(t ^ 3 / 24 : ℝ)) • A ^ 3

private lemma dexpSeries_summable (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
    Summable (fun k : ℕ => ((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have : CompleteSpace (Matrix (Fin d) (Fin d) ℝ) := FiniteDimensional.complete ℝ _
  have hnorm_summ : Summable (fun k : ℕ => (|t| * ‖A‖) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (|t| * ‖A‖)
  refine Summable.of_norm_bounded (g := fun k : ℕ => (|t| * ‖A‖) ^ k / (k.factorial : ℝ))
    hnorm_summ fun k => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
    abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + 1) : (0 : ℝ) < ((k + 1).factorial : ℝ))]
  have hpow : ‖A ^ k‖ ≤ ‖A‖ ^ k := by
    cases k with
    | zero =>
      simp only [pow_zero]
      by_cases hd : d = 0
      · subst hd; simp [Matrix.linfty_opNorm_def]
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
        rw [Matrix.linfty_opNorm_def]
        have h1 : ∀ r : Fin d, (∑ c : Fin d, ‖(1 : Matrix (Fin d) (Fin d) ℝ) r c‖₊) = 1 := by
          intro r
          rw [Finset.sum_eq_single r]
          · simp
          · intro c _ hcr; simp [Ne.symm hcr]
          · intro hr; exact (hr (Finset.mem_univ r)).elim
        simp [h1]
    | succ m => exact norm_pow_le' A (Nat.succ_pos m)
  have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hdiv : |t| ^ k / ((k + 1).factorial : ℝ) ≤ |t| ^ k / (k.factorial : ℝ) :=
    div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) k) hfac_pos hfac
  calc |t| ^ k / ((k + 1).factorial : ℝ) * ‖A ^ k‖
      ≤ |t| ^ k / (k.factorial : ℝ) * ‖A‖ ^ k :=
        mul_le_mul hdiv hpow (norm_nonneg _) (div_nonneg (pow_nonneg (abs_nonneg t) k) hfac_pos.le)
    _ = (|t| * ‖A‖) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring

/-- Exact multiplication identity `(t • A) * dexpSeries d A t = 1 - exp((-t) • A)`. -/
public theorem dexpSeries_mul_identity (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
    letI := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
    (t • A) * dexpSeries d A t = 1 - NormedSpace.exp ((-t) • A) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have hsumm_d : Summable (fun k : ℕ => ((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) :=
    dexpSeries_summable d A t
  have hsumm_e : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) • ((-t) • A) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℝ) ((-t) • A)
  have hmul : HasSum (fun k : ℕ => (t • A) * (((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k))
      ((t • A) * dexpSeries d A t) := by
    unfold dexpSeries
    let φ : Matrix (Fin d) (Fin d) ℝ →+ Matrix (Fin d) (Fin d) ℝ :=
      { toFun := fun M => (t • A) * M
        map_zero' := Matrix.mul_zero _
        map_add' := fun M₁ M₂ => Matrix.mul_add _ M₁ M₂ }
    exact hsumm_d.hasSum.map φ (continuous_const.mul continuous_id)
  have hexp_split := hsumm_e.sum_add_tsum_nat_add 1
  have hexp_eq : NormedSpace.exp ((-t) • A) =
      1 + ∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • ((-t) • A) ^ (k + 1) := by
    rw [congrFun (NormedSpace.exp_eq_tsum ℝ (𝔸 := Matrix (Fin d) (Fin d) ℝ)) ((-t) • A),
      ← hexp_split]
    simp
  have hsub : 1 - NormedSpace.exp ((-t) • A) =
      -(∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • ((-t) • A) ^ (k + 1)) := by
    rw [hexp_eq]; abel
  have hneg : HasSum (fun k : ℕ => -((((k + 1).factorial : ℝ)⁻¹) • ((-t) • A) ^ (k + 1)))
      (1 - NormedSpace.exp ((-t) • A)) := by
    rw [hsub]
    exact (hsumm_e.comp_injective (add_left_injective 1)).hasSum.neg
  have hterm : ∀ k : ℕ,
      (t • A) * (((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) =
        -((((k + 1).factorial : ℝ)⁻¹) • ((-t) • A) ^ (k + 1)) := by
    intro k
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_succ', smul_pow, smul_smul, ← neg_smul]
    congr 1
    rw [pow_succ']
    ring
  simp_rw [hterm] at hmul
  exact hmul.unique hneg

private lemma dexpSeries_sub_poly3_bound (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      ‖dexpSeries d A t - dexpPoly3 d A t‖ ≤ C * |t| ^ 4 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  refine ⟨Real.exp ‖A‖ * ‖A‖ ^ 4, by positivity, fun t ht => ?_⟩
  have hsumm := dexpSeries_summable d A t
  have hsplit := hsumm.sum_add_tsum_nat_add 4
  have hpoly : ∑ i ∈ Finset.range 4, ((-t) ^ i / ((i + 1).factorial : ℝ)) • A ^ i =
      dexpPoly3 d A t := by
    ext i j
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, dexpPoly3, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  unfold dexpSeries
  rw [← hsplit, hpoly, add_sub_cancel_left]
  have htail_le :
      ‖∑' k : ℕ, ((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ ≤
        ∑' k : ℕ, ‖((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 4)).norm
  have hterm_le : ∀ k : ℕ,
      ‖((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ ≤
        (‖A‖ ^ k / (k.factorial : ℝ)) * (‖A‖ ^ 4 * |t| ^ 4) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
      abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + 5) : (0 : ℝ) < ((k + 5).factorial : ℝ))]
    have hpow : ‖A ^ (k + 4)‖ ≤ ‖A‖ ^ (k + 4) := norm_pow_le' A (by omega)
    have ht_pow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have hfac : (k.factorial : ℝ) ≤ ((k + 5).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hdiv : |t| ^ (k + 4) / ((k + 5).factorial : ℝ) ≤ |t| ^ 4 / (k.factorial : ℝ) := by
      have ht4 : |t| ^ (k + 4) ≤ |t| ^ 4 := by
        rw [pow_add]
        have := mul_le_mul_of_nonneg_right ht_pow (pow_nonneg (abs_nonneg t) 4)
        linarith
      exact (div_le_div_of_nonneg_right ht4 (by positivity)).trans
        (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) 4) hfac_pos hfac)
    calc |t| ^ (k + 4) / ((k + 5).factorial : ℝ) * ‖A ^ (k + 4)‖
        ≤ |t| ^ 4 / (k.factorial : ℝ) * ‖A‖ ^ (k + 4) :=
          mul_le_mul hdiv hpow (norm_nonneg _)
            (div_nonneg (pow_nonneg (abs_nonneg t) 4) hfac_pos.le)
      _ = (‖A‖ ^ k / (k.factorial : ℝ)) * (‖A‖ ^ 4 * |t| ^ 4) := by
          rw [pow_add]; ring
  have hsumm_exp : Summable (fun k : ℕ => (‖A‖ ^ k / (k.factorial : ℝ)) * (‖A‖ ^ 4 * |t| ^ 4)) :=
    (Real.summable_pow_div_factorial ‖A‖).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 4)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, ‖A‖ ^ x / (x.factorial : ℝ)) = Real.exp ‖A‖ := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖A‖).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  have hrew : Real.exp ‖A‖ * (‖A‖ ^ 4 * |t| ^ 4) = Real.exp ‖A‖ * ‖A‖ ^ 4 * |t| ^ 4 := by ring
  linarith

private lemma dexpSeries_transpose_neg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ = -A) (t : ℝ) :
    (dexpSeries d A (-t))ᵀ = dexpSeries d A t := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  have hsumm1 := dexpSeries_summable d A (-t)
  have hsumm2 := dexpSeries_summable d A t
  have heval_cont : ∀ i j : Fin d, Continuous (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) := by
    intro i j
    refine Metric.continuous_iff.mpr fun M ε hε => ⟨ε, hε, fun M' hM' => ?_⟩
    rw [dist_eq_norm] at hM' ⊢
    have hle : ‖(M' - M) i j‖ ≤ ‖M' - M‖ := by
      have h1 : ‖(M' - M) i j‖ ≤ ∑ c : Fin d, ‖(M' - M) i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ c : Fin d, ‖(M' - M) i c‖ ≤ ‖M' - M‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin d, ‖(M' - M) i c‖₊) ≤
            Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖(M' - M) r c‖₊) :=
          Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖(M' - M) r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      linarith
    simpa [Matrix.sub_apply] using lt_of_le_of_lt hle hM'
  ext i j
  have h1 : HasSum (fun k : ℕ => (((-(-t)) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) j i)
      ((dexpSeries d A (-t)) j i) := by
    unfold dexpSeries
    let φ : Matrix (Fin d) (Fin d) ℝ →+ ℝ :=
      { toFun := fun M => M j i
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact hsumm1.hasSum.map φ (heval_cont j i)
  have h2 : HasSum (fun k : ℕ => (((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) i j)
      ((dexpSeries d A t) i j) := by
    unfold dexpSeries
    let ψ : Matrix (Fin d) (Fin d) ℝ →+ ℝ :=
      { toFun := fun M => M i j
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact hsumm2.hasSum.map ψ (heval_cont i j)
  have hterm : ∀ k : ℕ,
      ((((-(-t)) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) j i) =
      ((((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k) i j) := by
    intro k
    have hpowT : (A ^ k)ᵀ = (-1 : ℝ) ^ k • A ^ k := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Matrix.transpose_mul, ih, hA, Matrix.neg_mul, Matrix.mul_smul,
          ← neg_smul, pow_succ' (-1 : ℝ) m, neg_one_mul, ← pow_succ', pow_succ]
    have hsm : (((-(-t)) ^ k / ((k + 1).factorial : ℝ)) • A ^ k)ᵀ =
        ((-t) ^ k / ((k + 1).factorial : ℝ)) • A ^ k := by
      rw [Matrix.transpose_smul, hpowT, smul_smul]
      congr 1
      rw [neg_neg]
      have : (-t) ^ k = t ^ k * (-1 : ℝ) ^ k := by rw [← mul_pow]; ring_nf
      rw [this]; ring
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsm i) j
  simp_rw [hterm] at h1
  simpa [Matrix.transpose_apply] using h1.unique h2

/-- Evenness of `t ↦ det (dexpSeries d A t)` for every skew-symmetric real matrix `Aᵀ = -A`. -/
public lemma dexpSeries_det_even {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ = -A) (t : ℝ) :
    (dexpSeries d A (-t)).det = (dexpSeries d A t).det := by
  rw [← Matrix.det_transpose, dexpSeries_transpose_neg A hA t]

private lemma finset_prod_sub_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (R ε : ℝ)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (ha : ∀ i ∈ s, |a i| ≤ R) (hb : ∀ i ∈ s, |b i| ≤ R)
    (hab : ∀ i ∈ s, |a i - b i| ≤ ε) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ (s.card : ℝ) * R ^ s.card * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, a i + b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpa : |∏ i ∈ s, a i| ≤ R ^ s.card := by
      rw [Finset.abs_prod]
      have hgen : ∀ (t : Finset ι), (∀ i ∈ t, |a i| ≤ R) → ∏ i ∈ t, |a i| ≤ R ^ t.card := by
        intro t ht
        induction t using Finset.induction_on with
        | empty => simp
        | insert y t hy iht =>
          rw [Finset.prod_insert hy, Finset.card_insert_of_notMem hy, pow_succ']
          exact mul_le_mul (ht y (Finset.mem_insert_self y t))
            (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))
            (Finset.prod_nonneg fun i _ => abs_nonneg _) (by linarith)
      exact hgen s (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hrec := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hab i (Finset.mem_insert_of_mem hi))
    have hax := hab x (Finset.mem_insert_self x s)
    have hbx := hb x (Finset.mem_insert_self x s)
    have h1 : |(a x - b x) * ∏ i ∈ s, a i| ≤ ε * R ^ s.card := by
      rw [abs_mul]
      exact mul_le_mul hax hpa (abs_nonneg _) hε
    have h2 : |b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)| ≤ R * ((s.card : ℝ) * R ^ s.card * ε) := by
      rw [abs_mul]
      exact mul_le_mul hbx hrec (abs_nonneg _) (by linarith)
    have hRpow : R ^ s.card ≤ R ^ (s.card + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ R) s.card]
    have htri := abs_add_le ((a x - b x) * ∏ i ∈ s, a i) (b x * (∏ i ∈ s, a i - ∏ i ∈ s, b i))
    push_cast
    have hrew : R * ((s.card : ℝ) * R ^ s.card * ε) = (s.card : ℝ) * R ^ (s.card + 1) * ε := by
      rw [pow_succ]; ring
    nlinarith [mul_le_mul_of_nonneg_right hRpow hε]

private lemma det_sub_bound {d : ℕ} (M P : Matrix (Fin d) (Fin d) ℝ) (R ε : ℝ)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hM : ∀ i j, |M i j| ≤ R) (hP : ∀ i j, |P i j| ≤ R)
    (hMP : ∀ i j, |M i j - P i j| ≤ ε) :
    |M.det - P.det| ≤ (d.factorial : ℝ) * (d : ℝ) * R ^ d * ε := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have h1 : |∑ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i -
       Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i)| ≤
      ∑ σ : Equiv.Perm (Fin d),
        |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i -
         Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      |Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i -
       Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i| ≤ (d : ℝ) * R ^ d * ε := by
    intro σ
    rw [← smul_sub, Units.smul_def, zsmul_eq_mul, abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    simpa [Fintype.card_fin] using
      finset_prod_sub_bound (Finset.univ : Finset (Fin d))
        (fun i => M (σ i) i) (fun i => P (σ i) i) R ε hR hε
        (fun i _ => hM (σ i) i) (fun i _ => hP (σ i) i) (fun i _ => hMP (σ i) i)
  calc |∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ • ∏ i : Fin d, M (σ i) i -
         Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i)|
      ≤ ∑ _σ : Equiv.Perm (Fin d), (d : ℝ) * R ^ d * ε :=
        h1.trans (Finset.sum_le_sum fun σ _ => hterm σ)
    _ = (d.factorial : ℝ) * (d : ℝ) * R ^ d * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma poly_eval_sub_deg3_bound (q : Polynomial ℝ) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      |q.eval t - (q.coeff 0 + q.coeff 1 * t + q.coeff 2 * t ^ 2 + q.coeff 3 * t ^ 3)| ≤
        C * |t| ^ 4 := by
  let N := max 4 (q.natDegree + 1)
  refine ⟨∑ k ∈ Finset.Ico 4 N, |q.coeff k|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  have hsum : q.eval t = ∑ k ∈ Finset.range N, q.coeff k * t ^ k := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
  have hsplit : ∑ k ∈ Finset.range N, q.coeff k * t ^ k =
      (∑ k ∈ Finset.range 4, q.coeff k * t ^ k) + ∑ k ∈ Finset.Ico 4 N, q.coeff k * t ^ k :=
    (Finset.sum_range_add_sum_Ico (fun k => q.coeff k * t ^ k) (le_max_left 4 _)).symm
  have hr4 : ∑ k ∈ Finset.range 4, q.coeff k * t ^ k =
      q.coeff 0 + q.coeff 1 * t + q.coeff 2 * t ^ 2 + q.coeff 3 * t ^ 3 := by
    simp [Finset.sum_range_succ]
  rw [hsum, hsplit, hr4, add_sub_cancel_left]
  calc |∑ k ∈ Finset.Ico 4 N, q.coeff k * t ^ k|
      ≤ ∑ k ∈ Finset.Ico 4 N, |q.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.Ico 4 N, |q.coeff k| * |t| ^ 4 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul, abs_pow]
        have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
        have hpow : |t| ^ k ≤ |t| ^ 4 := by
          have h1 : |t| ^ (k - 4) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
          have hsp : |t| ^ k = |t| ^ 4 * |t| ^ (k - 4) := by
            rw [← pow_add, Nat.add_sub_of_le hk4]
          rw [hsp]
          nlinarith [pow_nonneg (abs_nonneg t) 4]
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = (∑ k ∈ Finset.Ico 4 N, |q.coeff k|) * |t| ^ 4 := by rw [Finset.sum_mul]

private lemma prod_coeff_zero_of_dvd_X {ι : Type*} (s S : Finset ι) (hSs : S ⊆ s)
    (p : ι → Polynomial ℝ) (hp : ∀ i ∈ S, (p i).coeff 0 = 0) :
    ∀ k < S.card, (∏ i ∈ s, p i).coeff k = 0 := by
  classical
  have hdvd : Polynomial.X ^ S.card ∣ ∏ i ∈ s, p i := by
    have h1 : Polynomial.X ^ S.card ∣ ∏ i ∈ S, p i := by
      have : Polynomial.X ^ S.card = ∏ _i ∈ S, (Polynomial.X : Polynomial ℝ) := by
        rw [Finset.prod_const]
      rw [this]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i hi => Polynomial.X_dvd_iff.mpr (hp i hi)
    exact h1.trans (Finset.prod_dvd_prod_of_subset S s p hSs)
  exact Polynomial.X_pow_dvd_iff.mp hdvd

private lemma prod_coeff_deg2_diag {ι : Type*} (s : Finset ι) (p : ι → Polynomial ℝ)
    (h0 : ∀ i ∈ s, (p i).coeff 0 = 1) (h1 : ∀ i ∈ s, (p i).coeff 1 = 0) :
    (∏ i ∈ s, p i).coeff 0 = 1 ∧
    (∏ i ∈ s, p i).coeff 1 = 0 ∧
    (∏ i ∈ s, p i).coeff 2 = ∑ i ∈ s, (p i).coeff 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | insert x s hx ih =>
    obtain ⟨ih0, ih1, ih2⟩ := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hx0 := h0 x (Finset.mem_insert_self x s)
    have hx1 := h1 x (Finset.mem_insert_self x s)
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    refine ⟨?_, ?_, ?_⟩
    · rw [Polynomial.mul_coeff_zero, hx0, ih0, one_mul]
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hx0, hx1, ih0, ih1]
    · rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hx0, hx1, ih0, ih1, ih2]
      ring

/-- General algebraic determinant expansion for any skew-symmetric real matrix `Aᵀ = -A`:
`det (dexpSeries d A t) = 1 + (1 / 24) * t² * Tr(A²) + O(t⁴)` for all `|t| ≤ 1`. -/
public theorem dexpSeries_det_fourth_order {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : Aᵀ = -A) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      |(dexpSeries d A t).det - (1 + (1 / 24 : ℝ) * t ^ 2 * (A ^ 2).trace)| ≤ C * t ^ 4 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have hAdiag : ∀ i : Fin d, A i i = 0 := by
    intro i
    have h := congrFun (congrFun hA i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    linarith
  let B₁ : Matrix (Fin d) (Fin d) ℝ := (-(1 / 2 : ℝ)) • A
  let B₂ : Matrix (Fin d) (Fin d) ℝ := (1 / 6 : ℝ) • A ^ 2
  let B₃ : Matrix (Fin d) (Fin d) ℝ := (-(1 / 24 : ℝ)) • A ^ 3
  have hB1_diag : ∀ i : Fin d, B₁ i i = 0 := by
    intro i; simp [B₁, hAdiag i]
  let Pmat : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
    fun i j =>
      Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℝ) i j) +
      Polynomial.C (B₁ i j) * Polynomial.X +
      Polynomial.C (B₂ i j) * Polynomial.X ^ 2 +
      Polynomial.C (B₃ i j) * Polynomial.X ^ 3
  let q : Polynomial ℝ := Pmat.det
  have hq_eval : ∀ t : ℝ, q.eval t = (dexpPoly3 d A t).det := by
    intro t
    have hev : Pmat.map (Polynomial.evalRingHom t) = dexpPoly3 d A t := by
      ext i j
      change Polynomial.eval t (Pmat i j) = (dexpPoly3 d A t) i j
      simp [Pmat, dexpPoly3, B₁, B₂, B₃]
      ring
    rw [← hev]
    exact (Polynomial.evalRingHom t).map_det Pmat
  -- Coefficients of `Pmat i j`
  have hP_c0 : ∀ i j : Fin d, (Pmat i j).coeff 0 = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
    intro i j
    simp [Pmat, Polynomial.coeff_X, Polynomial.coeff_X_pow]
  have hP_c1 : ∀ i j : Fin d, (Pmat i j).coeff 1 = B₁ i j := by
    intro i j
    simp [Pmat]
  have hP_c2 : ∀ i j : Fin d, (Pmat i j).coeff 2 = B₂ i j := by
    intro i j
    simp [Pmat]
  -- Support of a permutation `σ`
  let supp : Equiv.Perm (Fin d) → Finset (Fin d) :=
    fun σ => Finset.univ.filter (fun i => σ i ≠ i)
  have hsupp_zero_iff : ∀ σ : Equiv.Perm (Fin d), supp σ = ∅ ↔ σ = 1 := by
    intro σ
    constructor
    · intro h
      refine Equiv.ext fun i => ?_
      change σ i = i
      by_contra hne
      have : i ∈ supp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [h] at this
      exact Finset.notMem_empty i this
    · rintro rfl
      ext i; simp [supp]
  have hsupp_ne_one : ∀ σ : Equiv.Perm (Fin d), (supp σ).card ≠ 1 := by
    intro σ h1
    rcases Finset.card_eq_one.mp h1 with ⟨i, hi⟩
    have hi_mem : i ∈ supp σ := by rw [hi]; exact Finset.mem_singleton_self i
    have hne : σ i ≠ i := (Finset.mem_filter.mp hi_mem).2
    have hsi_ne : σ (σ i) ≠ σ i := fun h => hne (σ.injective h)
    have hsi_mem : σ i ∈ supp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi_ne⟩
    rw [hi, Finset.mem_singleton] at hsi_mem
    exact hne hsi_mem
  have hprod_vanish : ∀ (σ : Equiv.Perm (Fin d)) (k : ℕ), k < (supp σ).card →
      (∏ i : Fin d, Pmat (σ i) i).coeff k = 0 := by
    intro σ k hk
    refine prod_coeff_zero_of_dvd_X Finset.univ (supp σ) (Finset.subset_univ _)
      (fun i => Pmat (σ i) i) ?_ k hk
    intro i hi
    have hne : σ i ≠ i := (Finset.mem_filter.mp hi).2
    rw [hP_c0, Matrix.one_apply_ne hne]
  have hq_coeff_eq : ∀ k : ℕ,
      q.coeff k = ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin d, Pmat (σ i) i).coeff k := by
    intro k
    dsimp only [q]
    rw [Matrix.det_apply, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  -- Compute `q.coeff 0 = 1`
  have hq0 : q.coeff 0 = 1 := by
    rw [hq_coeff_eq 0, Finset.sum_eq_single (1 : Equiv.Perm (Fin d))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
      exact (prod_coeff_deg2_diag Finset.univ (fun i => Pmat i i)
        (fun i _ => by rw [hP_c0, Matrix.one_apply_eq])
        (fun i _ => by rw [hP_c1, hB1_diag])).1
    · intro σ _ hσ
      have hpos : 0 < (supp σ).card := by
        rw [Finset.card_pos, Finset.nonempty_iff_ne_empty]
        intro he
        exact hσ ((hsupp_zero_iff σ).mp he)
      rw [hprod_vanish σ 0 hpos, mul_zero]
    · intro h1; exact (h1 (Finset.mem_univ _)).elim
  -- Compute `q.coeff 2 = B₂.trace - (1/2) * (B₁ ^ 2).trace = (1/24) * (A ^ 2).trace`
  have hswap_coeff2 : ∀ (i j : Fin d), i ≠ j →
      (∏ k : Fin d, Pmat (Equiv.swap i j k) k).coeff 2 = B₁ j i * B₁ i j := by
    intro i j hij
    have hj_mem : j ∈ (Finset.univ : Finset (Fin d)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hsplit : (∏ k : Fin d, Pmat (Equiv.swap i j k) k) =
        Pmat j i * (Pmat i j * ∏ k ∈ ((Finset.univ : Finset (Fin d)).erase i).erase j, Pmat k k) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ hj_mem]
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
      congr 2
      refine Finset.prod_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    rw [hsplit]
    let R := ∏ k ∈ ((Finset.univ : Finset (Fin d)).erase i).erase j, Pmat k k
    have hR0 : R.coeff 0 = 1 :=
      (prod_coeff_deg2_diag _ (fun k => Pmat k k)
        (fun k _ => by rw [hP_c0, Matrix.one_apply_eq])
        (fun k _ => by rw [hP_c1, hB1_diag])).1
    have hji0 : (Pmat j i).coeff 0 = 0 := by rw [hP_c0, Matrix.one_apply_ne hij.symm]
    have hij0 : (Pmat i j).coeff 0 = 0 := by rw [hP_c0, Matrix.one_apply_ne hij]
    have hji1 : (Pmat j i).coeff 1 = B₁ j i := hP_c1 j i
    have hij1 : (Pmat i j).coeff 1 = B₁ i j := hP_c1 i j
    have hmul0 : (Pmat i j * R).coeff 0 = 0 := by
      rw [Polynomial.mul_coeff_zero, hij0, zero_mul]
    have hmul1 : (Pmat i j * R).coeff 1 = B₁ i j := by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp [Finset.sum_range_succ, hij0, hij1, hR0]
    change (Pmat j i * (Pmat i j * R)).coeff 2 = B₁ j i * B₁ i j
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, hji0, hji1, hmul0, hmul1]
  have hsupp2_iff : ∀ σ : Equiv.Perm (Fin d),
      (supp σ).card = 2 ↔ ∃ i j : Fin d, i ≠ j ∧ σ = Equiv.swap i j := by
    intro σ
    constructor
    · intro h2
      rcases Finset.card_eq_two.mp h2 with ⟨i, j, hij, hset⟩
      have hi_mem : i ∈ supp σ := by rw [hset]; simp
      have hj_mem : j ∈ supp σ := by rw [hset]; simp
      have hi : σ i ≠ i := (Finset.mem_filter.mp hi_mem).2
      have hj : σ j ≠ j := (Finset.mem_filter.mp hj_mem).2
      have hsi_mem : σ i ∈ supp σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hi (σ.injective h)⟩
      rw [hset] at hsi_mem
      have hsi : σ i = j := by
        rcases Finset.mem_insert.mp hsi_mem with h | h
        · exact (hi h).elim
        · exact Finset.mem_singleton.mp h
      have hsj_mem : σ j ∈ supp σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hj (σ.injective h)⟩
      rw [hset] at hsj_mem
      have hsj : σ j = i := by
        rcases Finset.mem_insert.mp hsj_mem with h | h
        · exact h
        · exact (hj (Finset.mem_singleton.mp h)).elim
      refine ⟨i, j, hij, ?_⟩
      refine Equiv.ext fun k => ?_
      change σ k = Equiv.swap i j k
      by_cases hki : k = i
      · subst hki; simp [hsi]
      · by_cases hkj : k = j
        · subst hkj; simp [hsj]
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
          by_contra hne
          have hk_mem : k ∈ supp σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          rw [hset] at hk_mem
          rcases Finset.mem_insert.mp hk_mem with h | h
          · exact hki h
          · exact hkj (Finset.mem_singleton.mp h)
    · rintro ⟨i, j, hij, rfl⟩
      have hset : supp (Equiv.swap i j) = {i, j} := by
        ext k
        simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hne
          by_contra h
          push Not at h
          exact hne (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
        · rintro (rfl | rfl)
          · simp [hij.symm]
          · simp [hij]
      rw [hset, Finset.card_pair hij]
  -- Sum over permutations with `(supp σ).card = 2` via 2-to-1 double counting over ordered pairs.
  let S2 : Finset (Equiv.Perm (Fin d)) := Finset.univ.filter (fun σ => (supp σ).card = 2)
  have hS2_sum : 2 * ∑ σ ∈ S2, (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin d, Pmat (σ i) i).coeff 2 =
      -(B₁ ^ 2).trace := by
    have hdouble :
        ∑ i : Fin d, ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, (-(B₁ j i * B₁ i j)) =
        ∑ σ ∈ S2, (2 : ℝ) * ((Equiv.Perm.sign σ : ℝ) * (∏ k : Fin d, Pmat (σ k) k).coeff 2) := by
      let P_off : Finset (Fin d × Fin d) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      have hlhs :
          ∑ i : Fin d, ∑ j ∈ (Finset.univ : Finset (Fin d)).erase i, (-(B₁ j i * B₁ i j)) =
          ∑ p ∈ P_off, (-(B₁ p.2 p.1 * B₁ p.1 p.2)) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j; simp [ne_comm]
      rw [hlhs]
      have hmaps : ∀ p ∈ P_off, Equiv.swap p.1 p.2 ∈ S2 := by
        intro p hp
        have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsupp2_iff _).mpr ⟨p.1, p.2, hne, rfl⟩⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun σ hσ => ?_
      have hcard2 : (supp σ).card = 2 := (Finset.mem_filter.mp hσ).2
      rcases (hsupp2_iff σ).mp hcard2 with ⟨i, j, hij, rfl⟩
      have hfib : P_off.filter (fun p => Equiv.swap p.1 p.2 = Equiv.swap i j) = {(i, j), (j, i)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, P_off, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hab, heq⟩
          have ha_supp : a ∈ supp (Equiv.swap i j) := by
            rw [← heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hab.symm]⟩
          have hb_supp : b ∈ supp (Equiv.swap i j) := by
            rw [← heq]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, by simp [hab]⟩
          have hsupp_ij : supp (Equiv.swap i j) = {i, j} := by
            ext k
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hne; by_contra h; push Not at h
              exact hne (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
            · rintro (rfl | rfl); simp [hij.symm]; simp [hij]
          rw [hsupp_ij, Finset.mem_insert, Finset.mem_singleton] at ha_supp hb_supp
          rcases ha_supp with rfl | rfl <;> rcases hb_supp with rfl | rfl
          · exact (hab rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hab rfl).elim
        · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
          · rw [ha, hb]; exact ⟨hij, rfl⟩
          · rw [ha, hb]; exact ⟨hij.symm, Equiv.swap_comm j i⟩
      rw [hfib, Finset.sum_pair (by intro h; exact hij (Prod.mk.inj h).1)]
      rw [Equiv.Perm.sign_swap hij, hswap_coeff2 i j hij]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring
    rw [← Finset.mul_sum] at hdouble
    rw [← hdouble]
    have htr : (B₁ ^ 2).trace = ∑ i : Fin d, ∑ j : Fin d, B₁ i j * B₁ j i := by
      rw [sq, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
    rw [htr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp [hB1_diag i, mul_comm]
  have hq2 : q.coeff 2 = (1 / 24 : ℝ) * (A ^ 2).trace := by
    rw [hq_coeff_eq 2]
    let f : Equiv.Perm (Fin d) → ℝ :=
      fun σ => (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin d, Pmat (σ i) i).coeff 2
    have hfilt : ∑ σ : Equiv.Perm (Fin d), f σ = f 1 + ∑ σ ∈ S2, f σ := by
      have hdisj : (1 : Equiv.Perm (Fin d)) ∉ S2 := by
        intro h1
        have hc : (supp 1).card = 2 := (Finset.mem_filter.mp h1).2
        have h0 : supp (1 : Equiv.Perm (Fin d)) = ∅ := (hsupp_zero_iff 1).mpr rfl
        rw [h0] at hc; norm_num at hc
      rw [← Finset.sum_insert hdisj]
      refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_).symm
      have hne1 : σ ≠ 1 := fun h => hnot (Finset.mem_insert.mpr (Or.inl h))
      have hne2 : (supp σ).card ≠ 2 := fun h =>
        hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, h⟩)))
      have hne0 : (supp σ).card ≠ 0 := fun h =>
        hne1 ((hsupp_zero_iff σ).mp (Finset.card_eq_zero.mp h))
      have hne1' := hsupp_ne_one σ
      have hgt : 2 < (supp σ).card := by omega
      dsimp only [f]
      rw [hprod_vanish σ 2 hgt, mul_zero]
    change ∑ σ : Equiv.Perm (Fin d), f σ = (1 / 24 : ℝ) * (A ^ 2).trace
    rw [hfilt]
    dsimp only [f]
    simp only [Equiv.Perm.coe_one, id_eq]
    have hdiag2 : (∏ i : Fin d, Pmat i i).coeff 2 = B₂.trace := by
      have hd := (prod_coeff_deg2_diag Finset.univ (fun i => Pmat i i)
        (fun i _ => by rw [hP_c0, Matrix.one_apply_eq])
        (fun i _ => by rw [hP_c1, hB1_diag])).2.2
      rw [hd]
      exact Finset.sum_congr rfl fun i _ => hP_c2 i i
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, hdiag2]
    have hB2_tr : B₂.trace = (1 / 6 : ℝ) * (A ^ 2).trace := by
      simp [B₂, Matrix.trace_smul]
    have hB1sq_tr : (B₁ ^ 2).trace = (1 / 4 : ℝ) * (A ^ 2).trace := by
      have : B₁ ^ 2 = (1 / 4 : ℝ) • A ^ 2 := by
        dsimp only [B₁]; rw [smul_pow]; norm_num
      rw [this, Matrix.trace_smul]; rfl
    linarith
  -- Combine polynomial tail, determinant Lipschitz bound, and evenness!
  rcases poly_eval_sub_deg3_bound q with ⟨Cq, hCq, hq_tail⟩
  rcases dexpSeries_sub_poly3_bound d A with ⟨Cd, hCd, hd_tail⟩
  let R : ℝ := 1 + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖A‖ / 2 + ‖A ^ 2‖ / 6 + ‖A ^ 3‖ / 24 + Cd
  have hR_ge1 : 1 ≤ R := by
    dsimp only [R]
    linarith [norm_nonneg (1 : Matrix (Fin d) (Fin d) ℝ), norm_nonneg A, norm_nonneg (A ^ 2),
      norm_nonneg (A ^ 3), hCd]
  let C_det : ℝ := (d.factorial : ℝ) * (d : ℝ) * R ^ d * Cd
  have hC_det : 0 ≤ C_det := by positivity
  have hentry_le_norm : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d), |M i j| ≤ ‖M‖ := by
    intro M i j
    have h1 : ‖M i j‖ ≤ ∑ c : Fin d, ‖M i c‖ :=
      Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ c : Fin d, ‖M i c‖ ≤ ‖M‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hsup : (∑ c : Fin d, ‖M i c‖₊) ≤
          Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) :=
        Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) (Finset.mem_univ i)
      simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hP_norm : ∀ t : ℝ, |t| ≤ 1 → ‖dexpPoly3 d A t‖ ≤ R - Cd := by
    intro t ht
    unfold dexpPoly3
    have h1 := norm_add_le
      ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A + (t ^ 2 / 6 : ℝ) • A ^ 2)
      ((-(t ^ 3 / 24 : ℝ)) • A ^ 3)
    have h2 := norm_add_le
      ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A)
      ((t ^ 2 / 6 : ℝ) • A ^ 2)
    have h3 := norm_add_le (1 : Matrix (Fin d) (Fin d) ℝ) ((-(t / 2 : ℝ)) • A)
    have ha1 : ‖(-(t / 2 : ℝ)) • A‖ ≤ ‖A‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 2))
        (norm_nonneg A)
      linarith
    have ha2 : ‖(t ^ 2 / 6 : ℝ) • A ^ 2‖ ≤ ‖A ^ 2‖ / 6 := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2 (by norm_num : (0 : ℝ) ≤ 6))
        (norm_nonneg (A ^ 2))
      linarith
    have ha3 : ‖(-(t ^ 3 / 24 : ℝ)) • A ^ 3‖ ≤ ‖A ^ 3‖ / 24 := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow,
        abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have ht3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht3 (by norm_num : (0 : ℝ) ≤ 24))
        (norm_nonneg (A ^ 3))
      linarith
    dsimp only [R]
    linarith
  have hbound_odd : ∀ t : ℝ, |t| ≤ 1 →
      |(dexpSeries d A t).det -
        (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)| ≤
        (C_det + Cq) * |t| ^ 4 := by
    intro t ht
    have hM_norm : ‖dexpSeries d A t‖ ≤ R := by
      have hdiff := hd_tail t ht
      have ht4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have h1 := norm_add_le (dexpSeries d A t - dexpPoly3 d A t) (dexpPoly3 d A t)
      rw [sub_add_cancel] at h1
      have hP := hP_norm t ht
      have hCd4 : Cd * |t| ^ 4 ≤ Cd := mul_le_of_le_one_right hCd ht4
      linarith
    have hdet_diff : |(dexpSeries d A t).det - (dexpPoly3 d A t).det| ≤ C_det * |t| ^ 4 := by
      have h := det_sub_bound (dexpSeries d A t) (dexpPoly3 d A t) R (Cd * |t| ^ 4)
        hR_ge1 (by positivity)
        (fun i j => (hentry_le_norm _ i j).trans hM_norm)
        (fun i j => (hentry_le_norm _ i j).trans ((hP_norm t ht).trans (by linarith)))
        (fun i j => by
          have := hentry_le_norm (dexpSeries d A t - dexpPoly3 d A t) i j
          simpa [Matrix.sub_apply] using this.trans (hd_tail t ht))
      dsimp only [C_det]
      linarith
    have hqt := hq_tail t ht
    rw [hq_eval t, hq0, hq2] at hqt
    have hrew :
        (dexpSeries d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3) =
        ((dexpSeries d A t).det - (dexpPoly3 d A t).det) +
        ((dexpPoly3 d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)) := by
      ring
    rw [hrew]
    linarith [abs_add_le ((dexpSeries d A t).det - (dexpPoly3 d A t).det)
      ((dexpPoly3 d A t).det -
        (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3))]
  -- Cancel odd `t` and `t^3` terms using evenness `det(dexpSeries d A (-t)) = det(dexpSeries d A t)`!
  refine ⟨C_det + Cq, by positivity, fun t ht => ?_⟩
  have hpos := hbound_odd t ht
  have hneg := hbound_odd (-t) (by rwa [abs_neg])
  rw [dexpSeries_det_even A hA t, abs_neg] at hneg
  have havg :
      (dexpSeries d A t).det - (1 + (1 / 24 : ℝ) * t ^ 2 * (A ^ 2).trace) =
      (((dexpSeries d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)) +
       ((dexpSeries d A t).det -
          (1 + q.coeff 1 * (-t) + (1 / 24 : ℝ) * (A ^ 2).trace * (-t) ^ 2 +
            q.coeff 3 * (-t) ^ 3))) / 2 := by ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    ((dexpSeries d A t).det -
      (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3))
    ((dexpSeries d A t).det -
      (1 + q.coeff 1 * (-t) + (1 / 24 : ℝ) * (A ^ 2).trace * (-t) ^ 2 + q.coeff 3 * (-t) ^ 3))
  have ht4_eq : |t| ^ 4 = t ^ 4 := by
    have : |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rw [ht4_eq] at hpos hneg
  linarith

/-- Section 4 algebraic Haar Jacobian expansion on the tangent Lie algebra `𝔤` (`§4`, Lemma 4.1):
for every `IsSimpleNonAbelianModel M`, every orthonormal tangent Lie-algebra basis `T` (carrying
`exp(t T_a) ∈ range(ρ)` and spanning), and every `X ∈ 𝔤`, the differential-of-exponential
determinant satisfies
`det (dexpBasisMat T X t) = 1 - (M.cG / 24) * t² * frobNormSq X + O(t⁴)` for all `|t| ≤ 1`. -/
public theorem haar_jacobian_fourth_order_expansion (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    ∃ C ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
      |(dexpBasisMat T X t).det - (1 - (M.cG / 24) * t ^ 2 * frobNormSq X)| ≤ C * t ^ 4 := by
  have hXskew : Xᴴ = -X := by
    refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩; exact hskew a
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  have hskew_ad : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      frobInner A (matAd X B) = -frobInner (matAd X A) B := by
    intro A B
    unfold frobInner matAd
    have h1 : (X * A - A * X)ᴴ * B = (X * Aᴴ - Aᴴ * X) * B := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXskew,
        Matrix.mul_neg, Matrix.neg_mul]
      abel_nf
    have htr : (Aᴴ * (X * B - B * X)).trace = -((X * Aᴴ - Aᴴ * X) * B).trace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
      have ht1 : (Aᴴ * (X * B)).trace = (Aᴴ * X * B).trace := by rw [Matrix.mul_assoc]
      have ht2 : (Aᴴ * (B * X)).trace = (X * Aᴴ * B).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (Aᴴ * B) X, ← Matrix.mul_assoc]
      rw [ht1, ht2]; ring
    rw [h1, htr, Complex.neg_re]
  have hA_skew : (adBasisMat T X)ᵀ = -adBasisMat T X := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adBasisMat]
    rw [hskew_ad (T b) (T a), frobInner_comm_ec (matAd X (T b)) (T a)]
  have hclosed_g : ∀ A ∈ Submodule.span ℝ (Set.range T), ∀ B ∈ Submodule.span ℝ (Set.range T),
      matAd A B ∈ Submodule.span ℝ (Set.range T) := by
    intro A hA
    refine Submodule.span_induction
      (p := fun A' _ => ∀ B ∈ Submodule.span ℝ (Set.range T),
        matAd A' B ∈ Submodule.span ℝ (Set.range T)) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨a, rfl⟩ B hB
      refine Submodule.span_induction
        (p := fun B' _ => matAd (T a) B' ∈ Submodule.span ℝ (Set.range T)) ?_ ?_ ?_ ?_ hB
      · rintro _ ⟨b, rfl⟩; exact hclosed a b
      · unfold matAd; simp
      · intro x y _ _ hx hy
        have : matAd (T a) (x + y) = matAd (T a) x + matAd (T a) y := by
          unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel
        rw [this]; exact Submodule.add_mem _ hx hy
      · intro r x _ hx
        have : matAd (T a) (r • x) = r • matAd (T a) x := by
          change matAd (T a) ((r : ℂ) • x) = (r : ℂ) • matAd (T a) x
          unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
        rw [this]; exact Submodule.smul_mem _ r hx
    · intro B _; unfold matAd; simp
    · intro x y _ _ hx hy B hB
      have : matAd (x + y) B = matAd x B + matAd y B := by
        unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel
      rw [this]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
    · intro r x _ hx B hB
      have : matAd (r • x) B = r • matAd x B := by
        change matAd ((r : ℂ) • x) B = (r : ℂ) • matAd x B
        unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      rw [this]; exact Submodule.smul_mem _ r (hx B hB)
  have hexpand_T : ∀ Y ∈ Submodule.span ℝ (Set.range T),
      Y = ∑ b : Fin M.dim, (frobInner (T b) Y : ℂ) • T b := by
    intro Y hY
    refine Submodule.span_induction
      (p := fun Z _ => Z = ∑ b : Fin M.dim, (frobInner (T b) Z : ℂ) • T b) ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨c, rfl⟩
      rw [Finset.sum_eq_single c]
      · rw [horth c c]; simp
      · intro b _ hbc; rw [horth b c]; simp [hbc]
      · intro hc; exact (hc (Finset.mem_univ c)).elim
    · simp [frobInner]
    · intro x y _ _ hx hy
      conv_lhs => rw [hx, hy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_add_right_ec, Complex.ofReal_add, add_smul]
    · intro r x _ hx
      have hrx : r • x = (r : ℂ) • x := rfl
      rw [hrx]
      conv_lhs => rw [hx]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [frobInner_smul_right_ec, Complex.ofReal_mul, mul_smul]
  have htr_sq : ((adBasisMat T X) ^ 2).trace = -M.cG * frobNormSq X := by
    have hdiag : ∀ a : Fin M.dim,
        ((adBasisMat T X) ^ 2) a a = frobInner (T a) (matAd X (matAd X (T a))) := by
      intro a
      rw [sq, Matrix.mul_apply]
      have hmem : matAd X (T a) ∈ Submodule.span ℝ (Set.range T) :=
        hclosed_g X hX (T a) (Submodule.subset_span ⟨a, rfl⟩)
      have hexp_a := hexpand_T (matAd X (T a)) hmem
      have hmatAd_sum : ∀ (s : Finset (Fin M.dim))
          (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          matAd X (∑ b ∈ s, f b) = ∑ b ∈ s, matAd X (f b) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => unfold matAd; simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb]
          have : matAd X (f b + ∑ x ∈ s, f x) = matAd X (f b) + matAd X (∑ x ∈ s, f x) := by
            unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel
          rw [this, ih]
      have hfrob_sum : ∀ (s : Finset (Fin M.dim))
          (f : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          frobInner (T a) (∑ b ∈ s, f b) = ∑ b ∈ s, frobInner (T a) (f b) := by
        intro s f
        induction s using Finset.induction_on with
        | empty => unfold frobInner; simp
        | insert b s hb ih =>
          rw [Finset.sum_insert hb, frobInner_add_right_ec, ih, Finset.sum_insert hb]
      conv_rhs => rw [hexp_a]
      rw [hmatAd_sum, hfrob_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsm : matAd X ((frobInner (T b) (matAd X (T a)) : ℂ) • T b) =
          (frobInner (T b) (matAd X (T a)) : ℂ) • matAd X (T b) := by
        unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hsm, frobInner_smul_right_ec]
      simp only [adBasisMat]
      ring
    rw [Matrix.trace]
    have hsum : ∑ a : Fin M.dim, ((adBasisMat T X) ^ 2).diag a =
        ∑ a : Fin M.dim, frobInner (T a) (matAd X (matAd X (T a))) :=
      Finset.sum_congr rfl fun a _ => hdiag a
    rw [hsum]
    exact adjoint_trace_sq_of_basis M hM T hskew horth hexp _hspan hclosed X hX
  rcases dexpSeries_det_fourth_order (adBasisMat T X) hA_skew with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun t ht => ?_⟩
  have h := hbound t ht
  rw [htr_sq] at h
  have hrew : (1 + (1 / 24 : ℝ) * t ^ 2 * (-M.cG * frobNormSq X)) =
      1 - M.cG / 24 * t ^ 2 * frobNormSq X := by ring
  rw [hrew] at h
  exact h

/-! ### 5. Uniform-Ball `O((‖X‖ + ‖Y‖)⁶)` Chord & `O(‖X‖⁴)` Haar Jacobian Expansions (§4 Kirwin Laplace) -/

private lemma exp_sub_expPoly5_uniform {N : ℕ} (S : ℝ) (hS : 1 ≤ S)
    (X : Matrix (Fin N) (Fin N) ℂ) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    letI := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
    ‖X‖ ≤ S → ∀ t : ℝ, |t| ≤ 1 →
      ‖NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t‖ ≤ Real.exp S * S ^ 6 * |t| ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  intro hXle t ht
  have hSpos : 0 ≤ S := by linarith
  have hsum := congrFun (NormedSpace.exp_eq_tsum ℂ (𝔸 := Matrix (Fin N) (Fin N) ℂ)) ((t : ℂ) • X)
  have hsumm : Summable (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) ((t : ℂ) • X)
  have hsplit := hsumm.sum_add_tsum_nat_add 6
  have hpoly : ∑ i ∈ Finset.range 6, ((i.factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ i = expPoly5 X t := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial, pow_zero, pow_one, smul_pow]
    unfold expPoly5 expPoly4
    simp only [Nat.cast_one, inv_one, one_smul, smul_smul]
    congr 1
    · congr 1 <;> [congr 1 <;> [congr 1 <;> [congr 1; skip]; skip]; skip]
      all_goals try (congr 1; push_cast; ring)
    · congr 1; push_cast; ring
  rw [hsum, ← hsplit, hpoly, add_sub_cancel_left]
  have htail_le :
      ‖∑' k : ℕ, (((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ ≤
        ∑' k : ℕ, ‖(((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ :=
    norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 6)).norm
  have hterm_le : ∀ k : ℕ,
      ‖(((k + 6).factorial : ℂ)⁻¹) • ((t : ℂ) • X) ^ (k + 6)‖ ≤
        (S ^ k / (k.factorial : ℝ)) * (S ^ 6 * |t| ^ 6) := by
    intro k
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have hpow : ‖((t : ℂ) • X) ^ (k + 6)‖ ≤ ‖(t : ℂ) • X‖ ^ (k + 6) := norm_pow_le' _ (by omega)
    have hsm : ‖(t : ℂ) • X‖ = |t| * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hpow2 : ‖(t : ℂ) • X‖ ^ (k + 6) = |t| ^ k * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by
      rw [hsm, mul_pow, pow_add, pow_add]
    have ht_pow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
    have hXk : ‖X‖ ^ k ≤ S ^ k := pow_le_pow_left₀ (norm_nonneg X) hXle k
    have hX6 : ‖X‖ ^ 6 ≤ S ^ 6 := pow_le_pow_left₀ (norm_nonneg X) hXle 6
    have hfac : (k.factorial : ℝ) ≤ ((k + 6).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hinv_le : (((k + 6).factorial : ℝ))⁻¹ ≤ ((k.factorial : ℝ))⁻¹ := inv_anti₀ hfac_pos hfac
    have hnorm_bound : ‖((t : ℂ) • X) ^ (k + 6)‖ ≤ |t| ^ 6 * (S ^ k * S ^ 6) := by
      calc ‖((t : ℂ) • X) ^ (k + 6)‖
          ≤ |t| ^ k * |t| ^ 6 * (‖X‖ ^ k * ‖X‖ ^ 6) := by rwa [← hpow2]
        _ ≤ 1 * |t| ^ 6 * (S ^ k * S ^ 6) := by
            have h1 : |t| ^ k * |t| ^ 6 ≤ 1 * |t| ^ 6 :=
              mul_le_mul_of_nonneg_right ht_pow (pow_nonneg (abs_nonneg t) 6)
            have h2 : ‖X‖ ^ k * ‖X‖ ^ 6 ≤ S ^ k * S ^ 6 :=
              mul_le_mul hXk hX6 (pow_nonneg (norm_nonneg X) 6) (pow_nonneg hSpos k)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = |t| ^ 6 * (S ^ k * S ^ 6) := by ring
    calc (((k + 6).factorial : ℝ))⁻¹ * ‖((t : ℂ) • X) ^ (k + 6)‖
        ≤ ((k.factorial : ℝ))⁻¹ * (|t| ^ 6 * (S ^ k * S ^ 6)) :=
          mul_le_mul hinv_le hnorm_bound (norm_nonneg _) (inv_nonneg.mpr hfac_pos.le)
      _ = (S ^ k / (k.factorial : ℝ)) * (S ^ 6 * |t| ^ 6) := by field_simp [hfac_pos.ne']
  have hsumm_exp : Summable (fun k : ℕ => (S ^ k / (k.factorial : ℝ)) * (S ^ 6 * |t| ^ 6)) :=
    (Real.summable_pow_div_factorial S).mul_right _
  have htsum_le :=
    Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 6)).norm hsumm_exp
  have hexp_r : (∑' x : ℕ, S ^ x / (x.factorial : ℝ)) = Real.exp S := by
    rw [Real.exp_eq_exp_ℝ]
    exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) S).symm
  rw [tsum_mul_right, hexp_r] at htsum_le
  have hrew : Real.exp S * (S ^ 6 * |t| ^ 6) = Real.exp S * S ^ 6 * |t| ^ 6 := by ring
  linarith

private lemma exp_chord_fourth_order_uniform_ray {N : ℕ} (S : ℝ) (hS : 1 ≤ S) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    ∃ C ≥ 0, ∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      Xᴴ = -X → Yᴴ = -Y → ‖X‖ ≤ S → ‖Y‖ ≤ S → ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (t ^ 2 * frobNormSq (Y - X) -
          (t ^ 4 / 12) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))| ≤
        C * t ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hSpos : 0 ≤ S := by linarith
  let B0 : ℝ := 4 * (N : ℝ) ^ 2 * S ^ 10
  have hB0 : 0 ≤ B0 := by positivity
  let M0_u : ℝ := 4 * B0
  have hM0_u : 0 ≤ M0_u := by positivity
  let CE_u : ℝ := 2 * (N : ℝ) * (Real.exp S * S ^ 6)
  have hCE_u : 0 ≤ CE_u := by positivity
  let C_u : ℝ := B0 + 2 * Real.sqrt M0_u * CE_u + CE_u ^ 2
  refine ⟨C_u, by positivity, fun X Y hX hY hXle hYle => ?_⟩
  let A1 := X - Y
  let A2 := X ^ 2 - Y ^ 2
  let A3 := X ^ 3 - Y ^ 3
  let A4 := X ^ 4 - Y ^ 4
  let A5 := X ^ 5 - Y ^ 5
  have hA1_skew : A1ᴴ = -A1 := by
    dsimp only [A1]; rw [Matrix.conjTranspose_sub, hX, hY]; abel
  have hA2_herm : A2ᴴ = A2 := by
    dsimp only [A2]
    rw [Matrix.conjTranspose_sub, sq, sq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hX, hY, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h12 : frobInner A1 A2 = 0 := frobInner_skew_herm_zero A1 A2 hA1_skew hA2_herm
  have h21 : frobInner A2 A1 = 0 := by rw [frobInner_comm_ec, h12]
  have hfn_symm : frobNormSq A1 = frobNormSq (Y - X) := by
    have hneg : A1 = -(Y - X) := by dsimp only [A1]; abel
    rw [hneg]; unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h4coeff :
      (1 / 4 : ℝ) * frobInner A2 A2 + (1 / 6 : ℝ) * frobInner A1 A3 +
        (1 / 6 : ℝ) * frobInner A3 A1 =
      -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) :=
    PCMMassGap.Proofs.bch_fourth_order_chord_identity_proof X Y hX hY
  have hpow_le : ∀ (k : ℕ), 1 ≤ k → k ≤ 5 →
      Real.sqrt (frobNormSq (X ^ k - Y ^ k)) ≤ 2 * (N : ℝ) * S ^ 5 := by
    intro k hk1 hk5
    have hnx : ‖X ^ k‖ ≤ S ^ k := (norm_pow_le' X hk1).trans (pow_le_pow_left₀ (norm_nonneg X) hXle k)
    have hny : ‖Y ^ k‖ ≤ S ^ k := (norm_pow_le' Y hk1).trans (pow_le_pow_left₀ (norm_nonneg Y) hYle k)
    have hSk : S ^ k ≤ S ^ 5 := pow_le_pow_right₀ hS hk5
    have hnorm : ‖X ^ k - Y ^ k‖ ≤ 2 * S ^ 5 := by
      have := norm_sub_le (X ^ k) (Y ^ k); linarith
    have hf := frobNormSq_le_linfty_sq (X ^ k - Y ^ k)
    have hsq : frobNormSq (X ^ k - Y ^ k) ≤ (2 * (N : ℝ) * S ^ 5) ^ 2 := by
      have h1 : ‖X ^ k - Y ^ k‖ ^ 2 ≤ (2 * S ^ 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : ((N : ℝ) ^ 2) * ‖X ^ k - Y ^ k‖ ^ 2 ≤ ((N : ℝ) ^ 2) * (2 * S ^ 5) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have h3 : ((N : ℝ) ^ 2) * (2 * S ^ 5) ^ 2 = (2 * (N : ℝ) * S ^ 5) ^ 2 := by ring
      linarith
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hinner_le : ∀ (j k : ℕ), 1 ≤ j → j ≤ 5 → 1 ≤ k → k ≤ 5 →
      |frobInner (X ^ j - Y ^ j) (X ^ k - Y ^ k)| ≤ B0 := by
    intro j k hj1 hj5 hk1 hk5
    have hcs := frobInner_cs_ec (X ^ j - Y ^ j) (X ^ k - Y ^ k)
    have h1 := hpow_le j hj1 hj5
    have h2 := hpow_le k hk1 hk5
    have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
    have hrew : (2 * (N : ℝ) * S ^ 5) * (2 * (N : ℝ) * S ^ 5) = B0 := by dsimp only [B0]; ring
    linarith
  have hA1_eq : A1 = X ^ 1 - Y ^ 1 := by simp [A1]
  have hb11 : |frobInner A1 A1| ≤ B0 := by rw [hA1_eq]; exact hinner_le 1 1 (by omega) (by omega) (by omega) (by omega)
  have hb22 : |frobInner A2 A2| ≤ B0 := hinner_le 2 2 (by omega) (by omega) (by omega) (by omega)
  have hb13 : |frobInner A1 A3| ≤ B0 := by rw [hA1_eq]; exact hinner_le 1 3 (by omega) (by omega) (by omega) (by omega)
  have hb31 : |frobInner A3 A1| ≤ B0 := by rw [hA1_eq]; exact hinner_le 3 1 (by omega) (by omega) (by omega) (by omega)
  have hb14 : |frobInner A1 A4| ≤ B0 := by rw [hA1_eq]; exact hinner_le 1 4 (by omega) (by omega) (by omega) (by omega)
  have hb23 : |frobInner A2 A3| ≤ B0 := hinner_le 2 3 (by omega) (by omega) (by omega) (by omega)
  have hb24 : |frobInner A2 A4| ≤ B0 := hinner_le 2 4 (by omega) (by omega) (by omega) (by omega)
  have hb33 : |frobInner A3 A3| ≤ B0 := hinner_le 3 3 (by omega) (by omega) (by omega) (by omega)
  have hb15 : |frobInner A1 A5| ≤ B0 := by rw [hA1_eq]; exact hinner_le 1 5 (by omega) (by omega) (by omega) (by omega)
  have hb34 : |frobInner A3 A4| ≤ B0 := hinner_le 3 4 (by omega) (by omega) (by omega) (by omega)
  have hb25 : |frobInner A2 A5| ≤ B0 := hinner_le 2 5 (by omega) (by omega) (by omega) (by omega)
  have hb44 : |frobInner A4 A4| ≤ B0 := hinner_le 4 4 (by omega) (by omega) (by omega) (by omega)
  have hb35 : |frobInner A3 A5| ≤ B0 := hinner_le 3 5 (by omega) (by omega) (by omega) (by omega)
  have hb45 : |frobInner A4 A5| ≤ B0 := hinner_le 4 5 (by omega) (by omega) (by omega) (by omega)
  have hb55 : |frobInner A5 A5| ≤ B0 := hinner_le 5 5 (by omega) (by omega) (by omega) (by omega)
  let c2 : ℝ := frobNormSq (Y - X)
  let c4 : ℝ := -(1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)
  let c5 : ℝ := frobInner A1 A4 / 12 + frobInner A2 A3 / 6
  have hc2_le : |c2| ≤ B0 := by dsimp only [c2]; rw [← hfn_symm]; exact hb11
  have hc4_le : |c4| ≤ B0 := by
    dsimp only [c4]; rw [← h4coeff]
    have htri := abs_add_le ((1 / 4 : ℝ) * frobInner A2 A2 + (1 / 6 : ℝ) * frobInner A1 A3)
      ((1 / 6 : ℝ) * frobInner A3 A1)
    have htri2 := abs_add_le ((1 / 4 : ℝ) * frobInner A2 A2) ((1 / 6 : ℝ) * frobInner A1 A3)
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)] at htri htri2
    linarith
  have hc5_le : |c5| ≤ B0 := by
    dsimp only [c5]
    have htri := abs_add_le (frobInner A1 A4 / 12) (frobInner A2 A3 / 6)
    simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)] at htri
    linarith
  have hPoly5 : ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (expPoly5 X t - expPoly5 Y t) - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)| ≤
        B0 * |t| ^ 6 := by
    intro t ht
    have hdiff5 : expPoly5 X t - expPoly5 Y t =
        (t : ℂ) • A1 + ((t ^ 2 / 2 : ℝ) : ℂ) • A2 +
        ((t ^ 3 / 6 : ℝ) : ℂ) • A3 + ((t ^ 4 / 24 : ℝ) : ℂ) • A4 +
        ((t ^ 5 / 120 : ℝ) : ℂ) • A5 := by
      unfold expPoly5 expPoly4; dsimp only [A1, A2, A3, A4, A5]; simp only [smul_sub]; abel
    have hexp5 :
        frobNormSq (expPoly5 X t - expPoly5 Y t) - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5) =
          t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60) +
          t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120) +
          t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360) +
          t ^ 9 * (frobInner A4 A5 / 1440) +
          t ^ 10 * (frobInner A5 A5 / 14400) := by
      rw [hdiff5]; dsimp only [c2, c4, c5]; rw [← hfn_symm, ← h4coeff]; unfold frobNormSq
      simp only [frobInner_add_left_ec, frobInner_add_right_ec,
        frobInner_smul_left_ec, frobInner_smul_right_ec, h12, h21]
      rw [frobInner_comm_ec A4 A1, frobInner_comm_ec A3 A2, frobInner_comm_ec A4 A2,
        frobInner_comm_ec A4 A3, frobInner_comm_ec A5 A1, frobInner_comm_ec A5 A2,
        frobInner_comm_ec A5 A3, frobInner_comm_ec A5 A4]
      ring
    rw [hexp5]
    have hpow_le_t : ∀ k : ℕ, 6 ≤ k → |t| ^ k ≤ |t| ^ 6 := by
      intro k hk
      have h1 : |t| ^ (k - 6) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hsp : |t| ^ k = |t| ^ 6 * |t| ^ (k - 6) := by rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hsp]; nlinarith [pow_nonneg (abs_nonneg t) 6]
    have habs5 : ∀ a b c d e : ℝ, |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
      intro a b c d e
      linarith [abs_add_le (a + b + c + d) e, abs_add_le (a + b + c) d,
        abs_add_le (a + b) c, abs_add_le a b]
    have h1 : |frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60| ≤ B0 / 10 := by
      have ha := abs_add_le (frobInner A2 A4 / 24 + frobInner A3 A3 / 36) (frobInner A1 A5 / 60)
      have hb := abs_add_le (frobInner A2 A4 / 24) (frobInner A3 A3 / 36)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
        abs_of_pos (by norm_num : (0 : ℝ) < 36), abs_of_pos (by norm_num : (0 : ℝ) < 60)] at ha hb
      linarith
    have h2 : |frobInner A3 A4 / 72 + frobInner A2 A5 / 120| ≤ B0 / 10 := by
      have ha := abs_add_le (frobInner A3 A4 / 72) (frobInner A2 A5 / 120)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 72),
        abs_of_pos (by norm_num : (0 : ℝ) < 120)] at ha
      linarith
    have h3 : |frobInner A4 A4 / 576 + frobInner A3 A5 / 360| ≤ B0 / 10 := by
      have ha := abs_add_le (frobInner A4 A4 / 576) (frobInner A3 A5 / 360)
      simp only [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 576),
        abs_of_pos (by norm_num : (0 : ℝ) < 360)] at ha
      linarith
    have h4 : |frobInner A4 A5 / 1440| ≤ B0 / 10 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1440)]; linarith
    have h5 : |frobInner A5 A5 / 14400| ≤ B0 / 10 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 14400)]; linarith
    calc |t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60) +
          t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120) +
          t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360) +
          t ^ 9 * (frobInner A4 A5 / 1440) +
          t ^ 10 * (frobInner A5 A5 / 14400)|
        ≤ |t ^ 6 * (frobInner A2 A4 / 24 + frobInner A3 A3 / 36 + frobInner A1 A5 / 60)| +
          |t ^ 7 * (frobInner A3 A4 / 72 + frobInner A2 A5 / 120)| +
          |t ^ 8 * (frobInner A4 A4 / 576 + frobInner A3 A5 / 360)| +
          |t ^ 9 * (frobInner A4 A5 / 1440)| +
          |t ^ 10 * (frobInner A5 A5 / 14400)| := habs5 _ _ _ _ _
      _ ≤ |t| ^ 6 * (B0 / 10) + |t| ^ 6 * (B0 / 10) + |t| ^ 6 * (B0 / 10) +
          |t| ^ 6 * (B0 / 10) + |t| ^ 6 * (B0 / 10) := by
          simp only [abs_mul, abs_pow]
          have hm1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg t) 6)
          have hm2 := mul_le_mul (hpow_le_t 7 (by omega)) h2 (abs_nonneg _) (pow_nonneg (abs_nonneg t) 6)
          have hm3 := mul_le_mul (hpow_le_t 8 (by omega)) h3 (abs_nonneg _) (pow_nonneg (abs_nonneg t) 6)
          have hm4 := mul_le_mul (hpow_le_t 9 (by omega)) h4 (abs_nonneg _) (pow_nonneg (abs_nonneg t) 6)
          have hm5 := mul_le_mul (hpow_le_t 10 (by omega)) h5 (abs_nonneg _) (pow_nonneg (abs_nonneg t) 6)
          linarith
      _ ≤ B0 * |t| ^ 6 := by
          have hnn := pow_nonneg (abs_nonneg t) 6
          have h5le : B0 / 10 + B0 / 10 + B0 / 10 + B0 / 10 + B0 / 10 ≤ B0 := by linarith
          have hmul := mul_le_mul_of_nonneg_left h5le hnn
          linarith
  have hbound_odd : ∀ t : ℝ, |t| ≤ 1 →
      |frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)| ≤ C_u * |t| ^ 6 := by
    intro t ht
    let P := expPoly5 X t - expPoly5 Y t
    let E := (NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t) -
      (NormedSpace.exp ((t : ℂ) • Y) - expPoly5 Y t)
    have hsplit : NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y) = P + E := by
      dsimp only [P, E]; abel
    have hfrob_split : frobNormSq (P + E) = frobNormSq P + 2 * frobInner P E + frobNormSq E := by
      unfold frobNormSq
      rw [frobInner_add_left_ec, frobInner_add_right_ec, frobInner_add_right_ec, frobInner_comm_ec E P]
      ring
    have hEnorm : ‖E‖ ≤ 2 * (Real.exp S * S ^ 6) * |t| ^ 6 := by
      have h1 := exp_sub_expPoly5_uniform S hS X hXle t ht
      have h2 := exp_sub_expPoly5_uniform S hS Y hYle t ht
      have htri := norm_sub_le (NormedSpace.exp ((t : ℂ) • X) - expPoly5 X t)
        (NormedSpace.exp ((t : ℂ) • Y) - expPoly5 Y t)
      linarith
    have hEfrob : frobNormSq E ≤ (CE_u * |t| ^ 6) ^ 2 := by
      have h1 := frobNormSq_le_linfty_sq E
      have h2 : ‖E‖ ^ 2 ≤ (2 * (Real.exp S * S ^ 6) * |t| ^ 6) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hEnorm 2
      have h3 : ((N : ℝ) ^ 2) * ‖E‖ ^ 2 ≤ ((N : ℝ) ^ 2) * (2 * (Real.exp S * S ^ 6) * |t| ^ 6) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      have h4 : ((N : ℝ) ^ 2) * (2 * (Real.exp S * S ^ 6) * |t| ^ 6) ^ 2 = (CE_u * |t| ^ 6) ^ 2 := by
        dsimp only [CE_u]; ring
      linarith
    have hEfrob_t6 : frobNormSq E ≤ CE_u ^ 2 * |t| ^ 6 := by
      have ht6_le1 : |t| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hpow : (|t| ^ 6) ^ 2 ≤ |t| ^ 6 := by
        rw [sq]; exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) 6) ht6_le1
      have hrew : (CE_u * |t| ^ 6) ^ 2 = CE_u ^ 2 * (|t| ^ 6) ^ 2 := by ring
      rw [hrew] at hEfrob
      have := mul_le_mul_of_nonneg_left hpow (sq_nonneg CE_u)
      linarith
    have hPfrob : frobNormSq P ≤ M0_u := by
      have hp := hPoly5 t ht
      have h1 := (abs_sub_le_iff.mp hp).1
      have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht5 : |t| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht6 : |t| ^ 6 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hb2 : c2 * t ^ 2 ≤ B0 := by
        calc c2 * t ^ 2 ≤ |c2 * t ^ 2| := le_abs_self _
          _ = |c2| * |t| ^ 2 := by rw [abs_mul, abs_pow]
          _ ≤ B0 * 1 := mul_le_mul hc2_le ht2 (pow_nonneg (abs_nonneg t) 2) hB0
          _ = B0 := mul_one _
      have hb4 : c4 * t ^ 4 ≤ B0 := by
        calc c4 * t ^ 4 ≤ |c4 * t ^ 4| := le_abs_self _
          _ = |c4| * |t| ^ 4 := by rw [abs_mul, abs_pow]
          _ ≤ B0 * 1 := mul_le_mul hc4_le ht4 (pow_nonneg (abs_nonneg t) 4) hB0
          _ = B0 := mul_one _
      have hb5 : c5 * t ^ 5 ≤ B0 := by
        calc c5 * t ^ 5 ≤ |c5 * t ^ 5| := le_abs_self _
          _ = |c5| * |t| ^ 5 := by rw [abs_mul, abs_pow]
          _ ≤ B0 * 1 := mul_le_mul hc5_le ht5 (pow_nonneg (abs_nonneg t) 5) hB0
          _ = B0 := mul_one _
      have hbr : B0 * |t| ^ 6 ≤ B0 := mul_le_of_le_one_right hB0 ht6
      dsimp only [M0_u]; linarith
    have hcross : |2 * frobInner P E| ≤ 2 * Real.sqrt M0_u * CE_u * |t| ^ 6 := by
      have hcs := frobInner_cs_ec P E
      have hsP : Real.sqrt (frobNormSq P) ≤ Real.sqrt M0_u := Real.sqrt_le_sqrt hPfrob
      have hsE : Real.sqrt (frobNormSq E) ≤ CE_u * |t| ^ 6 := by
        have := Real.sqrt_le_sqrt hEfrob
        rwa [Real.sqrt_sq (mul_nonneg hCE_u (pow_nonneg (abs_nonneg t) 6))] at this
      have hmul := mul_le_mul hsP hsE (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have hEfrob_nn : 0 ≤ frobNormSq E := by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    have hsum_step :
        |frobNormSq (P + E) - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)| ≤ C_u * |t| ^ 6 := by
      rw [hfrob_split]
      have hrew :
          frobNormSq P + 2 * frobInner P E + frobNormSq E - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5) =
          (frobNormSq P - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)) +
          (2 * frobInner P E + frobNormSq E) := by ring
      rw [hrew]
      have htri1 := abs_add_le
        (frobNormSq P - (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5))
        (2 * frobInner P E + frobNormSq E)
      have htri2 := abs_add_le (2 * frobInner P E) (frobNormSq E)
      rw [abs_of_nonneg hEfrob_nn] at htri2
      have hp := hPoly5 t ht
      have hC_def : C_u * |t| ^ 6 =
          B0 * |t| ^ 6 + 2 * Real.sqrt M0_u * CE_u * |t| ^ 6 + CE_u ^ 2 * |t| ^ 6 := by
        dsimp only [C_u]; ring
      linarith
    rwa [hsplit]
  intro t ht
  have hpos := hbound_odd t ht
  have hneg := hbound_odd (-t) (by rwa [abs_neg])
  rw [frobNormSq_exp_sub_even X Y hX hY t, abs_neg] at hneg
  have havg :
      frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
        (t ^ 2 * frobNormSq (Y - X) -
          t ^ 4 / 12 * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re)) =
      ((frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
          (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5)) +
       (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
          (c2 * (-t) ^ 2 + c4 * (-t) ^ 4 + c5 * (-t) ^ 5))) / 2 := by
    dsimp only [c2, c4, c5]; ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
      (c2 * t ^ 2 + c4 * t ^ 4 + c5 * t ^ 5))
    (frobNormSq (NormedSpace.exp ((t : ℂ) • X) - NormedSpace.exp ((t : ℂ) • Y)) -
      (c2 * (-t) ^ 2 + c4 * (-t) ^ 4 + c5 * (-t) ^ 5))
  have ht6_eq : |t| ^ 6 = t ^ 6 := by
    have : |t| ^ 6 = (|t| ^ 2) ^ 3 := by ring
    rw [this, sq_abs]; ring
  rw [ht6_eq] at hpos hneg
  linarith

/-- Uniform-ball 4th-order chord expansion in `linftyOp` norm (`§4`, Kirwin Theorem 2.1):
for EVERY radius `R ≥ 0`, there exists `C ≥ 0` INDEPENDENT of `X, Y` such that for ALL
skew-Hermitian `X, Y` with `‖X‖ ≤ R` and `‖Y‖ ≤ R`,
`|‖exp X - exp Y‖_HS² - (‖Y - X‖_HS² - (1/12)(‖[X, Y]‖_HS² + Re Tr((Y - X)⁴)))| ≤ C (‖X‖ + ‖Y‖)⁶`. -/
public theorem exp_chord_fourth_order_uniform_ball_linfty {N : ℕ} (R : ℝ) (_hR : 0 ≤ R) :
    letI := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
    ∃ C ≥ 0, ∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      Xᴴ = -X → Yᴴ = -Y → ‖X‖ ≤ R → ‖Y‖ ≤ R →
      |frobNormSq (NormedSpace.exp X - NormedSpace.exp Y) -
        (frobNormSq (Y - X) -
          (1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))| ≤
        C * (‖X‖ + ‖Y‖) ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  let S : ℝ := max 1 (2 * R)
  have hS : 1 ≤ S := le_max_left _ _
  have hS_pos : 0 < S := by linarith
  rcases exp_chord_fourth_order_uniform_ray (N := N) S hS with ⟨C0, hC0, hray⟩
  refine ⟨C0 / S ^ 6, by positivity, fun X Y hX hY hXle hYle => ?_⟩
  by_cases hr : ‖X‖ + ‖Y‖ = 0
  · have hX0 : X = 0 := norm_eq_zero.mp (by linarith [norm_nonneg X, norm_nonneg Y])
    have hY0 : Y = 0 := norm_eq_zero.mp (by linarith [norm_nonneg X, norm_nonneg Y])
    subst hX0; subst hY0
    simp [frobNormSq, frobInner, matAd]
  · have hr_pos : 0 < ‖X‖ + ‖Y‖ := lt_of_le_of_ne (add_nonneg (norm_nonneg X) (norm_nonneg Y)) (Ne.symm hr)
    let t : ℝ := (‖X‖ + ‖Y‖) / S
    have ht_pos : 0 < t := div_pos hr_pos hS_pos
    have ht_le1 : |t| ≤ 1 := by
      rw [abs_of_pos ht_pos]
      dsimp only [t]
      rw [div_le_one hS_pos]
      have : 2 * R ≤ S := le_max_right _ _
      linarith
    let X0 : Matrix (Fin N) (Fin N) ℂ := ((t⁻¹ : ℝ) : ℂ) • X
    let Y0 : Matrix (Fin N) (Fin N) ℂ := ((t⁻¹ : ℝ) : ℂ) • Y
    have hX0_skew : X0ᴴ = -X0 := by
      dsimp only [X0]; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg]
    have hY0_skew : Y0ᴴ = -Y0 := by
      dsimp only [Y0]; rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hY, smul_neg]
    have hX0_le : ‖X0‖ ≤ S := by
      dsimp only [X0]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      dsimp only [t]
      rw [inv_div]
      have h1 : ‖X‖ ≤ ‖X‖ + ‖Y‖ := by linarith [norm_nonneg Y]
      have h2 : S / (‖X‖ + ‖Y‖) * ‖X‖ ≤ S / (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hS_pos.le hr_pos.le)
      rwa [div_mul_cancel₀ S hr_pos.ne'] at h2
    have hY0_le : ‖Y0‖ ≤ S := by
      dsimp only [Y0]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      dsimp only [t]
      rw [inv_div]
      have h1 : ‖Y‖ ≤ ‖X‖ + ‖Y‖ := by linarith [norm_nonneg X]
      have h2 : S / (‖X‖ + ‖Y‖) * ‖Y‖ ≤ S / (‖X‖ + ‖Y‖) * (‖X‖ + ‖Y‖) :=
        mul_le_mul_of_nonneg_left h1 (div_nonneg hS_pos.le hr_pos.le)
      rwa [div_mul_cancel₀ S hr_pos.ne'] at h2
    have htX : (t : ℂ) • X0 = X := by
      dsimp only [X0]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
        Complex.ofReal_one, one_smul]
    have htY : (t : ℂ) • Y0 = Y := by
      dsimp only [Y0]; rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
        Complex.ofReal_one, one_smul]
    have h := hray X0 Y0 hX0_skew hY0_skew hX0_le hY0_le t ht_le1
    rw [htX, htY] at h
    -- Homogeneity of the `t²` and `t⁴` terms
    have hhom2 : t ^ 2 * frobNormSq (Y0 - X0) = frobNormSq (Y - X) := by
      have hYX : Y - X = (t : ℂ) • (Y0 - X0) := by rw [smul_sub, htX, htY]
      rw [hYX]; unfold frobNormSq
      rw [frobInner_smul_left_ec, frobInner_smul_right_ec]; ring
    have hhom_ad : t ^ 4 * frobNormSq (matAd X0 Y0) = frobNormSq (matAd X Y) := by
      have had : matAd X Y = ((t ^ 2 : ℝ) : ℂ) • matAd X0 Y0 := by
        rw [← htX, ← htY]
        unfold matAd
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
        congr 1
        push_cast; ring
      rw [had]; unfold frobNormSq
      rw [frobInner_smul_left_ec, frobInner_smul_right_ec]; ring
    have hhom_tr4 : t ^ 4 * (((Y0 - X0) ^ 4).trace).re = (((Y - X) ^ 4).trace).re := by
      have hYX : Y - X = (t : ℂ) • (Y0 - X0) := by rw [smul_sub, htX, htY]
      rw [hYX, smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hrhs : C0 * t ^ 6 = (C0 / S ^ 6) * (‖X‖ + ‖Y‖) ^ 6 := by
      dsimp only [t]; rw [div_pow]; ring
    have hmain : t ^ 2 * frobNormSq (Y0 - X0) -
        t ^ 4 / 12 * (frobNormSq (matAd X0 Y0) + (((Y0 - X0) ^ 4).trace).re) =
        frobNormSq (Y - X) - 1 / 12 * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re) := by
      linarith [hhom2, hhom_ad, hhom_tr4]
    rw [hmain, hrhs] at h
    exact h

/-- Uniform-ball 4th-order chord expansion in Frobenius norm (`§4`, Kirwin Theorem 2.1):
for EVERY radius `R ≥ 0`, there exists `C ≥ 0` INDEPENDENT of `X, Y` such that for ALL
skew-Hermitian `X, Y` with `frobNormSq X ≤ R²` and `frobNormSq Y ≤ R²`,
`|‖exp X - exp Y‖_HS² - (‖Y - X‖_HS² - (1/12)(‖[X, Y]‖_HS² + Re Tr((Y - X)⁴)))| ≤ C (‖X‖_HS + ‖Y‖_HS)⁶`. -/
public theorem exp_chord_fourth_order_uniform_ball {N : ℕ} (R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ (X Y : Matrix (Fin N) (Fin N) ℂ),
      Xᴴ = -X → Yᴴ = -Y → frobNormSq X ≤ R ^ 2 → frobNormSq Y ≤ R ^ 2 →
      |frobNormSq (NormedSpace.exp X - NormedSpace.exp Y) -
        (frobNormSq (Y - X) -
          (1 / 12 : ℝ) * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))| ≤
        C * (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 6 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  have hlinf_le : ∀ A : Matrix (Fin N) (Fin N) ℂ, ‖A‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) := by
    intro A
    have hfs : frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ‖A j i‖ ^ 2 := by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]; ring
    have hrow : ∀ r : Fin N, (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (N : ℝ) * frobNormSq A := by
      intro r
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ => (1 : ℝ)) (fun c => ‖A r c‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs
      have hsub : ∑ c : Fin N, ‖A r c‖ ^ 2 ≤ frobNormSq A := by
        rw [hfs]
        refine Finset.sum_le_sum fun c _ => ?_
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖A j c‖) (Finset.mem_univ r)
      exact hcs.trans (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg N))
    rw [Matrix.linfty_opNorm_def]
    have hnn : 0 ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) := by positivity
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun r _ => ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk]
    have hsq : (∑ c : Fin N, ‖A r c‖) ^ 2 ≤ (Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by rw [hfs]; positivity)]
      exact hrow r
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N))) (fun c _ => norm_nonneg (A r c))]
  rcases exp_chord_fourth_order_uniform_ball_linfty (N := N) (Real.sqrt (N : ℝ) * R) (by positivity) with
    ⟨C0, hC0, hball⟩
  refine ⟨C0 * (Real.sqrt (N : ℝ)) ^ 6, by positivity, fun X Y hX hY hXf hYf => ?_⟩
  have hXle : ‖X‖ ≤ Real.sqrt (N : ℝ) * R :=
    (hlinf_le X).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hXf).trans_eq (Real.sqrt_sq hR)) (Real.sqrt_nonneg _))
  have hYle : ‖Y‖ ≤ Real.sqrt (N : ℝ) * R :=
    (hlinf_le Y).trans (mul_le_mul_of_nonneg_left
      ((Real.sqrt_le_sqrt hYf).trans_eq (Real.sqrt_sq hR)) (Real.sqrt_nonneg _))
  have h := hball X Y hX hY hXle hYle
  have hsum_le : ‖X‖ + ‖Y‖ ≤ Real.sqrt (N : ℝ) * (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) := by
    linarith [hlinf_le X, hlinf_le Y]
  have hpow : (‖X‖ + ‖Y‖) ^ 6 ≤
      (Real.sqrt (N : ℝ)) ^ 6 * (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 6 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (add_nonneg (norm_nonneg X) (norm_nonneg Y)) hsum_le 6
  calc |frobNormSq (NormedSpace.exp X - NormedSpace.exp Y) -
        (frobNormSq (Y - X) - 1 / 12 * (frobNormSq (matAd X Y) + (((Y - X) ^ 4).trace).re))|
      ≤ C0 * (‖X‖ + ‖Y‖) ^ 6 := h
    _ ≤ C0 * ((Real.sqrt (N : ℝ)) ^ 6 * (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 6) :=
        mul_le_mul_of_nonneg_left hpow hC0
    _ = C0 * (Real.sqrt (N : ℝ)) ^ 6 * (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 6 := by
        ring

/-- Exact Haar Jacobian value at the origin: `J(0) = det (dexpBasisMat T 0 1) = 1 > 0`. -/
public lemma dexpBasisMat_zero_det {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (dexpBasisMat T 0 1).det = 1 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
  have hA0 : adBasisMat T 0 = 0 := by
    ext a b; simp [adBasisMat, matAd, frobInner]
  have hD1 : dexpBasisMat T 0 1 = 1 := by
    unfold dexpBasisMat dexpSeries
    rw [hA0]
    rw [tsum_eq_single 0]
    · simp
    · intro k hk
      rw [zero_pow hk, smul_zero]
  rw [hD1, Matrix.det_one]

private noncomputable def polyL1 (p : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (p.natDegree + 1), |p.coeff k|

private lemma polyL1_eq_sum_range (p : Polynomial ℝ) (N : ℕ) (hN : p.natDegree < N) :
    polyL1 p = ∑ k ∈ Finset.range N, |p.coeff k| := by
  unfold polyL1
  refine Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_
  have hgt : p.natDegree < k := by
    rw [Finset.mem_range] at hk; omega
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, abs_zero]

private lemma polyL1_nonneg (p : Polynomial ℝ) : 0 ≤ polyL1 p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma polyL1_add (p q : Polynomial ℝ) : polyL1 (p + q) ≤ polyL1 p + polyL1 q := by
  let N := max p.natDegree q.natDegree + 1
  have hpN : p.natDegree < N := Nat.lt_succ_of_le (le_max_left _ _)
  have hqN : q.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  have hpqN : (p + q).natDegree < N :=
    Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)
  rw [polyL1_eq_sum_range (p + q) N hpqN, polyL1_eq_sum_range p N hpN,
    polyL1_eq_sum_range q N hqN, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Polynomial.coeff_add]; exact abs_add_le _ _

private lemma polyL1_mul (p q : Polynomial ℝ) : polyL1 (p * q) ≤ polyL1 p * polyL1 q := by
  let N := p.natDegree + q.natDegree + 1
  have hN : (p * q).natDegree < N := Nat.lt_succ_of_le (Polynomial.natDegree_mul_le)
  rw [polyL1_eq_sum_range (p * q) N hN]
  have hle : ∑ k ∈ Finset.range N, |(p * q).coeff k| ≤
      ∑ k ∈ Finset.range N, ∑ x ∈ Finset.antidiagonal k, |p.coeff x.1| * |q.coeff x.2| := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Polynomial.coeff_mul]
    calc |∑ x ∈ Finset.antidiagonal k, p.coeff x.1 * q.coeff x.2|
        ≤ ∑ x ∈ Finset.antidiagonal k, |p.coeff x.1 * q.coeff x.2| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x ∈ Finset.antidiagonal k, |p.coeff x.1| * |q.coeff x.2| :=
          Finset.sum_congr rfl fun x _ => abs_mul _ _
  refine hle.trans ?_
  unfold polyL1
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  let S : Finset (ℕ × ℕ) := Finset.range (p.natDegree + 1) ×ˢ Finset.range (q.natDegree + 1)
  have hsub : ∀ k ∈ Finset.range N,
      ∑ x ∈ Finset.antidiagonal k, |p.coeff x.1| * |q.coeff x.2| =
      ∑ x ∈ S.filter (fun x => x.1 + x.2 = k), |p.coeff x.1| * |q.coeff x.2| := by
    intro k _
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ fun _ _ => rfl).symm
    · intro x hx
      rw [Finset.mem_antidiagonal]
      exact (Finset.mem_filter.mp hx).2
    · intro x hx
      rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, not_and] at hx
      have hnotS : x ∉ S := fun hS => hx.2 hS hx.1
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or] at hnotS
      rcases hnotS with h1 | h2
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < x.1), abs_zero, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < x.2), abs_zero, mul_zero]
  rw [Finset.sum_congr rfl hsub]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := Finset.range N) (g := fun x => x.1 + x.2)]
  intro x hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
  rw [Finset.mem_range]
  omega

private lemma polyL1_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hf : ∀ i ∈ s, polyL1 (f i) ≤ M) :
    polyL1 (∏ i ∈ s, f i) ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    unfold polyL1; simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, pow_succ']
    exact (polyL1_mul _ _).trans (mul_le_mul (hf x (Finset.mem_insert_self x s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)) (polyL1_nonneg _) hM)

private lemma dexpSeries_det_fourth_order_uniform_ray {d : ℕ} (S : ℝ) (hS : 1 ≤ S) :
    letI := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
    ∃ C ≥ 0, ∀ (A : Matrix (Fin d) (Fin d) ℝ), Aᵀ = -A → ‖A‖ ≤ S →
      ∀ t : ℝ, |t| ≤ 1 →
        |(dexpSeries d A t).det - (1 + (1 / 24 : ℝ) * t ^ 2 * (A ^ 2).trace)| ≤ C * t ^ 4 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin d) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin d) (R := ℝ) (α := ℝ)
  have hSpos : 0 ≤ S := by linarith
  let Cd_u : ℝ := Real.exp S * S ^ 4
  have hCd_u : 0 ≤ Cd_u := by positivity
  let R_u : ℝ := 1 + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + S / 2 + S ^ 2 / 6 + S ^ 3 / 24 + Cd_u
  have hR_u_ge1 : 1 ≤ R_u := by
    dsimp only [R_u]
    linarith [norm_nonneg (1 : Matrix (Fin d) (Fin d) ℝ), hCd_u, hSpos, sq_nonneg S, pow_nonneg hSpos 3]
  let C_det_u : ℝ := (d.factorial : ℝ) * (d : ℝ) * R_u ^ d * Cd_u
  let M_entry : ℝ := 1 + S / 2 + S ^ 2 / 6 + S ^ 3 / 24
  have hM_entry : 0 ≤ M_entry := by positivity
  let Cq_u : ℝ := (d.factorial : ℝ) * M_entry ^ d
  refine ⟨C_det_u + Cq_u, by positivity, fun A hA hAle => ?_⟩
  have hA2_le : ‖A ^ 2‖ ≤ S ^ 2 := (norm_pow_le' A (by omega)).trans (pow_le_pow_left₀ (norm_nonneg A) hAle 2)
  have hA3_le : ‖A ^ 3‖ ≤ S ^ 3 := (norm_pow_le' A (by omega)).trans (pow_le_pow_left₀ (norm_nonneg A) hAle 3)
  -- Re-use `dexpSeries_det_fourth_order` coefficients via `Pmat` and bound `Cq` by `Cq_u`!
  have hAdiag : ∀ i : Fin d, A i i = 0 := by
    intro i; have h := congrFun (congrFun hA i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linarith
  let B₁ : Matrix (Fin d) (Fin d) ℝ := (-(1 / 2 : ℝ)) • A
  let B₂ : Matrix (Fin d) (Fin d) ℝ := (1 / 6 : ℝ) • A ^ 2
  let B₃ : Matrix (Fin d) (Fin d) ℝ := (-(1 / 24 : ℝ)) • A ^ 3
  let Pmat : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
    fun i j =>
      Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℝ) i j) +
      Polynomial.C (B₁ i j) * Polynomial.X +
      Polynomial.C (B₂ i j) * Polynomial.X ^ 2 +
      Polynomial.C (B₃ i j) * Polynomial.X ^ 3
  let q : Polynomial ℝ := Pmat.det
  have hq_eval : ∀ t : ℝ, q.eval t = (dexpPoly3 d A t).det := by
    intro t
    have hev : Pmat.map (Polynomial.evalRingHom t) = dexpPoly3 d A t := by
      ext i j
      change Polynomial.eval t (Pmat i j) = (dexpPoly3 d A t) i j
      simp [Pmat, dexpPoly3, B₁, B₂, B₃]; ring
    rw [← hev]; exact (Polynomial.evalRingHom t).map_det Pmat
  -- Identify `q.coeff 0 = 1` and `q.coeff 2 = (1 / 24) * (A ^ 2).trace` from `dexpSeries_det_fourth_order`!
  have hq02 : q.coeff 0 = 1 ∧ q.coeff 2 = (1 / 24 : ℝ) * (A ^ 2).trace := by
    rcases dexpSeries_det_fourth_order A hA with ⟨C1, hC1, h1⟩
    rcases dexpSeries_sub_poly3_bound d A with ⟨Cd1, hCd1, hd1⟩
    rcases poly_eval_sub_deg3_bound q with ⟨Cq1, hCq1, hq1⟩
    -- Compare `(dexpPoly3 d A t).det` with `1 + (1/24) t² Tr(A²)` as `t → 0`
    let R1 : ℝ := 1 + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + ‖A‖ / 2 + ‖A ^ 2‖ / 6 + ‖A ^ 3‖ / 24 + Cd1
    have hR1 : 1 ≤ R1 := by
      dsimp only [R1]
      linarith [norm_nonneg (1 : Matrix (Fin d) (Fin d) ℝ), norm_nonneg A, norm_nonneg (A ^ 2),
        norm_nonneg (A ^ 3), hCd1]
    have hentry : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d), |M i j| ≤ ‖M‖ := by
      intro M i j
      have h1' : ‖M i j‖ ≤ ∑ c : Fin d, ‖M i c‖ :=
        Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
      have h2' : ∑ c : Fin d, ‖M i c‖ ≤ ‖M‖ := by
        rw [Matrix.linfty_opNorm_def]
        have hsup : (∑ c : Fin d, ‖M i c‖₊) ≤
            Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) :=
          Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) (Finset.mem_univ i)
        simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
      simpa [Real.norm_eq_abs] using h1'.trans h2'
    have hq_close : ∃ Ctot ≥ 0, ∀ t : ℝ, |t| ≤ 1 →
        |q.eval t - (1 + (1 / 24 : ℝ) * t ^ 2 * (A ^ 2).trace)| ≤ Ctot * t ^ 4 := by
      refine ⟨C1 + (d.factorial : ℝ) * (d : ℝ) * R1 ^ d * Cd1, by positivity, fun t ht => ?_⟩
      have hP1 : ‖dexpPoly3 d A t‖ ≤ R1 - Cd1 := by
        unfold dexpPoly3
        have ht1 : |t| ≤ 1 := ht
        have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have ht3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have hn1 := norm_add_le ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A +
          (t ^ 2 / 6 : ℝ) • A ^ 2) ((-(t ^ 3 / 24 : ℝ)) • A ^ 3)
        have hn2 := norm_add_le ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A)
          ((t ^ 2 / 6 : ℝ) • A ^ 2)
        have hn3 := norm_add_le (1 : Matrix (Fin d) (Fin d) ℝ) ((-(t / 2 : ℝ)) • A)
        have ha1 : ‖(-(t / 2 : ℝ)) • A‖ ≤ ‖A‖ / 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht1 (by norm_num : (0 : ℝ) ≤ 2))
            (norm_nonneg A); linarith
        have ha2 : ‖(t ^ 2 / 6 : ℝ) • A ^ 2‖ ≤ ‖A ^ 2‖ / 6 := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2 (by norm_num : (0 : ℝ) ≤ 6))
            (norm_nonneg (A ^ 2)); linarith
        have ha3 : ‖(-(t ^ 3 / 24 : ℝ)) • A ^ 3‖ ≤ ‖A ^ 3‖ / 24 := by
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
          have := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht3 (by norm_num : (0 : ℝ) ≤ 24))
            (norm_nonneg (A ^ 3)); linarith
        dsimp only [R1]; linarith
      have hM1 : ‖dexpSeries d A t‖ ≤ R1 := by
        have ht4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        have htri := norm_add_le (dexpSeries d A t - dexpPoly3 d A t) (dexpPoly3 d A t)
        rw [sub_add_cancel] at htri
        have hcd := (hd1 t ht).trans (mul_le_of_le_one_right hCd1 ht4)
        linarith
      have hdet := det_sub_bound (dexpSeries d A t) (dexpPoly3 d A t) R1 (Cd1 * |t| ^ 4)
        hR1 (by positivity) (fun i j => (hentry _ i j).trans hM1)
        (fun i j => (hentry _ i j).trans (hP1.trans (by linarith)))
        (fun i j => by simpa [Matrix.sub_apply] using (hentry _ i j).trans (hd1 t ht))
      have ht4 : |t| ^ 4 = t ^ 4 := by
        calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
          _ = (t ^ 2) ^ 2 := by rw [sq_abs]
          _ = t ^ 4 := by ring
      rw [ht4] at hdet
      rw [hq_eval t]
      have hsplit : (dexpPoly3 d A t).det - (1 + 1 / 24 * t ^ 2 * (A ^ 2).trace) =
          -((dexpSeries d A t).det - (dexpPoly3 d A t).det) +
          ((dexpSeries d A t).det - (1 + 1 / 24 * t ^ 2 * (A ^ 2).trace)) := by ring
      rw [hsplit]
      have htri := abs_add_le (-((dexpSeries d A t).det - (dexpPoly3 d A t).det))
        ((dexpSeries d A t).det - (1 + 1 / 24 * t ^ 2 * (A ^ 2).trace))
      rw [abs_neg] at htri
      linarith [h1 t ht]
    rcases hq_close with ⟨Ctot, hCtot, hqc⟩
    have h0 : q.coeff 0 = 1 := by
      have h := hqc 0 (by norm_num)
      simp only [zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 4 ≠ 0), mul_zero, zero_mul, add_zero, abs_nonpos_iff,
        sub_eq_zero] at h
      rw [Polynomial.coeff_zero_eq_eval_zero]
      exact h
    refine ⟨h0, ?_⟩
    -- Even average `(q.eval t + q.eval (-t)) / 2` isolates `q.coeff 2` as `t → 0`!
    by_contra hne
    have hdiff_pos : 0 < |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let K : ℝ := Ctot + Cq1 + 1
    have hK : 0 < K := by positivity
    let t0 : ℝ := min (1 / 2 : ℝ) (Real.sqrt (|q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / (2 * K)))
    have ht0_pos : 0 < t0 := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have ht0_le1 : |t0| ≤ 1 := by rw [abs_of_pos ht0_pos]; exact (min_le_left _ _).trans (by norm_num)
    have hp1 := hqc t0 ht0_le1
    have hp2 := hqc (-t0) (by rwa [abs_neg])
    have hq1_p := hq1 t0 ht0_le1
    have hq1_m := hq1 (-t0) (by rwa [abs_neg])
    rw [h0] at hq1_p hq1_m
    have ht4 : |t0| ^ 4 = t0 ^ 4 := by
      calc |t0| ^ 4 = (|t0| ^ 2) ^ 2 := by ring
        _ = (t0 ^ 2) ^ 2 := by rw [sq_abs]
        _ = t0 ^ 4 := by ring
    rw [ht4] at hq1_p
    rw [abs_neg, ht4] at hq1_m
    have havg : (q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace) * t0 ^ 2 =
        (((q.eval t0 - (1 + (1 / 24 : ℝ) * t0 ^ 2 * (A ^ 2).trace)) +
          (q.eval (-t0) - (1 + (1 / 24 : ℝ) * (-t0) ^ 2 * (A ^ 2).trace))) -
         ((q.eval t0 - (1 + q.coeff 1 * t0 + q.coeff 2 * t0 ^ 2 + q.coeff 3 * t0 ^ 3)) +
          (q.eval (-t0) - (1 + q.coeff 1 * (-t0) + q.coeff 2 * (-t0) ^ 2 + q.coeff 3 * (-t0) ^ 3)))) / 2 := by
      ring
    have habs_le : |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| * t0 ^ 2 ≤ (Ctot + Cq1) * t0 ^ 4 := by
      have hl : |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| * t0 ^ 2 =
          |(q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace) * t0 ^ 2| := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos ht0_pos)]
      rw [hl, havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri := abs_sub
        ((q.eval t0 - (1 + (1 / 24 : ℝ) * t0 ^ 2 * (A ^ 2).trace)) +
         (q.eval (-t0) - (1 + (1 / 24 : ℝ) * (-t0) ^ 2 * (A ^ 2).trace)))
        ((q.eval t0 - (1 + q.coeff 1 * t0 + q.coeff 2 * t0 ^ 2 + q.coeff 3 * t0 ^ 3)) +
         (q.eval (-t0) - (1 + q.coeff 1 * (-t0) + q.coeff 2 * (-t0) ^ 2 + q.coeff 3 * (-t0) ^ 3)))
      have ht1 := abs_add_le (q.eval t0 - (1 + (1 / 24 : ℝ) * t0 ^ 2 * (A ^ 2).trace))
        (q.eval (-t0) - (1 + (1 / 24 : ℝ) * (-t0) ^ 2 * (A ^ 2).trace))
      have ht2 := abs_add_le (q.eval t0 - (1 + q.coeff 1 * t0 + q.coeff 2 * t0 ^ 2 + q.coeff 3 * t0 ^ 3))
        (q.eval (-t0) - (1 + q.coeff 1 * (-t0) + q.coeff 2 * (-t0) ^ 2 + q.coeff 3 * (-t0) ^ 3))
      have hneg4 : (-t0) ^ 4 = t0 ^ 4 := by ring
      rw [hneg4] at hp2
      linarith
    have ht0_sq : t0 ^ 2 ≤ |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / (2 * K) := by
      have h1 : t0 ≤ Real.sqrt (|q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / (2 * K)) := min_le_right _ _
      exact (pow_le_pow_left₀ ht0_pos.le h1 2).trans_eq (Real.sq_sqrt (by positivity))
    have hdiv : |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| ≤ (Ctot + Cq1) * t0 ^ 2 := by
      have hmul : |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| * t0 ^ 2 ≤
          ((Ctot + Cq1) * t0 ^ 2) * t0 ^ 2 := by linarith
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ht0_pos)
    have hcontra : (Ctot + Cq1) * t0 ^ 2 < |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| := by
      calc (Ctot + Cq1) * t0 ^ 2
          ≤ (Ctot + Cq1) * (|q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / (2 * K)) :=
            mul_le_mul_of_nonneg_left ht0_sq (by positivity)
        _ < K * (|q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / (2 * K)) := by
            have hlt : Ctot + Cq1 < K := by dsimp only [K]; linarith
            exact mul_lt_mul_of_pos_right hlt (by positivity)
        _ = |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| / 2 := by field_simp [hK.ne']
        _ < |q.coeff 2 - (1 / 24 : ℝ) * (A ^ 2).trace| := by linarith
    linarith
  -- Uniform `polyL1` bound `polyL1 q ≤ Cq_u`
  have hentry_le : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d), |M i j| ≤ ‖M‖ := by
    intro M i j
    have h1 : ‖M i j‖ ≤ ∑ c : Fin d, ‖M i c‖ :=
      Finset.single_le_sum (fun c _ => norm_nonneg _) (Finset.mem_univ j)
    have h2 : ∑ c : Fin d, ‖M i c‖ ≤ ‖M‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hsup : (∑ c : Fin d, ‖M i c‖₊) ≤
          Finset.univ.sup (fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) :=
        Finset.le_sup (f := fun r : Fin d => ∑ c : Fin d, ‖M r c‖₊) (Finset.mem_univ i)
      simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.mpr hsup
    simpa [Real.norm_eq_abs] using h1.trans h2
  have hP_polyL1 : ∀ i j : Fin d, polyL1 (Pmat i j) ≤ M_entry := by
    intro i j
    have hdeg : (Pmat i j).natDegree < 4 := by
      have hd1 : (Polynomial.C ((1 : Matrix (Fin d) (Fin d) ℝ) i j) +
          Polynomial.C (B₁ i j) * Polynomial.X +
          Polynomial.C (B₂ i j) * Polynomial.X ^ 2 +
          Polynomial.C (B₃ i j) * Polynomial.X ^ 3).natDegree ≤ 3 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
          · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
            exact (Polynomial.natDegree_mul_le).trans (by simp)
          · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
        · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by norm_num)
      exact Nat.lt_succ_of_le hd1
    rw [polyL1_eq_sum_range (Pmat i j) 4 hdeg]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have hc0 : |(Pmat i j).coeff 0| ≤ 1 := by
      have : (Pmat i j).coeff 0 = (1 : Matrix (Fin d) (Fin d) ℝ) i j := by
        simp [Pmat, Polynomial.coeff_X, Polynomial.coeff_X_pow]
      rw [this]; by_cases h : i = j <;> simp [Matrix.one_apply, h]
    have hc1 : |(Pmat i j).coeff 1| ≤ S / 2 := by
      have : (Pmat i j).coeff 1 = B₁ i j := by simp [Pmat]
      rw [this]; dsimp only [B₁]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := (hentry_le A i j).trans hAle; linarith
    have hc2 : |(Pmat i j).coeff 2| ≤ S ^ 2 / 6 := by
      have : (Pmat i j).coeff 2 = B₂ i j := by simp [Pmat]
      rw [this]; dsimp only [B₂]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have := (hentry_le (A ^ 2) i j).trans hA2_le; linarith
    have hc3 : |(Pmat i j).coeff 3| ≤ S ^ 3 / 24 := by
      have : (Pmat i j).coeff 3 = B₃ i j := by simp [Pmat]
      rw [this]; dsimp only [B₃]
      simp only [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_neg, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 1), abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      have := (hentry_le (A ^ 3) i j).trans hA3_le; linarith
    dsimp only [M_entry]; linarith
  have hq_polyL1 : polyL1 q ≤ Cq_u := by
    have hsum_L1 : ∀ (s : Finset (Equiv.Perm (Fin d))) (f : Equiv.Perm (Fin d) → Polynomial ℝ),
        polyL1 (∑ σ ∈ s, f σ) ≤ ∑ σ ∈ s, polyL1 (f σ) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp [polyL1]
      | insert σ s hσ ih =>
        rw [Finset.sum_insert hσ, Finset.sum_insert hσ]
        exact (polyL1_add _ _).trans (add_le_add (le_refl _) ih)
    dsimp only [q]; rw [Matrix.det_apply]
    refine (hsum_L1 _ _).trans ?_
    have hterm : ∀ σ : Equiv.Perm (Fin d),
        polyL1 (Equiv.Perm.sign σ • ∏ i : Fin d, Pmat (σ i) i) ≤ M_entry ^ d := by
      intro σ
      have hsign : polyL1 (Equiv.Perm.sign σ • ∏ i : Fin d, Pmat (σ i) i) =
          polyL1 (∏ i : Fin d, Pmat (σ i) i) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
        · simp [hs]
        · simp only [hs, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
          unfold polyL1; simp [Polynomial.natDegree_neg]
      rw [hsign]
      simpa [Fintype.card_fin] using polyL1_finset_prod Finset.univ
        (fun i => Pmat (σ i) i) M_entry hM_entry (fun i _ => hP_polyL1 (σ i) i)
    calc ∑ σ : Equiv.Perm (Fin d), polyL1 (Equiv.Perm.sign σ • ∏ i : Fin d, Pmat (σ i) i)
        ≤ ∑ _σ : Equiv.Perm (Fin d), M_entry ^ d := Finset.sum_le_sum fun σ _ => hterm σ
      _ = Cq_u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  -- Uniform polynomial tail bound using `polyL1 q ≤ Cq_u`
  have hq_tail_u : ∀ t : ℝ, |t| ≤ 1 →
      |q.eval t - (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)| ≤
        Cq_u * |t| ^ 4 := by
    intro t ht
    let N := max 4 (q.natDegree + 1)
    have hsum : q.eval t = ∑ k ∈ Finset.range N, q.coeff k * t ^ k :=
      Polynomial.eval_eq_sum_range' (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) t
    have hsplit : ∑ k ∈ Finset.range N, q.coeff k * t ^ k =
        (∑ k ∈ Finset.range 4, q.coeff k * t ^ k) + ∑ k ∈ Finset.Ico 4 N, q.coeff k * t ^ k :=
      (Finset.sum_range_add_sum_Ico (fun k => q.coeff k * t ^ k) (le_max_left 4 (q.natDegree + 1))).symm
    have hr4 : ∑ k ∈ Finset.range 4, q.coeff k * t ^ k =
        1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3 := by
      simp [Finset.sum_range_succ, hq02.1, hq02.2]
    rw [hsum, hsplit, hr4, add_sub_cancel_left]
    have h1 : |∑ k ∈ Finset.Ico 4 N, q.coeff k * t ^ k| ≤
        (∑ k ∈ Finset.Ico 4 N, |q.coeff k|) * |t| ^ 4 := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [abs_mul, abs_pow]
      have hk4 : 4 ≤ k := (Finset.mem_Ico.mp hk).1
      have hpow : |t| ^ k ≤ |t| ^ 4 := by
        have h' : |t| ^ (k - 4) ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
        rw [show |t| ^ k = |t| ^ 4 * |t| ^ (k - 4) by rw [← pow_add, Nat.add_sub_of_le hk4]]
        nlinarith [pow_nonneg (abs_nonneg t) 4]
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    have h2 : ∑ k ∈ Finset.Ico 4 N, |q.coeff k| ≤ polyL1 q := by
      rw [polyL1_eq_sum_range q N (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2) (fun _ _ _ => abs_nonneg _)
    exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans hq_polyL1) (pow_nonneg (abs_nonneg t) 4))
  -- Uniform `dexpSeries - dexpPoly3` bound using `‖A‖ ≤ S`
  have hd_tail_u : ∀ t : ℝ, |t| ≤ 1 → ‖dexpSeries d A t - dexpPoly3 d A t‖ ≤ Cd_u * |t| ^ 4 := by
    intro t ht
    have h1 := (dexpSeries_sub_poly3_bound d A)
    -- Direct norm monotonicity: `Real.exp ‖A‖ * ‖A‖^4 ≤ Real.exp S * S^4 = Cd_u`
    have hsumm := dexpSeries_summable d A t
    have hsplit := hsumm.sum_add_tsum_nat_add 4
    have hpoly : ∑ i ∈ Finset.range 4, ((-t) ^ i / ((i + 1).factorial : ℝ)) • A ^ i = dexpPoly3 d A t := by
      ext i j
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial, pow_zero, pow_one, dexpPoly3, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    unfold dexpSeries
    rw [← hsplit, hpoly, add_sub_cancel_left]
    have htail_le := norm_tsum_le_tsum_norm (hsumm.comp_injective (add_left_injective 4)).norm
    have hterm_le : ∀ k : ℕ,
        ‖((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ ≤
          (S ^ k / (k.factorial : ℝ)) * (S ^ 4 * |t| ^ 4) := by
      intro k
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        abs_of_pos (by exact_mod_cast Nat.factorial_pos (k + 5) : (0 : ℝ) < ((k + 5).factorial : ℝ))]
      have hpow : ‖A ^ (k + 4)‖ ≤ S ^ (k + 4) :=
        (norm_pow_le' A (by omega)).trans (pow_le_pow_left₀ (norm_nonneg A) hAle (k + 4))
      have ht_pow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hfac : (k.factorial : ℝ) ≤ ((k + 5).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have hdiv : |t| ^ (k + 4) / ((k + 5).factorial : ℝ) ≤ |t| ^ 4 / (k.factorial : ℝ) := by
        have ht4 : |t| ^ (k + 4) ≤ |t| ^ 4 := by
          rw [pow_add]; nlinarith [pow_nonneg (abs_nonneg t) 4]
        exact (div_le_div_of_nonneg_right ht4 (by positivity)).trans
          (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) 4) hfac_pos hfac)
      calc |t| ^ (k + 4) / ((k + 5).factorial : ℝ) * ‖A ^ (k + 4)‖
          ≤ |t| ^ 4 / (k.factorial : ℝ) * S ^ (k + 4) :=
            mul_le_mul hdiv hpow (norm_nonneg _) (div_nonneg (pow_nonneg (abs_nonneg t) 4) hfac_pos.le)
        _ = (S ^ k / (k.factorial : ℝ)) * (S ^ 4 * |t| ^ 4) := by rw [pow_add]; ring
    have hsumm_exp : Summable (fun k : ℕ => (S ^ k / (k.factorial : ℝ)) * (S ^ 4 * |t| ^ 4)) :=
      (Real.summable_pow_div_factorial S).mul_right _
    have htsum_le := Summable.tsum_le_tsum hterm_le (hsumm.comp_injective (add_left_injective 4)).norm hsumm_exp
    have hexp_r : (∑' x : ℕ, S ^ x / (x.factorial : ℝ)) = Real.exp S := by
      rw [Real.exp_eq_exp_ℝ]; exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) S).symm
    rw [tsum_mul_right, hexp_r] at htsum_le
    have htail_le' : ‖∑' k : ℕ, ((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ ≤
        ∑' k : ℕ, ‖((-t) ^ (k + 4) / ((k + 5).factorial : ℝ)) • A ^ (k + 4)‖ := htail_le
    dsimp only [Cd_u]; linarith
  -- Combine + evenness!
  have hbound_odd : ∀ t : ℝ, |t| ≤ 1 →
      |(dexpSeries d A t).det -
        (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)| ≤
        (C_det_u + Cq_u) * |t| ^ 4 := by
    intro t ht
    have hP_norm : ‖dexpPoly3 d A t‖ ≤ R_u - Cd_u := by
      unfold dexpPoly3
      have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have ht3 : |t| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have hn1 := norm_add_le ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A +
        (t ^ 2 / 6 : ℝ) • A ^ 2) ((-(t ^ 3 / 24 : ℝ)) • A ^ 3)
      have hn2 := norm_add_le ((1 : Matrix (Fin d) (Fin d) ℝ) + (-(t / 2 : ℝ)) • A)
        ((t ^ 2 / 6 : ℝ) • A ^ 2)
      have hn3 := norm_add_le (1 : Matrix (Fin d) (Fin d) ℝ) ((-(t / 2 : ℝ)) • A)
      have ha1 : ‖(-(t / 2 : ℝ)) • A‖ ≤ S / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul (div_le_div_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 2)) hAle
          (norm_nonneg A) (by norm_num); linarith
      have ha2 : ‖(t ^ 2 / 6 : ℝ) • A ^ 2‖ ≤ S ^ 2 / 6 := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have := mul_le_mul (div_le_div_of_nonneg_right ht2 (by norm_num : (0 : ℝ) ≤ 6)) hA2_le
          (norm_nonneg (A ^ 2)) (by norm_num); linarith
      have ha3 : ‖(-(t ^ 3 / 24 : ℝ)) • A ^ 3‖ ≤ S ^ 3 / 24 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        have := mul_le_mul (div_le_div_of_nonneg_right ht3 (by norm_num : (0 : ℝ) ≤ 24)) hA3_le
          (norm_nonneg (A ^ 3)) (by norm_num); linarith
      dsimp only [R_u]; linarith
    have hM_norm : ‖dexpSeries d A t‖ ≤ R_u := by
      have ht4 : |t| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
      have htri := norm_add_le (dexpSeries d A t - dexpPoly3 d A t) (dexpPoly3 d A t)
      rw [sub_add_cancel] at htri
      have hcd := (hd_tail_u t ht).trans (mul_le_of_le_one_right hCd_u ht4)
      linarith
    have hdet_diff : |(dexpSeries d A t).det - (dexpPoly3 d A t).det| ≤ C_det_u * |t| ^ 4 := by
      have h := det_sub_bound (dexpSeries d A t) (dexpPoly3 d A t) R_u (Cd_u * |t| ^ 4)
        hR_u_ge1 (by positivity)
        (fun i j => (hentry_le _ i j).trans hM_norm)
        (fun i j => (hentry_le _ i j).trans (hP_norm.trans (by linarith)))
        (fun i j => by simpa [Matrix.sub_apply] using (hentry_le _ i j).trans (hd_tail_u t ht))
      dsimp only [C_det_u]; linarith
    have hqt := hq_tail_u t ht
    rw [hq_eval t] at hqt
    have hrew :
        (dexpSeries d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3) =
        ((dexpSeries d A t).det - (dexpPoly3 d A t).det) +
        ((dexpPoly3 d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)) := by ring
    rw [hrew]
    linarith [abs_add_le ((dexpSeries d A t).det - (dexpPoly3 d A t).det)
      ((dexpPoly3 d A t).det -
        (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3))]
  intro t ht
  have hpos := hbound_odd t ht
  have hneg := hbound_odd (-t) (by rwa [abs_neg])
  rw [dexpSeries_det_even A hA t, abs_neg] at hneg
  have havg :
      (dexpSeries d A t).det - (1 + (1 / 24 : ℝ) * t ^ 2 * (A ^ 2).trace) =
      (((dexpSeries d A t).det -
          (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3)) +
       ((dexpSeries d A t).det -
          (1 + q.coeff 1 * (-t) + (1 / 24 : ℝ) * (A ^ 2).trace * (-t) ^ 2 + q.coeff 3 * (-t) ^ 3))) / 2 := by
    ring
  rw [havg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le
    ((dexpSeries d A t).det -
      (1 + q.coeff 1 * t + (1 / 24 : ℝ) * (A ^ 2).trace * t ^ 2 + q.coeff 3 * t ^ 3))
    ((dexpSeries d A t).det -
      (1 + q.coeff 1 * (-t) + (1 / 24 : ℝ) * (A ^ 2).trace * (-t) ^ 2 + q.coeff 3 * (-t) ^ 3))
  have ht4 : |t| ^ 4 = t ^ 4 := by
    calc |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
      _ = (t ^ 2) ^ 2 := by rw [sq_abs]
      _ = t ^ 4 := by ring
  rw [ht4] at hpos hneg
  linarith

/-- Uniform-ball Section 4 Haar Jacobian expansion (`§4`, Kirwin Theorem 2.1):
for EVERY eligible `IsSimpleNonAbelianModel M`, EVERY orthonormal tangent Lie-algebra basis `T`,
and EVERY radius `R ≥ 0`, there exists `C ≥ 0` INDEPENDENT of `X ∈ 𝔤` such that for all `X ∈ 𝔤`
with `frobNormSq X ≤ R²`,
`|det (dexpBasisMat T X 1) - (1 - (M.cG / 24) * frobNormSq X)| ≤ C * (frobNormSq X)²`,
together with `det (dexpBasisMat T 0 1) = 1 > 0`. -/
public theorem haar_jacobian_fourth_order_uniform_ball (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C ≥ 0, ∀ X ∈ Submodule.span ℝ (Set.range T),
      frobNormSq X ≤ R ^ 2 →
      |(dexpBasisMat T X 1).det - (1 - (M.cG / 24) * frobNormSq X)| ≤ C * (frobNormSq X) ^ 2 := by
  let _ := Matrix.linftyOpNormedRing (n := Fin M.dim) (α := ℝ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin M.dim) (R := ℝ) (α := ℝ)
  have hcG_nn : 0 ≤ M.cG := le_of_lt M.cG_pos
  let K : ℝ := (M.dim : ℝ) * Real.sqrt M.cG
  have hK : 0 ≤ K := by positivity
  let S : ℝ := max 1 (K * R)
  have hS : 1 ≤ S := le_max_left _ _
  have hS_pos : 0 < S := by linarith
  rcases dexpSeries_det_fourth_order_uniform_ray (d := M.dim) S hS with ⟨C0, hC0, hray⟩
  refine ⟨C0 * (K / S) ^ 4, by positivity, fun X hX hXle => ?_⟩
  have hXskew : Xᴴ = -X := by
    refine Submodule.span_induction (p := fun Y _ => Yᴴ = -Y) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩; exact hskew a
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change ((r : ℂ) • x)ᴴ = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  have hA_skew : (adBasisMat T X)ᵀ = -adBasisMat T X := by
    ext a b
    simp only [Matrix.transpose_apply, Matrix.neg_apply, adBasisMat]
    unfold frobInner matAd
    have h1 : (X * T b - T b * X)ᴴ * T a = (X * (T b)ᴴ - (T b)ᴴ * X) * T a := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXskew,
        Matrix.mul_neg, Matrix.neg_mul]; abel_nf
    have htr : ((T b)ᴴ * (X * T a - T a * X)).trace = -((X * (T b)ᴴ - (T b)ᴴ * X) * T a).trace := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
      have ht1 : ((T b)ᴴ * (X * T a)).trace = ((T b)ᴴ * X * T a).trace := by rw [Matrix.mul_assoc]
      have ht2 : ((T b)ᴴ * (T a * X)).trace = (X * (T b)ᴴ * T a).trace := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((T b)ᴴ * T a) X, ← Matrix.mul_assoc]
      rw [ht1, ht2]; ring
    have hcomm : (((X * T b - T b * X)ᴴ * T a).trace).re = (((T a)ᴴ * (X * T b - T b * X)).trace).re := by
      have ht : ((X * T b - T b * X)ᴴ * T a).trace = star (((T a)ᴴ * (X * T b - T b * X)).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [ht, Complex.star_def, Complex.conj_re]
    rw [← hcomm, h1, htr, Complex.neg_re]
  have htr_sq : ((adBasisMat T X) ^ 2).trace = -M.cG * frobNormSq X := by
    -- Reuse the exact trace computation from `haar_jacobian_fourth_order_expansion`!
    rcases haar_jacobian_fourth_order_expansion M hM T hskew horth hexp _hspan hclosed X hX with
      ⟨C1, hC1, h1⟩
    rcases dexpSeries_det_fourth_order (adBasisMat T X) hA_skew with ⟨C2, hC2, h2⟩
    by_contra hne
    have hpos : 0 < |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let C12 := C1 + C2 + 1
    let t0 := min (1 / 2 : ℝ) (Real.sqrt (|((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / (48 * C12)))
    have ht0 : 0 < t0 := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have ht01 : |t0| ≤ 1 := by rw [abs_of_pos ht0]; exact (min_le_left _ _).trans (by norm_num)
    have ha := h1 t0 ht01
    have hb := h2 t0 ht01
    unfold dexpBasisMat at ha
    have hdiff : (1 / 24 : ℝ) * t0 ^ 2 * (((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)) =
        ((dexpSeries M.dim (adBasisMat T X) t0).det - (1 - M.cG / 24 * t0 ^ 2 * frobNormSq X)) -
        ((dexpSeries M.dim (adBasisMat T X) t0).det - (1 + 1 / 24 * t0 ^ 2 * ((adBasisMat T X) ^ 2).trace)) := by
      ring
    have habs : (1 / 24 : ℝ) * t0 ^ 2 * |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| ≤
        (C1 + C2) * t0 ^ 4 := by
      have h := abs_sub
        ((dexpSeries M.dim (adBasisMat T X) t0).det - (1 - M.cG / 24 * t0 ^ 2 * frobNormSq X))
        ((dexpSeries M.dim (adBasisMat T X) t0).det - (1 + 1 / 24 * t0 ^ 2 * ((adBasisMat T X) ^ 2).trace))
      rw [← hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24),
        abs_of_pos (sq_pos_of_pos ht0)] at h
      linarith
    have hdiv : |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| ≤ 24 * (C1 + C2) * t0 ^ 2 := by
      have hmul : |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| * t0 ^ 2 ≤
          (24 * (C1 + C2) * t0 ^ 2) * t0 ^ 2 := by linarith
      exact le_of_mul_le_mul_right hmul (sq_pos_of_pos ht0)
    have ht0_sq : t0 ^ 2 ≤ |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / (48 * C12) :=
      (pow_le_pow_left₀ ht0.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    have hcontra : 24 * (C1 + C2) * t0 ^ 2 < |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| := by
      have hlt : C1 + C2 < C12 := by dsimp only [C12]; linarith
      calc 24 * (C1 + C2) * t0 ^ 2
          ≤ 24 * (C1 + C2) * (|((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / (48 * C12)) :=
            mul_le_mul_of_nonneg_left ht0_sq (by positivity)
        _ < 24 * C12 * (|((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / (48 * C12)) := by
            have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 24))
              (by positivity : 0 < |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / (48 * C12))
            exact this
        _ = |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| / 2 := by
            have hC12_ne : C12 ≠ 0 := by dsimp only [C12]; linarith
            field_simp [hC12_ne]; ring
        _ < |((adBasisMat T X) ^ 2).trace - (-M.cG * frobNormSq X)| := by linarith
    linarith
  -- Bound `‖adBasisMat T X‖ ≤ K * √(frobNormSq X)` using `((adBasisMat T X)^2).trace = -M.cG * frobNormSq X`!
  have hA_norm_le : ‖adBasisMat T X‖ ≤ K * Real.sqrt (frobNormSq X) := by
    have hsum_sq : ∑ a : Fin M.dim, ∑ b : Fin M.dim, (adBasisMat T X a b) ^ 2 = M.cG * frobNormSq X := by
      have htr : ((adBasisMat T X) ^ 2).trace =
          -(∑ a : Fin M.dim, ∑ b : Fin M.dim, (adBasisMat T X a b) ^ 2) := by
        rw [sq, Matrix.trace, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hba : adBasisMat T X b a = -(adBasisMat T X a b) := by
          have := congrFun (congrFun hA_skew a) b
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
          exact this
        rw [hba]; ring
      linarith
    have hentry_sq : ∀ a b : Fin M.dim, |adBasisMat T X a b| ≤ Real.sqrt (M.cG * frobNormSq X) := by
      intro a b
      have h1 : (adBasisMat T X a b) ^ 2 ≤ ∑ c : Fin M.dim, (adBasisMat T X a c) ^ 2 :=
        Finset.single_le_sum (fun c _ => sq_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ c : Fin M.dim, (adBasisMat T X a c) ^ 2 ≤ M.cG * frobNormSq X := by
        rw [← hsum_sq]
        exact Finset.single_le_sum (fun r _ => Finset.sum_nonneg fun c _ => sq_nonneg _) (Finset.mem_univ a)
      have hle : (adBasisMat T X a b) ^ 2 ≤ M.cG * frobNormSq X := h1.trans h2
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
    rw [Matrix.linfty_opNorm_def]
    have hnn : 0 ≤ K * Real.sqrt (frobNormSq X) := by positivity
    rw [← NNReal.coe_mk _ hnn, NNReal.coe_le_coe]
    refine Finset.sup_le fun a _ => ?_
    rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_sum, coe_nnnorm, NNReal.coe_mk, Real.norm_eq_abs]
    calc ∑ b : Fin M.dim, |adBasisMat T X a b|
        ≤ ∑ _b : Fin M.dim, Real.sqrt (M.cG * frobNormSq X) :=
          Finset.sum_le_sum fun b _ => hentry_sq a b
      _ = (M.dim : ℝ) * Real.sqrt (M.cG * frobNormSq X) := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ = K * Real.sqrt (frobNormSq X) := by
          rw [Real.sqrt_mul hcG_nn]; dsimp only [K]; ring
  have hfn_nn : 0 ≤ frobNormSq X := by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (X k i).re, sq_nonneg (X k i).im]
  by_cases hX0 : frobNormSq X = 0
  · have hA0 : adBasisMat T X = 0 := by
      have hn0 : ‖adBasisMat T X‖ ≤ 0 := by simpa [hX0] using hA_norm_le
      exact norm_eq_zero.mp (le_antisymm hn0 (norm_nonneg _))
    have hD1 : dexpBasisMat T X 1 = 1 := by
      unfold dexpBasisMat dexpSeries; rw [hA0, tsum_eq_single 0]
      · simp
      · intro k hk; rw [zero_pow hk, smul_zero]
    rw [hD1, Matrix.det_one, hX0]; simp
  · have hXpos : 0 < frobNormSq X := lt_of_le_of_ne hfn_nn (Ne.symm hX0)
    by_cases hA0 : ‖adBasisMat T X‖ = 0
    · have hAeq0 : adBasisMat T X = 0 := norm_eq_zero.mp hA0
      have htr0 : ((adBasisMat T X) ^ 2).trace = 0 := by rw [hAeq0]; simp
      have h0 : M.cG * frobNormSq X = 0 := by linarith
      have hD1 : dexpBasisMat T X 1 = 1 := by
        unfold dexpBasisMat dexpSeries; rw [hAeq0, tsum_eq_single 0]
        · simp
        · intro k hk; rw [zero_pow hk, smul_zero]
      rw [hD1, Matrix.det_one]
      have hrew : (1 : ℝ) - (1 - M.cG / 24 * frobNormSq X) = (M.cG * frobNormSq X) / 24 := by ring
      rw [hrew, h0]; simp; positivity
    · have hApos : 0 < ‖adBasisMat T X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
      let t : ℝ := ‖adBasisMat T X‖ / S
      have ht_pos : 0 < t := div_pos hApos hS_pos
      have hA_le_KR : ‖adBasisMat T X‖ ≤ K * R :=
        hA_norm_le.trans (mul_le_mul_of_nonneg_left
          ((Real.sqrt_le_sqrt hXle).trans_eq (Real.sqrt_sq hR)) hK)
      have ht_le1 : |t| ≤ 1 := by
        rw [abs_of_pos ht_pos]; dsimp only [t]; rw [div_le_one hS_pos]
        exact hA_le_KR.trans (le_max_right _ _)
      let A0 : Matrix (Fin M.dim) (Fin M.dim) ℝ := t⁻¹ • adBasisMat T X
      have hA0_skew : A0ᵀ = -A0 := by
        dsimp only [A0]; rw [Matrix.transpose_smul, hA_skew, smul_neg]
      have hA0_norm : ‖A0‖ ≤ S := by
        dsimp only [A0]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
        dsimp only [t]; rw [inv_div, div_mul_cancel₀ S hApos.ne']
      have hdexp_eq : dexpSeries M.dim A0 t = dexpBasisMat T X 1 := by
        unfold dexpBasisMat dexpSeries
        refine tsum_congr fun k => ?_
        dsimp only [A0]
        rw [smul_pow, smul_smul]
        congr 1
        have h1 : (-t) ^ k = (-1 : ℝ) ^ k * t ^ k := by rw [← mul_pow]; ring_nf
        rw [h1, inv_pow]
        field_simp [ht_pos.ne']
      have htr0 : t ^ 2 * (A0 ^ 2).trace = -M.cG * frobNormSq X := by
        dsimp only [A0]
        rw [smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow, ← mul_assoc,
          mul_inv_cancel₀ (sq_pos_of_pos ht_pos).ne', one_mul, htr_sq]
      have h := hray A0 hA0_skew hA0_norm t ht_le1
      rw [hdexp_eq] at h
      have hmain : 1 + (1 / 24 : ℝ) * t ^ 2 * (A0 ^ 2).trace = 1 - M.cG / 24 * frobNormSq X := by
        linarith [htr0]
      rw [hmain] at h
      have ht4_le : t ^ 4 ≤ (K / S) ^ 4 * (frobNormSq X) ^ 2 := by
        have h1 : t ≤ (K / S) * Real.sqrt (frobNormSq X) := by
          dsimp only [t]
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hA_norm_le hS_pos.le
        have h4 := pow_le_pow_left₀ ht_pos.le h1 4
        have hsq : (Real.sqrt (frobNormSq X)) ^ 4 = (frobNormSq X) ^ 2 := by
          have : (Real.sqrt (frobNormSq X)) ^ 4 = ((Real.sqrt (frobNormSq X)) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt hfn_nn]
        rwa [mul_pow, hsq] at h4
      calc |(dexpBasisMat T X 1).det - (1 - M.cG / 24 * frobNormSq X)|
          ≤ C0 * t ^ 4 := h
        _ ≤ C0 * ((K / S) ^ 4 * (frobNormSq X) ^ 2) := mul_le_mul_of_nonneg_left ht4_le hC0
        _ = C0 * (K / S) ^ 4 * (frobNormSq X) ^ 2 := by ring

end PCMMassGap
