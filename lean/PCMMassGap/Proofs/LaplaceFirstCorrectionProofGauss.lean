-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib

/-!
# The first correction in the method of Laplace: the Gaussian weight

1. Continuous homogeneous functions are comparable with powers of the norm: `hom_abs_le`, `hom_lower`.
2. The weight `exp(-½ ⟨z, Q z⟩)`: integrability `integrable_mul_weight`, integration by parts `gauss_ibp`,
   the moments of order one, two and four `mom1`, `mom2`, `mom4`.
3. The normalized law `gaussLaw`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Filter

namespace LaplaceFirst

/-! ### 1. Homogeneous functions -/

/-- A continuous homogeneous function of degree `n ≥ 1` is at most a multiple of `‖y‖ⁿ`. -/
lemma hom_abs_le {k n : ℕ} (hn : n ≠ 0) {f : (Fin k → ℝ) → ℝ} (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (y : Fin k → ℝ), f (t • y) = t ^ n * f y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C * ‖y‖ ^ n := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy
  · have h0 := hhom 0 0
    rw [zero_smul, zero_pow hn, zero_mul] at h0
    simp [h0, hn]
  · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    have h1 : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hy', one_smul]
    have h2 : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hy']
    have h3 := hC _ h2
    rw [Real.norm_eq_abs] at h3
    calc |f y| = ‖y‖ ^ n * |f (‖y‖⁻¹ • y)| := by
          conv_lhs => rw [h1, hhom, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ ‖y‖ ^ n * max C 0 := by gcongr; exact h3.trans (le_max_left _ _)
      _ = _ := mul_comm _ _

/-- A continuous homogeneous function that is positive away from the origin is at least a positive
multiple of `‖y‖ⁿ`. -/
lemma hom_lower {k n : ℕ} (hn : n ≠ 0) {f : (Fin k → ℝ) → ℝ} (hf : Continuous f)
    (hhom : ∀ (t : ℝ) (y : Fin k → ℝ), f (t • y) = t ^ n * f y)
    (hpos : ∀ y, y ≠ 0 → 0 < f y) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, c * ‖y‖ ^ n ≤ f y := by
  have h00 : f 0 = 0 := by
    have h0 := hhom 0 0
    rwa [zero_smul, zero_pow hn, zero_mul] at h0
  rcases (Metric.sphere (0 : Fin k → ℝ) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp [h00, hn]
    · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have h2 : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hy']
      rw [he] at h2
      exact absurd h2 (Set.notMem_empty _)
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin k → ℝ) 1).exists_isMinOn hne hf.continuousOn
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu
    refine ⟨f u, hpos u hu0, fun y => ?_⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp [h00, hn]
    · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have h1 : y = ‖y‖ • (‖y‖⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hy', one_smul]
      have h2 : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : Fin k → ℝ) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hy']
      have h3 : f u ≤ f (‖y‖⁻¹ • y) := hmin h2
      calc f u * ‖y‖ ^ n ≤ f (‖y‖⁻¹ • y) * ‖y‖ ^ n := by gcongr
        _ = f y := by conv_rhs => rw [h1, hhom, mul_comm]

/-! ### 2. The Gaussian weight -/

/-- `exp(-c ‖z‖²)` is integrable for the maximum norm. -/
lemma integrable_exp_norm {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable fun z : Fin k → ℝ => Real.exp (-c * ‖z‖ ^ 2) := by
  have hb : 0 < c / (k + 1) := by positivity
  have h1 : Integrable fun z : Fin k → ℝ => ∏ i, Real.exp (-(c / (k + 1)) * z i ^ 2) :=
    Integrable.fintype_prod (f := fun (_ : Fin k) (x : ℝ) => Real.exp (-(c / (k + 1)) * x ^ 2))
      fun _ => integrable_exp_neg_mul_sq hb
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum, Real.exp_le_exp,
    ← Finset.mul_sum]
  have h2 : ∑ i, z i ^ 2 ≤ (k + 1) * ‖z‖ ^ 2 := by
    calc ∑ i, z i ^ 2 ≤ ∑ _i : Fin k, ‖z‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) 2
      _ = k * ‖z‖ ^ 2 := by simp
      _ ≤ (k + 1) * ‖z‖ ^ 2 := by gcongr; linarith
  have h3 : c / (k + 1) * ∑ i, z i ^ 2 ≤ c * ‖z‖ ^ 2 := by
    calc c / (k + 1) * ∑ i, z i ^ 2 ≤ c / (k + 1) * ((k + 1) * ‖z‖ ^ 2) := by gcongr
      _ = c * ‖z‖ ^ 2 := by field_simp
  linarith

/-- `‖z‖ⁿ exp(-c ‖z‖²)` is integrable. -/
lemma integrable_pow_mul_exp {k : ℕ} (n : ℕ) {c : ℝ} (hc : 0 < c) :
    Integrable fun z : Fin k → ℝ => ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2) := by
  have hc2 : 0 < c / 2 := by positivity
  refine ((integrable_exp_norm (k := k) hc2).const_mul (1 + n.factorial / (c / 2) ^ n)).mono'
    (by fun_prop) (Eventually.of_forall fun z => ?_)
  have hz := norm_nonneg z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖z‖ ^ n ≤ 1 + (‖z‖ ^ 2) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]
    nlinarith [sq_nonneg (‖z‖ ^ n - 1), sq_nonneg (‖z‖ ^ n)]
  have h2 : (c / 2 * ‖z‖ ^ 2) ^ n / n.factorial ≤ Real.exp (c / 2 * ‖z‖ ^ 2) :=
    Real.pow_div_factorial_le_exp _ (by positivity) n
  have h3 : (‖z‖ ^ 2) ^ n ≤ n.factorial / (c / 2) ^ n * Real.exp (c / 2 * ‖z‖ ^ 2) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h4 : 1 ≤ Real.exp (c / 2 * ‖z‖ ^ 2) := Real.one_le_exp (by positivity)
  have h5 : Real.exp (-c * ‖z‖ ^ 2) =
      Real.exp (-(c / 2) * ‖z‖ ^ 2) * Real.exp (-(c / 2) * ‖z‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : Real.exp (c / 2 * ‖z‖ ^ 2) * Real.exp (-(c / 2) * ‖z‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  calc ‖z‖ ^ n * Real.exp (-c * ‖z‖ ^ 2)
      ≤ ((1 + n.factorial / (c / 2) ^ n) * Real.exp (c / 2 * ‖z‖ ^ 2)) *
          Real.exp (-c * ‖z‖ ^ 2) := by
        gcongr
        linarith
    _ = (1 + n.factorial / (c / 2) ^ n) * (Real.exp (c / 2 * ‖z‖ ^ 2) *
          Real.exp (-(c / 2) * ‖z‖ ^ 2)) * Real.exp (-(c / 2) * ‖z‖ ^ 2) := by rw [h5]; ring
    _ = _ := by rw [h6, mul_one]

/-- A function of growth `‖z‖ⁿ` is integrable against `exp(-q)` if `q ≥ c ‖z‖²`. -/
lemma integrable_mul_weight {k : ℕ} {q g : (Fin k → ℝ) → ℝ} {c C : ℝ} (n : ℕ) (hc : 0 < c)
    (hqc : Continuous q) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ q z) (hg : Continuous g)
    (hgn : ∀ z, |g z| ≤ C * ‖z‖ ^ n) :
    Integrable fun z => g z * Real.exp (-q z) := by
  refine ((integrable_pow_mul_exp (k := k) n hc).const_mul C).mono' (by fun_prop)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
  have h1 : Real.exp (-q z) ≤ Real.exp (-c * ‖z‖ ^ 2) := Real.exp_le_exp.2 (by linarith [hq z])
  exact mul_le_mul (hgn z) h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hgn z))

section Moments

variable {k : ℕ} {Q Cov : Matrix (Fin k) (Fin k) ℝ}

/-- The quadratic form `½ ⟨z, Q z⟩`. -/
noncomputable def qf (Q : Matrix (Fin k) (Fin k) ℝ) (z : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct z (Q.mulVec z)

lemma qf_continuous : Continuous (qf Q) := by
  unfold qf dotProduct Matrix.mulVec dotProduct
  fun_prop

lemma qf_smul (t : ℝ) (z : Fin k → ℝ) : qf Q (t • z) = t ^ 2 * qf Q z := by
  unfold qf
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative of the weight `exp(-½ ⟨z, Q z⟩)` along a column of `Q⁻¹` is `- zᵢ` times it. -/
lemma weight_lineDeriv (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (i : Fin k) (z : Fin k → ℝ) :
    HasLineDerivAt ℝ (fun y => Real.exp (-qf Q y)) (-(z i * Real.exp (-qf Q z))) z
      (fun j => Cov j i) := by
  set v : Fin k → ℝ := fun j => Cov j i with hv
  have hQv : Q.mulVec v = Pi.single i 1 := by
    funext a
    have h1 := congrFun (congrFun hinv a) i
    rw [Matrix.mul_apply] at h1
    rw [Matrix.mulVec, dotProduct, h1, Matrix.one_apply, Pi.single_apply]
  have hsymm : dotProduct v (Q.mulVec z) = z i := by
    have hQT : Qᵀ = Q := by
      have := hQ.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQT, hQv]
    simp [dotProduct_comm]
  have hz : dotProduct z (Q.mulVec v) = z i := by rw [hQv]; simp
  have hexp : ∀ t : ℝ, qf Q (z + t • v) = qf Q z + t * z i + t ^ 2 * qf Q v := by
    intro t
    unfold qf
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hsymm, hz]
    simp only [smul_eq_mul]
    ring
  unfold HasLineDerivAt
  simp only [hexp]
  have h1 : HasDerivAt (fun t : ℝ => -(qf Q z + t * z i + t ^ 2 * qf Q v)) (-(z i)) 0 := by
    have h2 := ((((hasDerivAt_id (0 : ℝ)).mul_const (z i)).const_add (qf Q z)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (qf Q v))).neg
    convert! h2 using 1
    simp
  have h3 := h1.exp
  convert! h3 using 1
  simp
  ring

/-- Gaussian integration by parts along a column of the covariance. -/
lemma gauss_ibp (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (i : Fin k) {f f' : (Fin k → ℝ) → ℝ}
    (hf : ∀ z, HasLineDerivAt ℝ f (f' z) z (fun j => Cov j i))
    (h1 : Integrable fun z => f' z * Real.exp (-qf Q z))
    (h2 : Integrable fun z => (z i * f z) * Real.exp (-qf Q z))
    (h3 : Integrable fun z => f z * Real.exp (-qf Q z)) :
    ∫ z, (z i * f z) * Real.exp (-qf Q z) = ∫ z, f' z * Real.exp (-qf Q z) := by
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure (Fin k → ℝ))) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := f) (f' := f') (g := fun y => Real.exp (-qf Q y))
    (g' := fun z => -(z i * Real.exp (-qf Q z))) (v := fun j => Cov j i)
    (by simpa using h1) (by
      refine h2.neg.congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.neg_apply, ContinuousLinearMap.mul_apply']
      ring) (by simpa using h3)
    (fun z _ => hf z) (fun z _ => weight_lineDeriv hQ hinv i z)
  simp only [ContinuousLinearMap.mul_apply'] at h
  rw [← neg_inj, ← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

lemma cov_symm (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (i j : Fin k) : Cov i j = Cov j i := by
  have hQT : Qᵀ = Q := by
    have := hQ.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  have h1 : Covᵀ * Q = 1 := by
    have := congrArg Matrix.transpose hinv
    rwa [Matrix.transpose_mul, hQT, Matrix.transpose_one] at this
  have h2 : Covᵀ = Cov := by
    calc Covᵀ = Covᵀ * (Q * Cov) := by rw [hinv, mul_one]
      _ = Cov := by rw [← mul_assoc, h1, one_mul]
  exact congrFun (congrFun h2 j) i

variable {c : ℝ}

lemma abs_coord_le (z : Fin k → ℝ) (i : Fin k) : |z i| ≤ ‖z‖ := norm_le_pi_norm z i

lemma int_w0 (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) :
    Integrable fun z => Real.exp (-qf Q z) := by
  simpa using integrable_mul_weight (g := fun _ => 1) (C := 1) 0 hc qf_continuous hq
    continuous_const (by simp)

lemma int_w1 (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i : Fin k) :
    Integrable fun z : Fin k → ℝ => z i * Real.exp (-qf Q z) :=
  integrable_mul_weight (C := 1) 1 hc qf_continuous hq (by fun_prop) fun z => by
    simpa using abs_coord_le z i

lemma int_w2 (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i j : Fin k) :
    Integrable fun z : Fin k → ℝ => (z i * z j) * Real.exp (-qf Q z) :=
  integrable_mul_weight (C := 1) 2 hc qf_continuous hq (by fun_prop) fun z => by
    rw [abs_mul, one_mul, sq]
    have hi := abs_coord_le z i
    have hj := abs_coord_le z j
    gcongr

lemma int_w3 (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i j p : Fin k) :
    Integrable fun z : Fin k → ℝ => (z i * z j * z p) * Real.exp (-qf Q z) :=
  integrable_mul_weight (C := 1) 3 hc qf_continuous hq (by fun_prop) fun z => by
    rw [abs_mul, abs_mul, one_mul, pow_succ, sq]
    have hi := abs_coord_le z i
    have hj := abs_coord_le z j
    have hp := abs_coord_le z p
    gcongr

lemma int_w4 (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i j p l : Fin k) :
    Integrable fun z : Fin k → ℝ => (z i * z j * z p * z l) * Real.exp (-qf Q z) :=
  integrable_mul_weight (C := 1) 4 hc qf_continuous hq (by fun_prop) fun z => by
    rw [abs_mul, abs_mul, abs_mul, one_mul, pow_succ, pow_succ, sq]
    have hi := abs_coord_le z i
    have hj := abs_coord_le z j
    have hp := abs_coord_le z p
    have hl := abs_coord_le z l
    gcongr

/-- The line derivative of a coordinate. -/
lemma coord_lineDeriv (i j : Fin k) (z : Fin k → ℝ) :
    HasLineDerivAt ℝ (fun y : Fin k → ℝ => y j) (Cov j i) z (fun a => Cov a i) := by
  unfold HasLineDerivAt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Cov j i)).const_add (z j)

lemma mul_lineDeriv {f g : (Fin k → ℝ) → ℝ} {a b : ℝ} {z v : Fin k → ℝ}
    (hf : HasLineDerivAt ℝ f a z v) (hg : HasLineDerivAt ℝ g b z v) :
    HasLineDerivAt ℝ (fun y => f y * g y) (a * g z + f z * b) z v := by
  unfold HasLineDerivAt at *
  have h := hf.fun_mul hg
  simpa using h

lemma mom1 (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (hc : 0 < c)
    (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i : Fin k) :
    ∫ z : Fin k → ℝ, z i * Real.exp (-qf Q z) = 0 := by
  have h := gauss_ibp hQ hinv i (f := fun _ => 1) (f' := fun _ => 0)
    (fun z => by unfold HasLineDerivAt; simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ))
    (by simp) (by simpa using int_w1 hc hq i) (by simpa using int_w0 hc hq)
  simpa using h

lemma mom2 (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (hc : 0 < c)
    (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i j : Fin k) :
    ∫ z : Fin k → ℝ, (z i * z j) * Real.exp (-qf Q z) =
      Cov i j * ∫ z : Fin k → ℝ, Real.exp (-qf Q z) := by
  have h := gauss_ibp hQ hinv i (f := fun z => z j) (f' := fun _ => Cov j i)
    (fun z => coord_lineDeriv i j z)
    ((int_w0 hc hq).const_mul _) (int_w2 hc hq i j) (int_w1 hc hq j)
  rw [h, integral_const_mul, cov_symm hQ hinv i j]

lemma mom4 (hQ : Q.IsHermitian) (hinv : Q * Cov = 1) (hc : 0 < c)
    (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (i j p l : Fin k) :
    ∫ z : Fin k → ℝ, (z i * z j * z p * z l) * Real.exp (-qf Q z) =
      (Cov i j * Cov p l + Cov i p * Cov j l + Cov i l * Cov j p) *
        ∫ z : Fin k → ℝ, Real.exp (-qf Q z) := by
  have e1 := (int_w2 (Q := Q) hc hq p l).const_mul (Cov j i)
  have e2 := (int_w2 (Q := Q) hc hq j l).const_mul (Cov p i)
  have e3 := (int_w2 (Q := Q) hc hq j p).const_mul (Cov l i)
  have hsplit : ∀ z : Fin k → ℝ,
      ((Cov j i * z p + z j * Cov p i) * z l + z j * z p * Cov l i) * Real.exp (-qf Q z) =
        Cov j i * ((z p * z l) * Real.exp (-qf Q z)) +
          Cov p i * ((z j * z l) * Real.exp (-qf Q z)) +
          Cov l i * ((z j * z p) * Real.exp (-qf Q z)) := fun z => by ring
  have h := gauss_ibp hQ hinv i (f := fun z => z j * z p * z l)
    (f' := fun z => (Cov j i * z p + z j * Cov p i) * z l + z j * z p * Cov l i)
    (fun z => mul_lineDeriv (mul_lineDeriv (coord_lineDeriv i j z) (coord_lineDeriv i p z))
      (coord_lineDeriv i l z))
    (((e1.add e2).add e3).congr (Eventually.of_forall fun z => by
      simp only [Pi.add_apply]; exact (hsplit z).symm))
    ((int_w4 hc hq i j p l).congr (Eventually.of_forall fun z => by simp only; ring))
    (int_w3 hc hq j p l)
  have h0 : ∀ z : Fin k → ℝ, (z i * z j * z p * z l) * Real.exp (-qf Q z) =
      (z i * (z j * z p * z l)) * Real.exp (-qf Q z) := fun z => by ring
  simp only [h0]
  have a1 := integral_add (e1.add e2) e3
  have a2 := integral_add e1 e2
  simp only [Pi.add_apply] at a1
  rw [h]
  simp only [hsplit]
  rw [a1, a2, integral_const_mul, integral_const_mul,
    integral_const_mul, mom2 hQ hinv hc hq, mom2 hQ hinv hc hq, mom2 hQ hinv hc hq,
    cov_symm hQ hinv i j, cov_symm hQ hinv i p, cov_symm hQ hinv i l]
  ring

end Moments

/-! ### 3. The Gaussian probability -/

/-- The centered Gaussian law with density proportional to `exp(-½ ⟨z, Q z⟩)`. -/
noncomputable def gaussLaw {k : ℕ} (Q : Matrix (Fin k) (Fin k) ℝ) : Measure (Fin k → ℝ) :=
  volume.withDensity fun z =>
    ENNReal.ofReal (Real.exp (-qf Q z) / ∫ y : Fin k → ℝ, Real.exp (-qf Q y))

section Law

variable {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}

lemma mass_pos (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) :
    0 < ∫ y : Fin k → ℝ, Real.exp (-qf Q y) :=
  integral_exp_pos (f := fun y => -qf Q y) (int_w0 hc hq)

lemma density_measurable : Measurable fun z : Fin k → ℝ =>
    ENNReal.ofReal (Real.exp (-qf Q z) / ∫ y : Fin k → ℝ, Real.exp (-qf Q y)) := by
  have h := (qf_continuous (Q := Q)).measurable
  fun_prop

lemma gaussLaw_prob (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) :
    IsProbabilityMeasure (gaussLaw Q) := by
  have hG := mass_pos hc hq
  constructor
  rw [gaussLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((int_w0 hc hq).div_const _)
      (Eventually.of_forall fun z => by positivity), integral_div, div_self hG.ne',
    ENNReal.ofReal_one]

lemma gaussLaw_integral (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) (f : (Fin k → ℝ) → ℝ) :
    ∫ z, f z ∂(gaussLaw Q) =
      (∫ z, f z * Real.exp (-qf Q z)) / ∫ y : Fin k → ℝ, Real.exp (-qf Q y) := by
  have hG := mass_pos hc hq
  rw [gaussLaw, integral_withDensity_eq_integral_toReal_smul density_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

lemma gaussLaw_integrable (hc : 0 < c) (hq : ∀ z, c * ‖z‖ ^ 2 ≤ qf Q z) {f : (Fin k → ℝ) → ℝ}
    (hf : Integrable fun z => f z * Real.exp (-qf Q z)) : Integrable f (gaussLaw Q) := by
  have hG := mass_pos hc hq
  rw [gaussLaw, integrable_withDensity_iff_integrable_smul' density_measurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (hf.div_const (∫ y : Fin k → ℝ, Real.exp (-qf Q y))).congr
    (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

end Law

end LaplaceFirst

end PCMMassGap
