-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.OneStepRenewalClosure30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Protected Gaussian Integration by Parts, 8-Class Ratio Envelopes & Hole-Exterior `[SharpO4 App D]` Closure

Pure-Lean formalization of the concrete Section 3 (`[SharpO4 §5.5 + App D]`) protected Gaussian
expectation engine on the hole-restricted exterior Gaussian measure, wired
directly into `FrozenAngleChartsAndHoleResolvent30B`, `WindowResolvent30B`, `FullCoeffSpace30B`,
`OneStepRenewalClosure30B`, and `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` with
pure standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact Joint Gaussian Law (`HasLaw`) & Chernoff Tail Bounds for `centeredGaussProb Q` and
   the hole-restricted exterior measure:**
   - `centeredGaussProb_linear_hasLaw`: for ANY symmetric positive-definite precision `Q`
     (`c_min ‖v‖² ≤ ⟨v, Q v⟩`, `Q * Cov = 1`) and ANY `v : Fin N → ℝ`, the linear functional
     `z ↦ ∑ i, v i * z i` has exact law `gaussianReal 0 ⟨⟨v, Cov v⟩, _⟩` under `centeredGaussProb Q`,
     with `⟨v, Cov v⟩ ≤ c_min⁻¹ ‖v‖²`.
   - `centeredGaussProb_linear_fourth_moment` & `centeredGaussProb_linear_eighth_moment`:
     exact `L⁴` (`3 σ⁴`) and `L⁸` (`105 σ⁸`) moment identities for linear functionals, yielding
     `L⁴` score norms for both first-order and second-order (Hessian) protected scores.
   - `centeredGaussProb_linear_tail_prob`: exact two-sided Chernoff Gaussian tail bound
     `P({z | t ≤ |⟨w, z⟩|}) ≤ 2 exp(-t² / (2 ⟨w, Cov w⟩))` via `mgf_gaussianReal`.
   - `holeExtFullPrecision` & `holeExtFullPrecision_spectral_and_law`: lifts
     `tensorIdMat (holeExteriorMatrix fam h m H_hole) d` to `Fin N`, proving symmetry,
     uniform-in-`(h, m, H_hole)` coercivity `[holePrecLowerConst L, holePrecUpperConst fam]`,
     exact inverse, probability measure, and the exact `HasLaw` premise of
     `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` with `c_* = (holePrecLowerConst L)⁻¹`.
2. **Protected Read-Set Marginal Transport IBP (`[SharpO4 §5.5, (5.28)]`):**
   - `protectedReadTransportField` & `protectedReadScore`: for ANY read subset `R : Finset (Fin N)`
     and shift `u : R → ℝ`, constructs the exact marginal conditional transport field
     `v_prot = Cov *ᵥ (ext_R (CovR⁻¹ *ᵥ u))` agreeing with `u` on `R`, whose Gaussian score
     `score_R(z) = ∑ i ∈ R, (CovR⁻¹ *ᵥ u) i * z i` is supported STRICTLY on `R`.
   - `centeredGaussProb_protected_read_set_ibp`: exact Gaussian IBP identity
     `∫ (∑ i ∈ R, u i * dF i z) dγ_Q = ∫ score_R(z) * F(z) dγ_Q`, together with the
     **dimension-free & `c_min`-free `L⁴` score bound**
     `(∫ score_R⁴ dγ_Q)^{1/4} ≤ 3^{1/4} √C_max ‖u‖₂` (and pairwise Hessian product score bound
     `(∫ (score_{R₁} * score_{R₂})⁴ dγ_Q)^{1/4} ≤ 105^{1/4} C_max ‖u₁‖₂ ‖u₂‖₂`)!
3. **All 8 Factor Classes of `[SharpO4 §5.5 + App D]` & Ratio-Factor Envelopes:**
   - `FactorClass30B`: explicit 8-class classification covering regular letters, old regular errors,
     window Neumann remainders, window log-det remainders, frozen-angle Jacobian remainders,
     block-projection remainders, hole-boundary decoupling remainders, and Mayer cluster bridges.
   - `ratio_factor_envelope_of_poly_bound`, `ratio_factor_envelope_of_exp_perturbation`, and
     `eight_class_ratio_envelope`: certifies the exact `[SharpO4 App D]` ratio bound
     `|R_α(z)| ≤ √e_α exp(2 √e_α (1 + ∑_{i ∈ I_α} z_i²))` for all 8 classes.
4. **Automatic Product Integrability under `(D.1)` & End-to-End Wired Hole-Exterior Protected IBP:**
   - `centeredGaussProb_appD_product_integrable`: proves `Integrable (ord * fail * score * ∏ R_α)`
     automatically from `(D.1)` (`∑_{α ∋ i} √e_α ≤ 1 / (64 c_*)`) and `Integrable (score⁴)` via
     the elementary inequality `a b ≤ a⁴ + b²` (`a ≥ 0, b ≥ 1`).
   - `hole_ext_protected_gaussian_ibp_bound` & `hole_ext_protected_ibp_with_score_absorption`:
     wires `holeExtFullPrecision_spectral_and_law`, `centeredGaussProb_protected_read_set_ibp`,
     `FullCoeffSpace30B.appD_gaussian_product_from_hop_hits`, and
     `OneStepRenewalClosure30B.protected_gaussian_score_absorption` end-to-end!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Exact Joint Gaussian Law (`HasLaw`), Higher Linear Moments & Chernoff Tail Bounds -/

private lemma integrable_fin_prod_real_p2 {N : ℕ} (f : Fin N → ℝ → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    exact integrable_const (1 : ℝ)
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl)

private lemma integrable_fin_prod_complex {N : ℕ} (f : Fin N → ℝ → ℂ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x : Fin N → ℝ => ∏ i : Fin N, f i (x i)) := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    have : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩
    exact integrable_const (1 : ℂ)
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      (hf 0).mul_prod (ih (fun j => f j.succ) (fun j => hf j.succ))
    exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod).congr
      (Filter.Eventually.of_forall fun x => by
        simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl)

private lemma integral_pi_prod_complex {N : ℕ} (f : Fin N → ℝ → ℂ) (hf : ∀ i, Integrable (f i)) :
    (∫ x : Fin N → ℝ, ∏ i : Fin N, f i (x i)) = ∏ i : Fin N, ∫ t : ℝ, f i t := by
  induction N with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      have : (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ : Fin 0 => (volume : Measure ℝ) := rfl
      rw [this]
      have hu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hu, Measure.pi_pi]; simp
    simp [MeasureTheory.integral_const, measureReal_def, hvol]
  | succ m ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have hmp : MeasurePreserving e (volume : Measure (Fin (m + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin m → ℝ))) :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
    have heq : ∀ x : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), f i (x i)) =
        (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) (e x) := fun x => by
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl
    simp_rw [heq]
    rw [hmp.integral_comp' (g := fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)),
      MeasureTheory.integral_prod_mul (f := f 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, f j.succ (y j)),
      ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- 1D complex Fourier transform of the normalized Gaussian density `exp(-(lam/2) t^2) / Z_lam`
derived directly from Mathlib's `charFun_gaussianReal`. -/
private lemma integral_1d_gauss_charFun {lam : ℝ} (hlam : 0 < lam) (s : ℝ) :
    (∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.exp (-(lam / 2) * x ^ 2) / (Real.sqrt (2 * Real.pi) / Real.sqrt lam) : ℝ) : ℂ)) =
      Complex.exp (-(lam⁻¹ : ℂ) * (s : ℂ) ^ 2 / 2) := by
  let v : ℝ≥0 := ⟨lam⁻¹, inv_nonneg.mpr hlam.le⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (inv_pos.mpr hlam).ne' this
  have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := v) s
  rw [charFun_apply_real, gaussianReal_of_var_ne_zero 0 hv_ne,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hcf
  have hv_coe : (v : ℝ) = lam⁻¹ := rfl
  have hpdf_eq : ∀ x : ℝ, (gaussianPDF 0 v x).toReal =
      Real.exp (-(lam / 2) * x ^ 2) / (Real.sqrt (2 * Real.pi) / Real.sqrt lam) := by
    intro x
    rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 v x), gaussianPDFReal_def]
    simp only [sub_zero]
    have hcoeff : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
        (Real.sqrt (2 * Real.pi) / Real.sqrt lam)⁻¹ := by
      have h1 : 2 * Real.pi * (v : ℝ) = (2 * Real.pi) / lam := by
        rw [hv_coe, div_eq_mul_inv]
      rw [h1, Real.sqrt_div (by positivity)]
    have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -(lam / 2) * x ^ 2 := by
      rw [hv_coe]; field_simp [hlam.ne']
    rw [hcoeff, hexp, mul_comm, ← div_eq_mul_inv]
  have hLHS : (∫ x : ℝ, (gaussianPDF 0 v x).toReal • Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I)) =
      ∫ x : ℝ, Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) *
        ((Real.exp (-(lam / 2) * x ^ 2) / (Real.sqrt (2 * Real.pi) / Real.sqrt lam) : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only []
    rw [hpdf_eq x, Complex.real_smul, mul_comm]
  rw [hLHS] at hcf
  convert hcf using 2
  rw [hv_coe]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  push_cast; ring

/-- **Exact Joint Gaussian Law (`HasLaw`) for `centeredGaussProb Q` (`[SharpO4 App D]`):**
for EVERY symmetric positive-definite `Q : Matrix (Fin N) (Fin N) ℝ` with `c_min ‖v‖² ≤ ⟨v, Q v⟩`
and inverse `Cov` (`Q * Cov = 1`), and EVERY linear vector `v : Fin N → ℝ`,
`z ↦ ∑ i, v i * z i` has exact law `gaussianReal 0 σsq` under `centeredGaussProb Q`, with
`(σsq : ℝ) = dotProduct v (Cov *ᵥ v) ≤ c_min⁻¹ * ∑ i, v i ^ 2`! -/
public theorem centeredGaussProb_linear_hasLaw {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (v : Fin N → ℝ) :
    ∃ σsq : NNReal,
      (σsq : ℝ) = dotProduct v (Cov *ᵥ v) ∧
      (σsq : ℝ) ≤ c_min⁻¹ * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun z : Fin N → ℝ => ∑ i : Fin N, v i * z i)
        (gaussianReal 0 σsq) (centeredGaussProb Q) := by
  let U : Matrix (Fin N) (Fin N) ℝ := (hQ.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
  let lamQ : Fin N → ℝ := hQ.eigenvalues
  have hstarU : star U = Uᵀ := rfl
  have hspec : Q = U * Matrix.diagonal lamQ * Uᵀ := by
    rw [← hstarU]
    simpa [U, lamQ, Unitary.conjStarAlgAut_apply, Function.comp_def] using hQ.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, hstarU] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, hstarU] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  have heig_ge : ∀ a : Fin N, c_min ≤ lamQ a := by
    intro a
    let u : Fin N → ℝ := hQ.eigenvectorBasis a
    have hu_norm : ∑ x : Fin N, u x ^ 2 = 1 := by
      have h1 := hQ.eigenvectorBasis.orthonormal.1 a
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin N, ‖u x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have heq : lamQ a = dotProduct u (Q *ᵥ u) := by
      simpa [lamQ, RCLike.re_to_real, star_trivial] using hQ.eigenvalues_eq a
    have := hlo u; rw [hu_norm, mul_one] at this; linarith only [this, heq]
  have heig_pos : ∀ a : Fin N, 0 < lamQ a := fun a => lt_of_lt_of_le hc_pos (heig_ge a)
  have hCov_eq : Cov = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by
    have hinv_left : (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ) * Q = 1 := by
      rw [hspec]
      calc U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (U * Matrix.diagonal lamQ * Uᵀ)
          = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * (Uᵀ * U) * Matrix.diagonal lamQ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun a => (lamQ a)⁻¹) * Matrix.diagonal lamQ) * Uᵀ := by
            rw [hUT_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * 1 * Uᵀ := by
            congr 2; rw [Matrix.diagonal_mul_diagonal]
            ext a b; by_cases hab : a = b
            · subst hab; simp [(heig_pos a).ne']
            · simp [hab]
        _ = 1 := by rw [Matrix.mul_one, hU_mul]
    calc Cov = 1 * Cov := (Matrix.one_mul Cov).symm
      _ = (U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * Q) * Cov := by rw [hinv_left]
      _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ * (Q * Cov) := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun a => (lamQ a)⁻¹) * Uᵀ := by rw [hCov, Matrix.mul_one]
  let w : Fin N → ℝ := Uᵀ *ᵥ v
  have hdot_vCovv : dotProduct v (Cov *ᵥ v) = ∑ a : Fin N, (lamQ a)⁻¹ * w a ^ 2 := by
    rw [hCov_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    change dotProduct w (Matrix.diagonal (fun a => (lamQ a)⁻¹) *ᵥ w) = _
    unfold dotProduct
    refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_diagonal]; ring
  have hw_norm : ∑ a : Fin N, w a ^ 2 = ∑ i : Fin N, v i ^ 2 := by
    have h1 : dotProduct w w = dotProduct v v := by
      dsimp only [w]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    simpa [dotProduct, sq] using h1
  have hvar_nn : 0 ≤ dotProduct v (Cov *ᵥ v) := by
    rw [hdot_vCovv]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (inv_nonneg.mpr (heig_pos a).le) (sq_nonneg _)
  have hvar_le : dotProduct v (Cov *ᵥ v) ≤ c_min⁻¹ * ∑ i : Fin N, v i ^ 2 := by
    rw [hdot_vCovv, ← hw_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos (heig_ge a)) (sq_nonneg _)
  let σsq : NNReal := ⟨dotProduct v (Cov *ᵥ v), hvar_nn⟩
  refine ⟨σsq, rfl, hvar_le, ?_⟩
  let f : (Fin N → ℝ) → ℝ := fun z => ∑ i : Fin N, v i * z i
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have : IsProbabilityMeasure (centeredGaussProb Q) := centeredGaussProb_isProb Q hQ c_min hc_pos hlo
  have : IsFiniteMeasure ((centeredGaussProb Q).map f) :=
    Measure.isFiniteMeasure_map (centeredGaussProb Q) f
  refine ⟨hf_cont.measurable.aemeasurable, ?_⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real,
    integral_map (φ := f) (f := fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      hf_cont.measurable.aemeasurable
      (Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul
        continuous_const))).aestronglyMeasurable,
    charFun_gaussianReal]
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  have ⟨hdet_pos, hZ_pos, hZ_eq⟩ := gaussZ_exact_formula Q hQ c_min hc_pos hlo
  have hZ_prod : gaussZ Q = ∏ a : Fin N, (Real.sqrt (2 * Real.pi) / Real.sqrt (lamQ a)) := by
    rw [hZ_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hnum : Real.sqrt (2 * Real.pi) ^ N = (2 * Real.pi) ^ ((N : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hdet_eq : Q.det = ∏ a : Fin N, lamQ a := by
      simpa [lamQ] using hQ.det_eq_prod_eigenvalues
    have hden : ∏ a : Fin N, Real.sqrt (lamQ a) = Real.sqrt Q.det := by
      rw [hdet_eq, Real.sqrt_prod _ (fun a _ => (heig_pos a).le)]
    rw [hnum, hden]
  -- Orthogonal change of variables `z = U *ᵥ y`
  let L : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      map_add' := Matrix.mulVec_add U
      map_smul' := Matrix.mulVec_smul U
      left_inv := fun y => by dsimp only; rw [Matrix.mulVec_mulVec, hUT_mul, Matrix.one_mulVec]
      right_inv := fun x => by dsimp only; rw [Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec] }
  let eL : (Fin N → ℝ) ≃ᵐ (Fin N → ℝ) :=
    L.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hmp_L : MeasurePreserving eL volume volume := by
    have hdet_U_abs : |LinearMap.det L.symm.toLinearMap| = 1 := by
      have hdetL : LinearMap.det L.symm.toLinearMap = Uᵀ.det := LinearMap.det_toLin' Uᵀ
      rw [hdetL, Matrix.det_transpose]
      have hsq : U.det ^ 2 = 1 := by
        have h1 : U.det * U.det = U.det * Uᵀ.det := by rw [Matrix.det_transpose]
        rw [sq, h1, ← Matrix.det_mul, hU_mul, Matrix.det_one]
      have habs_sq : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact hsq
      nlinarith only [habs_sq, abs_nonneg U.det]
    refine ⟨eL.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply eL.measurable hs]
    have hpre : (eL ⁻¹' s : Set (Fin N → ℝ)) = (L ⁻¹' s : Set (Fin N → ℝ)) := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume L s, hdet_U_abs, ENNReal.ofReal_one, one_mul]
  have hquad_L : ∀ y : Fin N → ℝ,
      gaussDensity Q (eL y) = ∏ a : Fin N, Real.exp (-(lamQ a / 2) * y a ^ 2) := by
    intro y
    unfold gaussDensity
    have heLy : eL y = U *ᵥ y := rfl
    have hdot : dotProduct (eL y) (Q *ᵥ eL y) = ∑ a : Fin N, lamQ a * y a ^ 2 := by
      rw [heLy, hspec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec y Uᵀ U, hUT_mul, Matrix.one_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        hUT_mul, Matrix.one_mulVec]
      unfold dotProduct
      refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mulVec_diagonal]; ring
    rw [hdot, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun a _ => by congr 1; ring
  have hf_L : ∀ y : Fin N → ℝ, f (eL y) = ∑ a : Fin N, w a * y a := by
    intro y
    change dotProduct v (U *ᵥ y) = dotProduct w y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hcongr_z : (∫ z : Fin N → ℝ,
        (ENNReal.ofReal (gaussDensity Q z / gaussZ Q)).toReal •
          Complex.exp ((t : ℂ) * (f z : ℂ) * Complex.I)) =
      ∫ z : Fin N → ℝ, Complex.exp ((t : ℂ) * (f z : ℂ) * Complex.I) *
        ((gaussDensity Q z / gaussZ Q : ℝ) : ℂ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hgd_pos : 0 < gaussDensity Q z := Real.exp_pos _
    dsimp only []
    rw [ENNReal.toReal_ofReal (div_nonneg hgd_pos.le hZ_pos.le), Complex.real_smul, mul_comm]
  rw [hcongr_z, ← hmp_L.integral_comp' (g := fun z =>
    Complex.exp ((t : ℂ) * (f z : ℂ) * Complex.I) * ((gaussDensity Q z / gaussZ Q : ℝ) : ℂ))]
  let g1 : Fin N → ℝ → ℂ := fun a x =>
    Complex.exp (((t * w a : ℝ) : ℂ) * (x : ℂ) * Complex.I) *
      ((Real.exp (-(lamQ a / 2) * x ^ 2) / (Real.sqrt (2 * Real.pi) / Real.sqrt (lamQ a)) : ℝ) : ℂ)
  have hprod_eq : ∀ y : Fin N → ℝ,
      Complex.exp ((t : ℂ) * (f (eL y) : ℂ) * Complex.I) * ((gaussDensity Q (eL y) / gaussZ Q : ℝ) : ℂ) =
      ∏ a : Fin N, g1 a (y a) := by
    intro y
    rw [hf_L y, hquad_L y, hZ_prod, ← Finset.prod_div_distrib]
    have hexp_f : Complex.exp ((t : ℂ) * ((∑ a : Fin N, w a * y a : ℝ) : ℂ) * Complex.I) =
        ∏ a : Fin N, Complex.exp (((t * w a : ℝ) : ℂ) * (y a : ℂ) * Complex.I) := by
      push_cast
      rw [Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun a _ => by congr 1; ring
    rw [hexp_f, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hprod_eq]
  have hg1_int : ∀ a : Fin N, Integrable (g1 a) := by
    intro a
    have hcont : Continuous (g1 a) := by
      dsimp only [g1]
      exact (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp
          ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div_const _))
    have hdom : Integrable (fun x : ℝ =>
        Real.exp (-(lamQ a / 2) * x ^ 2) / (Real.sqrt (2 * Real.pi) / Real.sqrt (lamQ a))) :=
      (integrable_exp_neg_mul_sq (half_pos (heig_pos a))).div_const _
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [g1]
    have hphase : (((t * w a : ℝ) : ℂ) * (x : ℂ) * Complex.I) = (((t * w a * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [norm_mul, hphase, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))]
  rw [integral_pi_prod_complex g1 hg1_int]
  have h1d : ∀ a : Fin N, ∫ x : ℝ, g1 a x =
      Complex.exp (-((lamQ a)⁻¹ : ℂ) * ((t * w a : ℝ) : ℂ) ^ 2 / 2) :=
    fun a => integral_1d_gauss_charFun (heig_pos a) (t * w a)
  simp_rw [h1d, ← Complex.exp_sum]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  have hsum_eq : (∑ a : Fin N, -((lamQ a)⁻¹ : ℂ) * ((t * w a : ℝ) : ℂ) ^ 2 / 2) =
      -((∑ a : Fin N, (lamQ a)⁻¹ * w a ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 := by
    push_cast
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsum_eq, ← hdot_vCovv]
  have hσ_coe : ((σsq : ℝ) : ℂ) = ((dotProduct v (Cov *ᵥ v) : ℝ) : ℂ) := rfl
  rw [hσ_coe]; ring

/-- Exact 4th moment of ANY linear functional `dotProduct w z` under `centeredGaussProb Q`:
`∫ z, (dotProduct w z)^4 ∂γ_Q = 3 * (dotProduct w (Cov *ᵥ w))^2`! -/
public theorem centeredGaussProb_linear_fourth_moment {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (w : Fin N → ℝ) :
    Integrable (fun z : Fin N → ℝ => (dotProduct w z) ^ 4) (centeredGaussProb Q) ∧
    ∫ z : Fin N → ℝ, (dotProduct w z) ^ 4 ∂(centeredGaussProb Q) =
      3 * (dotProduct w (Cov *ᵥ w)) ^ 2 := by
  have hwick := centeredGaussProb_wick_moments Q Cov hQ c_min hc_pos hlo hCov
  have hexp : ∀ z : Fin N → ℝ, (dotProduct w z) ^ 4 =
      ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (z i * z j * z k * z l) := by
    intro z
    unfold dotProduct
    rw [show (∑ i : Fin N, w i * z i) ^ 4 =
        (∑ i : Fin N, w i * z i) * ((∑ j : Fin N, w j * z j) *
        ((∑ k : Fin N, w k * z k) * (∑ l : Fin N, w l * z l))) by ring]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hint_term : ∀ i j k l : Fin N,
      Integrable (fun z : Fin N → ℝ => (w i * w j * w k * w l) * (z i * z j * z k * z l))
        (centeredGaussProb Q) :=
    fun i j k l => (hwick.2.2 i j k l).1.const_mul _
  have hint_all : Integrable (fun z : Fin N → ℝ => (dotProduct w z) ^ 4) (centeredGaussProb Q) := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l
  refine ⟨hint_all, ?_⟩
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
  have hstep1 : ∀ i : Fin N,
      ∫ z, (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
          (w i * w j * w k * w l) * (z i * z j * z k * z l)) ∂(centeredGaussProb Q) =
      ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (Cov i j * Cov k l + Cov i k * Cov j l + Cov i l * Cov j k) := by
    intro i
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
      integrable_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => hint_term i j k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, (hwick.2.2 i j k l).2]
  simp_rw [hstep1]
  have hpair : (∑ i : Fin N, ∑ j : Fin N, w i * w j * Cov i j) = dotProduct w (Cov *ᵥ w) := by
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hS1 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (w i * w j * w k * w l) * (Cov i j * Cov k l)) = (dotProduct w (Cov *ᵥ w)) ^ 2 := by
    rw [← hpair, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
  have hS2 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (w i * w j * w k * w l) * (Cov i k * Cov j l)) = (dotProduct w (Cov *ᵥ w)) ^ 2 := by
    calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (w i * w j * w k * w l) * (Cov i k * Cov j l))
        = ∑ i : Fin N, ∑ k : Fin N, ∑ j : Fin N, ∑ l : Fin N,
            (w i * w k * w j * w l) * (Cov i k * Cov j l) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun l _ => by ring
      _ = (dotProduct w (Cov *ᵥ w)) ^ 2 := hS1
  have hS3 : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (w i * w j * w k * w l) * (Cov i l * Cov j k)) = (dotProduct w (Cov *ᵥ w)) ^ 2 := by
    calc (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
            (w i * w j * w k * w l) * (Cov i l * Cov j k))
        = ∑ i : Fin N, ∑ l : Fin N, ∑ j : Fin N, ∑ k : Fin N,
            (w i * w l * w j * w k) * (Cov i l * Cov j k) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc (∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N, (w i * w j * w k * w l) * (Cov i l * Cov j k))
              = ∑ j : Fin N, ∑ l : Fin N, ∑ k : Fin N, (w i * w j * w k * w l) * (Cov i l * Cov j k) :=
                Finset.sum_congr rfl fun j _ => Finset.sum_comm
            _ = ∑ l : Fin N, ∑ j : Fin N, ∑ k : Fin N, (w i * w l * w j * w k) * (Cov i l * Cov j k) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun k _ => by ring
      _ = (dotProduct w (Cov *ᵥ w)) ^ 2 := hS1
  have hsplit : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
      (w i * w j * w k * w l) * (Cov i j * Cov k l + Cov i k * Cov j l + Cov i l * Cov j k)) =
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (Cov i j * Cov k l)) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (Cov i k * Cov j l)) +
      (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ∑ l : Fin N,
        (w i * w j * w k * w l) * (Cov i l * Cov j k)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hS1, hS2, hS3]; ring

/-- Exact 8th moment of ANY linear functional `dotProduct w z` under `centeredGaussProb Q`:
`∫ z, (dotProduct w z)^8 ∂γ_Q = 105 * (dotProduct w (Cov *ᵥ w))^4`
(enabling exact `L⁴` score bounds for second-order / Hessian protected IBP products `s₁ * s₂`!). -/
public theorem centeredGaussProb_linear_eighth_moment {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (w : Fin N → ℝ) :
    Integrable (fun z : Fin N → ℝ => (dotProduct w z) ^ 8) (centeredGaussProb Q) ∧
    ∫ z : Fin N → ℝ, (dotProduct w z) ^ 8 ∂(centeredGaussProb Q) =
      105 * (dotProduct w (Cov *ᵥ w)) ^ 4 := by
  obtain ⟨σsq, hσ_eq, _, hLaw⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov w
  let Y : (Fin N → ℝ) → ℝ := fun z => dotProduct w z
  have hY_cont : Continuous Y :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  have hLawY : HasLaw Y (gaussianReal 0 σsq) (centeredGaussProb Q) := hLaw
  -- Transfer `∫ Y^8 dγ_Q = ∫ x^8 d(gaussianReal 0 σsq)` via `hLawY`
  have h8_int_g : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 σsq) := by
    have hmem : MemLp (id : ℝ → ℝ) (8 : ℝ≥0) (gaussianReal 0 σsq) := memLp_id_gaussianReal (8 : ℝ≥0)
    have hpow := hmem.integrable_norm_rpow (by norm_num : (8 : ℝ≥0∞) ≠ 0) (by simp)
    refine hpow.congr (Filter.Eventually.of_forall fun x => ?_)
    have h8r : ((8 : ℝ≥0) : ENNReal).toReal = (8 : ℕ) := by norm_num
    simp only [id_eq, Real.norm_eq_abs, h8r, Real.rpow_natCast]
    rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
  have h8_int : Integrable (fun z : Fin N → ℝ => (Y z) ^ 8) (centeredGaussProb Q) := by
    have hcomp : Integrable ((fun x : ℝ => x ^ 8) ∘ Y) (centeredGaussProb Q) :=
      (integrable_map_measure ((continuous_pow 8).aestronglyMeasurable) hY_cont.measurable.aemeasurable).mp
        (by rwa [hLawY.map_eq])
    exact hcomp
  refine ⟨h8_int, ?_⟩
  have hmap_eq : (∫ z, (Y z) ^ 8 ∂(centeredGaussProb Q)) = ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 σsq) := by
    rw [← hLawY.map_eq, integral_map (φ := Y) (f := fun x : ℝ => x ^ 8)
      hY_cont.measurable.aemeasurable (continuous_pow 8).aestronglyMeasurable]
  rw [hmap_eq, ← hσ_eq]
  by_cases h0 : σsq = 0
  · subst h0; simp
  · have hσ_pos : 0 < (σsq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
    -- Scale `x = √σsq * u` where `u ~ gaussianReal 0 1`
    have hstd : gaussianReal 0 σsq = (gaussianReal 0 1).map (fun u : ℝ => Real.sqrt (σsq : ℝ) * u) := by
      rw [gaussianReal_map_const_mul (Real.sqrt (σsq : ℝ)), mul_zero, mul_one]
      congr 1
      apply NNReal.eq
      simp only [NNReal.coe_mk, Real.sq_sqrt hσ_pos.le]
    rw [hstd, integral_map (φ := fun u : ℝ => Real.sqrt (σsq : ℝ) * u) (f := fun x : ℝ => x ^ 8)
      (continuous_const.mul continuous_id).measurable.aemeasurable
      ((continuous_pow 8).aestronglyMeasurable)]
    have hpull : (fun u : ℝ => (Real.sqrt (σsq : ℝ) * u) ^ 8) =
        fun u => ((σsq : ℝ) ^ 4) * u ^ 8 := by
      ext u
      rw [mul_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul, Real.sq_sqrt hσ_pos.le]
    rw [hpull, integral_const_mul]
    -- Compute `∫ u^8 d(gaussianReal 0 1) = 105` via `centeredGaussProb_stein_prod` on `Fin 1`!
    let Q1 : Matrix (Fin 1) (Fin 1) ℝ := 1
    have hQ1_herm : Q1.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp [Q1]
    have hQ1_lo : ∀ v : Fin 1 → ℝ, (1 : ℝ) * (∑ i : Fin 1, v i ^ 2) ≤ dotProduct v (Q1 *ᵥ v) := by
      intro v; simp [Q1, dotProduct, sq]
    have hQ1_inv : Q1 * Q1 = 1 := by simp [Q1]
    obtain ⟨σ1, hσ1_eq, _, hLaw1⟩ :=
      centeredGaussProb_linear_hasLaw Q1 Q1 hQ1_herm 1 zero_lt_one hQ1_lo hQ1_inv (fun _ => 1)
    have hσ1_one : σ1 = 1 := by
      apply NNReal.eq; rw [hσ1_eq]; simp [Q1, dotProduct]
    rw [hσ1_one] at hLaw1
    have hfun1 : (fun z : Fin 1 → ℝ => ∑ i : Fin 1, (1 : ℝ) * z i) = fun z => z 0 := by
      ext z; simp
    rw [hfun1] at hLaw1
    have h8_int_std : Integrable (fun u : ℝ => u ^ 8) (gaussianReal 0 1) := by
      have hmem : MemLp (id : ℝ → ℝ) (8 : ℝ≥0) (gaussianReal 0 1) := memLp_id_gaussianReal (8 : ℝ≥0)
      have hpow := hmem.integrable_norm_rpow (by norm_num : (8 : ℝ≥0∞) ≠ 0) (by simp)
      refine hpow.congr (Filter.Eventually.of_forall fun x => ?_)
      have h8r : ((8 : ℝ≥0) : ENNReal).toReal = (8 : ℕ) := by norm_num
      simp only [id_eq, Real.norm_eq_abs, h8r, Real.rpow_natCast]
      rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, sq_abs, ← pow_mul]
    have h8_to_fin1 : ∫ u : ℝ, u ^ 8 ∂(gaussianReal 0 1) =
        ∫ z : Fin 1 → ℝ, (z 0) ^ 8 ∂(centeredGaussProb Q1) := by
      rw [← hLaw1.map_eq, integral_map (φ := fun z : Fin 1 → ℝ => z 0) (f := fun u : ℝ => u ^ 8)
        (continuous_apply 0).measurable.aemeasurable (continuous_pow 8).aestronglyMeasurable]
    have hstein := centeredGaussProb_stein_prod Q1 Q1 hQ1_herm 1 zero_lt_one hQ1_lo hQ1_inv
    have hstep : ∀ m : ℕ,
        ∫ z : Fin 1 → ℝ, (z 0) ^ (m + 2) ∂(centeredGaussProb Q1) =
          ((m + 1 : ℕ) : ℝ) * ∫ z : Fin 1 → ℝ, (z 0) ^ m ∂(centeredGaussProb Q1) := by
      intro m
      have hs := (hstein (m + 1) 0 (fun _ => 0)).2
      have hlhs : (fun z : Fin 1 → ℝ => z 0 * ∏ _r : Fin (m + 1), z 0) =
          fun z => (z 0) ^ (m + 2) := by
        ext z; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_succ']
      have hrhs : ∀ j : Fin (m + 1),
          (fun z : Fin 1 → ℝ => ∏ _r ∈ Finset.univ.erase j, z 0) = fun z => (z 0) ^ m := by
        intro j; ext z
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
      rw [hlhs] at hs
      simp_rw [hrhs] at hs
      rw [hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hQ00 : Q1 0 0 = 1 := by simp [Q1]
      rw [hQ00, one_mul]
    have : IsProbabilityMeasure (centeredGaussProb Q1) :=
      centeredGaussProb_isProb Q1 hQ1_herm 1 zero_lt_one hQ1_lo
    have h0_val : ∫ z : Fin 1 → ℝ, (z 0) ^ 0 ∂(centeredGaussProb Q1) = 1 := by simp
    have h2_val : ∫ z : Fin 1 → ℝ, (z 0) ^ 2 ∂(centeredGaussProb Q1) = 1 := by
      have := hstep 0; rw [h0_val] at this; norm_num at this; exact this
    have h4_val : ∫ z : Fin 1 → ℝ, (z 0) ^ 4 ∂(centeredGaussProb Q1) = 3 := by
      have := hstep 2; rw [h2_val] at this; norm_num at this; exact this
    have h6_val : ∫ z : Fin 1 → ℝ, (z 0) ^ 6 ∂(centeredGaussProb Q1) = 15 := by
      have := hstep 4; rw [h4_val] at this; norm_num at this; exact this
    have h8_val : ∫ u : ℝ, u ^ 8 ∂(gaussianReal 0 1) = 105 := by
      rw [h8_to_fin1]
      have := hstep 6; rw [h6_val] at this; norm_num at this; exact this
    rw [h8_val]; ring

/-- **Exact Two-Sided Gaussian Chernoff Tail Probability for `centeredGaussProb Q`:**
for any `w : Fin N → ℝ` with `σ² = dotProduct w (Cov *ᵥ w) > 0` and any `t ≥ 0`:
`((centeredGaussProb Q) {z | t ≤ |dotProduct w z|}).toReal ≤ 2 * exp(-t² / (2 σ²))`
(and hence `≤ 2 * exp(-c_min * t² / (2 * ∑ w_i²))`)! -/
public theorem centeredGaussProb_linear_tail_prob {N : ℕ} (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1) (w : Fin N → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hσ_pos : 0 < dotProduct w (Cov *ᵥ w)) :
    ((centeredGaussProb Q) {z : Fin N → ℝ | t ≤ |dotProduct w z|}).toReal ≤
      2 * Real.exp (-t ^ 2 / (2 * dotProduct w (Cov *ᵥ w))) := by
  obtain ⟨σsq, hσ_eq, _, hLaw⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov w
  have : IsProbabilityMeasure (centeredGaussProb Q) := centeredGaussProb_isProb Q hQ c_min hc_pos hlo
  have hone_side : ∀ Y : (Fin N → ℝ) → ℝ,
      HasLaw Y (gaussianReal 0 σsq) (centeredGaussProb Q) →
      ((centeredGaussProb Q) {z | t ≤ Y z}).toReal ≤
        Real.exp (-t ^ 2 / (2 * dotProduct w (Cov *ᵥ w))) := by
    intro Y hLY
    let lam : ℝ := t / dotProduct w (Cov *ᵥ w)
    have hlam_nn : 0 ≤ lam := div_nonneg ht hσ_pos.le
    have hmgf := mgf_gaussianReal hLY lam
    have hint_exp : Integrable (fun z => Real.exp (lam * Y z)) (centeredGaussProb Q) := by
      have h1 : Integrable (fun x : ℝ => Real.exp (lam * x)) (gaussianReal 0 σsq) :=
        integrable_exp_mul_gaussianReal (μ := 0) (v := σsq) lam
      have hcont : Continuous (fun x : ℝ => Real.exp (lam * x)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_id)
      exact (integrable_map_measure hcont.aestronglyMeasurable hLY.aemeasurable).mp
        (by rwa [hLY.map_eq])
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := centeredGaussProb Q)
      (f := fun z => Real.exp (lam * Y z))
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) hint_exp (Real.exp (lam * t))
    have hsub : {z | t ≤ Y z} ⊆ {z | Real.exp (lam * t) ≤ Real.exp (lam * Y z)} := by
      intro z hz
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hlam_nn)
    have hmeas_le : ((centeredGaussProb Q) {z | t ≤ Y z}).toReal ≤
        ((centeredGaussProb Q) {z | Real.exp (lam * t) ≤ Real.exp (lam * Y z)}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hbound : Real.exp (lam * t) * ((centeredGaussProb Q) {z | t ≤ Y z}).toReal ≤
        Real.exp ((σsq : ℝ) * lam ^ 2 / 2) := by
      have hmgf' : ∫ z, Real.exp (lam * Y z) ∂(centeredGaussProb Q) =
          Real.exp ((σsq : ℝ) * lam ^ 2 / 2) := by
        simpa [mgf, mul_zero, zero_add] using hmgf
      have h1 : Real.exp (lam * t) * ((centeredGaussProb Q) {z | t ≤ Y z}).toReal ≤
          Real.exp (lam * t) *
            ((centeredGaussProb Q) {z | Real.exp (lam * t) ≤ Real.exp (lam * Y z)}).toReal :=
        mul_le_mul_of_nonneg_left hmeas_le (Real.exp_pos _).le
      have h2 : Real.exp (lam * t) *
            ((centeredGaussProb Q) {z | Real.exp (lam * t) ≤ Real.exp (lam * Y z)}).toReal ≤
          ∫ z, Real.exp (lam * Y z) ∂(centeredGaussProb Q) := by
        simpa [measureReal_def] using hmarkov
      linarith only [h1, h2, hmgf']
    have hdiv : ((centeredGaussProb Q) {z | t ≤ Y z}).toReal ≤
        Real.exp ((σsq : ℝ) * lam ^ 2 / 2) / Real.exp (lam * t) :=
      (le_div_iff₀' (Real.exp_pos _)).mpr hbound
    refine hdiv.trans_eq ?_
    rw [← Real.exp_sub, hσ_eq]
    congr 1; dsimp only [lam]; field_simp [hσ_pos.ne']; ring
  have hneg_law : HasLaw (fun z : Fin N → ℝ => -(dotProduct w z))
      (gaussianReal 0 σsq) (centeredGaussProb Q) := by
    have h1 := ProbabilityTheory.gaussianReal_neg hLaw
    rw [neg_zero] at h1
    exact h1
  have hunion : {z : Fin N → ℝ | t ≤ |dotProduct w z|} ⊆
      {z | t ≤ dotProduct w z} ∪ {z | t ≤ -(dotProduct w z)} := by
    intro z hz
    have hz' : t ≤ |dotProduct w z| := hz
    rcases le_or_gt 0 (dotProduct w z) with hge | hlt
    · left; change t ≤ dotProduct w z; rwa [abs_of_nonneg hge] at hz'
    · right; change t ≤ -(dotProduct w z); rwa [abs_of_neg hlt] at hz'
  calc ((centeredGaussProb Q) {z | t ≤ |dotProduct w z|}).toReal
      ≤ ((centeredGaussProb Q) ({z | t ≤ dotProduct w z} ∪ {z | t ≤ -(dotProduct w z)})).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hunion)
    _ ≤ ((centeredGaussProb Q) {z | t ≤ dotProduct w z} +
          (centeredGaussProb Q) {z | t ≤ -(dotProduct w z)}).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
          (measure_union_le _ _)
    _ = ((centeredGaussProb Q) {z | t ≤ dotProduct w z}).toReal +
        ((centeredGaussProb Q) {z | t ≤ -(dotProduct w z)}).toReal :=
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    _ ≤ Real.exp (-t ^ 2 / (2 * dotProduct w (Cov *ᵥ w))) +
        Real.exp (-t ^ 2 / (2 * dotProduct w (Cov *ᵥ w))) :=
        add_le_add (hone_side _ hLaw) (hone_side _ hneg_law)
    _ = 2 * Real.exp (-t ^ 2 / (2 * dotProduct w (Cov *ᵥ w))) := by ring

/-- Concrete hole-exterior full precision matrix `Q_ext = tensorIdMat (holeExteriorMatrix fam h m H_hole) d`
transported to `Fin N` along an indexing equivalence `e`. -/
noncomputable def holeExtFullPrecision {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (d N : ℕ)
    (e : {x // x ∈ holeExteriorSites m L H_hole} × Fin d ≃ Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => tensorIdMat (holeExteriorMatrix fam h m H_hole) d (e.symm i) (e.symm j)

/-- Concrete hole-exterior full covariance matrix `Cov_ext = tensorIdMat (holeExteriorMatrix fam h m H_hole)⁻¹ d`
transported to `Fin N` along `e`. -/
noncomputable def holeExtFullCov {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (d N : ℕ)
    (e : {x // x ∈ holeExteriorSites m L H_hole} × Fin d ≃ Fin N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun i j => tensorIdMat (holeExteriorMatrix fam h m H_hole)⁻¹ d (e.symm i) (e.symm j)

/-- **Hole-Exterior Full Precision Spectral Bounds, Exact Inverse & `HasLaw` (`[SharpO4 §5.5 + App D]`):**
for EVERY hole set `H_hole` and tangent dimension `d`, `holeExtFullPrecision` is symmetric, obeys
the exact uniform-in-`(h, m, H_hole, d)` coercivity `[holePrecLowerConst L, holePrecUpperConst fam]`,
has exact inverse `holeExtFullCov`, induces a probability measure `centeredGaussProb Q_ext`, and
discharges the exact `HasLaw` premise of `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`
with `c_star = (holePrecLowerConst L)⁻¹`! -/
public theorem holeExtFullPrecision_spectral_and_law {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) (d N : ℕ)
    (e : {x // x ∈ holeExteriorSites m L H_hole} × Fin d ≃ Fin N) :
    let Q_ext := holeExtFullPrecision fam h m H_hole d N e
    let Cov_ext := holeExtFullCov fam h m H_hole d N e
    let c_L := holePrecLowerConst L
    let C_L := holePrecUpperConst fam
    Q_ext.IsHermitian ∧
    (∀ v : Fin N → ℝ, c_L * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q_ext *ᵥ v)) ∧
    (∀ v : Fin N → ℝ, dotProduct v (Q_ext *ᵥ v) ≤ C_L * (∑ i : Fin N, v i ^ 2)) ∧
    Q_ext * Cov_ext = 1 ∧
    IsProbabilityMeasure (centeredGaussProb Q_ext) ∧
    (∀ v : Fin N → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ c_L⁻¹ * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun z : Fin N → ℝ => ∑ i : Fin N, v i * z i)
        (gaussianReal 0 σsq) (centeredGaussProb Q_ext)) := by
  intro Q_ext Cov_ext c_L C_L
  have hc_pos : 0 < c_L := holePrecLowerConst_pos hL
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hpd := pd_shift_invertible_and_bounds (holeExteriorMatrix fam h m H_hole) hsp.1 c_L C_L
    0 hc_pos le_rfl hsp.2.1 hsp.2.2.1
  simp only [zero_smul, add_zero] at hpd
  have hA_mul : holeExteriorMatrix fam h m H_hole * (holeExteriorMatrix fam h m H_hole)⁻¹ = 1 := hpd.2.1
  have hA_symm : ∀ x y, holeExteriorMatrix fam h m H_hole x y = holeExteriorMatrix fam h m H_hole y x := by
    have hT : (holeExteriorMatrix fam h m H_hole)ᵀ = holeExteriorMatrix fam h m H_hole := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp.1
    exact fun x y => congrFun (congrFun hT y) x
  have hQ_herm : Q_ext.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, Q_ext, holeExtFullPrecision, tensorIdMat]
    by_cases hcolor : (e.symm j).2 = (e.symm i).2
    · rw [ite_eq_left hcolor, ite_eq_left hcolor.symm]; exact hA_symm _ _
    · have hne : (e.symm i).2 ≠ (e.symm j).2 := Ne.symm hcolor
      rw [ite_eq_right hcolor, ite_eq_right hne]
  have hquad_eq : ∀ v : Fin N → ℝ,
      dotProduct v (Q_ext *ᵥ v) =
        ∑ a : Fin d, dotProduct (fun x => v (e (x, a)))
          (holeExteriorMatrix fam h m H_hole *ᵥ (fun x => v (e (x, a)))) := by
    intro v
    change ∑ i : Fin N, v i * (∑ j : Fin N, Q_ext i j * v j) =
      ∑ a : Fin d, ∑ x, v (e (x, a)) *
        (∑ y, holeExteriorMatrix fam h m H_hole x y * v (e (y, a)))
    rw [← e.sum_comp]
    have hinner : ∀ p : {x // x ∈ holeExteriorSites m L H_hole} × Fin d,
        v (e p) * ∑ j : Fin N, Q_ext (e p) j * v j =
        v (e p) * ∑ y : {x // x ∈ holeExteriorSites m L H_hole},
          holeExteriorMatrix fam h m H_hole p.1 y * v (e (y, p.2)) := by
      intro p
      congr 1
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single p.2]
      · dsimp only [Q_ext, holeExtFullPrecision, tensorIdMat]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_left rfl]
      · intro b _ hb
        dsimp only [Q_ext, holeExtFullPrecision, tensorIdMat]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right (Ne.symm hb), zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp_rw [hinner]
    rw [Fintype.sum_prod_type_right]
  have hnorm_eq : ∀ v : Fin N → ℝ,
      ∑ i : Fin N, v i ^ 2 = ∑ a : Fin d, ∑ x, v (e (x, a)) ^ 2 := by
    intro v; rw [← e.sum_comp, Fintype.sum_prod_type_right]
  have hQ_lo : ∀ v : Fin N → ℝ, c_L * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q_ext *ᵥ v) := fun v => by
    rw [hquad_eq v, hnorm_eq v, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hsp.2.1 (fun x => v (e (x, a)))
  have hQ_hi : ∀ v : Fin N → ℝ, dotProduct v (Q_ext *ᵥ v) ≤ C_L * (∑ i : Fin N, v i ^ 2) := fun v => by
    rw [hquad_eq v, hnorm_eq v, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hsp.2.2.1 (fun x => v (e (x, a)))
  have hQCov : Q_ext * Cov_ext = 1 := by
    ext i j
    rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_prod_type]
    have hsum_k : ∀ z : {x // x ∈ holeExteriorSites m L H_hole},
        ∑ b : Fin d, Q_ext i (e (z, b)) * Cov_ext (e (z, b)) j =
        if (e.symm i).2 = (e.symm j).2 then
          holeExteriorMatrix fam h m H_hole (e.symm i).1 z *
            (holeExteriorMatrix fam h m H_hole)⁻¹ z (e.symm j).1
        else 0 := by
      intro z
      by_cases hcol : (e.symm i).2 = (e.symm j).2
      · simp only [hcol, ↓reduceIte]
        rw [Finset.sum_eq_single (e.symm j).2]
        · dsimp only [Q_ext, Cov_ext, holeExtFullPrecision, holeExtFullCov, tensorIdMat]
          rw [Equiv.symm_apply_apply]
          simp only [hcol, ↓reduceIte]
        · intro b _ hb
          dsimp only [Q_ext, Cov_ext, holeExtFullPrecision, holeExtFullCov, tensorIdMat]
          rw [Equiv.symm_apply_apply]
          simp only [hcol, Ne.symm hb, ↓reduceIte, zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hcol, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        dsimp only [Q_ext, Cov_ext, holeExtFullPrecision, holeExtFullCov, tensorIdMat]
        rw [Equiv.symm_apply_apply]
        by_cases h1 : (e.symm i).2 = b
        · subst h1
          simp only [hcol, ↓reduceIte, mul_zero]
        · simp only [h1, ↓reduceIte, zero_mul]
    simp_rw [hsum_k]
    by_cases hcol : (e.symm i).2 = (e.symm j).2
    · simp only [hcol, ↓reduceIte]
      have hmul_entry : ∑ z, holeExteriorMatrix fam h m H_hole (e.symm i).1 z *
          (holeExteriorMatrix fam h m H_hole)⁻¹ z (e.symm j).1 =
          (1 : Matrix _ _ ℝ) (e.symm i).1 (e.symm j).1 := by
        rw [← Matrix.mul_apply, hA_mul]
      rw [hmul_entry]
      by_cases hsite : (e.symm i).1 = (e.symm j).1
      · have hij : i = j := e.symm.injective (Prod.ext hsite hcol)
        subst hij; simp
      · have hij : i ≠ j := fun heq => hsite (by rw [heq])
        simp [hsite, hij]
    · simp only [hcol, ↓reduceIte, Finset.sum_const_zero]
      have hij : i ≠ j := fun heq => hcol (by rw [heq])
      simp [hij]
  have hprob : IsProbabilityMeasure (centeredGaussProb Q_ext) :=
    centeredGaussProb_isProb Q_ext hQ_herm c_L hc_pos hQ_lo
  have hlaw : ∀ v : Fin N → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ c_L⁻¹ * ∑ i : Fin N, (v i) ^ 2 ∧
      HasLaw (fun z : Fin N → ℝ => ∑ i : Fin N, v i * z i)
        (gaussianReal 0 σsq) (centeredGaussProb Q_ext) := fun v => by
    obtain ⟨σsq, _, hle, hl⟩ :=
      centeredGaussProb_linear_hasLaw Q_ext Cov_ext hQ_herm c_L hc_pos hQ_lo hQCov v
    exact ⟨σsq, hle, hl⟩
  exact ⟨hQ_herm, hQ_lo, hQ_hi, hQCov, hprob, hlaw⟩

/-! ### 2. Protected Read-Set Marginal Transport IBP & Dimension-Free `L⁴` Score Bounds (`[SharpO4 §5.5, (5.28)]`) -/

/-- Principal marginal covariance submatrix `CovR = Cov|_{R × R}` on a read set `R : Finset (Fin N)`. -/
def marginalCovSubmatrix {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ) (R : Finset (Fin N)) :
    Matrix R R ℝ :=
  fun i j => Cov i.1 j.1

/-- Zero-extended marginal precision weight `α_R(u) = ext_R (CovR⁻¹ *ᵥ u)` supported strictly on `R`. -/
noncomputable def protectedReadScoreWeight {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ)
    (R : Finset (Fin N)) (u : R → ℝ) : Fin N → ℝ :=
  fun i => if hi : i ∈ R then ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) ⟨i, hi⟩ else 0

/-- Exact protected marginal conditional transport field `v_prot = Cov *ᵥ α_R(u)` (`[SharpO4 §5.5]`).
It is constant in `z`, agrees EXACTLY with `u` on every read coordinate `i ∈ R`, and has Gaussian
score `⟨Q z, v_prot⟩ = ⟨α_R(u), z⟩` supported strictly on `R`! -/
noncomputable def protectedReadTransportField {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ)
    (R : Finset (Fin N)) (u : R → ℝ) : Fin N → ℝ :=
  Cov *ᵥ protectedReadScoreWeight Cov R u

/-- Exact protected read-set Gaussian score `score_R(z) = ∑ i ∈ R, (CovR⁻¹ *ᵥ u) i * z i`. -/
noncomputable def protectedReadScore {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ)
    (R : Finset (Fin N)) (u : R → ℝ) (z : Fin N → ℝ) : ℝ :=
  dotProduct (protectedReadScoreWeight Cov R u) z

/-- **Protected Read-Set Transport IBP Identity & Dimension-Free `L⁴` Score Bound (`[SharpO4 §5.5, (5.28)]`):**
for ANY symmetric PD precision `Q` (`c_min I ≤ Q ≤ C_max I`, `Q * Cov = 1`), ANY read subset
`R : Finset (Fin N)`, and ANY shift vector `u : R → ℝ`:
1. `v_prot = protectedReadTransportField Cov R u` satisfies `v_prot i = u ⟨i, hi⟩` for EVERY `i ∈ R`.
2. Its Gaussian score equals `protectedReadScore Cov R u z = ∑ i ∈ R, (CovR⁻¹ *ᵥ u) i * z i`
   (supported strictly on `R`!).
3. Its variance obeys `dotProduct α (Cov *ᵥ α) ≤ C_max * ∑ i : R, u i ^ 2` — INDEPENDENT of `N`
   and `c_min⁻¹`!
4. `score_R` is `L⁴`-integrable under `centeredGaussProb Q` with exact bound
   `(∫ score_R⁴ dγ_Q)^{1/4} ≤ (3 : ℝ)^{1/4} * √C_max * √(∑ i : R, u i ^ 2)`!
5. For EVERY `C¹` test function `F : (Fin N → ℝ) → ℝ` with partial derivatives `dF` satisfying the
   vanishing boundary and integrability hypotheses along `v_prot`:
   `∫ (∑ i, v_prot i * dF i z) dγ_Q = ∫ score_R(z) * F(z) dγ_Q`
   (in particular, when `F` depends only on coordinates in `R`, `dF i = 0` for `i ∉ R`, so the LHS
   is literally `∫ (∑ i : R, u i * dF i.1 z) dγ_Q`!)! -/
public theorem centeredGaussProb_protected_read_set_ibp {N : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min C_max : ℝ) (hc_pos : 0 < c_min) (hC_pos : 0 < C_max)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (Q *ᵥ v) ≤ C_max * (∑ i : Fin N, v i ^ 2))
    (hCov : Q * Cov = 1) (R : Finset (Fin N)) (u : R → ℝ) :
    let v_prot := protectedReadTransportField Cov R u
    let score_R := protectedReadScore Cov R u
    let α := protectedReadScoreWeight Cov R u
    (∀ (i : Fin N) (hi : i ∈ R), v_prot i = u ⟨i, hi⟩) ∧
    (∀ z : Fin N → ℝ, dotProduct (Q *ᵥ z) v_prot = score_R z) ∧
    (∀ z : Fin N → ℝ, score_R z = ∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) i * z i.1) ∧
    dotProduct α (Cov *ᵥ α) ≤ C_max * (∑ i : R, u i ^ 2) ∧
    Measurable score_R ∧
    Integrable (fun z : Fin N → ℝ => (score_R z) ^ 4) (centeredGaussProb Q) ∧
    (∫ z : Fin N → ℝ, (score_R z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt C_max * Real.sqrt (∑ i : R, u i ^ 2) ∧
    (∀ (F : (Fin N → ℝ) → ℝ) (dF : Fin N → (Fin N → ℝ) → ℝ),
      (∀ (i : Fin N) (z : Fin N → ℝ),
        HasDerivAt (fun t : ℝ => F (Function.update z i t)) (dF i z) (z i)) →
      (∀ (i : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_prot i * F (Function.update z i t) *
          gaussDensity Q (Function.update z i t)) atTop (𝓝 0)) →
      (∀ (i : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_prot i * F (Function.update z i t) *
          gaussDensity Q (Function.update z i t)) atBot (𝓝 0)) →
      (∀ i : Fin N, Integrable (fun z => v_prot i * dF i z * gaussDensity Q z)) →
      (∀ i : Fin N, Integrable (fun z => (Q *ᵥ z) i * v_prot i * F z * gaussDensity Q z)) →
      ∫ z : Fin N → ℝ, (∑ i : Fin N, v_prot i * dF i z) ∂(centeredGaussProb Q) =
        ∫ z : Fin N → ℝ, (score_R z * F z) ∂(centeredGaussProb Q)) := by
  intro v_prot score_R α
  have hpd := pd_shift_invertible_and_bounds Q hQ c_min C_max 0 hc_pos le_rfl hlo hhi
  simp only [zero_smul, add_zero] at hpd
  have hCov_eq_inv : Cov = Q⁻¹ := by
    calc Cov = 1 * Cov := (Matrix.one_mul Cov).symm
      _ = (Q⁻¹ * Q) * Cov := by rw [hpd.2.2.1]
      _ = Q⁻¹ * (Q * Cov) := Matrix.mul_assoc _ _ _
      _ = Q⁻¹ := by rw [hCov, Matrix.mul_one]
  have hmarg := marginal_cov_lower_bound Q hQ c_min C_max hc_pos hC_pos hlo hhi R
  have hCovR_eq : marginalCovSubmatrix Cov R = fun i j : R => Q⁻¹ i.1 j.1 := by
    ext i j; simp [marginalCovSubmatrix, hCov_eq_inv]
  have hCovR_herm : (marginalCovSubmatrix Cov R).IsHermitian := by
    rw [hCovR_eq]; exact hmarg.1
  have hCovR_lo : ∀ w : R → ℝ, C_max⁻¹ * (∑ i : R, w i ^ 2) ≤
      dotProduct w (marginalCovSubmatrix Cov R *ᵥ w) := by
    intro w; rw [hCovR_eq]; exact (hmarg.2.1 w).1
  have hCovR_hi : ∀ w : R → ℝ, dotProduct w (marginalCovSubmatrix Cov R *ᵥ w) ≤
      c_min⁻¹ * (∑ i : R, w i ^ 2) := by
    intro w; rw [hCovR_eq]; exact (hmarg.2.1 w).2
  have hCovR_pd := pd_shift_invertible_and_bounds (marginalCovSubmatrix Cov R) hCovR_herm
    C_max⁻¹ c_min⁻¹ 0 (inv_pos.mpr hC_pos) le_rfl hCovR_lo hCovR_hi
  simp only [zero_smul, add_zero] at hCovR_pd
  have hCovR_mul_inv : marginalCovSubmatrix Cov R * (marginalCovSubmatrix Cov R)⁻¹ = 1 := hCovR_pd.2.1
  have hCovR_inv_hi : ∀ w : R → ℝ,
      dotProduct w ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w) ≤ C_max * (∑ i : R, w i ^ 2) := by
    intro w
    have hnorm : Real.sqrt (∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w) i ^ 2) ≤
        C_max * Real.sqrt (∑ i : R, w i ^ 2) := by
      rw [hCovR_eq]; exact hmarg.2.2.2 w
    -- Cauchy-Schwarz: `dotProduct w (CovR⁻¹ *ᵥ w) ≤ ‖w‖₂ ‖CovR⁻¹ w‖₂ ≤ C_max ‖w‖₂²`
    have hcs : dotProduct w ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w) ≤
        Real.sqrt (∑ i : R, w i ^ 2) *
          Real.sqrt (∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w) i ^ 2) := by
      have hsq : (dotProduct w ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w)) ^ 2 ≤
          (∑ i : R, w i ^ 2) * (∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w) i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w)
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      exact (le_abs_self _).trans h1
    calc dotProduct w ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ w)
        ≤ Real.sqrt (∑ i : R, w i ^ 2) * (C_max * Real.sqrt (∑ i : R, w i ^ 2)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
      _ = C_max * (Real.sqrt (∑ i : R, w i ^ 2) ^ 2) := by ring
      _ = C_max * (∑ i : R, w i ^ 2) := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  -- 1. `v_prot i = u ⟨i, hi⟩` for every `i ∈ R`
  have hv_on_R : ∀ (i : Fin N) (hi : i ∈ R), v_prot i = u ⟨i, hi⟩ := by
    intro i hi
    dsimp only [v_prot, protectedReadTransportField]
    unfold Matrix.mulVec dotProduct
    have hsub : ∑ j : Fin N, Cov i j * protectedReadScoreWeight Cov R u j =
        ∑ j ∈ R, Cov i j * protectedReadScoreWeight Cov R u j := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      simp [protectedReadScoreWeight, hj]
    rw [hsub, ← Finset.sum_coe_sort R (fun j => Cov i j * protectedReadScoreWeight Cov R u j)]
    have hpt : ∀ j : R, Cov i j.1 * protectedReadScoreWeight Cov R u j.1 =
        marginalCovSubmatrix Cov R ⟨i, hi⟩ j * ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) j := fun j => by
      simp [marginalCovSubmatrix, protectedReadScoreWeight, j.2]
    simp_rw [hpt]
    change (marginalCovSubmatrix Cov R *ᵥ ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u)) ⟨i, hi⟩ = u ⟨i, hi⟩
    rw [Matrix.mulVec_mulVec, hCovR_mul_inv, Matrix.one_mulVec]
  -- 2. `dotProduct (Q *ᵥ z) v_prot = score_R z`
  have hQ_symm : Qᵀ = Q := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hscore_eq : ∀ z : Fin N → ℝ, dotProduct (Q *ᵥ z) v_prot = score_R z := fun z => by
    dsimp only [v_prot, score_R, protectedReadTransportField, protectedReadScore]
    calc dotProduct (Q *ᵥ z) (Cov *ᵥ protectedReadScoreWeight Cov R u)
        = dotProduct (Cov *ᵥ protectedReadScoreWeight Cov R u) (Q *ᵥ z) := dotProduct_comm _ _
      _ = dotProduct ((Cov *ᵥ protectedReadScoreWeight Cov R u) ᵥ* Q) z := Matrix.dotProduct_mulVec _ Q z
      _ = dotProduct (Qᵀ *ᵥ (Cov *ᵥ protectedReadScoreWeight Cov R u)) z := by rw [Matrix.mulVec_transpose]
      _ = dotProduct ((Q * Cov) *ᵥ protectedReadScoreWeight Cov R u) z := by rw [hQ_symm, Matrix.mulVec_mulVec]
      _ = dotProduct (protectedReadScoreWeight Cov R u) z := by rw [hCov, Matrix.one_mulVec]
  -- 3. `score_R` supported strictly on `R`
  have hscore_R : ∀ z : Fin N → ℝ,
      score_R z = ∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) i * z i.1 := fun z => by
    dsimp only [score_R, protectedReadScore, dotProduct]
    have hsub : ∑ i : Fin N, protectedReadScoreWeight Cov R u i * z i =
        ∑ i ∈ R, protectedReadScoreWeight Cov R u i * z i := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
        simp [protectedReadScoreWeight, hi]
    rw [hsub, ← Finset.sum_coe_sort R (fun i => protectedReadScoreWeight Cov R u i * z i)]
    exact Finset.sum_congr rfl fun i _ => by simp [protectedReadScoreWeight, i.2]
  -- 4. Exact variance `dotProduct α (Cov *ᵥ α) = dotProduct u (CovR⁻¹ *ᵥ u) ≤ C_max ‖u‖₂²`
  have hvar_eq : dotProduct α (Cov *ᵥ α) = dotProduct u ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) := by
    have h1 : dotProduct α (Cov *ᵥ α) = ∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) i * v_prot i.1 := by
      dsimp only [α, v_prot, protectedReadTransportField]
      exact hscore_R (Cov *ᵥ protectedReadScoreWeight Cov R u)
    rw [h1]
    unfold dotProduct
    refine Finset.sum_congr rfl fun i _ => by rw [hv_on_R i.1 i.2, mul_comm]
  have hvar_le : dotProduct α (Cov *ᵥ α) ≤ C_max * (∑ i : R, u i ^ 2) := by
    rw [hvar_eq]; exact hCovR_inv_hi u
  have hvar_nn : 0 ≤ dotProduct α (Cov *ᵥ α) := by
    obtain ⟨σsq, hσ, _, _⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov α
    rw [← hσ]; exact σsq.coe_nonneg
  -- 5. Measurability, `L⁴` integrability, and `L⁴` norm bound
  have hmeas_score : Measurable score_R := by
    change Measurable (fun z : Fin N → ℝ => ∑ i : Fin N, protectedReadScoreWeight Cov R u i * z i)
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
  have h4 := centeredGaussProb_linear_fourth_moment Q Cov hQ c_min hc_pos hlo hCov α
  have hL4_le : (∫ z : Fin N → ℝ, (score_R z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤
      (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt C_max * Real.sqrt (∑ i : R, u i ^ 2) := by
    rw [show (fun z => (score_R z) ^ 4) = fun z => (dotProduct α z) ^ 4 from rfl, h4.2]
    have hsq_le : 3 * (dotProduct α (Cov *ᵥ α)) ^ 2 ≤ 3 * (C_max * ∑ i : R, u i ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvar_nn hvar_le 2) (by norm_num)
    calc (3 * (dotProduct α (Cov *ᵥ α)) ^ 2) ^ (1 / 4 : ℝ)
        ≤ (3 * (C_max * ∑ i : R, u i ^ 2) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * ((C_max * ∑ i : R, u i ^ 2) ^ 2) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow (by norm_num) (sq_nonneg _)
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (C_max * ∑ i : R, u i ^ 2) := by
          congr 1
          rw [← Real.rpow_natCast (C_max * ∑ i : R, u i ^ 2) 2,
            ← Real.rpow_mul (mul_nonneg hC_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
            show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      _ = (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt C_max * Real.sqrt (∑ i : R, u i ^ 2) := by
          rw [Real.sqrt_mul hC_pos.le, mul_assoc]
  refine ⟨hv_on_R, hscore_eq, hscore_R, hvar_le, hmeas_score, h4.1, hL4_le, ?_⟩
  -- 6. Exact IBP identity via `WindowResolvent30B.gaussian_transport_ibp_identity`
  intro F dF hdF htop hbot hint_grad hint_score
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).2.1
  have hibp := gaussian_transport_ibp_identity Q hQ (fun _ => v_prot) (fun _ _ => 0) F dF
    (fun i x => hasDerivAt_const (x i) (v_prot i)) hdF htop hbot
    (fun _ => by simp) hint_grad hint_score
  simp only [Finset.sum_const_zero, zero_mul, zero_add] at hibp
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  have hrew_prob : ∀ g : (Fin N → ℝ) → ℝ,
      ∫ z : Fin N → ℝ, g z ∂(centeredGaussProb Q) =
        (∫ z : Fin N → ℝ, g z * gaussDensity Q z) / gaussZ Q := fun g => by
    rw [centeredGaussProb, integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    have hgd_pos : 0 < gaussDensity Q z := Real.exp_pos _
    dsimp only []
    rw [ENNReal.toReal_ofReal (div_nonneg hgd_pos.le hZ_pos.le), smul_eq_mul]; ring
  rw [hrew_prob, hrew_prob]
  congr 1
  simp_rw [← hscore_eq]
  exact hibp

/-- **Second-Order (Hessian) Protected Score Product `L⁴` Bound (`[SharpO4 §5.5]`):**
for ANY two read sets `R₁, R₂ : Finset (Fin N)` and shift vectors `u₁ : R₁ → ℝ`, `u₂ : R₂ → ℝ`,
the product of their protected read-set scores `s₁(z) * s₂(z)` is `L⁴`-integrable under
`centeredGaussProb Q` with dimension-free bound
`(∫ (s₁ * s₂)⁴ dγ_Q)^{1/4} ≤ 105^{1/4} * C_max * ‖u₁‖₂ * ‖u₂‖₂`! -/
public theorem centeredGaussProb_protected_score_pair_L4 {N : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min C_max : ℝ) (hc_pos : 0 < c_min) (hC_pos : 0 < C_max)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (Q *ᵥ v) ≤ C_max * (∑ i : Fin N, v i ^ 2))
    (hCov : Q * Cov = 1)
    (R₁ R₂ : Finset (Fin N)) (u₁ : R₁ → ℝ) (u₂ : R₂ → ℝ) :
    let s₁ := protectedReadScore Cov R₁ u₁
    let s₂ := protectedReadScore Cov R₂ u₂
    Integrable (fun z : Fin N → ℝ => (s₁ z * s₂ z) ^ 4) (centeredGaussProb Q) ∧
    (∫ z : Fin N → ℝ, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤
      (105 : ℝ) ^ (1 / 4 : ℝ) * C_max *
        Real.sqrt (∑ i : R₁, u₁ i ^ 2) * Real.sqrt (∑ i : R₂, u₂ i ^ 2) := by
  intro s₁ s₂
  let α₁ := protectedReadScoreWeight Cov R₁ u₁
  let α₂ := protectedReadScoreWeight Cov R₂ u₂
  have h1 := centeredGaussProb_protected_read_set_ibp Q Cov hQ c_min C_max hc_pos hC_pos hlo hhi hCov R₁ u₁
  have h2 := centeredGaussProb_protected_read_set_ibp Q Cov hQ c_min C_max hc_pos hC_pos hlo hhi hCov R₂ u₂
  have h8_1 := centeredGaussProb_linear_eighth_moment Q Cov hQ c_min hc_pos hlo hCov α₁
  have h8_2 := centeredGaussProb_linear_eighth_moment Q Cov hQ c_min hc_pos hlo hCov α₂
  have hvar1_nn : 0 ≤ dotProduct α₁ (Cov *ᵥ α₁) := by
    obtain ⟨σsq, hσ, _, _⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov α₁
    rw [← hσ]; exact σsq.coe_nonneg
  have hvar2_nn : 0 ≤ dotProduct α₂ (Cov *ᵥ α₂) := by
    obtain ⟨σsq, hσ, _, _⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov α₂
    rw [← hσ]; exact σsq.coe_nonneg
  have hmeas_prod : Measurable (fun z => (s₁ z * s₂ z) ^ 4) :=
    (h1.2.2.2.2.1.mul h2.2.2.2.2.1).pow_const 4
  have hint_prod : Integrable (fun z : Fin N → ℝ => (s₁ z * s₂ z) ^ 4) (centeredGaussProb Q) := by
    refine (h8_1.1.add h8_2.1).mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Pi.add_apply]
    have hsq : 0 ≤ ((s₁ z) ^ 4 - (s₂ z) ^ 4) ^ 2 := sq_nonneg _
    have heq : (s₁ z * s₂ z) ^ 4 = (s₁ z) ^ 4 * (s₂ z) ^ 4 := mul_pow _ _ 4
    have h8a : ((s₁ z) ^ 4) ^ 2 = (dotProduct α₁ z) ^ 8 := by dsimp only [s₁, protectedReadScore, α₁]; ring
    have h8b : ((s₂ z) ^ 4) ^ 2 = (dotProduct α₂ z) ^ 8 := by dsimp only [s₂, protectedReadScore, α₂]; ring
    nlinarith only [hsq, heq, h8a, h8b]
  refine ⟨hint_prod, ?_⟩
  -- Cauchy–Schwarz on `L²`: `∫ (s₁⁴ * s₂⁴) ≤ √(∫ s₁⁸) * √(∫ s₂⁸)` via AM-GM / quadratic discriminant!
  have hcs : ∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q) ≤
      Real.sqrt (∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q)) *
        Real.sqrt (∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q)) := by
    have hI1_nn : 0 ≤ ∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q) :=
      integral_nonneg fun _ => by positivity
    have hI2_nn : 0 ≤ ∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q) :=
      integral_nonneg fun _ => by positivity
    by_cases hI1_0 : ∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q) = 0
    · rw [h8_1.2] at hI1_0
      have hvar1_0 : dotProduct α₁ (Cov *ᵥ α₁) = 0 :=
        (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (by linarith only [hI1_0])
      have h4_0 : ∫ z, (s₁ z) ^ 4 ∂(centeredGaussProb Q) = 0 := by
        have h4_1 := (centeredGaussProb_linear_fourth_moment Q Cov hQ c_min hc_pos hlo hCov α₁).2
        rw [hvar1_0] at h4_1; simpa [s₁, protectedReadScore, α₁] using h4_1
      have hae0 : (fun z => (s₁ z) ^ 4) =ᵐ[centeredGaussProb Q] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) h1.2.2.2.2.2.1).mp h4_0
      have hzero : ∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q) = 0 := by
        rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun z hz => by
          have hz' : (s₁ z) ^ 4 = 0 := hz
          rw [mul_pow, hz', zero_mul])]
        simp
      rw [hzero]; positivity
    · have hI1_pos : 0 < ∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q) := lt_of_le_of_ne hI1_nn (Ne.symm hI1_0)
      by_cases hI2_0 : ∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q) = 0
      · rw [h8_2.2] at hI2_0
        have hvar2_0 : dotProduct α₂ (Cov *ᵥ α₂) = 0 :=
          (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (by linarith only [hI2_0])
        have h4_0 : ∫ z, (s₂ z) ^ 4 ∂(centeredGaussProb Q) = 0 := by
          have h4_2 := (centeredGaussProb_linear_fourth_moment Q Cov hQ c_min hc_pos hlo hCov α₂).2
          rw [hvar2_0] at h4_2; simpa [s₂, protectedReadScore, α₂] using h4_2
        have hae0 : (fun z => (s₂ z) ^ 4) =ᵐ[centeredGaussProb Q] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) h2.2.2.2.2.2.1).mp h4_0
        have hzero : ∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q) = 0 := by
          rw [integral_congr_ae (g := fun _ => (0 : ℝ)) (hae0.mono fun z hz => by
            have hz' : (s₂ z) ^ 4 = 0 := hz
            rw [mul_pow, hz', mul_zero])]
          simp
        rw [hzero]; positivity
      · have hI2_pos : 0 < ∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q) := lt_of_le_of_ne hI2_nn (Ne.symm hI2_0)
        let r1 : ℝ := Real.sqrt (∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q))
        let r2 : ℝ := Real.sqrt (∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q))
        have hr1 : 0 < r1 := Real.sqrt_pos.mpr hI1_pos
        have hr2 : 0 < r2 := Real.sqrt_pos.mpr hI2_pos
        have hpt : ∀ z : Fin N → ℝ, (s₁ z * s₂ z) ^ 4 ≤
            (r2 / (2 * r1)) * (dotProduct α₁ z) ^ 8 + (r1 / (2 * r2)) * (dotProduct α₂ z) ^ 8 := by
          intro z
          have hsq : 0 ≤ (Real.sqrt (r2 / r1) * (s₁ z) ^ 4 - Real.sqrt (r1 / r2) * (s₂ z) ^ 4) ^ 2 := sq_nonneg _
          have hmul : Real.sqrt (r2 / r1) * Real.sqrt (r1 / r2) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg hr2.le hr1.le)]
            have : r2 / r1 * (r1 / r2) = 1 := by field_simp [hr1.ne', hr2.ne']
            rw [this, Real.sqrt_one]
          have hs1 : Real.sqrt (r2 / r1) ^ 2 = r2 / r1 := Real.sq_sqrt (div_nonneg hr2.le hr1.le)
          have hs2 : Real.sqrt (r1 / r2) ^ 2 = r1 / r2 := Real.sq_sqrt (div_nonneg hr1.le hr2.le)
          have h8a : ((s₁ z) ^ 4) ^ 2 = (dotProduct α₁ z) ^ 8 := by dsimp only [s₁, protectedReadScore, α₁]; ring
          have h8b : ((s₂ z) ^ 4) ^ 2 = (dotProduct α₂ z) ^ 8 := by dsimp only [s₂, protectedReadScore, α₂]; ring
          have hexp : (Real.sqrt (r2 / r1) * (s₁ z) ^ 4 - Real.sqrt (r1 / r2) * (s₂ z) ^ 4) ^ 2 =
              2 * ((r2 / (2 * r1)) * (dotProduct α₁ z) ^ 8 + (r1 / (2 * r2)) * (dotProduct α₂ z) ^ 8) -
                2 * (s₁ z * s₂ z) ^ 4 := by
            calc (Real.sqrt (r2 / r1) * (s₁ z) ^ 4 - Real.sqrt (r1 / r2) * (s₂ z) ^ 4) ^ 2
                = Real.sqrt (r2 / r1) ^ 2 * ((s₁ z) ^ 4) ^ 2 -
                  2 * (Real.sqrt (r2 / r1) * Real.sqrt (r1 / r2)) * ((s₁ z) ^ 4 * (s₂ z) ^ 4) +
                  Real.sqrt (r1 / r2) ^ 2 * ((s₂ z) ^ 4) ^ 2 := by ring
              _ = (r2 / r1) * (dotProduct α₁ z) ^ 8 - 2 * (s₁ z * s₂ z) ^ 4 +
                  (r1 / r2) * (dotProduct α₂ z) ^ 8 := by rw [hs1, hs2, h8a, h8b, hmul, mul_pow]; ring
              _ = 2 * ((r2 / (2 * r1)) * (dotProduct α₁ z) ^ 8 + (r1 / (2 * r2)) * (dotProduct α₂ z) ^ 8) -
                  2 * (s₁ z * s₂ z) ^ 4 := by ring
          linarith only [hsq, hexp]
        have hint_rhs : Integrable (fun z : Fin N → ℝ =>
            (r2 / (2 * r1)) * (dotProduct α₁ z) ^ 8 + (r1 / (2 * r2)) * (dotProduct α₂ z) ^ 8)
            (centeredGaussProb Q) :=
          (h8_1.1.const_mul (r2 / (2 * r1))).add (h8_2.1.const_mul (r1 / (2 * r2)))
        have hle := integral_mono hint_prod hint_rhs hpt
        rw [integral_add (h8_1.1.const_mul _) (h8_2.1.const_mul _),
          integral_const_mul, integral_const_mul] at hle
        have hr1sq : ∫ z, (dotProduct α₁ z) ^ 8 ∂(centeredGaussProb Q) = r1 ^ 2 := (Real.sq_sqrt hI1_nn).symm
        have hr2sq : ∫ z, (dotProduct α₂ z) ^ 8 ∂(centeredGaussProb Q) = r2 ^ 2 := (Real.sq_sqrt hI2_nn).symm
        rw [hr1sq, hr2sq] at hle
        have hsimpl : r2 / (2 * r1) * r1 ^ 2 + r1 / (2 * r2) * r2 ^ 2 = r1 * r2 := by
          field_simp [hr1.ne', hr2.ne']; ring
        linarith only [hle, hsimpl]
  rw [h8_1.2, h8_2.2] at hcs
  have h105 : Real.sqrt (105 * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 4) *
      Real.sqrt (105 * (dotProduct α₂ (Cov *ᵥ α₂)) ^ 4) ≤
      105 * (C_max * (∑ i : R₁, u₁ i ^ 2)) ^ 2 * (C_max * (∑ i : R₂, u₂ i ^ 2)) ^ 2 := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have hs1 : Real.sqrt ((dotProduct α₁ (Cov *ᵥ α₁)) ^ 4) = (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    have hs2 : Real.sqrt ((dotProduct α₂ (Cov *ᵥ α₂)) ^ 4) = (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sqrt_sq (sq_nonneg _)]
    rw [hs1, hs2]
    have h105sq : Real.sqrt 105 * Real.sqrt 105 = 105 := Real.mul_self_sqrt (by norm_num)
    have hrew : Real.sqrt 105 * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 *
        (Real.sqrt 105 * (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2) =
        105 * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 * (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2 := by
      calc Real.sqrt 105 * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 *
            (Real.sqrt 105 * (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2)
          = (Real.sqrt 105 * Real.sqrt 105) * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 *
            (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2 := by ring
        _ = 105 * (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 * (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2 := by rw [h105sq]
    rw [hrew]
    have hb1 : (dotProduct α₁ (Cov *ᵥ α₁)) ^ 2 ≤ (C_max * ∑ i : R₁, u₁ i ^ 2) ^ 2 :=
      pow_le_pow_left₀ hvar1_nn h1.2.2.2.1 2
    have hb2 : (dotProduct α₂ (Cov *ᵥ α₂)) ^ 2 ≤ (C_max * ∑ i : R₂, u₂ i ^ 2) ^ 2 :=
      pow_le_pow_left₀ hvar2_nn h2.2.2.2.1 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by norm_num)) hb2 (sq_nonneg _) (by positivity)
  have hcomb : ∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q) ≤
      105 * (C_max ^ 4 * (∑ i : R₁, u₁ i ^ 2) ^ 2 * (∑ i : R₂, u₂ i ^ 2) ^ 2) := by
    linarith only [hcs, h105]
  have hnn_int : 0 ≤ ∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q) :=
    integral_nonneg fun _ => by positivity
  calc (∫ z, (s₁ z * s₂ z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ)
      ≤ (105 * (C_max ^ 4 * (∑ i : R₁, u₁ i ^ 2) ^ 2 * (∑ i : R₂, u₂ i ^ 2) ^ 2)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hnn_int hcomb (by norm_num)
    _ = (105 : ℝ) ^ (1 / 4 : ℝ) *
        (C_max ^ 4 * (∑ i : R₁, u₁ i ^ 2) ^ 2 * (∑ i : R₂, u₂ i ^ 2) ^ 2) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ = (105 : ℝ) ^ (1 / 4 : ℝ) * C_max *
        Real.sqrt (∑ i : R₁, u₁ i ^ 2) * Real.sqrt (∑ i : R₂, u₂ i ^ 2) := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg _), Real.mul_rpow (by positivity) (sq_nonneg _)]
        have hC : (C_max ^ 4) ^ (1 / 4 : ℝ) = C_max := by
          rw [← Real.rpow_natCast C_max 4, ← Real.rpow_mul hC_pos.le,
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
        have hu1 : ((∑ i : R₁, u₁ i ^ 2) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (∑ i : R₁, u₁ i ^ 2) := by
          rw [← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        have hu2 : ((∑ i : R₂, u₂ i ^ 2) ^ 2) ^ (1 / 4 : ℝ) = Real.sqrt (∑ i : R₂, u₂ i ^ 2) := by
          rw [← Real.rpow_natCast _ 2,
            ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        rw [hC, hu1, hu2]; ring

/-! ### 3. The 8 Factor Classes of `[SharpO4 §5.5 + App D]` & Universal Ratio-Factor Envelopes -/

/-- The 8 factor classes appearing in the protected Gaussian cluster product of
`[SharpO4 §5.5 + App D]`. -/
inductive FactorClass30B : Type
  | regularLetter
  | oldRegularError
  | windowNeumannRem
  | windowLogDetRem
  | jacobianRem
  | projectionRem
  | holeDecouplingRem
  | clusterMayerBridge
  deriving DecidableEq

/-- **Universal Polynomial-to-Ratio-Envelope Lemma (`[SharpO4 App D]`):**
for ANY polynomial degree `p : ℕ` (e.g. `p = 0` for log-det / constant factors, `p = 1` for
quadratic kinetic / Hessian / Jacobian remainders, `p = 2` for quartic Taylor remainders,
`p = 3` for 6th-order remainders) and any `e_α > 0`, if `|R_α z| ≤ C_α * (1 + ∑_{i ∈ I_α} z_i²)^p`
with `C_α * (Nat.factorial p : ℝ) ≤ Real.sqrt e_α * (2 * Real.sqrt e_α) ^ p`, then
`|R_α z| ≤ Real.sqrt e_α * Real.exp (2 * Real.sqrt e_α * (1 + ∑ i ∈ I_α, z i ^ 2))`! -/
public theorem ratio_factor_envelope_of_poly_bound {N : ℕ}
    (I_supp : Finset (Fin N)) (R_fac : (Fin N → ℝ) → ℝ)
    (p : ℕ) {C_α e_α : ℝ} (he_pos : 0 < e_α)
    (hC_small : C_α * (Nat.factorial p : ℝ) ≤ Real.sqrt e_α * (2 * Real.sqrt e_α) ^ p)
    (hpoly : ∀ z : Fin N → ℝ, |R_fac z| ≤ C_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2) ^ p) :
    ∀ z : Fin N → ℝ,
      |R_fac z| ≤ Real.sqrt e_α *
        Real.exp (2 * Real.sqrt e_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2)) := by
  intro z
  let S : ℝ := 1 + ∑ i ∈ I_supp, (z i) ^ 2
  have hS_pos : 0 < S := by
    dsimp only [S]
    have hnn : 0 ≤ ∑ i ∈ I_supp, (z i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hnn]
  let a : ℝ := 2 * Real.sqrt e_α
  have ha_pos : 0 < a := mul_pos (by norm_num) (Real.sqrt_pos.mpr he_pos)
  have hfac_pos : (0 : ℝ) < (Nat.factorial p : ℝ) := by exact_mod_cast Nat.factorial_pos p
  have hexp_term : (a * S) ^ p / (Nat.factorial p : ℝ) ≤ Real.exp (a * S) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha_pos.le hS_pos.le) (p + 1)
    exact (Finset.single_le_sum (fun k _ => div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self p))).trans hsum
  have hSp : S ^ p ≤ ((Nat.factorial p : ℝ) / a ^ p) * Real.exp (a * S) := by
    rw [mul_pow] at hexp_term
    have hap_pos : 0 < a ^ p := pow_pos ha_pos p
    have h1 : a ^ p * S ^ p ≤ (Nat.factorial p : ℝ) * Real.exp (a * S) := by
      rw [mul_comm (Nat.factorial p : ℝ)]; exact (div_le_iff₀ hfac_pos).mp hexp_term
    calc S ^ p = (a ^ p)⁻¹ * (a ^ p * S ^ p) := by field_simp [hap_pos.ne']
      _ ≤ (a ^ p)⁻¹ * ((Nat.factorial p : ℝ) * Real.exp (a * S)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hap_pos.le)
      _ = ((Nat.factorial p : ℝ) / a ^ p) * Real.exp (a * S) := by ring
  have hC_nn : 0 ≤ C_α := by
    have h0 := (abs_nonneg (R_fac 0)).trans (hpoly 0)
    have hS0 : (1 + ∑ i ∈ I_supp, ((0 : Fin N → ℝ) i) ^ 2) ^ p = 1 := by simp
    rw [hS0, mul_one] at h0; exact h0
  calc |R_fac z|
      ≤ C_α * S ^ p := hpoly z
    _ ≤ C_α * (((Nat.factorial p : ℝ) / a ^ p) * Real.exp (a * S)) :=
        mul_le_mul_of_nonneg_left hSp hC_nn
    _ = (C_α * (Nat.factorial p : ℝ) / a ^ p) * Real.exp (a * S) := by ring
    _ ≤ Real.sqrt e_α * Real.exp (a * S) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [div_le_iff₀ (pow_pos ha_pos p)]
        exact hC_small

/-- **Exponential Perturbation Ratio-Envelope Lemma (`[SharpO4 App D]`):**
for Mayer / cluster-expansion bridge or log-det ratio factors `R_fac z = Real.exp (Φ z) - 1`,
if `0 < e_α ≤ 1` and `|Φ z| ≤ e_α * (1 + ∑_{i ∈ I_α} z_i²)`, then
`|Real.exp (Φ z) - 1| ≤ Real.sqrt e_α * Real.exp (2 * Real.sqrt e_α * (1 + ∑_{i ∈ I_α} z_i²))`! -/
public theorem ratio_factor_envelope_of_exp_perturbation {N : ℕ}
    (I_supp : Finset (Fin N)) (Φ : (Fin N → ℝ) → ℝ)
    {e_α : ℝ} (he_pos : 0 < e_α) (he_le1 : e_α ≤ 1)
    (hΦ : ∀ z : Fin N → ℝ, |Φ z| ≤ e_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2)) :
    ∀ z : Fin N → ℝ,
      |Real.exp (Φ z) - 1| ≤ Real.sqrt e_α *
        Real.exp (2 * Real.sqrt e_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2)) := by
  intro z
  let S : ℝ := 1 + ∑ i ∈ I_supp, (z i) ^ 2
  have hS_nn : 0 ≤ S := by
    dsimp only [S]; have h := Finset.sum_nonneg (s := I_supp) (f := fun i => (z i) ^ 2) (fun _ _ => sq_nonneg _)
    linarith only [h]
  -- Elementary bound `|exp u - 1| ≤ |u| * exp |u|`
  have hexp_sub : |Real.exp (Φ z) - 1| ≤ |Φ z| * Real.exp |Φ z| := by
    rcases le_or_gt 0 (Φ z) with hge | hlt
    · rw [abs_of_nonneg hge, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hge))]
      have h1 : 1 - Real.exp (-Φ z) ≤ Φ z := by
        have := Real.add_one_le_exp (-Φ z); linarith only [this]
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (Φ z)).le
      have hmul : (1 - Real.exp (-Φ z)) * Real.exp (Φ z) = Real.exp (Φ z) - 1 := by
        rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      linarith only [h2, hmul]
    · rw [abs_of_neg hlt, abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hlt))]
      have h1 : 1 - Real.exp (Φ z) ≤ -Φ z := by
        have := Real.add_one_le_exp (Φ z); linarith only [this]
      have h2 : (-Φ z) * 1 ≤ (-Φ z) * Real.exp (-Φ z) :=
        mul_le_mul_of_nonneg_left (Real.one_le_exp (by linarith only [hlt])) (by linarith only [hlt])
      linarith only [h1, h2]
  have hsq_e : Real.sqrt e_α * Real.sqrt e_α = e_α := Real.mul_self_sqrt he_pos.le
  have hsqrt_le : e_α ≤ Real.sqrt e_α := by
    have h1 : Real.sqrt e_α ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt he_le1
    nlinarith only [hsq_e, h1, Real.sqrt_nonneg e_α]
  have hlin_exp : Real.sqrt e_α * S ≤ Real.exp (Real.sqrt e_α * S) := by
    have := Real.add_one_le_exp (Real.sqrt e_α * S); linarith only [this]
  calc |Real.exp (Φ z) - 1|
      ≤ |Φ z| * Real.exp |Φ z| := hexp_sub
    _ ≤ (e_α * S) * Real.exp (e_α * S) :=
        mul_le_mul (hΦ z) (Real.exp_le_exp.mpr (hΦ z)) (Real.exp_pos _).le (mul_nonneg he_pos.le hS_nn)
    _ = Real.sqrt e_α * (Real.sqrt e_α * S) * Real.exp (e_α * S) := by
        have h1 : e_α * S = Real.sqrt e_α * (Real.sqrt e_α * S) := by rw [← mul_assoc, hsq_e]
        rw [h1]
    _ ≤ Real.sqrt e_α * Real.exp (Real.sqrt e_α * S) * Real.exp (Real.sqrt e_α * S) := by
        have hA : Real.sqrt e_α * (Real.sqrt e_α * S) ≤ Real.sqrt e_α * Real.exp (Real.sqrt e_α * S) :=
          mul_le_mul_of_nonneg_left hlin_exp (Real.sqrt_nonneg e_α)
        have hB : Real.exp (e_α * S) ≤ Real.exp (Real.sqrt e_α * S) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsqrt_le hS_nn)
        exact mul_le_mul hA hB (Real.exp_pos _).le (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    _ = Real.sqrt e_α * Real.exp (2 * Real.sqrt e_α * S) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Unified 8-Class Ratio-Factor Envelope (`[SharpO4 §5.5 + App D]`):**
every factor `R_α` tagged by one of the 8 `FactorClass30B` classes obeying either a degree-`p`
polynomial amplitude bound (`regularLetter`, `oldRegularError`, `windowNeumannRem`,
`windowLogDetRem`, `jacobianRem`, `projectionRem`, `holeDecouplingRem`) OR an exponential bridge
perturbation bound (`clusterMayerBridge`) satisfies the exact `[SharpO4 App D]` ratio bound! -/
public theorem eight_class_ratio_envelope {N : ℕ}
    (cls : FactorClass30B) (I_supp : Finset (Fin N)) (R_fac : (Fin N → ℝ) → ℝ)
    {e_α : ℝ} (he_pos : 0 < e_α) (he_le1 : e_α ≤ 1)
    (hcls :
      (∃ (p : ℕ) (C_α : ℝ),
        C_α * (Nat.factorial p : ℝ) ≤ Real.sqrt e_α * (2 * Real.sqrt e_α) ^ p ∧
        ∀ z : Fin N → ℝ, |R_fac z| ≤ C_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2) ^ p) ∨
      (cls = FactorClass30B.clusterMayerBridge ∧
        ∃ Φ : (Fin N → ℝ) → ℝ,
          (∀ z, R_fac z = Real.exp (Φ z) - 1) ∧
          (∀ z, |Φ z| ≤ e_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2)))) :
    ∀ z : Fin N → ℝ,
      |R_fac z| ≤ Real.sqrt e_α *
        Real.exp (2 * Real.sqrt e_α * (1 + ∑ i ∈ I_supp, (z i) ^ 2)) := by
  rcases hcls with ⟨p, C_α, hC, hpoly⟩ | ⟨_, Φ, hEq, hΦ⟩
  · exact ratio_factor_envelope_of_poly_bound I_supp R_fac p he_pos hC hpoly
  · intro z; rw [hEq z]
    exact ratio_factor_envelope_of_exp_perturbation I_supp Φ he_pos he_le1 hΦ z

/-! ### 4. Automatic Full-Product Integrability under `(D.1)` & End-to-End Hole-Exterior Closure -/

/-- Elementary Young-type bound: for `a ≥ 0` and `b ≥ 1`, `a * b ≤ a^4 + b^2`. -/
private lemma mul_le_pow4_add_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) :
    a * b ≤ a ^ 4 + b ^ 2 := by
  rcases le_total a b with hab | hba
  · have h1 : a * b ≤ b ^ 2 := by nlinarith only [hab, hb]
    have h2 : 0 ≤ a ^ 4 := pow_nonneg ha 4
    linarith only [h1, h2]
  · have ha1 : 1 ≤ a := le_trans hb hba
    have h1 : a * b ≤ a ^ 2 := by nlinarith only [hba, ha]
    have h2 : a ^ 2 ≤ a ^ 4 := by
      have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
      nlinarith only [ha2, sq_nonneg a]
    have h3 : 0 ≤ b ^ 2 := sq_nonneg b
    linarith only [h1, h2, h3]

/-- **Automatic Product Integrability under `(D.1)` (`[SharpO4 App D]`):**
under `centeredGaussProb Q` (`c_min ‖z‖² ≤ ⟨z, Q z⟩`, `c_* = c_min⁻¹`), ANY measurable product
`ord_prod * fail_prod * score * ∏ α, R_fac α` meeting `|ord_prod| ≤ M_ord`, `|fail_prod| ≤ 1`,
`Integrable (score^4)`, `(D.1)` (`∑_{α ∋ i} √e_α ≤ 1 / (64 c_min⁻¹)`), and the `[SharpO4 App D]`
ratio envelope is AUTOMATICALLY integrable under `centeredGaussProb Q`! -/
public theorem centeredGaussProb_appD_product_integrable {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    {ιR : Type} [Fintype ιR]
    (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ)
    (R_fac : ιR → (Fin N → ℝ) → ℝ) (ord_prod fail_prod score : (Fin N → ℝ) → ℝ)
    (M_ord : ℝ) (hMO : 0 ≤ M_ord)
    (_he_pos : ∀ α, 0 < e_α α)
    (hD1 : ∀ i : Fin N, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤
      1 / (64 * c_min⁻¹))
    (hmO : Measurable ord_prod) (hmF : Measurable fail_prod) (hmS : Measurable score)
    (hmR : ∀ α, Measurable (R_fac α))
    (hord : ∀ z, |ord_prod z| ≤ M_ord) (hfail : ∀ z, |fail_prod z| ≤ 1)
    (hsc4 : Integrable (fun z => (score z) ^ 4) (centeredGaussProb Q))
    (hRb : ∀ α z, |R_fac α z| ≤ Real.sqrt (e_α α) *
      Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (z i) ^ 2))) :
    Integrable (fun z : Fin N → ℝ =>
      ord_prod z * fail_prod z * score z * ∏ α : ιR, R_fac α z) (centeredGaussProb Q) := by
  have hZ_pos : 0 < gaussZ Q := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).2.1
  let C_pre : ℝ := M_ord * ∏ α : ιR, (Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α)))
  have hC_pre_nn : 0 ≤ C_pre :=
    mul_nonneg hMO (Finset.prod_nonneg fun α _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  -- `exp((c_min / 16) ∑ z_i²)` is integrable under `centeredGaussProb Q` since `(c_min / 2 - c_min / 16) = 7 c_min / 16 > 0`!
  have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
    have hcont : Continuous (gaussDensity Q) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
  have hexp_int : Integrable (fun z : Fin N → ℝ => Real.exp ((c_min / 16) * ∑ i : Fin N, (z i) ^ 2))
      (centeredGaussProb Q) := by
    rw [centeredGaussProb, integrable_withDensity_iff hmeas_d
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcont_e : Continuous (fun z : Fin N → ℝ =>
        Real.exp ((c_min / 16) * ∑ i : Fin N, (z i) ^ 2) * (gaussDensity Q z / gaussZ Q)) := by
      have h1 : Continuous (fun z : Fin N → ℝ => Real.exp ((c_min / 16) * ∑ i : Fin N, (z i) ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2))
      have h2 : Continuous (gaussDensity Q) := by
        unfold gaussDensity dotProduct Matrix.mulVec
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_apply j))))
      exact h1.mul (h2.div_const _)
    have hdom_prod : Integrable (fun z : Fin N → ℝ =>
        (gaussZ Q)⁻¹ * ∏ i : Fin N, Real.exp (-(7 * c_min / 16) * (z i) ^ 2)) := by
      have h1d : ∀ _i : Fin N, Integrable (fun t : ℝ => Real.exp (-(7 * c_min / 16) * t ^ 2)) :=
        fun _ => integrable_exp_neg_mul_sq (by positivity)
      exact (integrable_fin_prod_real_p2 (fun _ => fun t => Real.exp (-(7 * c_min / 16) * t ^ 2)) h1d).const_mul _
    refine (hdom_prod.mono' hcont_e.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)).congr
      (Filter.Eventually.of_forall fun z => ?_)
    · have hgd_pos : 0 < gaussDensity Q z := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hgd_pos.le hZ_pos.le))]
      have hrew : Real.exp ((c_min / 16) * ∑ i : Fin N, z i ^ 2) * (gaussDensity Q z / gaussZ Q) =
          (gaussZ Q)⁻¹ * (Real.exp ((c_min / 16) * ∑ i : Fin N, z i ^ 2) * gaussDensity Q z) := by
        rw [div_eq_mul_inv]; ring
      rw [hrew]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hZ_pos.le)
      unfold gaussDensity
      rw [← Real.exp_add, ← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hlo_z := hlo z
      have hsum_eq : ∑ i : Fin N, -(7 * c_min / 16) * z i ^ 2 = -(7 * c_min / 16) * ∑ i : Fin N, z i ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hsum_eq]; linarith only [hlo_z]
    · have hgd_pos : 0 < gaussDensity Q z := Real.exp_pos _
      dsimp only []
      rw [ENNReal.toReal_ofReal (div_nonneg hgd_pos.le hZ_pos.le)]
  -- Dominate the full product by `C_pre * ((score z)^4 + exp((c_min / 16) ∑ z_i²))`!
  have hmeas_prod : Measurable (fun z : Fin N → ℝ =>
      ord_prod z * fail_prod z * score z * ∏ α : ιR, R_fac α z) :=
    ((hmO.mul hmF).mul hmS).mul (Finset.measurable_prod _ fun α _ => hmR α)
  refine ((hsc4.add hexp_int).const_mul C_pre).mono' hmeas_prod.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Finset.abs_prod]
  have hprod_R : ∏ α : ιR, |R_fac α z| ≤
      (∏ α : ιR, (Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α)))) *
        Real.exp ((c_min / 32) * ∑ i : Fin N, (z i) ^ 2) := by
    have hstep1 : ∏ α : ιR, |R_fac α z| ≤
        ∏ α : ιR, ((Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α))) *
          Real.exp (2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2)) := by
      classical
      have hpt_R : ∀ α : ιR, |R_fac α z| ≤
          (Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α))) *
            Real.exp (2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2) := fun α => by
        have h := hRb α z
        have hsplit : Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (z i) ^ 2)) =
            Real.exp (2 * Real.sqrt (e_α α)) * Real.exp (2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit] at h; linarith only [h]
      have hind : ∀ s : Finset ιR, ∏ α ∈ s, |R_fac α z| ≤
          ∏ α ∈ s, ((Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α))) *
            Real.exp (2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2)) := fun s =>
        Finset.induction_on s (by simp) fun a s ha ih => by
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hpt_R a) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (Real.exp_pos _).le)
      exact hind Finset.univ
    rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hstep1
    refine hstep1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun α _ => mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le))
    have hswap : ∑ α : ιR, 2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2 =
        ∑ i : Fin N, (2 * ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α)) * (z i) ^ 2 := by
      calc ∑ α : ιR, 2 * Real.sqrt (e_α α) * ∑ i ∈ I_supp α, (z i) ^ 2
          = ∑ α : ιR, ∑ i : Fin N, if i ∈ I_supp α then (2 * Real.sqrt (e_α α)) * (z i) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr (by ext i; simp) fun i _ => rfl
        _ = ∑ i : Fin N, ∑ α : ιR, if i ∈ I_supp α then (2 * Real.sqrt (e_α α)) * (z i) ^ 2 else 0 :=
            Finset.sum_comm
        _ = ∑ i : Fin N, (2 * ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α)) * (z i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            symm
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hd := hD1 i
    have hcoeff : 2 * ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤ c_min / 32 := by
      have h1 : 1 / (64 * c_min⁻¹) = c_min / 64 := by field_simp [hc_pos.ne']
      linarith only [hd, h1]
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hOF : |ord_prod z| * |fail_prod z| ≤ M_ord := by
    calc |ord_prod z| * |fail_prod z| ≤ M_ord * 1 :=
          mul_le_mul (hord z) (hfail z) (abs_nonneg _) hMO
      _ = M_ord := mul_one M_ord
  let b : ℝ := Real.exp ((c_min / 32) * ∑ i : Fin N, (z i) ^ 2)
  have hb_ge1 : 1 ≤ b := Real.one_le_exp (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hb_sq : b ^ 2 = Real.exp ((c_min / 16) * ∑ i : Fin N, (z i) ^ 2) := by
    dsimp only [b]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hyoung : |score z| * b ≤ (score z) ^ 4 + b ^ 2 := by
    have h := mul_le_pow4_add_sq (abs_nonneg (score z)) hb_ge1
    have habs4 : |score z| ^ 4 = (score z) ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
    rwa [habs4] at h
  calc |ord_prod z| * |fail_prod z| * |score z| * ∏ α : ιR, |R_fac α z|
      ≤ M_ord * |score z| *
          ((∏ α : ιR, (Real.sqrt (e_α α) * Real.exp (2 * Real.sqrt (e_α α)))) * b) := by
        have h1 : |ord_prod z| * |fail_prod z| * |score z| ≤ M_ord * |score z| :=
          mul_le_mul_of_nonneg_right hOF (abs_nonneg _)
        exact mul_le_mul h1 hprod_R (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hMO (abs_nonneg _))
    _ = C_pre * (|score z| * b) := by dsimp only [C_pre]; ring
    _ ≤ C_pre * ((score z) ^ 4 + Real.exp ((c_min / 16) * ∑ i : Fin N, (z i) ^ 2)) := by
        rw [← hb_sq]; exact mul_le_mul_of_nonneg_left hyoung hC_pre_nn

/-- **End-to-End Hole-Exterior Protected Gaussian IBP Theorem (`[SharpO4 §5.5 + App D]`):**
wires `holeExtFullPrecision_spectral_and_law`, `centeredGaussProb_protected_read_set_ibp`,
`centeredGaussProb_appD_product_integrable`, and `FullCoeffSpace30B.appD_gaussian_product_from_hop_hits`
(`H_blk.sharpO4_appD_gaussian_product`) on the hole-restricted exterior measure:
for ANY hole set `H_hole`, tangent dimension `d`, read set `R : Finset (Fin N)`, shift `u : R → ℝ`,
and 8-class cluster product meeting the hop-hit cardinality & ratio envelopes, AUTOMATICALLY
discharges `HasLaw`, `(D.1)–(D.2)`, `L⁴` protected score norm, and full product integrability to
conclude the exact `M_ord * (3^{1/4} √C_L ‖u‖₂) * exp(-τ n_fail / 2) * ∏ e_α^{1/4}` bound! -/
public theorem hole_ext_protected_gaussian_ibp_bound
    (H_blk : SharpO4ClusterBlockInputs)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    {C_I C_p C_e c_L_rate B' : ℝ}
    (hCI : 0 ≤ C_I) (hCp : 1 ≤ C_p) (hCe : 0 < C_e) (hcL : 0 < c_L_rate) (hB' : 0 ≤ B') (D : ℕ) :
    ∃ M₀ : ℝ, 2 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      ∀ (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) (d N : ℕ)
        (e : {x // x ∈ holeExteriorSites m L H_hole} × Fin d ≃ Fin N)
        (R : Finset (Fin N)) (u : R → ℝ)
        (ιR : Type) [Fintype ιR]
        (I_supp : ιR → Finset (Fin N)) (e_α : ιR → ℝ) (hop : ιR → ℕ)
        (R_fac : ιR → (Fin N → ℝ) → ℝ) (ord_prod fail_prod : (Fin N → ℝ) → ℝ)
        (E_fail : Set (Fin N → ℝ)) (τ : ℝ) (n_fail : ℕ) (M_ord : ℝ),
        let Q_ext := holeExtFullPrecision fam h m H_hole d N e
        let Cov_ext := holeExtFullCov fam h m H_hole d N e
        let P_ext := centeredGaussProb Q_ext
        let score_R := protectedReadScore Cov_ext R u
        (∀ α, 1 ≤ hop α) →
        (∀ α, ((I_supp α).card : ℝ) ≤ C_I * (1 + (hop α : ℝ)) * M ^ D) →
        (∀ α, 0 < e_α α ∧ e_α α ≤ C_e * Real.exp (-c_L_rate * M * (hop α : ℝ))) →
        (∀ (i : Fin N) (r : ℕ),
          ((Finset.univ.filter (fun α : ιR => i ∈ I_supp α ∧ hop α = r + 1)).card : ℝ) ≤
            (C_p * M ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D *
              Real.exp (B' * ((r + 1 : ℕ) : ℝ))) →
        MeasurableSet E_fail →
        (n_fail = 0 → E_fail = Set.univ) →
        0 ≤ τ →
        (P_ext E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
        Measurable ord_prod →
        Measurable fail_prod →
        (∀ α, Measurable (R_fac α)) →
        (∀ z, (z ∈ E_fail → |fail_prod z| ≤ 1) ∧ (z ∉ E_fail → fail_prod z = 0)) →
        0 ≤ M_ord →
        (∀ z, |ord_prod z| ≤ M_ord) →
        (∀ α z, |R_fac α z| ≤ Real.sqrt (e_α α) *
          Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (z i) ^ 2))) →
        |∫ z : Fin N → ℝ,
            (ord_prod z * fail_prod z * score_R z * ∏ α : ιR, R_fac α z) ∂P_ext| ≤
          M_ord * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam) *
              Real.sqrt (∑ i : R, u i ^ 2)) *
            Real.exp (-(τ * (n_fail : ℝ)) / 2) *
            ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ) := by
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hC_pos : 0 < holePrecUpperConst fam := holePrecUpperConst_pos fam
  have hc_star_pos : 0 < (holePrecLowerConst L)⁻¹ := inv_pos.mpr hc_pos
  obtain ⟨M₀, hM₀, hver⟩ := appD_verify_D1_and_D2_from_hop_hits hc_star_pos hCI hCp hCe hcL hB' D
  refine ⟨M₀, hM₀, ?_⟩
  intro M hM h m _ H_hole d N e R u ιR _ I_supp e_α hop R_fac ord_prod fail_prod
    E_fail τ n_fail M_ord Q_ext Cov_ext P_ext score_R hhop hI he hhit hEm hn0 hτ hPE hmO hmF
    hmR hfail hMO hord hRb
  have hspec := holeExtFullPrecision_spectral_and_law hL fam hL_hist h m H_hole d N e
  have : IsProbabilityMeasure P_ext := hspec.2.2.2.2.1
  have hibp := centeredGaussProb_protected_read_set_ibp Q_ext Cov_ext hspec.1
    (holePrecLowerConst L) (holePrecUpperConst fam) hc_pos hC_pos hspec.2.1 hspec.2.2.1 hspec.2.2.2.1 R u
  obtain ⟨he_01, _, hD1, hD2⟩ := hver M hM N ιR I_supp e_α hop hhop hI he hhit
  have hfail_le1 : ∀ z, |fail_prod z| ≤ 1 := fun z => by
    by_cases hz : z ∈ E_fail
    · exact (hfail z).1 hz
    · rw [(hfail z).2 hz, abs_zero]; exact zero_le_one
  have hint_prod : Integrable (fun z : Fin N → ℝ =>
      ord_prod z * fail_prod z * score_R z * ∏ α : ιR, R_fac α z) P_ext :=
    centeredGaussProb_appD_product_integrable Q_ext hspec.1 (holePrecLowerConst L) hc_pos
      hspec.2.1 I_supp e_α R_fac ord_prod fail_prod score_R M_ord hMO (fun α => (he_01 α).1)
      hD1 hmO hmF hibp.2.2.2.2.1 hmR hord hfail_le1 hibp.2.2.2.2.2.1 hRb
  let M_score : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam) *
    Real.sqrt (∑ i : R, u i ^ 2)
  have hMS_nn : 0 ≤ M_score := by positivity
  exact H_blk.sharpO4_appD_gaussian_product N (holePrecLowerConst L)⁻¹ hc_star_pos
    (Fin N → ℝ) P_ext id hspec.2.2.2.2.2 ιR I_supp e_α R_fac ord_prod fail_prod score_R
    E_fail τ n_fail M_ord M_score he_01 hD1 hD2 hEm hn0 hτ hPE hmO hmF
    hibp.2.2.2.2.1 hmR hfail hMO hMS_nn hord hibp.2.2.2.2.2.1 hibp.2.2.2.2.2.2.1 hRb hint_prod

/-- **Protected Gaussian IBP + Exceptional-Reserve Score Absorption (`[SharpO4 §5.5 + v1.tex:1085–1100]`):**
chains `hole_ext_protected_gaussian_ibp_bound` with `OneStepRenewalClosure30B.protected_gaussian_score_absorption`:
whenever `n_fail ≥ 1` with failure-event exponent `τ ≥ 2 * c_fail * p_j² / M^D`, the protected
score factor `(3^{1/4} √C_L ‖u‖₂)` together with any inverse-tangent derivative loss
`C_der * (M^D)^{k_der} * g^{-k_der}` is absorbed into `exp(-(c_fail / 2) * p_j² / M^D)` for all
`H_j ≥ H₀`! -/
public theorem hole_ext_protected_ibp_with_score_absorption
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    {C_der c_fail : ℝ} (hCder : 0 ≤ C_der) (hcf : 0 < c_fail) (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ H₀ : ℝ, 8 ≤ H₀ ∧
      ∀ H_j b : ℝ, H₀ ≤ H_j → b ≤ 2 * H_j → 0 < b →
        let M : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
        let p_j : ℝ := (Real.log H_j) ^ P
        let g : ℝ := b ^ (-(1 / 2 : ℝ))
        ∀ (u_norm : ℝ), 0 ≤ u_norm → u_norm ≤ (M ^ D) ^ k_der →
          C_der * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam) * u_norm) *
            g ^ (-(k_der : ℝ)) * Real.exp (-c_fail * p_j ^ 2 / M ^ D) ≤
          Real.exp (-(c_fail / 2) * p_j ^ 2 / M ^ D) := by
  intro P
  let C_prot : ℝ := C_der * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam))
  have hCp_nn : 0 ≤ C_prot := by positivity
  obtain ⟨H₀, hH₀, habs⟩ := protected_gaussian_score_absorption hCp_nn hcf D k_der
  refine ⟨H₀, hH₀, ?_⟩
  intro H_j b hHj hb_hi hb_pos M p_j g u_norm _hu_nn hu_le
  have h0 := habs H_j b hHj hb_hi hb_pos
  have hstep : C_der * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam) * u_norm) *
      g ^ (-(k_der : ℝ)) * Real.exp (-c_fail * p_j ^ 2 / M ^ D) ≤
      C_prot * (M ^ D) ^ k_der * g ^ (-(k_der : ℝ)) * Real.exp (-c_fail * p_j ^ 2 / M ^ D) := by
    have hrew : C_der * ((3 : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (holePrecUpperConst fam) * u_norm) =
        C_prot * u_norm := by dsimp only [C_prot]; ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hCp_nn)
        (Real.rpow_nonneg (Real.rpow_nonneg hb_pos.le _) _))
      (Real.exp_pos _).le
  exact hstep.trans h0

/-! ### 5. Local Symmetrized Window Covariance `C_s = (Π + Πᵀ) / 2`, Right-Translated Chart `exp(y) g₀`, & Two-History Window Stability -/

/-- Purely local symmetrized principal-window covariance `C_s = (1/2) • (Π + Πᵀ)` on the
hole exterior (`[SharpO4 2454–2469, 5290–5313]`): unlike a masked full exterior inverse, every
entry depends ONLY on the local radius-`R_win` principal-window inverses (never reading holes
outside the window). -/
noncomputable def holeSymmLocalCov {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ) :
    Matrix {x // x ∈ holeExteriorSites m L H_hole} {x // x ∈ holeExteriorSites m L H_hole} ℝ :=
  (1 / 2 : ℝ) • (holeWindowApproxInv fam h m H_hole R_win +
    (holeWindowApproxInv fam h m H_hole R_win)ᵀ)

/-- Exact `ℓ¹` matrix-row-sum bound for `A_ext⁻¹`: uniform in `(h, m, H_hole)`. -/
private lemma hole_ext_inv_row_sum_le {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (x : {z // z ∈ holeExteriorSites m L H_hole}) :
    ∑ y, |(holeExteriorMatrix fam h m H_hole)⁻¹ x y| ≤
      (2 / holePrecLowerConst L) * (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2 := by
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hα_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
  have hct := hole_exterior_combes_thomas_decay hL fam hL_hist h m H_hole 0 le_rfl
  simp only [zero_smul, add_zero] at hct
  have hle1 : ∑ y : {z // z ∈ holeExteriorSites m L H_hole}, |(holeExteriorMatrix fam h m H_hole)⁻¹ x y| ≤
      (2 / holePrecLowerConst L) *
        ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          Real.exp (-(holeCTRate fam / 2) * torusL1Dist (m * L) x.1 y.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => (hct x y).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_nonneg (by norm_num) hc_pos.le)
    have hd := torusL1Dist_nonneg (m * L) x.1 y.1
    nlinarith only [hα_pos, hd]
  -- Bound `∑ y ∈ E_ext, exp(-β * torusL1Dist x y) ≤ (2 / (1 - exp(-β)))^2`
  let β : ℝ := holeCTRate fam / 2
  have hβ_pos : 0 < β := half_pos hα_pos
  have h1d : ∀ a : ZMod (m * L),
      ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤ 2 / (1 - Real.exp (-β)) := by
    intro a
    have hlt1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
    have hden_pos : 0 < 1 - Real.exp (-β) := by linarith only [hlt1]
    have hsplit : ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤
        (∑ b : ZMod (m * L), Real.exp (-β * ((b - a).val : ℝ))) +
        (∑ b : ZMod (m * L), Real.exp (-β * ((a - b).val : ℝ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun b _ => ?_
      unfold zmodDist
      rcases le_total (a - b).val (b - a).val with hle | hle
      · rw [min_eq_left hle]; linarith only [Real.exp_pos (-β * ((b - a).val : ℝ))]
      · rw [min_eq_right hle]; linarith only [Real.exp_pos (-β * ((a - b).val : ℝ))]
    have hgeom : ∀ (f : ZMod (m * L) → ZMod (m * L)), Function.Bijective f →
        ∑ b : ZMod (m * L), Real.exp (-β * ((f b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β)) := by
      intro f hf
      let eF := Equiv.ofBijective f hf
      change ∑ b : ZMod (m * L), Real.exp (-β * ((eF b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β))
      rw [eF.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
      have heqv : ∑ c : ZMod (m * L), Real.exp (-β * (c.val : ℝ)) =
          ∑ k ∈ Finset.range (m * L), Real.exp (-β) ^ k := by
        rw [← Fin.sum_univ_eq_sum_range]
        let ez : Fin (m * L) ≃ ZMod (m * L) :=
          { toFun := fun k => (k.1 : ZMod (m * L))
            invFun := fun c => ⟨c.val, c.val_lt⟩
            left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
            right_inv := fun c => ZMod.natCast_zmod_val c }
        rw [← ez.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hval : (ez k).val = k.1 := ZMod.val_natCast_of_lt k.isLt
        rw [hval, ← Real.exp_nat_mul]; congr 1; ring
      rw [heqv, geom_sum_eq hlt1.ne]
      have hpow_nn : 0 ≤ Real.exp (-β) ^ (m * L) := pow_nonneg (Real.exp_pos _).le _
      have hnum : (Real.exp (-β) ^ (m * L) - 1) / (Real.exp (-β) - 1) =
          (1 - Real.exp (-β) ^ (m * L)) / (1 - Real.exp (-β)) := by
        field_simp [hden_pos.ne', (sub_ne_zero.mpr hlt1.ne)]
        ring
      rw [hnum]
      exact div_le_div_of_nonneg_right (by linarith only [hpow_nn]) hden_pos.le
    have h1 := hgeom (fun b => b - a) ⟨fun u v h => by linear_combination h, fun c => ⟨c + a, by ring⟩⟩
    have h2 := hgeom (fun b => a - b) ⟨fun u v h => by linear_combination -h, fun c => ⟨a - c, by ring⟩⟩
    have hadd2 : 1 / (1 - Real.exp (-β)) + 1 / (1 - Real.exp (-β)) = 2 / (1 - Real.exp (-β)) := by ring
    linarith only [hsplit, h1, h2, hadd2]
  have h2d : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
      Real.exp (-β * torusL1Dist (m * L) x.1 y.1) ≤ (2 / (1 - Real.exp (-β))) ^ 2 := by
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun y => Real.exp (-β * torusL1Dist (m * L) x.1 y))]
    have hsub := Finset.sum_le_univ_sum_of_nonneg (s := holeExteriorSites m L H_hole)
      (f := fun y : TorusSite (m * L) => Real.exp (-β * torusL1Dist (m * L) x.1 y))
      (fun _ => (Real.exp_pos _).le)
    refine hsub.trans ?_
    rw [Fintype.sum_prod_type]
    have hfact : ∀ y1 : ZMod (m * L),
        ∑ y2 : ZMod (m * L), Real.exp (-β * torusL1Dist (m * L) x.1 (y1, y2)) =
        Real.exp (-β * (zmodDist (m * L) x.1.1 y1 : ℝ)) *
          ∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.2 y2 : ℝ)) := fun y1 => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
      unfold torusL1Dist; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfact, ← Finset.sum_mul]
    have hnn : 0 ≤ 2 / (1 - Real.exp (-β)) := by
      have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
      exact div_nonneg (by norm_num) (by linarith only [this])
    calc (∑ y1 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.1 y1 : ℝ))) *
          (∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.2 y2 : ℝ)))
        ≤ (2 / (1 - Real.exp (-β))) * (2 / (1 - Real.exp (-β))) :=
          mul_le_mul (h1d x.1.1) (h1d x.1.2)
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hnn
      _ = (2 / (1 - Real.exp (-β))) ^ 2 := (sq _).symm
  exact hle1.trans (mul_le_mul_of_nonneg_left h2d (div_nonneg (by norm_num) hc_pos.le))

/-- **Exact Symmetrized Local Principal-Window Covariance Theorem (`[SharpO4 2454–2469, 5290–5313]`):**
for `C_s := holeSymmLocalCov fam h m H_hole R_win = (1/2) • (Pi_ext + Pi_extᵀ)` and
`E := A_ext * Pi_ext - 1`, `E_s := A_ext * C_s - 1`:
1. `C_s.IsHermitian` (purely local, symmetric!).
2. Exact identities `C_s - A_ext⁻¹ = (1/2) • (A_ext⁻¹ * E + Eᵀ * A_ext⁻¹)` and
   `E_s = (1/2) • (E + A_ext * Eᵀ * A_ext⁻¹)`.
3. Uniform quadratic perturbation `|⟨v, (C_s - A_ext⁻¹) v⟩| ≤ (c_L⁻¹ * ρ_win) * ‖v‖₂²`.
4. Whenever `c_L⁻¹ * ρ_win ≤ (2 * C_L)⁻¹`:
   - EVERY principal marginal `C_s|_{R × R}` (`R ⊆ E_ext`) retains half the spectral lower bound:
     `(2 * C_L)⁻¹ ‖w‖₂² ≤ ⟨w, C_s|_{R × R} w⟩ ≤ (c_L⁻¹ + (2 * C_L)⁻¹) ‖w‖₂²`,
   - `C_s` is strictly positive definite, invertible (`IsUnit C_s.det`), and satisfies the exact
     inverse-correction identity `(1 + E_s) * C_s⁻¹ = A_ext`!
5. Whenever `ρ_symm := (1/2) * (1 + (famKExpConst fam + exp 1) * (2 / c_L) * (2 / (1 - exp(-(α/2))))^2) * ρ_win < 1`:
   - `∀ x, ∑ y, |E_s x y| ≤ ρ_symm`,
   - `0 < (1 + E_s).det`,
   - exact non-Hermitian trace series `|log det(1 + E_s) - ∑_{r=1}^R (-1)^{r+1} Tr(E_s^r)/r| ≤ |E_ext| ρ_symm^{R+1}/((R+1)(1-ρ_symm))`, and
   - exact Gaussian half-log-det multiplicity `-(1/2) * log det(tensorIdMat (1 + E_s) d) = -(d/2) * log det(1 + E_s)`! -/
public theorem hole_symm_local_cov_properties {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) :
    let A := holeExteriorMatrix fam h m H_hole
    let Pi := holeWindowApproxInv fam h m H_hole R_win
    let E := A * Pi - 1
    let C_s := holeSymmLocalCov fam h m H_hole R_win
    let E_s := A * C_s - 1
    let c_L := holePrecLowerConst L
    let C_L := holePrecUpperConst fam
    let ρ_win := holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)
    let G_inv := (2 / c_L) * (2 / (1 - Real.exp (-(holeCTRate fam / 2)))) ^ 2
    let ρ_symm := (1 / 2 : ℝ) * (1 + (famKExpConst fam + Real.exp 1) * G_inv) * ρ_win
    C_s.IsHermitian ∧
    C_s - A⁻¹ = (1 / 2 : ℝ) • (A⁻¹ * E + Eᵀ * A⁻¹) ∧
    E_s = (1 / 2 : ℝ) • (E + A * Eᵀ * A⁻¹) ∧
    (∀ v, |dotProduct v ((C_s - A⁻¹) *ᵥ v)| ≤ (c_L⁻¹ * ρ_win) * ∑ x, v x ^ 2) ∧
    (∀ x, ∑ y, |E_s x y| ≤ ρ_symm) ∧
    (c_L⁻¹ * ρ_win ≤ (2 * C_L)⁻¹ →
      (∀ w, (2 * C_L)⁻¹ * (∑ x, w x ^ 2) ≤ dotProduct w (C_s *ᵥ w) ∧
        dotProduct w (C_s *ᵥ w) ≤ (c_L⁻¹ + (2 * C_L)⁻¹) * (∑ x, w x ^ 2)) ∧
      (∀ R : Finset {x // x ∈ holeExteriorSites m L H_hole},
        let C_R : Matrix R R ℝ := fun i j => C_s i.1 j.1
        C_R.IsHermitian ∧
        ∀ w : R → ℝ, (2 * C_L)⁻¹ * (∑ i : R, w i ^ 2) ≤ dotProduct w (C_R *ᵥ w) ∧
          dotProduct w (C_R *ᵥ w) ≤ (c_L⁻¹ + (2 * C_L)⁻¹) * (∑ i : R, w i ^ 2)) ∧
      IsUnit C_s.det ∧ (1 + E_s) * C_s⁻¹ = A) ∧
    (ρ_symm < 1 → ∀ (R d : ℕ),
      0 < (1 + E_s).det ∧
      |Real.log (1 + E_s).det -
          (∑ r ∈ Finset.Icc 1 R, (-1 : ℝ) ^ (r + 1) * (E_s ^ r).trace / (r : ℝ))| ≤
        (Fintype.card {z // z ∈ holeExteriorSites m L H_hole} : ℝ) * ρ_symm ^ (R + 1) /
          (((R : ℝ) + 1) * (1 - ρ_symm)) ∧
      -(1 / 2 : ℝ) * Real.log (tensorIdMat (1 + E_s) d).det =
        -((d : ℝ) / 2) * Real.log (1 + E_s).det) := by
  intro A Pi E C_s E_s c_L C_L ρ_win G_inv ρ_symm
  have hc_pos : 0 < c_L := holePrecLowerConst_pos hL
  have hC_pos : 0 < C_L := holePrecUpperConst_pos fam
  have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
  have hpd := pd_shift_invertible_and_bounds A hsp.1 c_L C_L 0 hc_pos le_rfl hsp.2.1 hsp.2.2.1
  simp only [zero_smul, add_zero] at hpd
  have hA_mul : A * A⁻¹ = 1 := hpd.2.1
  have hAinv_mul : A⁻¹ * A = 1 := hpd.2.2.1
  have hA_T : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp.1
  have hAinv_T : (A⁻¹)ᵀ = A⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hpd.2.2.2.1
  have hwin := hole_window_neumann_and_logdet hL fam hL_hist h m H_hole R_win hR
  have hE_row : ∀ x, ∑ y, |E x y| ≤ ρ_win := hwin.1
  have hE_col : ∀ y, ∑ x, |E x y| ≤ ρ_win := hwin.2.1
  -- 1. `C_s.IsHermitian`
  have hCs_herm : C_s.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C_s, holeSymmLocalCov]
    rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  -- 2. Exact algebraic identities
  have hPi_sub : Pi - A⁻¹ = A⁻¹ * E := by
    dsimp only [E]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAinv_mul, Matrix.one_mul]
  have hPiT_sub : Piᵀ - A⁻¹ = Eᵀ * A⁻¹ := by
    calc Piᵀ - A⁻¹ = Piᵀ - (A⁻¹)ᵀ := by rw [hAinv_T]
      _ = (Pi - A⁻¹)ᵀ := (Matrix.transpose_sub Pi A⁻¹).symm
      _ = (A⁻¹ * E)ᵀ := by rw [hPi_sub]
      _ = Eᵀ * (A⁻¹)ᵀ := Matrix.transpose_mul A⁻¹ E
      _ = Eᵀ * A⁻¹ := by rw [hAinv_T]
  have hCs_sub : C_s - A⁻¹ = (1 / 2 : ℝ) • (A⁻¹ * E + Eᵀ * A⁻¹) := by
    ext x y
    have h1 := congrFun (congrFun hPi_sub x) y
    have h2 := congrFun (congrFun hPiT_sub x) y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      C_s, holeSymmLocalCov] at h1 h2 ⊢
    linarith only [h1, h2]
  have hEs_eq : E_s = (1 / 2 : ℝ) • (E + A * Eᵀ * A⁻¹) := by
    calc E_s = A * (C_s - A⁻¹) := by
          dsimp only [E_s]; rw [Matrix.mul_sub, hA_mul]
      _ = A * ((1 / 2 : ℝ) • (A⁻¹ * E + Eᵀ * A⁻¹)) := by rw [hCs_sub]
      _ = (1 / 2 : ℝ) • (A * (A⁻¹ * E + Eᵀ * A⁻¹)) := Matrix.mul_smul A (1 / 2 : ℝ) _
      _ = (1 / 2 : ℝ) • (A * (A⁻¹ * E) + A * (Eᵀ * A⁻¹)) := by rw [Matrix.mul_add]
      _ = (1 / 2 : ℝ) • (E + A * Eᵀ * A⁻¹) := by
          rw [← Matrix.mul_assoc A A⁻¹ E, hA_mul, Matrix.one_mul, ← Matrix.mul_assoc A Eᵀ A⁻¹]
  -- 3. Uniform quadratic perturbation `|⟨v, (C_s - A⁻¹) v⟩| ≤ (c_L⁻¹ * ρ_win) * ‖v‖₂²`
  have hquad_pert : ∀ v, |dotProduct v ((C_s - A⁻¹) *ᵥ v)| ≤ (c_L⁻¹ * ρ_win) * ∑ x, v x ^ 2 := by
    intro v
    have hsym_quad : dotProduct v ((C_s - A⁻¹) *ᵥ v) = dotProduct (A⁻¹ *ᵥ v) (E *ᵥ v) := by
      rw [hCs_sub, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hterm1 : dotProduct v ((A⁻¹ * E) *ᵥ v) = dotProduct (A⁻¹ *ᵥ v) (E *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAinv_T]
      have hterm2 : dotProduct v ((Eᵀ * A⁻¹) *ᵥ v) = dotProduct (A⁻¹ *ᵥ v) (E *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          Matrix.transpose_transpose, dotProduct_comm]
      rw [hterm1, hterm2]; ring
    rw [hsym_quad]
    -- Cauchy–Schwarz + `‖A⁻¹ v‖₂ ≤ c_L⁻¹ ‖v‖₂` + `‖E v‖₂ ≤ ρ_win ‖v‖₂`
    have hcs : |dotProduct (A⁻¹ *ᵥ v) (E *ᵥ v)| ≤
        Real.sqrt (∑ x, (A⁻¹ *ᵥ v) x ^ 2) * Real.sqrt (∑ x, (E *ᵥ v) x ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A⁻¹ *ᵥ v) (E *ᵥ v)
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
      exact h1
    have hAinv_v : Real.sqrt (∑ x, (A⁻¹ *ᵥ v) x ^ 2) ≤ c_L⁻¹ * Real.sqrt (∑ x, v x ^ 2) :=
      hpd.2.2.2.2.1 v
    have hρ_nn : 0 ≤ ρ_win := by
      dsimp only [ρ_win, holeWinConst]
      have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
        have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
        linarith only [h0, Real.exp_pos 1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn)
        (sq_nonneg _)) (Real.exp_pos _).le
    have hEv_sq : ∑ x, (E *ᵥ v) x ^ 2 ≤ ρ_win ^ 2 * ∑ y, v y ^ 2 := by
      have hpt : ∀ x, (E *ᵥ v) x ^ 2 ≤ ρ_win * ∑ y, |E x y| * v y ^ 2 := fun x => by
        have h1 : |(E *ᵥ v) x| ≤ ∑ y, Real.sqrt |E x y| * (Real.sqrt |E x y| * |v y|) := by
          unfold Matrix.mulVec dotProduct
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have hsq1 : (E *ᵥ v) x ^ 2 ≤ (∑ y, Real.sqrt |E x y| * (Real.sqrt |E x y| * |v y|)) ^ 2 := by
          rw [← sq_abs ((E *ᵥ v) x)]
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hcs_x := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun y => Real.sqrt |E x y|) (fun y => Real.sqrt |E x y| * |v y|)
        have hsimp1 : ∑ y, (Real.sqrt |E x y|) ^ 2 = ∑ y, |E x y| :=
          Finset.sum_congr rfl fun y _ => Real.sq_sqrt (abs_nonneg _)
        have hsimp2 : ∑ y, (Real.sqrt |E x y| * |v y|) ^ 2 = ∑ y, |E x y| * v y ^ 2 :=
          Finset.sum_congr rfl fun y _ => by rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
        rw [hsimp1, hsimp2] at hcs_x
        exact hsq1.trans (hcs_x.trans (mul_le_mul_of_nonneg_right (hE_row x)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))))
      calc ∑ x, (E *ᵥ v) x ^ 2
          ≤ ∑ x, ρ_win * ∑ y, |E x y| * v y ^ 2 := Finset.sum_le_sum fun x _ => hpt x
        _ = ρ_win * ∑ y, (∑ x, |E x y|) * v y ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
        _ ≤ ρ_win * ∑ y, ρ_win * v y ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_right (hE_col y) (sq_nonneg _)) hρ_nn
        _ = ρ_win ^ 2 * ∑ y, v y ^ 2 := by rw [← Finset.mul_sum]; ring
    have hEv : Real.sqrt (∑ x, (E *ᵥ v) x ^ 2) ≤ ρ_win * Real.sqrt (∑ x, v x ^ 2) := by
      calc Real.sqrt (∑ x, (E *ᵥ v) x ^ 2)
          ≤ Real.sqrt (ρ_win ^ 2 * ∑ y, v y ^ 2) := Real.sqrt_le_sqrt hEv_sq
        _ = ρ_win * Real.sqrt (∑ y, v y ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ_nn]
    calc |dotProduct (A⁻¹ *ᵥ v) (E *ᵥ v)|
        ≤ Real.sqrt (∑ x, (A⁻¹ *ᵥ v) x ^ 2) * Real.sqrt (∑ x, (E *ᵥ v) x ^ 2) := hcs
      _ ≤ (c_L⁻¹ * Real.sqrt (∑ x, v x ^ 2)) * (ρ_win * Real.sqrt (∑ x, v x ^ 2)) :=
          mul_le_mul hAinv_v hEv (Real.sqrt_nonneg _) (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.sqrt_nonneg _))
      _ = (c_L⁻¹ * ρ_win) * (Real.sqrt (∑ x, v x ^ 2) ^ 2) := by ring
      _ = (c_L⁻¹ * ρ_win) * ∑ x, v x ^ 2 := by
          rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  -- 4. Row sum bound for `E_s = (1/2) (E + A Eᵀ A⁻¹)`
  have hEs_row : ∀ x, ∑ y, |E_s x y| ≤ ρ_symm := by
    intro x
    have hA_row : ∀ z, ∑ w, |A z w| ≤ famKExpConst fam + Real.exp 1 := by
      intro z
      have hα_pos : 0 < holeCTRate fam := holeCTRate_pos hL fam
      have h1 : ∑ w, |A z w| ≤ ∑ w, |A z w| * Real.exp (holeCTRate fam * torusL1Dist (m * L) z.1 w.1) :=
        Finset.sum_le_sum fun w _ => by
          have he1 := Real.one_le_exp (mul_nonneg hα_pos.le (torusL1Dist_nonneg (m * L) z.1 w.1))
          nlinarith only [he1, abs_nonneg (A z w)]
      refine h1.trans ?_
      change ∑ w : {w // w ∈ holeExteriorSites m L H_hole},
          |torusCondPrec fam h m z.1 w.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) z.1 w.1) ≤ _
      rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
        (fun w => |torusCondPrec fam h m z.1 w| * Real.exp (holeCTRate fam * torusL1Dist (m * L) z.1 w))]
      exact (Finset.sum_le_univ_sum_of_nonneg fun w => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
        (torusCondPrec_exp_row_sum_le hL fam h m z.1)
    have hAinv_row : ∀ u, ∑ y, |A⁻¹ u y| ≤ G_inv := fun u =>
      hole_ext_inv_row_sum_le hL fam hL_hist h m H_hole u
    have hρ_nn : 0 ≤ ρ_win := by
      dsimp only [ρ_win, holeWinConst]
      have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
        have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
        linarith only [h0, Real.exp_pos 1]
      exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn)
        (sq_nonneg _)) (Real.exp_pos _).le
    have hG_nn : 0 ≤ G_inv := mul_nonneg (div_nonneg (by norm_num) hc_pos.le) (sq_nonneg _)
    have htriple : ∑ y, |(A * Eᵀ * A⁻¹) x y| ≤ (famKExpConst fam + Real.exp 1) * G_inv * ρ_win := by
      have hstep1 : ∑ y, |(A * Eᵀ * A⁻¹) x y| ≤
          ∑ w, |A x w| * ∑ u, |E u w| * ∑ y, |A⁻¹ u y| := by
        have hpt : ∀ y, |(A * Eᵀ * A⁻¹) x y| ≤ ∑ w, ∑ u, |A x w| * |E u w| * |A⁻¹ u y| := fun y => by
          rw [Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun u _ => ?_
          rw [abs_mul, Matrix.mul_apply, ← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun w _ => by rw [abs_mul, Matrix.transpose_apply])) (abs_nonneg _)
        calc ∑ y, |(A * Eᵀ * A⁻¹) x y|
            ≤ ∑ y, ∑ w, ∑ u, |A x w| * |E u w| * |A⁻¹ u y| := Finset.sum_le_sum fun y _ => hpt y
          _ = ∑ w, ∑ u, ∑ y, |A x w| * |E u w| * |A⁻¹ u y| := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
          _ = ∑ w, |A x w| * ∑ u, |E u w| * ∑ y, |A⁻¹ u y| := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
      refine hstep1.trans ?_
      calc ∑ w, |A x w| * ∑ u, |E u w| * ∑ y, |A⁻¹ u y|
          ≤ ∑ w, |A x w| * ∑ u, |E u w| * G_inv :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hAinv_row u) (abs_nonneg _))
              (abs_nonneg _)
        _ = ∑ w, |A x w| * ((∑ u, |E u w|) * G_inv) := by
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
        _ ≤ ∑ w, |A x w| * (ρ_win * G_inv) :=
            Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hE_col w) hG_nn) (abs_nonneg _)
        _ = (∑ w, |A x w|) * (ρ_win * G_inv) := (Finset.sum_mul _ _ _).symm
        _ ≤ (famKExpConst fam + Real.exp 1) * (ρ_win * G_inv) :=
            mul_le_mul_of_nonneg_right (hA_row x) (mul_nonneg hρ_nn hG_nn)
        _ = (famKExpConst fam + Real.exp 1) * G_inv * ρ_win := by ring
    have hsplit : ∑ y, |E_s x y| ≤ (1 / 2 : ℝ) * ((∑ y, |E x y|) + ∑ y, |(A * Eᵀ * A⁻¹) x y|) := by
      rw [hEs_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    have h1 := hE_row x
    dsimp only [ρ_symm]
    linarith only [hsplit, h1, htriple]
  refine ⟨hCs_herm, hCs_sub, hEs_eq, hquad_pert, hEs_row, ?_, ?_⟩
  · -- 5. Local marginal positivity & `(1 + E_s) * C_s⁻¹ = A`
    intro hsmall
    have hCs_bounds : ∀ w, (2 * C_L)⁻¹ * (∑ x, w x ^ 2) ≤ dotProduct w (C_s *ᵥ w) ∧
        dotProduct w (C_s *ᵥ w) ≤ (c_L⁻¹ + (2 * C_L)⁻¹) * (∑ x, w x ^ 2) := by
      intro w
      have hAinv_lo := hpd.2.2.2.2.2.2 w hC_pos
      have hAinv_hi := hpd.2.2.2.2.2.1 w
      have hdiff := hquad_pert w
      have hEq : dotProduct w (C_s *ᵥ w) - dotProduct w (A⁻¹ *ᵥ w) =
          dotProduct w ((C_s - A⁻¹) *ᵥ w) := by
        rw [Matrix.sub_mulVec, dotProduct_sub]
      have hle_abs := abs_le.mp hdiff
      have hnorm_nn : 0 ≤ ∑ x, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hpert_le : (c_L⁻¹ * ρ_win) * ∑ x, w x ^ 2 ≤ (2 * C_L)⁻¹ * ∑ x, w x ^ 2 :=
        mul_le_mul_of_nonneg_right hsmall hnorm_nn
      have hhalf : C_L⁻¹ * ∑ x, w x ^ 2 - (2 * C_L)⁻¹ * ∑ x, w x ^ 2 = (2 * C_L)⁻¹ * ∑ x, w x ^ 2 := by
        have h1 : C_L⁻¹ - (2 * C_L)⁻¹ = (2 * C_L)⁻¹ := by field_simp [hC_pos.ne']; ring
        rw [← sub_mul, h1]
      have hadd_hi : c_L⁻¹ * ∑ x, w x ^ 2 + (2 * C_L)⁻¹ * ∑ x, w x ^ 2 =
          (c_L⁻¹ + (2 * C_L)⁻¹) * ∑ x, w x ^ 2 := (add_mul _ _ _).symm
      constructor <;> linarith only [hAinv_lo, hAinv_hi, hEq, hle_abs.1, hle_abs.2, hpert_le, hhalf, hadd_hi]
    have hCs_pd := pd_shift_invertible_and_bounds C_s hCs_herm (2 * C_L)⁻¹ (c_L⁻¹ + (2 * C_L)⁻¹)
      0 (by positivity) le_rfl (fun w => (hCs_bounds w).1) (fun w => (hCs_bounds w).2)
    simp only [zero_smul, add_zero] at hCs_pd
    have hinv_corr : (1 + E_s) * C_s⁻¹ = A := by
      have h1 : 1 + E_s = A * C_s := by dsimp only [E_s]; abel
      rw [h1, Matrix.mul_assoc, hCs_pd.2.1, Matrix.mul_one]
    refine ⟨hCs_bounds, fun R => ?_, hCs_pd.1, hinv_corr⟩
    intro C_R
    have hCR_herm : C_R.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      have hT : C_sᵀ = C_s := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCs_herm
      change C_s j.1 i.1 = C_s i.1 j.1
      exact congrFun (congrFun hT i.1) j.1
    refine ⟨hCR_herm, fun w => ?_⟩
    let wExt : {x // x ∈ holeExteriorSites m L H_hole} → ℝ :=
      fun z => if hz : z ∈ R then w ⟨z, hz⟩ else 0
    have hnorm_w : ∑ z, wExt z ^ 2 = ∑ i : R, w i ^ 2 := by
      have h1 : ∑ z, wExt z ^ 2 = ∑ z ∈ R, wExt z ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [wExt, hz]
      rw [h1, ← Finset.sum_coe_sort R]
      exact Finset.sum_congr rfl fun i _ => by simp [wExt, i.2]
    have hquad_w : dotProduct wExt (C_s *ᵥ wExt) = dotProduct w (C_R *ᵥ w) := by
      change ∑ z, wExt z * (∑ y, C_s z y * wExt y) = ∑ i : R, w i * (∑ j : R, C_R i j * w j)
      have h1 : ∑ z, wExt z * (∑ y, C_s z y * wExt y) = ∑ z ∈ R, wExt z * (∑ y, C_s z y * wExt y) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [wExt, hz]
      rw [h1, ← Finset.sum_coe_sort R]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [wExt, i.2, ↓reduceDIte]
      congr 1
      have h2 : ∑ y, C_s i.1 y * (if hy : y ∈ R then w ⟨y, hy⟩ else 0) =
          ∑ y ∈ R, C_s i.1 y * (if hy : y ∈ R then w ⟨y, hy⟩ else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => by simp [hy]
      rw [h2, ← Finset.sum_coe_sort R]
      exact Finset.sum_congr rfl fun j _ => by simp [C_R, j.2]
    have hb := hCs_bounds wExt
    rw [hnorm_w, hquad_w] at hb
    exact hb
  · -- 6. Log-det trace series & exact Gaussian half-log-det multiplicity
    intro hρ_lt R d
    have hlogdet := log_det_one_add_nonhermitian_of_pd_factor A C_s hsp.1 hCs_herm
      c_L hc_pos hsp.2.1 ρ_symm hρ_lt hEs_row R
    have htens := (tensor_Id_det_and_log_det (1 + E_s) d).2
    exact ⟨hlogdet.1, hlogdet.2, htens⟩

/-- Right-invariance of the compact group Haar probability measure `M.haarProb`. -/
private lemma haarProb_isMulRightInvariant_p2 (M : PCMGroupRep) :
    M.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hleft : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have heq : ((fun x : M.G => h * x) ∘ (fun x : M.G => x * g)) =
        ((fun x : M.G => x * g) ∘ (fun x : M.G => h * x)) :=
      funext fun x => (mul_assoc h x g).symm
    rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) :=
    Measure.isFiniteMeasure_map M.haarProb (· * g)
  have hsmul := Measure.isMulLeftInvariant_eq_smul
    (Measure.map (· * g) M.haarProb) M.haarProb
  have huniv : (Measure.map (· * g) M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map (· * g) M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hsmul, hc, one_smul]

/-- **Frozen-Angle Right-Translated Exponential Haar Chart `y ↦ expMap y * g₀` (`v1.tex:982, 1091`):**
for EVERY eligible group model `M` with orthonormal tangent basis `T` and EVERY frozen anchor
`g₀ : M.G`, right-translating the local exponential chart via `ψg g := ψ (g * g₀⁻¹)` preserves
openness, continuity, ball-mapping, strict Jacobian positivity, EVEN Jacobian `J(-y) = J(y)`,
and the exact Haar pushforward density! -/
public theorem frozen_angle_right_haar_chart (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (ψ : M.G → (Fin M.dim → ℝ)) (expMap : (Fin M.dim → ℝ) → M.G)
      (c₀ : ℝ) (_ : 0 < c₀),
      Measurable ψ ∧ ContinuousOn ψ W₀ ∧ Continuous expMap ∧
      (∀ y, M.ρ (expMap y) = NormedSpace.exp (∑ a : Fin M.dim, (y a : ℂ) • T a)) ∧
      (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
        0 < (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) ∧
      (∀ y : Fin M.dim → ℝ,
        (dexpBasisMat T (∑ a : Fin M.dim, ((-y a) : ℂ) • T a) 1).det =
        (dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det) ∧
      (∀ g₀ : M.G,
        let Wg : Set M.G := (fun g => g * g₀) '' W₀
        let ψg : M.G → (Fin M.dim → ℝ) := fun g => ψ (g * g₀⁻¹)
        IsOpen Wg ∧ g₀ ∈ Wg ∧ ContinuousOn ψg Wg ∧
        (∀ g ∈ Wg, ψg g ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ ∧ expMap (ψg g) * g₀ = g) ∧
        (∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀, expMap y * g₀ ∈ Wg ∧ ψg (expMap y * g₀) = y) ∧
        Measure.map ψg (M.haarProb.restrict Wg) =
          (volume.restrict (Metric.ball (0 : Fin M.dim → ℝ) r₀)).withDensity
            (fun y => ENNReal.ofReal (c₀ *
              max 0 ((dexpBasisMat T (∑ a : Fin M.dim, (y a : ℂ) • T a) 1).det)))) := by
  obtain ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀,
    hψ_meas, hψ_cont, hexp_cont, _hψ1, _hexp0, hρ_exp, hmaps1, hmaps2, hleft_inv, hright_inv,
    hdet_pos, hmap_eq⟩ := exists_local_exp_haar_chart M T hskew horth hexp hspan hclosed
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_p2 M
  refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, ψ, expMap, c₀, hc₀, hψ_meas, hψ_cont, hexp_cont,
    hρ_exp, hdet_pos, ?_, ?_⟩
  · intro y
    have hX_mem : (∑ a : Fin M.dim, (y a : ℂ) • T a) ∈ Submodule.span ℝ (Set.range T) :=
      Submodule.sum_mem _ fun a _ => by
        have hsm : ((y a : ℝ) : ℂ) • T a = (y a : ℝ) • T a := rfl
        rw [hsm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hneg : (∑ a : Fin M.dim, ((-y a) : ℂ) • T a) = -(∑ a : Fin M.dim, (y a : ℂ) • T a) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => by simp [neg_smul]
    rw [hneg]
    exact dexpBasisMat_det_neg M T hskew _ hX_mem 1
  · intro g₀ Wg ψg
    have hWg_pre : Wg = (fun g => g * g₀⁻¹) ⁻¹' W₀ := by
      ext g; simp only [Wg, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨h, hh, rfl⟩; simpa using hh
      · intro hg; exact ⟨g * g₀⁻¹, hg, by simp⟩
    have hWg_open : IsOpen Wg := by
      rw [hWg_pre]; exact hW₀_open.preimage (continuous_id.mul continuous_const)
    have hg₀_in : g₀ ∈ Wg := ⟨1, h1_W₀, one_mul g₀⟩
    have hψg_cont : ContinuousOn ψg Wg :=
      hψ_cont.comp (continuous_id.mul continuous_const).continuousOn
        (fun g hg => by rwa [hWg_pre] at hg)
    have hlinv : ∀ g ∈ Wg, ψg g ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀ ∧ expMap (ψg g) * g₀ = g := by
      rintro g ⟨h, hh, rfl⟩
      dsimp only [ψg]; rw [mul_inv_cancel_right]
      exact ⟨hmaps1 hh, by rw [hleft_inv h hh]⟩
    have hrinv : ∀ y ∈ Metric.ball (0 : Fin M.dim → ℝ) r₀,
        expMap y * g₀ ∈ Wg ∧ ψg (expMap y * g₀) = y := by
      intro y hy
      refine ⟨⟨expMap y, hmaps2 hy, rfl⟩, ?_⟩
      dsimp only [ψg]; rw [mul_inv_cancel_right, hright_inv y hy]
    have hpush : Measure.map ψg (M.haarProb.restrict Wg) = Measure.map ψ (M.haarProb.restrict W₀) := by
      have hmul_meas : Measurable (fun g : M.G => g * g₀⁻¹) := (continuous_id.mul continuous_const).measurable
      have hmul_pres : MeasurePreserving (fun g : M.G => g * g₀⁻¹) M.haarProb M.haarProb :=
        MeasureTheory.measurePreserving_mul_right M.haarProb g₀⁻¹
      have hcomp : ψg = ψ ∘ (fun g : M.G => g * g₀⁻¹) := rfl
      rw [hcomp, ← Measure.map_map hψ_meas hmul_meas]
      congr 1
      have hres : Measure.map (fun g : M.G => g * g₀⁻¹) (M.haarProb.restrict Wg) =
          (Measure.map (fun g : M.G => g * g₀⁻¹) M.haarProb).restrict W₀ := by
        rw [hWg_pre]
        exact (Measure.restrict_map hmul_meas hW₀_open.measurableSet).symm
      rw [hres, hmul_pres.map_eq]
    rw [hpush, hmap_eq]
    exact ⟨hWg_open, hg₀_in, hψg_cont, hlinv, hrinv, rfl⟩

/-- **Exact Two-History Principal-Window Difference Estimate (`|Π′_u - Π_u| ≤ F_u |ΔA| F_u`):**
for ANY two histories `h₁, h₂` on the SAME hole set `H_hole`, SAME window radius `R_win ≥ 0`,
and ANY shift `u ≥ 0`, with `A₁ = A_ext(h₁)`, `A₂ = A_ext(h₂)`, `ΔA = A₂ - A₁`,
`Π₁_u = principalWindowInvMat (A₁ + u • 1) W`, `Π₂_u = principalWindowInvMat (A₂ + u • 1) W`,
and common Combes–Thomas envelope `F_u(y, z) = (2 / (c_L + u)) * exp(-α * dist(y, z))`:
1. Entrywise comparison with ZERO window-volume loss:
   `|Π₂_u y x - Π₁_u y x| ≤ ∑ a, ∑ b, F_u y a * |ΔA a b| * F_u b x`.
2. Weighted `ℓ¹` difference at rate `α / 2` (for any uniform row-sum bound `η` on `|ΔA|` at rate `α / 2`):
   `∑ y, |Π₂_u y x - Π₁_u y x| * exp((α / 2) * dist(y, x)) ≤ g_u ^ 2 * η`,
   where `g_u = (2 / (c_L + u)) * (2 / (1 - exp(-(α / 2)))) ^ 2`. -/
public theorem hole_window_history_diff_bound {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h₁ h₂ m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) (u : ℝ) (hu : 0 ≤ u) :
    let A₁ := holeExteriorMatrix fam h₁ m H_hole
    let A₂ := holeExteriorMatrix fam h₂ m H_hole
    let ΔA := A₂ - A₁
    let W := holeExtWindow m L H_hole R_win
    let Pi₁ := principalWindowInvMat (A₁ + u • 1) W
    let Pi₂ := principalWindowInvMat (A₂ + u • 1) W
    let α := holeCTRate fam
    let c_L := holePrecLowerConst L
    let F_u : {z // z ∈ holeExteriorSites m L H_hole} → {z // z ∈ holeExteriorSites m L H_hole} → ℝ :=
      fun y z => (2 / (c_L + u)) * Real.exp (-α * torusL1Dist (m * L) y.1 z.1)
    let g_u : ℝ := (2 / (c_L + u)) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2
    (∀ y x, |Pi₂ y x - Pi₁ y x| ≤ ∑ a, ∑ b, F_u y a * |ΔA a b| * F_u b x) ∧
    (∀ η : ℝ, (∀ b, ∑ a, |ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1) ≤ η) →
      ∀ x, ∑ y, |Pi₂ y x - Pi₁ y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤ g_u ^ 2 * η) := by
  intro A₁ A₂ ΔA W Pi₁ Pi₂ α c_L F_u g_u
  have hc_pos : 0 < c_L := holePrecLowerConst_pos hL
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hcu_pos : 0 < c_L + u := by linarith only [hc_pos, hu]
  have hF_nn : ∀ y z, 0 ≤ F_u y z := fun y z =>
    mul_nonneg (div_nonneg (by norm_num) hcu_pos.le) (Real.exp_pos _).le
  -- Uniform entrywise Combes–Thomas domination of BOTH window inverses by `F_u`
  have hwin_ct : ∀ (h : ℕ) (x : {z // z ∈ holeExteriorSites m L H_hole}),
      let A := holeExteriorMatrix fam h m H_hole
      let AW : Matrix (W x) (W x) ℝ := fun a b => (A + u • 1) a.1 b.1
      IsUnit AW.det ∧ AW * AW⁻¹ = 1 ∧ AW⁻¹ * AW = 1 ∧
      ∀ a b : W x, |AW⁻¹ a b| ≤ F_u a.1 b.1 := by
    intro h x A AW
    -- Identify `W x` with the hole exterior of `H_sub := univ \ (W x).image Subtype.val`
    let H_sub : Finset (TorusSite (m * L)) := Finset.univ \ (W x).image Subtype.val
    have hE_eq : holeExteriorSites m L H_sub = (W x).image Subtype.val := by
      ext z; simp [holeExteriorSites, H_sub]
    let eW : {z // z ∈ W x} ≃ {z // z ∈ holeExteriorSites m L H_sub} :=
      { toFun := fun a => ⟨a.1.1, by rw [hE_eq]; exact Finset.mem_image_of_mem _ a.2⟩
        invFun := fun b =>
          let hb : b.1 ∈ (W x).image Subtype.val := by rw [← hE_eq]; exact b.2
          let hx_mem : b.1 ∈ holeExteriorSites m L H_hole := by
            rcases Finset.mem_image.mp hb with ⟨c, _, hce⟩; rw [← hce]; exact c.2
          ⟨⟨b.1, hx_mem⟩, by
            rcases Finset.mem_image.mp hb with ⟨c, hc, hce⟩
            have : c = ⟨b.1, hx_mem⟩ := Subtype.ext hce
            rwa [← this]⟩
        left_inv := fun a => Subtype.ext (Subtype.ext rfl)
        right_inv := fun b => Subtype.ext rfl }
    have hsp_sub := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_sub
    let A_sub := holeExteriorMatrix fam h m H_sub
    have hAW_eq : ∀ a b : W x, AW a b = (A_sub + u • 1) (eW a) (eW b) := fun a b => by
      dsimp only [AW, A, A_sub]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hbase : holeExteriorMatrix fam h m H_hole a.1 b.1 =
          holeExteriorMatrix fam h m H_sub (eW a) (eW b) := rfl
      rw [hbase]
      congr 1
      have hiff : (a.1 = b.1) ↔ (eW a = eW b) := by
        constructor
        · intro h1; exact congrArg eW (Subtype.ext h1)
        · intro h1; exact congrArg Subtype.val (eW.injective h1)
      by_cases hab : a.1 = b.1
      · simp [hab, hiff.mp hab]
      · have hne : eW a ≠ eW b := fun h1 => hab (hiff.mpr h1)
        simp [hab, hne]
    have hpd_sub := pd_shift_invertible_and_bounds A_sub hsp_sub.1 c_L (holePrecUpperConst fam)
      u hc_pos hu hsp_sub.2.1 hsp_sub.2.2.1
    let P_inv : Matrix (W x) (W x) ℝ := fun a b => (A_sub + u • 1)⁻¹ (eW a) (eW b)
    have hmul_R : AW * P_inv = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      have hcongr : ∑ c : W x, AW a c * P_inv c b =
          ∑ c : W x, (A_sub + u • 1) (eW a) (eW c) * (A_sub + u • 1)⁻¹ (eW c) (eW b) :=
        Finset.sum_congr rfl fun c _ => by rw [hAW_eq a c]
      rw [hcongr, eW.sum_comp (fun c => (A_sub + u • 1) (eW a) c * (A_sub + u • 1)⁻¹ c (eW b)),
        ← Matrix.mul_apply, hpd_sub.2.1]
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : eW a ≠ eW b := fun heq => hab (eW.injective heq)
        simp [hab, hne]
    have hmul_L : P_inv * AW = 1 := by
      ext a b
      rw [Matrix.mul_apply]
      have hcongr : ∑ c : W x, P_inv a c * AW c b =
          ∑ c : W x, (A_sub + u • 1)⁻¹ (eW a) (eW c) * (A_sub + u • 1) (eW c) (eW b) :=
        Finset.sum_congr rfl fun c _ => by rw [hAW_eq c b]
      rw [hcongr, eW.sum_comp (fun c => (A_sub + u • 1)⁻¹ (eW a) c * (A_sub + u • 1) c (eW b)),
        ← Matrix.mul_apply, hpd_sub.2.2.1]
      simp only [Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : eW a ≠ eW b := fun heq => hab (eW.injective heq)
        simp [hab, hne]
    have hunit : IsUnit AW.det :=
      isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul_R, Matrix.det_one]))
    have hinv_eq : AW⁻¹ = P_inv := by
      calc AW⁻¹ = AW⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = AW⁻¹ * (AW * P_inv) := by rw [hmul_R]
        _ = (AW⁻¹ * AW) * P_inv := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * P_inv := by rw [Matrix.nonsing_inv_mul AW hunit]
        _ = P_inv := Matrix.one_mul _
    have hct_sub := hole_exterior_combes_thomas_decay hL fam hL_hist h m H_sub u hu
    refine ⟨hunit, by rw [hinv_eq]; exact hmul_R, by rw [hinv_eq]; exact hmul_L, fun a b => ?_⟩
    rw [hinv_eq]
    exact hct_sub (eW a) (eW b)
  -- 1. Entrywise comparison `|Pi₂ y x - Pi₁ y x| ≤ ∑ a, ∑ b, F_u y a * |ΔA a b| * F_u b x`
  have hentry : ∀ y x, |Pi₂ y x - Pi₁ y x| ≤ ∑ a, ∑ b, F_u y a * |ΔA a b| * F_u b x := by
    intro y x
    have hx_in : x ∈ W x := by
      dsimp only [W, holeExtWindow]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusL1Dist_self]
      exact hR
    by_cases hy_in : y ∈ W x
    · have h1 := hwin_ct h₁ x
      have h2 := hwin_ct h₂ x
      let AW₁ : Matrix (W x) (W x) ℝ := fun a b => (A₁ + u • 1) a.1 b.1
      let AW₂ : Matrix (W x) (W x) ℝ := fun a b => (A₂ + u • 1) a.1 b.1
      have hPi1_val : Pi₁ y x = AW₁⁻¹ ⟨y, hy_in⟩ ⟨x, hx_in⟩ := by
        dsimp only [Pi₁, principalWindowInvMat]
        rw [dite_eq_left hy_in, dite_eq_left hx_in]; rfl
      have hPi2_val : Pi₂ y x = AW₂⁻¹ ⟨y, hy_in⟩ ⟨x, hx_in⟩ := by
        dsimp only [Pi₂, principalWindowInvMat]
        rw [dite_eq_left hy_in, dite_eq_left hx_in]; rfl
      have hres : AW₂⁻¹ - AW₁⁻¹ = -(AW₁⁻¹ * (AW₂ - AW₁) * AW₂⁻¹) := by
        calc AW₂⁻¹ - AW₁⁻¹
            = AW₁⁻¹ * AW₁ * AW₂⁻¹ - AW₁⁻¹ * AW₂ * AW₂⁻¹ := by
              rw [h1.2.2.1, Matrix.one_mul, Matrix.mul_assoc AW₁⁻¹ AW₂ AW₂⁻¹, h2.2.1, Matrix.mul_one]
          _ = AW₁⁻¹ * (AW₁ - AW₂) * AW₂⁻¹ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
          _ = -(AW₁⁻¹ * (AW₂ - AW₁) * AW₂⁻¹) := by
              rw [show AW₁ - AW₂ = -(AW₂ - AW₁) by abel, Matrix.mul_neg, Matrix.neg_mul]
      have hdiff_eq : AW₂⁻¹ ⟨y, hy_in⟩ ⟨x, hx_in⟩ - AW₁⁻¹ ⟨y, hy_in⟩ ⟨x, hx_in⟩ =
          -(∑ a : W x, ∑ b : W x, AW₁⁻¹ ⟨y, hy_in⟩ a * ΔA a.1 b.1 * AW₂⁻¹ b ⟨x, hx_in⟩) := by
        have hpt := congrFun (congrFun hres ⟨y, hy_in⟩) ⟨x, hx_in⟩
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply] at hpt
        rw [hpt]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hΔ : AW₂ a b - AW₁ a b = ΔA a.1 b.1 := by
          dsimp only [AW₁, AW₂, ΔA]
          simp only [Matrix.sub_apply, Matrix.add_apply]; ring
        rw [hΔ]
      rw [hPi2_val, hPi1_val, hdiff_eq, abs_neg]
      have hsub_W : |∑ a : W x, ∑ b : W x, AW₁⁻¹ ⟨y, hy_in⟩ a * ΔA a.1 b.1 * AW₂⁻¹ b ⟨x, hx_in⟩| ≤
          ∑ a : W x, ∑ b : W x, F_u y a.1 * |ΔA a.1 b.1| * F_u b.1 x := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (h1.2.2.2 ⟨y, hy_in⟩ a) (abs_nonneg _))
          (h2.2.2.2 b ⟨x, hx_in⟩) (abs_nonneg _) (mul_nonneg (hF_nn y a.1) (abs_nonneg _))
      refine hsub_W.trans ?_
      rw [Finset.sum_coe_sort (W x) (fun a => ∑ b : W x, F_u y a * |ΔA a b.1| * F_u b.1 x)]
      have hstepA : ∑ a ∈ W x, ∑ b : W x, F_u y a * |ΔA a b.1| * F_u b.1 x ≤
          ∑ a ∈ W x, ∑ b, F_u y a * |ΔA a b| * F_u b x := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_coe_sort (W x) (fun b => F_u y a * |ΔA a b| * F_u b x)]
        exact Finset.sum_le_univ_sum_of_nonneg fun b =>
          mul_nonneg (mul_nonneg (hF_nn y a) (abs_nonneg _)) (hF_nn b x)
      exact hstepA.trans (Finset.sum_le_univ_sum_of_nonneg fun a =>
        Finset.sum_nonneg fun b _ => mul_nonneg (mul_nonneg (hF_nn y a) (abs_nonneg _)) (hF_nn b x))
    · have hPi1_0 : Pi₁ y x = 0 := by dsimp only [Pi₁, principalWindowInvMat]; rw [dite_eq_right hy_in]
      have hPi2_0 : Pi₂ y x = 0 := by dsimp only [Pi₂, principalWindowInvMat]; rw [dite_eq_right hy_in]
      rw [hPi2_0, hPi1_0, sub_self, abs_zero]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hF_nn y a) (abs_nonneg _)) (hF_nn b x)
  -- 2. Weighted `ℓ¹` matrix-product bound at rate `α / 2`
  refine ⟨hentry, fun η hη x => ?_⟩
  have hF_col : ∀ z, ∑ y, F_u y z * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 z.1) ≤ g_u := by
    intro z
    let β : ℝ := α / 2
    have hβ_pos : 0 < β := half_pos hα_pos
    have hrew : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          F_u y z * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 z.1) =
        (2 / (c_L + u)) *
          ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
            Real.exp (-β * torusL1Dist (m * L) z.1 y.1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [F_u, β]; rw [mul_assoc, ← Real.exp_add, torusL1Dist_symm (m * L) y.1 z.1]
      congr 2; ring
    rw [hrew]
    -- Same 2D geometric sum bound `≤ (2 / (1 - exp(-β)))^2`
    have h1d : ∀ a : ZMod (m * L),
        ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤ 2 / (1 - Real.exp (-β)) := by
      intro a
      have hlt1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
      have hden_pos : 0 < 1 - Real.exp (-β) := by linarith only [hlt1]
      have hsplit : ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤
          (∑ b : ZMod (m * L), Real.exp (-β * ((b - a).val : ℝ))) +
          (∑ b : ZMod (m * L), Real.exp (-β * ((a - b).val : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        unfold zmodDist
        rcases le_total (a - b).val (b - a).val with hle | hle
        · rw [min_eq_left hle]; linarith only [Real.exp_pos (-β * ((b - a).val : ℝ))]
        · rw [min_eq_right hle]; linarith only [Real.exp_pos (-β * ((a - b).val : ℝ))]
      have hgeom : ∀ (f : ZMod (m * L) → ZMod (m * L)), Function.Bijective f →
          ∑ b : ZMod (m * L), Real.exp (-β * ((f b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β)) := by
        intro f hf
        let eF := Equiv.ofBijective f hf
        change ∑ b : ZMod (m * L), Real.exp (-β * ((eF b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β))
        rw [eF.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
        have heqv : ∑ c : ZMod (m * L), Real.exp (-β * (c.val : ℝ)) =
            ∑ k ∈ Finset.range (m * L), Real.exp (-β) ^ k := by
          rw [← Fin.sum_univ_eq_sum_range]
          let ez : Fin (m * L) ≃ ZMod (m * L) :=
            { toFun := fun k => (k.1 : ZMod (m * L))
              invFun := fun c => ⟨c.val, c.val_lt⟩
              left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
              right_inv := fun c => ZMod.natCast_zmod_val c }
          rw [← ez.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hval : (ez k).val = k.1 := ZMod.val_natCast_of_lt k.isLt
          rw [hval, ← Real.exp_nat_mul]; congr 1; ring
        rw [heqv, geom_sum_eq hlt1.ne]
        have hpow_nn : 0 ≤ Real.exp (-β) ^ (m * L) := pow_nonneg (Real.exp_pos _).le _
        have hnum : (Real.exp (-β) ^ (m * L) - 1) / (Real.exp (-β) - 1) =
            (1 - Real.exp (-β) ^ (m * L)) / (1 - Real.exp (-β)) := by
          field_simp [hden_pos.ne', (sub_ne_zero.mpr hlt1.ne)]; ring
        rw [hnum]
        exact div_le_div_of_nonneg_right (by linarith only [hpow_nn]) hden_pos.le
      have h1 := hgeom (fun b => b - a) ⟨fun u v h => by linear_combination h, fun c => ⟨c + a, by ring⟩⟩
      have h2 := hgeom (fun b => a - b) ⟨fun u v h => by linear_combination -h, fun c => ⟨a - c, by ring⟩⟩
      have hadd2 : 1 / (1 - Real.exp (-β)) + 1 / (1 - Real.exp (-β)) = 2 / (1 - Real.exp (-β)) := by ring
      linarith only [hsplit, h1, h2, hadd2]
    have h2d : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        Real.exp (-β * torusL1Dist (m * L) z.1 y.1) ≤ (2 / (1 - Real.exp (-β))) ^ 2 := by
      rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
        (fun y => Real.exp (-β * torusL1Dist (m * L) z.1 y))]
      refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)).trans ?_
      rw [Fintype.sum_prod_type]
      have hfact : ∀ y1 : ZMod (m * L),
          ∑ y2 : ZMod (m * L), Real.exp (-β * torusL1Dist (m * L) z.1 (y1, y2)) =
          Real.exp (-β * (zmodDist (m * L) z.1.1 y1 : ℝ)) *
            ∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) z.1.2 y2 : ℝ)) := fun y1 => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
        unfold torusL1Dist; rw [← Real.exp_add]; congr 1; ring
      simp_rw [hfact, ← Finset.sum_mul]
      have hnn : 0 ≤ 2 / (1 - Real.exp (-β)) := by
        have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
        exact div_nonneg (by norm_num) (by linarith only [this])
      calc (∑ y1 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) z.1.1 y1 : ℝ))) *
            (∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) z.1.2 y2 : ℝ)))
          ≤ (2 / (1 - Real.exp (-β))) * (2 / (1 - Real.exp (-β))) :=
            mul_le_mul (h1d z.1.1) (h1d z.1.2)
              (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hnn
        _ = (2 / (1 - Real.exp (-β))) ^ 2 := (sq _).symm
    exact mul_le_mul_of_nonneg_left h2d (div_nonneg (by norm_num) hcu_pos.le)
  have hg_nn : 0 ≤ g_u := mul_nonneg (div_nonneg (by norm_num) hcu_pos.le) (sq_nonneg _)
  have hη_nn : 0 ≤ η := (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hη x)
  calc ∑ y, |Pi₂ y x - Pi₁ y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
      ≤ ∑ y, (∑ a, ∑ b, F_u y a * |ΔA a b| * F_u b x) *
          Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hentry y x) (Real.exp_pos _).le
    _ ≤ ∑ y, ∑ a, ∑ b,
          (F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
          (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) *
          (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun b _ => ?_
        have htri1 := torusL1Dist_triangle (m * L) y.1 a.1 x.1
        have htri2 := torusL1Dist_triangle (m * L) a.1 b.1 x.1
        have hexp_tri : Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤
            Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1) *
            Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1) *
            Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith only [hα_pos, htri1, htri2])
        have hcoeff_nn : 0 ≤ F_u y a * |ΔA a b| * F_u b x :=
          mul_nonneg (mul_nonneg (hF_nn y a) (abs_nonneg _)) (hF_nn b x)
        calc F_u y a * |ΔA a b| * F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
            ≤ F_u y a * |ΔA a b| * F_u b x *
                (Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1) *
                 Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1) *
                 Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
              mul_le_mul_of_nonneg_left hexp_tri hcoeff_nn
          _ = (F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
              (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) *
              (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by ring
    _ = ∑ b, (∑ a, (∑ y, F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
          (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1))) *
          (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
        rw [Finset.sum_comm]
        calc ∑ a, ∑ y, ∑ b, (F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
                (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) *
                (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1))
            = ∑ a, ∑ b, ∑ y, (F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
                (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) *
                (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ b, ∑ a, ∑ y, (F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
                (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) *
                (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ ∑ b, (g_u * η) * (F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ?_
          (mul_nonneg (hF_nn b x) (Real.exp_pos _).le)
        calc ∑ a, (∑ y, F_u y a * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 a.1)) *
              (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1))
            ≤ ∑ a, g_u * (|ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1)) :=
              Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hF_col a)
                (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
          _ = g_u * ∑ a, |ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ g_u * η := mul_le_mul_of_nonneg_left (hη b) hg_nn
    _ = (g_u * η) * ∑ b, F_u b x * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (g_u * η) * g_u := mul_le_mul_of_nonneg_left (hF_col x) (mul_nonneg hg_nn hη_nn)
    _ = g_u ^ 2 * η := by ring

/-! ### 6. Simultaneous `n`-Failure Signed-Witness Tail `(5.27)` & Exact 2nd-Order Protected Weight -/

/-- **Simultaneous `n`-Failure Gaussian Tail Bound via Signed Witnesses (`[SharpO4 (5.27)]`):**
suppose `n ≥ 1` failures each force `|z_i| ≥ T` (`T ≥ 0`) on a stencil `S r : Finset (Fin N)`
of size `≤ s` (`s ≥ 1`), and each coordinate `i : Fin N` lies in at most `ν` (`ν ≥ 1`) stencils.
Summing one signed witness per failure gives `w` with `‖w‖₂² ≤ ν * n` and `w · z ≥ n * T`,
yielding with NO independence or disjoint-stencil assumption:
1. `P(∀ r, ∃ i ∈ S r, T ≤ |z i|) ≤ 2 * (2 s)^n * exp(-n T² / (2 c_min⁻¹ ν))`, and
2. Whenever `log (4 s) ≤ T² / (4 c_min⁻¹ ν)`:
   `P(∀ r, ∃ i ∈ S r, T ≤ |z i|) ≤ exp(-n T² / (4 c_min⁻¹ ν))`! -/
public theorem centeredGaussProb_simultaneous_failure_tail {N : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hCov : Q * Cov = 1)
    {n s ν : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) (hν : 1 ≤ ν)
    (S : Fin n → Finset (Fin N))
    (hS_card : ∀ r : Fin n, (S r).card ≤ s)
    (hoverlap : ∀ i : Fin N, (Finset.univ.filter (fun r : Fin n => i ∈ S r)).card ≤ ν)
    (T : ℝ) (hT : 0 ≤ T) :
    let E_fail : Set (Fin N → ℝ) := {z | ∀ r : Fin n, ∃ i ∈ S r, T ≤ |z i|}
    ((centeredGaussProb Q) E_fail).toReal ≤
      2 * (2 * (s : ℝ)) ^ n * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) ∧
    (Real.log (4 * (s : ℝ)) ≤ T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ)) →
      ((centeredGaussProb Q) E_fail).toReal ≤
        Real.exp (-(n : ℝ) * T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ)))) := by
  intro E_fail
  have : IsProbabilityMeasure (centeredGaussProb Q) := centeredGaussProb_isProb Q hQ c_min hc_pos hlo
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast (by omega : 0 < ν)
  -- Finite index set of signed witness tuples `(idx, sgn)` with `idx r ∈ S r`, `sgn r : Bool`
  let Wit := (∀ r : Fin n, {i : Fin N // i ∈ S r}) × (Fin n → Bool)
  let sgnVal : Bool → ℝ := fun b => if b then 1 else -1
  let witVec : Wit → (Fin N → ℝ) := fun p i =>
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i), sgnVal (p.2 r)
  have hwit_dot : ∀ (p : Wit) (z : Fin N → ℝ),
      dotProduct (witVec p) z = ∑ r : Fin n, sgnVal (p.2 r) * z (p.1 r).1 := fun p z => by
    unfold dotProduct witVec
    calc ∑ i : Fin N, (∑ r ∈ Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i), sgnVal (p.2 r)) * z i
        = ∑ i : Fin N, ∑ r : Fin n, if (p.1 r).1 = i then sgnVal (p.2 r) * z i else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ r : Fin n, ∑ i : Fin N, if (p.1 r).1 = i then sgnVal (p.2 r) * z i else 0 := Finset.sum_comm
      _ = ∑ r : Fin n, sgnVal (p.2 r) * z (p.1 r).1 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_eq_single (p.1 r).1]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
  -- Squared `ℓ²` norm bound `∑ i, (witVec p i)^2 ≤ ν * n`
  have hwit_norm : ∀ p : Wit, ∑ i : Fin N, (witVec p i) ^ 2 ≤ (ν : ℝ) * (n : ℝ) := by
    intro p
    have hpt : ∀ i : Fin N, (witVec p i) ^ 2 ≤
        (ν : ℝ) * ((Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i)).card : ℝ) := by
      intro i
      let Fi := Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i)
      have habs : |witVec p i| ≤ (Fi.card : ℝ) := by
        dsimp only [witVec, Fi]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∑ r ∈ Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i), |sgnVal (p.2 r)| ≤
            ∑ _r ∈ Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ => by dsimp only [sgnVal]; split_ifs <;> norm_num
        simpa using h1
      have hcard_le : (Fi.card : ℝ) ≤ (ν : ℝ) := by
        have hsub : Fi ⊆ Finset.univ.filter (fun r : Fin n => i ∈ S r) := by
          intro r hr
          simp only [Fi, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          rw [← hr]; exact (p.1 r).2
        exact_mod_cast (Finset.card_le_card hsub).trans (hoverlap i)
      have hsq : (witVec p i) ^ 2 ≤ (Fi.card : ℝ) ^ 2 := by
        rw [← sq_abs (witVec p i)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hnn : (0 : ℝ) ≤ (Fi.card : ℝ) := Nat.cast_nonneg _
      nlinarith only [hsq, hcard_le, hnn]
    calc ∑ i : Fin N, (witVec p i) ^ 2
        ≤ ∑ i : Fin N, (ν : ℝ) * ((Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i)).card : ℝ) :=
          Finset.sum_le_sum fun i _ => hpt i
      _ = (ν : ℝ) * ∑ i : Fin N, ((Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i)).card : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ = (ν : ℝ) * (n : ℝ) := by
          congr 1
          have hsum_card : ∑ i : Fin N, (Finset.univ.filter (fun r : Fin n => (p.1 r).1 = i)).card = n := by
            have h1 := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
              (t := (Finset.univ : Finset (Fin N))) (g := fun r => (p.1 r).1)
            simpa using h1
          exact_mod_cast hsum_card
  -- Cover `E_fail ⊆ ⋃ p : Wit, {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|}`
  have hcover : E_fail ⊆ ⋃ p : Wit, {z : Fin N → ℝ | (n : ℝ) * T ≤ |dotProduct (witVec p) z|} := by
    intro z hz
    have hchoose : ∀ r : Fin n, ∃ (i : {i : Fin N // i ∈ S r}) (b : Bool), T ≤ sgnVal b * z i.1 := by
      intro r
      rcases hz r with ⟨i, hi, hTi⟩
      rcases le_or_gt 0 (z i) with hge | hlt
      · refine ⟨⟨i, hi⟩, true, ?_⟩
        rw [abs_of_nonneg hge] at hTi; simp [sgnVal, hTi]
      · refine ⟨⟨i, hi⟩, false, ?_⟩
        rw [abs_of_neg hlt] at hTi; simp [sgnVal]; linarith only [hTi]
    choose idx sgn hge using hchoose
    refine Set.mem_iUnion.mpr ⟨(idx, sgn), ?_⟩
    change (n : ℝ) * T ≤ |dotProduct (witVec (idx, sgn)) z|
    rw [hwit_dot]
    have hsum_ge : (n : ℝ) * T ≤ ∑ r : Fin n, sgnVal (sgn r) * z (idx r).1 := by
      calc (n : ℝ) * T = ∑ _r : Fin n, T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ r : Fin n, sgnVal (sgn r) * z (idx r).1 := Finset.sum_le_sum fun r _ => hge r
    exact hsum_ge.trans (le_abs_self _)
  -- Tail bound for EACH single witness `p : Wit`
  have hone_wit : ∀ p : Wit,
      ((centeredGaussProb Q) {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|}).toReal ≤
        2 * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) := by
    intro p
    obtain ⟨σsq, hσ_eq, hσ_le, hLaw⟩ :=
      centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_pos hlo hCov (witVec p)
    by_cases hσ0 : dotProduct (witVec p) (Cov *ᵥ witVec p) = 0
    · by_cases hT0 : T = 0
      · subst hT0; simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
        have hle1 : ((centeredGaussProb Q) {z : Fin N → ℝ | (0 : ℝ) ≤ |dotProduct (witVec p) z|}).toReal ≤ 1 := by
          have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := centeredGaussProb Q)
            (s := {z : Fin N → ℝ | (0 : ℝ) ≤ |dotProduct (witVec p) z|}))
          rwa [ENNReal.toReal_one] at h1
        linarith only [hle1]
      · have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
        have hσsq0 : σsq = 0 := NNReal.eq (by rw [hσ_eq, hσ0]; rfl)
        rw [hσsq0, gaussianReal_zero_var] at hLaw
        have hmeas_set : MeasurableSet {x : ℝ | (n : ℝ) * T ≤ |x|} :=
          isClosed_le continuous_const continuous_abs |>.measurableSet
        have hpre : {z : Fin N → ℝ | (n : ℝ) * T ≤ |dotProduct (witVec p) z|} =
            (fun z => ∑ i : Fin N, witVec p i * z i) ⁻¹' {x : ℝ | (n : ℝ) * T ≤ |x|} := rfl
        have hf_meas : Measurable (fun z : Fin N → ℝ => ∑ i : Fin N, witVec p i * z i) :=
          (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)).measurable
        have hzero : (centeredGaussProb Q) {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|} = 0 := by
          rw [hpre, ← Measure.map_apply hf_meas hmeas_set, hLaw.map_eq, Measure.dirac_apply' _ hmeas_set]
          have hnot_mem : (0 : ℝ) ∉ {x : ℝ | (n : ℝ) * T ≤ |x|} := by
            intro h
            have h' : (n : ℝ) * T ≤ |(0 : ℝ)| := h
            rw [abs_zero] at h'
            linarith only [h', mul_pos hn_pos hT_pos]
          exact Set.indicator_of_notMem hnot_mem _
        rw [hzero, ENNReal.toReal_zero]; positivity
    · have hσ_pos : 0 < dotProduct (witVec p) (Cov *ᵥ witVec p) :=
        lt_of_le_of_ne (by rw [← hσ_eq]; exact σsq.coe_nonneg) (Ne.symm hσ0)
      have htail := centeredGaussProb_linear_tail_prob Q Cov hQ c_min hc_pos hlo hCov (witVec p)
        ((n : ℝ) * T) (mul_nonneg hn_pos.le hT) hσ_pos
      refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
      have hσ_ub : dotProduct (witVec p) (Cov *ᵥ witVec p) ≤ c_min⁻¹ * ((ν : ℝ) * (n : ℝ)) := by
        rw [← hσ_eq]
        exact hσ_le.trans (mul_le_mul_of_nonneg_left (hwit_norm p) (inv_nonneg.mpr hc_pos.le))
      have hdiv_ge : (n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)) ≤
          ((n : ℝ) * T) ^ 2 / (2 * dotProduct (witVec p) (Cov *ᵥ witVec p)) := by
        have hrew : (n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)) =
            ((n : ℝ) * T) ^ 2 / (2 * (c_min⁻¹ * ((ν : ℝ) * (n : ℝ)))) := by
          field_simp [hn_pos.ne', hc_pos.ne', hν_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hσ_ub (by norm_num))
      have hneg1 : -(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)) =
          -((n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) := by ring
      have hneg2 : -((n : ℝ) * T) ^ 2 / (2 * dotProduct (witVec p) (Cov *ᵥ witVec p)) =
          -(((n : ℝ) * T) ^ 2 / (2 * dotProduct (witVec p) (Cov *ᵥ witVec p))) := by ring
      linarith only [hdiv_ge, hneg1, hneg2]
  -- Cardinality `Fintype.card Wit ≤ (2 * s) ^ n`
  have hcard_wit : (Fintype.card Wit : ℝ) ≤ (2 * (s : ℝ)) ^ n := by
    have hnat : Fintype.card Wit ≤ (2 * s) ^ n := by
      dsimp only [Wit]
      rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc (∏ r : Fin n, Fintype.card {i : Fin N // i ∈ S r}) * 2 ^ n
          ≤ (∏ _r : Fin n, s) * 2 ^ n := by
            refine Nat.mul_le_mul_right _ (Finset.prod_le_prod fun r _ => ?_)
            simpa only [Fintype.card_coe] using hS_card r
        _ = s ^ n * 2 ^ n := by simp
        _ = (2 * s) ^ n := by rw [Nat.mul_comm, ← Nat.mul_pow]
    exact_mod_cast hnat
  -- Union bound over `Wit`
  have hmain : ((centeredGaussProb Q) E_fail).toReal ≤
      2 * (2 * (s : ℝ)) ^ n * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) := by
    have h1 : (centeredGaussProb Q) E_fail ≤
        ∑ p : Wit, (centeredGaussProb Q) {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|} :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    have h2 : ((centeredGaussProb Q) E_fail).toReal ≤
        ∑ p : Wit, ((centeredGaussProb Q) {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|}).toReal := by
      rw [← ENNReal.toReal_sum (fun p _ => measure_ne_top _ _)]
      exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun p _ => measure_ne_top _ _) h1
    refine h2.trans ?_
    calc ∑ p : Wit, ((centeredGaussProb Q) {z | (n : ℝ) * T ≤ |dotProduct (witVec p) z|}).toReal
        ≤ ∑ _p : Wit, 2 * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) :=
          Finset.sum_le_sum fun p _ => hone_wit p
      _ = (Fintype.card Wit : ℝ) * (2 * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * (s : ℝ)) ^ n * (2 * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard_wit (by positivity)
      _ = 2 * (2 * (s : ℝ)) ^ n * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) := by ring
  refine ⟨hmain, fun hlog => ?_⟩
  refine hmain.trans ?_
  have h2_le : (2 : ℝ) * (2 * (s : ℝ)) ^ n ≤ (4 * (s : ℝ)) ^ n := by
    have h4s : (4 * (s : ℝ)) ^ n = 2 ^ n * (2 * (s : ℝ)) ^ n := by rw [← mul_pow]; congr 1; ring
    rw [h4s]
    have h2n : (2 : ℝ) ≤ (2 : ℝ) ^ n := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
      simpa using this
    exact mul_le_mul_of_nonneg_right h2n (by positivity)
  have hpow_exp : (4 * (s : ℝ)) ^ n ≤ Real.exp ((n : ℝ) * T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ))) := by
    have h4s_pos : 0 < 4 * (s : ℝ) := by positivity
    rw [show (4 * (s : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (4 * (s : ℝ))) by
      rw [Real.exp_nat_mul, Real.exp_log h4s_pos]]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left hlog hn_pos.le
    have h2 : (n : ℝ) * (T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ))) = (n : ℝ) * T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ)) := by ring
    linarith only [h1, h2]
  calc 2 * (2 * (s : ℝ)) ^ n * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ)))
      ≤ (4 * (s : ℝ)) ^ n * Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) :=
        mul_le_mul_of_nonneg_right h2_le (Real.exp_pos _).le
    _ ≤ Real.exp ((n : ℝ) * T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ))) *
          Real.exp (-(n : ℝ) * T ^ 2 / (2 * c_min⁻¹ * (ν : ℝ))) :=
        mul_le_mul_of_nonneg_right hpow_exp (Real.exp_pos _).le
    _ = Real.exp (-(n : ℝ) * T ^ 2 / (4 * c_min⁻¹ * (ν : ℝ))) := by
        rw [← Real.exp_add]; congr 1; ring

/-- Exact 2nd-order constant-shift protected Gaussian derivative weight on a joint read set `R`:
`s_u(z) * s_v(z) - uᵀ CovR⁻¹ v` (subtracting the exact cross-derivative `∂_{v_prot} s_u = uᵀ CovR⁻¹ v`!). -/
noncomputable def protectedReadSecondScore {N : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ)
    (R : Finset (Fin N)) (u v : R → ℝ) (z : Fin N → ℝ) : ℝ :=
  protectedReadScore Cov R u z * protectedReadScore Cov R v z -
    dotProduct u ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v)

/-- **Exact 2nd-Order Protected Read-Set Gaussian IBP & Dimension-Free `L⁴` Bound:**
for ANY read set `R : Finset (Fin N)` and ANY two shift directions `u, v : R → ℝ` on `R`:
1. `protectedReadSecondScore Cov R u v` is measurable, `L⁴`-integrable under `centeredGaussProb Q`,
   and obeys the dimension-free bound
   `(∫ (protectedReadSecondScore Cov R u v z)^4 dγ_Q)^{1/4} ≤ 6 * C_max * ‖u‖₂ * ‖v‖₂`.
2. For any `C²` test `F` with partial derivatives `dF` and mixed partial derivatives `d2F`
   satisfying boundary vanishing and integrability along `v_u = v_prot(u)` and `v_v = v_prot(v)`:
   `∫ (∑ i, ∑ j, v_u i * v_v j * d2F i j z) dγ_Q = ∫ protectedReadSecondScore Cov R u v z * F z dγ_Q`! -/
public theorem centeredGaussProb_protected_second_order_ibp {N : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.IsHermitian) (c_min C_max : ℝ) (hc_pos : 0 < c_min) (hC_pos : 0 < C_max)
    (hlo : ∀ w : Fin N → ℝ, c_min * (∑ i : Fin N, w i ^ 2) ≤ dotProduct w (Q *ᵥ w))
    (hhi : ∀ w : Fin N → ℝ, dotProduct w (Q *ᵥ w) ≤ C_max * (∑ i : Fin N, w i ^ 2))
    (hCov : Q * Cov = 1) (R : Finset (Fin N)) (u v : R → ℝ) :
    let v_u := protectedReadTransportField Cov R u
    let v_v := protectedReadTransportField Cov R v
    let s2 := protectedReadSecondScore Cov R u v
    Measurable s2 ∧
    Integrable (fun z : Fin N → ℝ => (s2 z) ^ 4) (centeredGaussProb Q) ∧
    (∫ z : Fin N → ℝ, (s2 z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤
      6 * C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2) ∧
    (∀ (F : (Fin N → ℝ) → ℝ) (dF : Fin N → (Fin N → ℝ) → ℝ)
      (d2F : Fin N → Fin N → (Fin N → ℝ) → ℝ),
      (∀ (i : Fin N) (z : Fin N → ℝ),
        HasDerivAt (fun t : ℝ => F (Function.update z i t)) (dF i z) (z i)) →
      (∀ (i j : Fin N) (z : Fin N → ℝ),
        HasDerivAt (fun t : ℝ => dF j (Function.update z i t)) (d2F i j z) (z i)) →
      (∀ (i : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_u i * (∑ j : Fin N, v_v j * dF j (Function.update z i t)) *
          gaussDensity Q (Function.update z i t)) atTop (𝓝 0)) →
      (∀ (i : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_u i * (∑ j : Fin N, v_v j * dF j (Function.update z i t)) *
          gaussDensity Q (Function.update z i t)) atBot (𝓝 0)) →
      (∀ i : Fin N, Integrable (fun z => v_u i * (∑ j : Fin N, v_v j * d2F i j z) * gaussDensity Q z)) →
      (∀ i : Fin N, Integrable (fun z => (Q *ᵥ z) i * v_u i *
        (∑ j : Fin N, v_v j * dF j z) * gaussDensity Q z)) →
      (∀ (j : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_v j * (protectedReadScore Cov R u (Function.update z j t) *
          F (Function.update z j t)) * gaussDensity Q (Function.update z j t)) atTop (𝓝 0)) →
      (∀ (j : Fin N) (z : Fin N → ℝ),
        Tendsto (fun t : ℝ => v_v j * (protectedReadScore Cov R u (Function.update z j t) *
          F (Function.update z j t)) * gaussDensity Q (Function.update z j t)) atBot (𝓝 0)) →
      (∀ j : Fin N, Integrable (fun z => v_v j *
        (protectedReadScoreWeight Cov R u j * F z + protectedReadScore Cov R u z * dF j z) *
          gaussDensity Q z)) →
      (∀ j : Fin N, Integrable (fun z => (Q *ᵥ z) j * v_v j *
        (protectedReadScore Cov R u z * F z) * gaussDensity Q z)) →
      Integrable (fun z => protectedReadScore Cov R u z * (∑ j : Fin N, v_v j * dF j z))
        (centeredGaussProb Q) →
      Integrable (fun z => dotProduct u ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v) * F z)
        (centeredGaussProb Q) →
      Integrable (fun z => protectedReadScore Cov R u z * protectedReadScore Cov R v z * F z)
        (centeredGaussProb Q) →
      ∫ z : Fin N → ℝ, (∑ i : Fin N, ∑ j : Fin N, v_u i * v_v j * d2F i j z) ∂(centeredGaussProb Q) =
        ∫ z : Fin N → ℝ, (s2 z * F z) ∂(centeredGaussProb Q)) := by
  intro v_u v_v s2
  have : IsProbabilityMeasure (centeredGaussProb Q) := centeredGaussProb_isProb Q hQ c_min hc_pos hlo
  have h1 := centeredGaussProb_protected_read_set_ibp Q Cov hQ c_min C_max hc_pos hC_pos hlo hhi hCov R u
  have h2 := centeredGaussProb_protected_read_set_ibp Q Cov hQ c_min C_max hc_pos hC_pos hlo hhi hCov R v
  have hpair := centeredGaussProb_protected_score_pair_L4 Q Cov hQ c_min C_max hc_pos hC_pos hlo hhi hCov R R u v
  let c_uv : ℝ := dotProduct u ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v)
  have hpd := pd_shift_invertible_and_bounds Q hQ c_min C_max 0 hc_pos le_rfl hlo hhi
  simp only [zero_smul, add_zero] at hpd
  have hCov_eq_inv : Cov = Q⁻¹ := by
    calc Cov = 1 * Cov := (Matrix.one_mul Cov).symm
      _ = (Q⁻¹ * Q) * Cov := by rw [hpd.2.2.1]
      _ = Q⁻¹ * (Q * Cov) := Matrix.mul_assoc _ _ _
      _ = Q⁻¹ := by rw [hCov, Matrix.mul_one]
  have hmarg := marginal_cov_lower_bound Q hQ c_min C_max hc_pos hC_pos hlo hhi R
  have hc_uv_le : |c_uv| ≤ C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2) := by
    have hcs : |c_uv| ≤ Real.sqrt (∑ i : R, u i ^ 2) *
        Real.sqrt (∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v) i ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v)
      have hsq' := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq'
      exact hsq'
    have hnorm : Real.sqrt (∑ i : R, ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ v) i ^ 2) ≤
        C_max * Real.sqrt (∑ i : R, v i ^ 2) := by
      have hEq : marginalCovSubmatrix Cov R = fun i j : R => Q⁻¹ i.1 j.1 := by
        ext i j; simp [marginalCovSubmatrix, hCov_eq_inv]
      rw [hEq]; exact hmarg.2.2.2 v
    calc |c_uv| ≤ Real.sqrt (∑ i : R, u i ^ 2) * (C_max * Real.sqrt (∑ i : R, v i ^ 2)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
      _ = C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2) := by ring
  have hmeas_s2 : Measurable s2 := (h1.2.2.2.2.1.mul h2.2.2.2.2.1).sub measurable_const
  have hpoly4 : ∀ a b : ℝ, (a - b) ^ 4 ≤ 8 * (a ^ 4 + b ^ 4) := fun a b => by
    have hident : 8 * (a ^ 4 + b ^ 4) - (a - b) ^ 4 =
        (a + b) ^ 2 * (5 * (a - b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by ring
    have hnn : 0 ≤ (a + b) ^ 2 * (5 * (a - b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) :=
      mul_nonneg (sq_nonneg _) (by nlinarith only [sq_nonneg (a - b), sq_nonneg a, sq_nonneg b])
    linarith only [hident, hnn]
  have hint_s2 : Integrable (fun z : Fin N → ℝ => (s2 z) ^ 4) (centeredGaussProb Q) := by
    have hdom : Integrable (fun z : Fin N → ℝ =>
        8 * ((protectedReadScore Cov R u z * protectedReadScore Cov R v z) ^ 4 + c_uv ^ 4))
        (centeredGaussProb Q) :=
      (hpair.1.add (integrable_const (c_uv ^ 4))).const_mul 8
    refine hdom.mono' (hmeas_s2.pow_const 4).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpoly4 _ _
  have hL4_s2 : (∫ z : Fin N → ℝ, (s2 z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤
      6 * C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2) := by
    let B : ℝ := C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2)
    have hB_nn : 0 ≤ B := by positivity
    have hpair_4 : ∫ z, (protectedReadScore Cov R u z * protectedReadScore Cov R v z) ^ 4
        ∂(centeredGaussProb Q) ≤ 105 * B ^ 4 := by
      have hnn : 0 ≤ ∫ z, (protectedReadScore Cov R u z * protectedReadScore Cov R v z) ^ 4
          ∂(centeredGaussProb Q) := integral_nonneg fun _ => by positivity
      have hpow4 := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hpair.2 (by norm_num : (0 : ℝ) ≤ 4)
      rw [← Real.rpow_mul hnn, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one] at hpow4
      have hrhs : ((105 : ℝ) ^ (1 / 4 : ℝ) * C_max * Real.sqrt (∑ i : R, u i ^ 2) *
          Real.sqrt (∑ i : R, v i ^ 2)) ^ (4 : ℝ) = 105 * B ^ 4 := by
        rw [show (105 : ℝ) ^ (1 / 4 : ℝ) * C_max * Real.sqrt (∑ i : R, u i ^ 2) *
            Real.sqrt (∑ i : R, v i ^ 2) = (105 : ℝ) ^ (1 / 4 : ℝ) * B by dsimp only [B]; ring]
        rw [Real.mul_rpow (Real.rpow_nonneg (by norm_num) _) hB_nn,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 105),
          show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
          show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      linarith only [hpow4, hrhs]
    have hc4 : c_uv ^ 4 ≤ B ^ 4 := by
      have habs4 : c_uv ^ 4 = |c_uv| ^ 4 := by
        rw [show c_uv ^ 4 = (c_uv ^ 2) ^ 2 by ring, ← sq_abs c_uv]; ring
      rw [habs4]
      exact pow_le_pow_left₀ (abs_nonneg _) hc_uv_le 4
    have hdom_int : Integrable (fun z : Fin N → ℝ =>
        8 * ((protectedReadScore Cov R u z * protectedReadScore Cov R v z) ^ 4 + c_uv ^ 4))
        (centeredGaussProb Q) :=
      (hpair.1.add (integrable_const (c_uv ^ 4))).const_mul 8
    have hle_int : ∫ z, (s2 z) ^ 4 ∂(centeredGaussProb Q) ≤ 848 * B ^ 4 := by
      have h1 := integral_mono hint_s2 hdom_int (fun z => hpoly4 _ _)
      rw [integral_const_mul, integral_add hpair.1 (integrable_const _), integral_const] at h1
      simp only [probReal_univ, one_smul] at h1
      linarith only [h1, hpair_4, hc4]
    have h64 : 848 * B ^ 4 ≤ (6 * B) ^ 4 := by
      have hB4 : 0 ≤ B ^ 4 := pow_nonneg hB_nn 4
      have : (6 * B) ^ 4 = 1296 * B ^ 4 := by ring
      linarith only [hB4, this]
    have hnn_s2 : 0 ≤ ∫ z, (s2 z) ^ 4 ∂(centeredGaussProb Q) := integral_nonneg fun _ => by positivity
    calc (∫ z, (s2 z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ)
        ≤ ((6 * B) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hnn_s2 (hle_int.trans h64) (by norm_num)
      _ = 6 * B := by
          rw [← Real.rpow_natCast (6 * B) 4, ← Real.rpow_mul (by positivity),
            show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ = 6 * C_max * Real.sqrt (∑ i : R, u i ^ 2) * Real.sqrt (∑ i : R, v i ^ 2) := by
          dsimp only [B]; ring
  refine ⟨hmeas_s2, hint_s2, hL4_s2, ?_⟩
  -- Exact 2nd-order protected IBP identity
  intro F dF d2F hdF hd2F htop1 hbot1 hint_g1 hint_s1 htop2 hbot2 hint_g2 hint_s2_ibp
    hint_suFv hint_cF hint_susvF
  -- Step 1: apply 1st-order protected IBP in direction `v_u` to `G z := ∑ j, v_v j * dF j z`
  let G : (Fin N → ℝ) → ℝ := fun z => ∑ j : Fin N, v_v j * dF j z
  let dG : Fin N → (Fin N → ℝ) → ℝ := fun i z => ∑ j : Fin N, v_v j * d2F i j z
  have hdG : ∀ (i : Fin N) (z : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => G (Function.update z i t)) (dG i z) (z i) := fun i z => by
    dsimp only [G, dG]
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hd2F i j z).const_mul (v_v j)
  have hstep1 := h1.2.2.2.2.2.2.2 G dG hdG htop1 hbot1 hint_g1 hint_s1
  have hstep1_rew : ∫ z : Fin N → ℝ, (∑ i : Fin N, ∑ j : Fin N, v_u i * v_v j * d2F i j z)
      ∂(centeredGaussProb Q) =
      ∫ z : Fin N → ℝ, (protectedReadScore Cov R u z * G z) ∂(centeredGaussProb Q) := by
    rw [← hstep1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [dG]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  -- Step 2: apply 1st-order protected IBP in direction `v_v` to `H z := protectedReadScore Cov R u z * F z`
  let H : (Fin N → ℝ) → ℝ := fun z => protectedReadScore Cov R u z * F z
  let dH : Fin N → (Fin N → ℝ) → ℝ := fun j z =>
    protectedReadScoreWeight Cov R u j * F z + protectedReadScore Cov R u z * dF j z
  have hdH : ∀ (j : Fin N) (z : Fin N → ℝ),
      HasDerivAt (fun t : ℝ => H (Function.update z j t)) (dH j z) (z j) := fun j z => by
    have hd_su : HasDerivAt (fun t : ℝ => protectedReadScore Cov R u (Function.update z j t))
        (protectedReadScoreWeight Cov R u j) (z j) := by
      have hlin : ∀ t : ℝ, protectedReadScore Cov R u (Function.update z j t) =
          protectedReadScoreWeight Cov R u j * t +
            ∑ k ∈ Finset.univ.erase j, protectedReadScoreWeight Cov R u k * z k := fun t => by
        unfold protectedReadScore dotProduct
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        congr 1; refine Finset.sum_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      simp_rw [hlin]
      simpa using ((hasDerivAt_id (z j)).const_mul (protectedReadScoreWeight Cov R u j)).fun_add
        (hasDerivAt_const (z j) (∑ k ∈ Finset.univ.erase j, protectedReadScoreWeight Cov R u k * z k))
    convert hd_su.fun_mul (hdF j z) using 1
    dsimp only [dH]; rw [Function.update_eq_self]
  have hstep2 := h2.2.2.2.2.2.2.2 H dH hdH htop2 hbot2 hint_g2 hint_s2_ibp
  -- Evaluate `∑ j, v_v j * protectedReadScoreWeight Cov R u j = dotProduct u (CovR⁻¹ *ᵥ v)`!
  have hcross : ∑ j : Fin N, v_v j * protectedReadScoreWeight Cov R u j = c_uv := by
    have h1' : ∑ j : Fin N, v_v j * protectedReadScoreWeight Cov R u j =
        ∑ j : R, v j * ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) j := by
      have hsub : ∑ j : Fin N, v_v j * protectedReadScoreWeight Cov R u j =
          ∑ j ∈ R, v_v j * protectedReadScoreWeight Cov R u j := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
          simp [protectedReadScoreWeight, hj]
      rw [hsub, ← Finset.sum_coe_sort R]
      refine Finset.sum_congr rfl fun j _ => by
        dsimp only [v_v]
        rw [h2.1 j.1 j.2]; simp [protectedReadScoreWeight, j.2]
    rw [h1']
    -- Symmetry of `CovR⁻¹`
    have hCovR_inv_T : ((marginalCovSubmatrix Cov R)⁻¹)ᵀ = (marginalCovSubmatrix Cov R)⁻¹ := by
      have hCovR_eq : marginalCovSubmatrix Cov R = fun i j : R => Q⁻¹ i.1 j.1 := by
        ext i j; simp [marginalCovSubmatrix, hCov_eq_inv]
      have hCovR_herm : (marginalCovSubmatrix Cov R).IsHermitian := by rw [hCovR_eq]; exact hmarg.1
      have hCovR_pd := pd_shift_invertible_and_bounds (marginalCovSubmatrix Cov R) hCovR_herm
        C_max⁻¹ c_min⁻¹ 0 (inv_pos.mpr hC_pos) le_rfl
        (fun w => by rw [hCovR_eq]; exact (hmarg.2.1 w).1)
        (fun w => by rw [hCovR_eq]; exact (hmarg.2.1 w).2)
      simp only [zero_smul, add_zero] at hCovR_pd
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCovR_pd.2.2.2.1
    change dotProduct v ((marginalCovSubmatrix Cov R)⁻¹ *ᵥ u) = c_uv
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hCovR_inv_T, dotProduct_comm]
  have hsplit_dH : (fun z : Fin N → ℝ => ∑ j : Fin N, v_v j * dH j z) =
      fun z => c_uv * F z + protectedReadScore Cov R u z * G z := by
    ext z
    dsimp only [dH, G]
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [← hcross, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit_dH, integral_add hint_cF hint_suFv] at hstep2
  have hRHS_eq : (∫ z : Fin N → ℝ, (protectedReadScore Cov R v z * H z) ∂(centeredGaussProb Q)) -
      (∫ z : Fin N → ℝ, (c_uv * F z) ∂(centeredGaussProb Q)) =
      ∫ z : Fin N → ℝ, (s2 z * F z) ∂(centeredGaussProb Q) := by
    have hH_eq : (fun z : Fin N → ℝ => protectedReadScore Cov R v z * H z) =
        fun z => protectedReadScore Cov R u z * protectedReadScore Cov R v z * F z := by
      ext z; dsimp only [H]; ring
    rw [hH_eq, ← integral_sub hint_susvF hint_cF]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [s2, protectedReadSecondScore, c_uv]; ring
  rw [hstep1_rew]
  linarith only [hstep2, hRHS_eq]

end PCMMassGap
