-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.ExteriorGaussianRefFieldAndSplit30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Torus Exterior `HasLaw` Verification & End-to-End Exterior Haar Integral Bound via Lemma D.1

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) wiring
`ExteriorGaussianRefFieldAndSplit30B`, `ProtectedGaussianIBP30B.centeredGaussProb_linear_hasLaw`,
and `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` directly on the concrete finite-torus
hole exterior `E_ext = holeExteriorSites m L H_hole`:

1. **`holeExteriorTensorPrec_linear_hasLaw`:**
   - Proves that under `centeredGaussProb (holeExteriorTensorPrec fam h m d H_hole b)`, every
     linear functional `z ↦ ∑ i, v i * z i` has exact centered Gaussian law `gaussianReal 0 σsq`
     with `(σsq : ℝ) ≤ (b * holePrecLowerConst L)⁻¹ * ∑ i, (v i) ^ 2` — directly discharging the
     `HasLaw` covariance-ceiling premise of `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product`!
2. **`exterior_haar_appD_product_bound`:**
   - Combines `exterior_haar_to_centeredGaussProb_factorization` with
     `holeExteriorTensorPrec_linear_hasLaw` and `S4.sharpO4_appD_gaussian_product` on the finite
     torus `TorusSite (m * L)` to prove the exact end-to-end exterior Haar integral bound:
     `|∫ U in W_prod, F U ∂(M.productHaar E_ext)| ≤ gaussZ Q_ext * M_ord * M_score * exp(-τ n_fail / 2) * ∏ α, (e_α α)^{1/4}`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-- **Finite-Torus Exterior `HasLaw` & Covariance Ceiling (`[SharpO4 §5.4, App D]`):**
for every hole set `H_hole : Finset (TorusSite (m * L))` and coupling `b > 0`, every linear
functional `z ↦ ∑ i, v i * z i` under `centeredGaussProb (holeExteriorTensorPrec fam h m d H_hole b)`
has exact centered Gaussian law `gaussianReal 0 σsq` with
`(σsq : ℝ) ≤ (b * holePrecLowerConst L)⁻¹ * ∑ i, (v i) ^ 2`! -/
public theorem holeExteriorTensorPrec_linear_hasLaw {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m d : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) {b : ℝ} (hb : 0 < b)
    (v : Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ) :
    let Q := holeExteriorTensorPrec fam h m d H_hole b
    ∃ σsq : NNReal,
      (σsq : ℝ) ≤ (b * holePrecLowerConst L)⁻¹ * ∑ i, (v i) ^ 2 ∧
      HasLaw (fun z => ∑ i, v i * z i) (gaussianReal 0 σsq) (centeredGaussProb Q) := by
  intro Q
  have hQp := holeExteriorTensorPrec_props hL fam hL_hist h m d H_hole hb
  have hc_pos : 0 < b * holePrecLowerConst L := mul_pos hb (holePrecLowerConst_pos hL)
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQp.2.2.2.1.ne')
  obtain ⟨σsq, _, hle, hlaw⟩ := centeredGaussProb_linear_hasLaw Q Q⁻¹ hQp.1
    (b * holePrecLowerConst L) hc_pos hQp.2.1 hQ_inv v
  exact ⟨σsq, hle, hlaw⟩

/-- **End-to-End Finite-Torus Exterior Haar Integral Bound via Lemma D.1 (`[SharpO4 §5.4, App D]`):**
combines `exterior_haar_to_centeredGaussProb_factorization`, `holeExteriorTensorPrec_linear_hasLaw`,
and `SharpO4ClusterBlockInputs.sharpO4_appD_gaussian_product` directly on the concrete hole exterior
`E_ext = holeExteriorSites m L H_hole` with covariance ceiling `c_* = (b * holePrecLowerConst L)⁻¹`,
bounding the exterior Haar integral `|∫ U in W_prod, F U ∂(M.productHaar E_ext)|` by
`gaussZ Q_ext * M_ord * M_score * exp(-τ n_fail / 2) * ∏ α, (e_α α)^{1/4}`! -/
public theorem exterior_haar_appD_product_bound
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (S4 : SharpO4ClusterBlockInputs)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) {b : ℝ} (hb : 0 < b) :
    let E_ext := {x // x ∈ holeExteriorSites m L H_hole}
    let D := Fintype.card E_ext * M.dim
    let Q := holeExteriorTensorPrec fam h m M.dim H_hole b
    let c_star : ℝ := (b * holePrecLowerConst L)⁻¹
    let flat := flattenPiEquiv E_ext M.dim
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (W₀ : Set M.G) (_ : IsOpen W₀) (_ : (1 : M.G) ∈ W₀)
      (expMap : (Fin M.dim → ℝ) → M.G) (J : (Fin M.dim → ℝ) → ℝ),
      Continuous expMap ∧ Measurable J ∧ (∀ y, 0 ≤ J y) ∧
      (∀ (q0 : E_ext → M.G),
        let W_prod : Set (E_ext → M.G) :=
          Set.univ.pi (fun x : E_ext => (fun g => q0 x * g) '' W₀)
        let B_prod : Set (E_ext → (Fin M.dim → ℝ)) :=
          Set.univ.pi (fun _ : E_ext => Metric.ball (0 : Fin M.dim → ℝ) r₀)
        let exp_prod : (E_ext → (Fin M.dim → ℝ)) → (E_ext → M.G) :=
          fun y x => q0 x * expMap (y x)
        ∀ {ιR : Type} [Fintype ιR]
          (I_supp : ιR → Finset (Fin D)) (e_α : ιR → ℝ)
          (R_fac : ιR → (Fin D → ℝ) → ℝ)
          (ord_prod fail_prod score : (Fin D → ℝ) → ℝ)
          (E_fail : Set (Fin D → ℝ)) (τ : ℝ) (n_fail : ℕ) (M_ord M_score : ℝ)
          (F : (E_ext → M.G) → ℝ),
          Measurable F →
          (∀ α, 0 < e_α α ∧ e_α α ≤ 1) →
          (∀ i : Fin D, ∑ α ∈ Finset.univ.filter (fun α => i ∈ I_supp α), Real.sqrt (e_α α) ≤
            1 / (64 * c_star)) →
          (∀ α : ιR, (2 + 4 * c_star * ((I_supp α).card : ℝ)) * Real.sqrt (e_α α) ≤
            (1 / 4 : ℝ) * Real.log (1 / e_α α)) →
          MeasurableSet E_fail →
          (n_fail = 0 → E_fail = Set.univ) →
          0 ≤ τ →
          ((centeredGaussProb Q) E_fail).toReal ≤ Real.exp (-τ * (n_fail : ℝ)) →
          Measurable ord_prod →
          Measurable fail_prod →
          Measurable score →
          (∀ α, Measurable (R_fac α)) →
          (∀ z, (z ∈ E_fail → |fail_prod z| ≤ 1) ∧ (z ∉ E_fail → fail_prod z = 0)) →
          0 ≤ M_ord → 0 ≤ M_score →
          (∀ z, |if flat.symm z ∈ B_prod then (∏ x : E_ext, J (flat.symm z x)) * ord_prod z else 0| ≤
            M_ord) →
          Integrable (fun z => (score z) ^ 4) (centeredGaussProb Q) →
          (∫ z, (score z) ^ 4 ∂(centeredGaussProb Q)) ^ (1 / 4 : ℝ) ≤ M_score →
          (∀ α z, |R_fac α z| ≤ Real.sqrt (e_α α) *
            Real.exp (2 * Real.sqrt (e_α α) * (1 + ∑ i ∈ I_supp α, (z i) ^ 2))) →
          Integrable (fun z =>
            (if flat.symm z ∈ B_prod then (∏ x : E_ext, J (flat.symm z x)) * ord_prod z else 0) *
              fail_prod z * score z * ∏ α : ιR, R_fac α z) (centeredGaussProb Q) →
          (∀ y ∈ B_prod, F (exp_prod y) = gaussDensity Q (flat y) *
            (ord_prod (flat y) * fail_prod (flat y) * score (flat y) * ∏ α : ιR, R_fac α (flat y))) →
          |∫ U in W_prod, F U ∂(M.productHaar E_ext)| ≤
            gaussZ Q * M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
              ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ)) := by
  classical
  intro E_ext D Q c_star flat
  obtain ⟨hZ_pos, hprob, r₀, hr₀, W₀, hW₀_open, h1_W₀, expMap, J,
      hexp_cont, hJ_meas, hJ_nn, _hJ_even, hfac_thm⟩ :=
    exterior_haar_to_centeredGaussProb_factorization M hL fam hL_hist T hskew horth hexp hspan
      hclosed h m H_hole hb
  have : IsProbabilityMeasure (centeredGaussProb Q) := hprob
  have hc_star_pos : 0 < c_star := inv_pos.mpr (mul_pos hb (holePrecLowerConst_pos hL))
  refine ⟨r₀, hr₀, W₀, hW₀_open, h1_W₀, expMap, J, hexp_cont, hJ_meas, hJ_nn, ?_⟩
  intro q0 W_prod B_prod exp_prod ιR _ I_supp e_α R_fac ord_prod fail_prod score E_fail τ n_fail
    M_ord M_score F hF_meas he_range hD1 hD2 hEfail_meas hEfail0 hτ hP_fail hord_meas hfail_meas
    hscore_meas hR_meas hfail_bd hMord hMscore hordJ_bd hscore_int hscore_L4 hR_env hint_prod hF_eq
  let G_prep : (E_ext → (Fin M.dim → ℝ)) → ℝ := fun y =>
    ord_prod (flat y) * fail_prod (flat y) * score (flat y) * ∏ α : ιR, R_fac α (flat y)
  have hG_meas : Measurable G_prep :=
    (((hord_meas.comp flat.measurable).mul (hfail_meas.comp flat.measurable)).mul
      (hscore_meas.comp flat.measurable)).mul
      (Finset.measurable_prod _ fun α _ => (hR_meas α).comp flat.measurable)
  have hcov := hfac_thm q0 F G_prep hF_meas hG_meas hF_eq
  rw [hcov, abs_mul, abs_of_pos hZ_pos]
  let ord_J : (Fin D → ℝ) → ℝ := fun z =>
    if flat.symm z ∈ B_prod then (∏ x : E_ext, J (flat.symm z x)) * ord_prod z else 0
  have hB_meas : MeasurableSet B_prod :=
    MeasurableSet.univ_pi fun _ => Metric.isOpen_ball.measurableSet
  have hordJ_meas : Measurable ord_J := by
    unfold ord_J
    have hset : MeasurableSet {z : Fin D → ℝ | flat.symm z ∈ B_prod} :=
      hB_meas.preimage flat.symm.measurable
    have hprod_meas : Measurable (fun z : Fin D → ℝ =>
        (∏ x : E_ext, J (flat.symm z x)) * ord_prod z) :=
      (Finset.measurable_prod _ fun x _ =>
        hJ_meas.comp ((measurable_pi_apply x).comp flat.symm.measurable)).mul hord_meas
    exact Measurable.ite hset hprod_meas measurable_const
  have hint_eq : (∫ z : Fin D → ℝ,
      (if flat.symm z ∈ B_prod then (1 : ℝ) else 0) *
        (∏ x : E_ext, J (flat.symm z x)) * G_prep (flat.symm z)
      ∂(centeredGaussProb Q)) =
      ∫ z : Fin D → ℝ,
        ord_J z * fail_prod z * score z * ∏ α : ιR, R_fac α z ∂(centeredGaussProb Q) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only [G_prep, ord_J]
    simp only [MeasurableEquiv.apply_symm_apply]
    by_cases hz : flat.symm z ∈ B_prod
    · rw [ite_eq_left hz, ite_eq_left hz]; ring
    · rw [ite_eq_right hz, ite_eq_right hz]; ring
  rw [hint_eq]
  have hlaw : ∀ v : Fin D → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ c_star * ∑ i : Fin D, (v i) ^ 2 ∧
      HasLaw (fun z : Fin D → ℝ => ∑ i, v i * z i) (gaussianReal 0 σsq) (centeredGaussProb Q) :=
    fun v => holeExteriorTensorPrec_linear_hasLaw hL fam hL_hist h m M.dim H_hole hb v
  have happD := S4.sharpO4_appD_gaussian_product D c_star hc_star_pos (Fin D → ℝ)
    (centeredGaussProb Q) id hlaw ιR I_supp e_α R_fac ord_J fail_prod score E_fail τ n_fail
    M_ord M_score he_range hD1 hD2 hEfail_meas hEfail0 hτ hP_fail hordJ_meas hfail_meas
    hscore_meas hR_meas hfail_bd hMord hMscore hordJ_bd hscore_int hscore_L4 hR_env hint_prod
  calc gaussZ Q * |∫ z : Fin D → ℝ,
          ord_J z * fail_prod z * score z * ∏ α : ιR, R_fac α z ∂(centeredGaussProb Q)|
      ≤ gaussZ Q * (M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
          ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left happD hZ_pos.le
    _ = gaussZ Q * M_ord * M_score * Real.exp (-(τ * (n_fail : ℝ)) / 2) *
          ∏ α : ιR, (e_α α) ^ (1 / 4 : ℝ) := by ring

end PCMMassGap
