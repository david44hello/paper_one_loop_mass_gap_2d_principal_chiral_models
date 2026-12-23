-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCumulant30B
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib

/-!
# Section 3, the canonical orbit: Gaussian moments

The fluctuation of `StepModel.law` is a `multivariateGaussian` with a given covariance `S`. If `S` is the
inverse of a precision matrix `Q ≥ c`, its moments are the Wick sums of `S` (`integral_prod_eq_wick`),
and every polynomial times `exp(a |z|²)` with `2 a < c` is integrable.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The covariance `S` is the inverse of a precision matrix with lower bound `c`. -/
structure IsPrec (S Q : Matrix ι ι ℝ) (c : ℝ) : Prop where
  herm : Q.IsHermitian
  pos : 0 < c
  lower : ∀ v : ι → ℝ, c * ∑ i, v i ^ 2 ≤ dotProduct v (Q *ᵥ v)
  inv : Q * S = 1

/-- Coordinates of `Fin N` on the Euclidean space. -/
def coordEquiv {N : ℕ} (e : ι ≃ Fin N) : (Fin N → ℝ) ≃ᵐ EuclideanSpace ℝ ι where
  toFun z := WithLp.toLp 2 fun i => z (e i)
  invFun w j := w (e.symm j)
  left_inv z := by funext j; simp
  right_inv w := by ext i; simp
  measurable_toFun := (by fun_prop :
    Measurable fun z : Fin N → ℝ => (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι))
  measurable_invFun := (by fun_prop :
    Measurable fun (w : EuclideanSpace ℝ ι) (j : Fin N) => w (e.symm j))

namespace IsPrec

variable {S Q : Matrix ι ι ℝ} {c : ℝ}

/-- The same data on `Fin N`. -/
lemma reindex (h : IsPrec S Q c) {N : ℕ} (e : ι ≃ Fin N) :
    IsPrec (S.submatrix e.symm e.symm) (Q.submatrix e.symm e.symm) c where
  herm := h.herm.submatrix _
  pos := h.pos
  lower v := by
    have h1 := h.lower (v ∘ e)
    have h2 : ∑ i, (v ∘ e) i ^ 2 = ∑ j, v j ^ 2 := e.sum_comp fun j => v j ^ 2
    have h3 : dotProduct (v ∘ e) (Q *ᵥ (v ∘ e)) =
        dotProduct v (Q.submatrix e.symm e.symm *ᵥ v) := by
      unfold dotProduct Matrix.mulVec dotProduct
      rw [← e.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp]
      simp
    rw [h2, h3] at h1
    exact h1
  inv := by
    rw [Matrix.submatrix_mul_equiv, h.inv]
    exact Matrix.submatrix_one_equiv e.symm

lemma eq_inv (h : IsPrec S Q c) : S = Q⁻¹ := (Matrix.inv_eq_right_inv h.inv).symm

lemma posDef (h : IsPrec S Q c) : Q.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos h.herm fun v hv => ?_
  have h1 : 0 < ∑ i, v i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, by
      have : v i ≠ 0 := hi
      positivity⟩
  have h2 := h.lower v
  have h3 := mul_pos h.pos h1
  simpa using h3.trans_le h2

lemma posSemidef (h : IsPrec S Q c) : S.PosSemidef := by
  rw [h.eq_inv]; exact h.posDef.inv.posSemidef

/-- The multivariate Gaussian with covariance `S` in terms of the density of the precision `Q`. -/
theorem law_eq (h : IsPrec S Q c) {N : ℕ} (e : ι ≃ Fin N) :
    multivariateGaussian 0 S = (centeredGaussProb (Q.submatrix e.symm e.symm)).map
      fun z => (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι) := by
  have h' := h.reindex e
  have hprob : IsProbabilityMeasure (centeredGaussProb (Q.submatrix e.symm e.symm)) :=
    centeredGaussProb_isProb _ h'.herm c h'.pos h'.lower
  have hmeas : Measurable fun z : Fin N → ℝ =>
      (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι) := by fun_prop
  have : IsProbabilityMeasure ((centeredGaussProb (Q.submatrix e.symm e.symm)).map
      fun z => (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian h.posSemidef, charFun_apply,
    integral_map hmeas.aemeasurable (by fun_prop)]
  obtain ⟨v, hv1, _, hlaw⟩ := centeredGaussProb_linear_hasLaw _ _ h'.herm c h'.pos h'.lower h'.inv
    fun j => t (e.symm j)
  have h1 : ∀ z : Fin N → ℝ, inner ℝ (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι) t =
      ∑ j, t (e.symm j) * z j := fun z => by
    rw [PiLp.inner_apply, ← e.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by simp
  simp_rw [h1]
  have h2 := charFun_gaussianReal (μ := 0) (v := v) 1
  rw [charFun_apply_real, ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)] at h2
  have h3 : dotProduct (fun j => t (e.symm j)) (S.submatrix e.symm e.symm *ᵥ fun j => t (e.symm j)) =
      t ⬝ᵥ S *ᵥ t := by
    unfold dotProduct Matrix.mulVec dotProduct
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    simp
  rw [h3] at hv1
  simp only [Complex.ofReal_one, one_mul] at h2
  rw [h2]
  rw [← hv1]
  simp

/-- Integrals against the Gaussian law, in the coordinates of `Fin N`. -/
lemma integral_eq (h : IsPrec S Q c) {N : ℕ} (e : ι ≃ Fin N) (f : EuclideanSpace ℝ ι → ℝ) :
    ∫ z, f z ∂(multivariateGaussian 0 S) =
      ∫ z, f (WithLp.toLp 2 fun i => z (e i)) ∂(centeredGaussProb (Q.submatrix e.symm e.symm)) := by
  rw [h.law_eq e]
  exact integral_map_equiv (coordEquiv e) f

lemma integrable_iff (h : IsPrec S Q c) {N : ℕ} (e : ι ≃ Fin N) (f : EuclideanSpace ℝ ι → ℝ) :
    Integrable f (multivariateGaussian 0 S) ↔
      Integrable (fun z => f (WithLp.toLp 2 fun i => z (e i)))
        (centeredGaussProb (Q.submatrix e.symm e.symm)) := by
  rw [h.law_eq e]
  exact integrable_map_equiv (coordEquiv e) f

/-- Gaussian integration by parts for monomials. -/
theorem stein (h : IsPrec S Q c) {I : Type} [DecidableEq I] (x : I → ι) (p : ι) (s : Finset I) :
    Integrable (fun z : EuclideanSpace ℝ ι => z p * ∏ i ∈ s, z (x i)) (multivariateGaussian 0 S) ∧
    ∫ z, z p * ∏ i ∈ s, z (x i) ∂(multivariateGaussian 0 S) =
      ∑ j ∈ s, S p (x j) * ∫ z, ∏ i ∈ s.erase j, z (x i) ∂(multivariateGaussian 0 S) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h' := h.reindex e
  let σ : Fin s.card ≃ s := s.equivFin.symm
  have hprod : ∀ (z : Fin N → ℝ), ∏ i ∈ s, z (e (x i)) = ∏ r, z (e (x (σ r))) := fun z => by
    rw [← Finset.prod_coe_sort s, ← σ.prod_comp]
  have hs := centeredGaussProb_stein_prod _ _ h'.herm c h'.pos h'.lower h'.inv s.card (e p)
    fun r => e (x (σ r))
  constructor
  · rw [h.integrable_iff e]
    exact hs.1.congr (Filter.Eventually.of_forall fun z => by simp only [hprod])
  · rw [h.integral_eq e]
    simp only [hprod]
    rw [hs.2, ← Finset.sum_coe_sort s, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h.integral_eq e]
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
    congr 2
    funext z
    have hj : s.erase (σ j) = ((Finset.univ.erase j).map σ.toEmbedding).map
        (Function.Embedding.subtype _) := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_univ, and_true,
        Function.Embedding.subtype_apply, Equiv.coe_toEmbedding, exists_exists_and_eq_and]
      constructor
      · rintro ⟨hne, hi⟩
        refine ⟨σ.symm ⟨i, hi⟩, fun h => hne ?_, by simp⟩
        rw [← h]; simp
      · rintro ⟨r, hr, rfl⟩
        exact ⟨fun h => hr (σ.injective (Subtype.ext h)), (σ r).2⟩
    rw [hj, Finset.prod_map, Finset.prod_map]
    rfl

/-- **Moments of the fluctuation.** The mean of a product of components is the sum over the pairings. -/
theorem integral_prod_eq_wick (h : IsPrec S Q c) {I : Type} [LinearOrder I] (x : I → ι)
    (s : Finset I) : Integrable (fun z : EuclideanSpace ℝ ι => ∏ i ∈ s, z (x i))
      (multivariateGaussian 0 S) ∧
    ∫ z, ∏ i ∈ s, z (x i) ∂(multivariateGaussian 0 S) = wick (fun i j => S (x i) (x j)) s := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    subst hn
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp [wick_empty]
    · have hsplit : ∀ z : EuclideanSpace ℝ ι, ∏ i ∈ s, z (x i) =
          z (x (s.min' hs)) * ∏ i ∈ s.erase (s.min' hs), z (x i) := fun z =>
        (Finset.mul_prod_erase s (fun i => z (x i)) (s.min'_mem hs)).symm
      have h1 := h.stein x (x (s.min' hs)) (s.erase (s.min' hs))
      simp only [hsplit]
      refine ⟨h1.1, ?_⟩
      rw [h1.2, wick_eq _ hs]
      exact Finset.sum_congr rfl fun j _ => by
        rw [(ih _ (card_erase_erase_lt hs j) _ rfl).2]

/-- Exponential moments of the squared length. -/
theorem integrable_exp_sq (h : IsPrec S Q c) {a : ℝ} (ha : 2 * a < c) :
    Integrable (fun z : EuclideanSpace ℝ ι => Real.exp (a * ∑ i, z i ^ 2))
      (multivariateGaussian 0 S) := by
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have h' := h.reindex e
  rw [h.integrable_iff e]
  have hsum : ∀ z : Fin N → ℝ, ∑ i, z (e i) ^ 2 = ∑ j, z j ^ 2 := fun z =>
    e.sum_comp fun j => z j ^ 2
  simp only [hsum]
  have hZ : 0 < gaussZ (Q.submatrix e.symm e.symm) :=
    (gaussZ_exact_formula _ h'.herm c h'.pos h'.lower).2.1
  unfold centeredGaussProb
  have hcont : Continuous (gaussDensity (Q.submatrix e.symm e.symm)) := by
    unfold gaussDensity dotProduct Matrix.mulVec dotProduct
    exact Real.continuous_exp.comp (by fun_prop)
  have hm1 : Measurable fun z : Fin N → ℝ => ENNReal.ofReal
      (gaussDensity (Q.submatrix e.symm e.symm) z / gaussZ (Q.submatrix e.symm e.symm)) :=
    (hcont.measurable.div_const _).ennreal_ofReal
  have hm2 : Measurable fun z : Fin N → ℝ => Real.exp (a * ∑ j, z j ^ 2) :=
    (Real.continuous_exp.comp (by fun_prop)).measurable
  rw [integrable_withDensity_iff hm1 (Filter.Eventually.of_forall fun _ =>
    ENNReal.ofReal_lt_top)]
  have hdom : Integrable fun z : Fin N → ℝ => ∏ j, Real.exp (-(c / 2 - a) * z j ^ 2) :=
    Integrable.fintype_prod fun _ => integrable_exp_neg_mul_sq (by linarith)
  refine (hdom.mul_const (gaussZ (Q.submatrix e.symm e.symm))⁻¹).mono' (hm2.mul hm1.ennreal_toReal).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  have hd : 0 ≤ gaussDensity (Q.submatrix e.symm e.symm) z := (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal (div_nonneg hd hZ.le), Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hd hZ.le)), div_eq_mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hZ.le)
  unfold gaussDensity
  rw [← Real.exp_add, ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have h2 := h'.lower z
  rw [← Finset.mul_sum]
  nlinarith

end IsPrec

end PCMMassGap
