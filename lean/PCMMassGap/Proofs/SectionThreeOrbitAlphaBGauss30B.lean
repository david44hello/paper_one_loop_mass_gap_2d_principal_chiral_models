-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: the law of the fluctuation without its Gaussian factor

`alb_flat`: with the factor `exp(Z · C⁻¹ Z / 2)` the law of the fluctuation is a multiple of the volume, also after a
shift and a scaling. The multiple does not depend on the shift.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S Q : Matrix ι ι ℝ} {c : ℝ}

/-- The Gaussian law times the inverse of its exponential is a multiple of the volume. -/
lemma alb_gauss (h : IsPrec S Q c) {N : ℕ} (e : ι ≃ Fin N) (φ : EuclideanSpace ℝ ι → ℝ) :
    ∫ Z, φ Z * Real.exp ((1 / 2 : ℝ) * dotProduct (fun i => Z i) (Q *ᵥ fun i => Z i)) ∂(multivariateGaussian 0 S) =
      (gaussZ (Q.submatrix e.symm e.symm))⁻¹ * ∫ z : Fin N → ℝ, φ (WithLp.toLp 2 fun i => z (e i)) := by
  have h' := h.reindex e
  have hZ : 0 < gaussZ (Q.submatrix e.symm e.symm) := (gaussZ_exact_formula _ h'.herm c h'.pos h'.lower).2.1
  have hcont : Continuous (gaussDensity (Q.submatrix e.symm e.symm)) := by
    unfold gaussDensity dotProduct Matrix.mulVec dotProduct
    exact Real.continuous_exp.comp (by fun_prop)
  have hm1 : Measurable fun z : Fin N → ℝ => ENNReal.ofReal
      (gaussDensity (Q.submatrix e.symm e.symm) z / gaussZ (Q.submatrix e.symm e.symm)) :=
    (hcont.measurable.div_const _).ennreal_ofReal
  rw [h.integral_eq e]
  unfold centeredGaussProb
  rw [integral_withDensity_eq_integral_toReal_smul hm1 (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  beta_reduce
  have h1 : dotProduct (fun i => (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι) i)
      (Q *ᵥ fun i => (WithLp.toLp 2 fun i => z (e i) : EuclideanSpace ℝ ι) i) =
      dotProduct z (Q.submatrix e.symm e.symm *ᵥ z) := by
    unfold dotProduct Matrix.mulVec dotProduct
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e.sum_comp]
    simp
  have h2 : 0 < gaussDensity (Q.submatrix e.symm e.symm) z := Real.exp_pos _
  rw [ENNReal.toReal_ofReal (div_pos h2 hZ).le, h1, smul_eq_mul]
  have h3 : gaussDensity (Q.submatrix e.symm e.symm) z *
      Real.exp ((1 / 2 : ℝ) * dotProduct z (Q.submatrix e.symm e.symm *ᵥ z)) = 1 := by
    unfold gaussDensity
    rw [← Real.exp_add, ← Real.exp_zero]
    congr 1; ring
  rw [div_eq_mul_inv]
  linear_combination (gaussZ (Q.submatrix e.symm e.symm))⁻¹ * φ (WithLp.toLp 2 fun i => z (e i)) * h3

end

/-- A linear change of variables multiplies the volume by a constant. -/
lemma alb_linear {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
    [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasureSpace E'] [BorelSpace E'] [(volume : Measure E').IsAddHaarMeasure]
    (A : E ≃L[ℝ] E') : ∃ κ : ℝ, ∀ φ : E' → ℝ, ∫ z, φ (A z) = κ * ∫ y, φ y := by
  have h1 : (Measure.map A (volume : Measure E)).IsAddHaarMeasure := A.isAddHaarMeasure_map volume
  have hk := Measure.isAddLeftInvariant_eq_smul (Measure.map A (volume : Measure E)) (volume : Measure E')
  refine ⟨((Measure.map A (volume : Measure E)).addHaarScalarFactor (volume : Measure E') : ℝ), fun φ => ?_⟩
  have h2 := A.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure E)) φ
  change ∫ y, φ y ∂(Measure.map A volume) = ∫ z, φ (A z) at h2
  rw [← h2]
  conv_lhs => rw [hk]
  rw [integral_smul_nnreal_measure]
  rfl

section Step

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) {σ : ℝ}

/-- **The law of the fluctuation with the factor `exp(alpGauss)`**, shifted and scaled. -/
lemma alb_flat (hL : 6 ≤ L) (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (h : ℕ)
    (l : CanonLists M σ) (n : ℕ) [NeZero n] {g : ℝ} (hg : 0 < g) :
    ∃ κ : ℝ, ∀ (b : TorusSite (n * L) → Fin M.dim → ℝ) (φ : (TorusSite (n * L) → Fin M.dim → ℝ) → ℝ),
      ∫ Z, φ (fun x a => b x a + g * Z (x, a)) * Real.exp (alpGauss fam h n fun x a => Z (x, a))
        ∂((fullModel T fam spec h l).law n) = κ * ∫ y, φ y := by
  have hP := isPrec_colorCov hL fam hhist h n M.dim
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin (TorusSite (n * L) × Fin M.dim)
  have hlaw : (fullModel T fam spec h l).law n = multivariateGaussian 0
      (Matrix.of fun p p' : TorusSite (n * L) × Fin M.dim => if p.2 = p'.2 then torusC fam h n p.1 p'.1 else 0) := by
    unfold StepModel.law
    congr 1
    ext p p'
    simp only [Matrix.of_apply]
    congr 1
    exact dite_eq_right (NeZero.ne n)
  have hquad : ∀ Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim), alpGauss fam h n (fun x a => Z (x, a)) =
      (1 / 2 : ℝ) * dotProduct (fun i => Z i) ((Matrix.of fun p p' : TorusSite (n * L) × Fin M.dim =>
        if p.2 = p'.2 then torusCondPrec fam h n p.1 p'.1 else 0) *ᵥ fun i => Z i) := by
    intro Z
    unfold alpGauss dotProduct Matrix.mulVec dotProduct
    congr 1
    have h1 : ∀ (x : TorusSite (n * L)) (a : Fin M.dim),
        ∑ p' : TorusSite (n * L) × Fin M.dim, (Matrix.of fun p p' : TorusSite (n * L) × Fin M.dim =>
          if p.2 = p'.2 then torusCondPrec fam h n p.1 p'.1 else 0) (x, a) p' * Z p' =
        ∑ y, torusCondPrec fam h n x y * Z (y, a) := fun x a => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (congrArg (Z (x, a) * ·) (h1 x a)).symm
    beta_reduce
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  let A₀ : (Fin N → ℝ) ≃ₗ[ℝ] (TorusSite (n * L) → Fin M.dim → ℝ) :=
    { toFun := fun z x a => g * z (e (x, a))
      map_add' := fun z z' => by funext x a; simp [mul_add]
      map_smul' := fun r z => by funext x a; simp; ring
      invFun := fun y j => g⁻¹ * y (e.symm j).1 (e.symm j).2
      left_inv := fun z => by funext j; simp [hg.ne']
      right_inv := fun y => by funext x a; simp [hg.ne'] }
  obtain ⟨κ, hκ⟩ := alb_linear (E := Fin N → ℝ) (E' := TorusSite (n * L) → Fin M.dim → ℝ)
    A₀.toContinuousLinearEquiv
  refine ⟨(gaussZ ((Matrix.of fun p p' : TorusSite (n * L) × Fin M.dim =>
    if p.2 = p'.2 then torusCondPrec fam h n p.1 p'.1 else 0).submatrix e.symm e.symm))⁻¹ * κ, fun b φ => ?_⟩
  rw [hlaw]
  simp only [hquad]
  rw [alb_gauss hP e fun Z => φ (fun x a => b x a + g * Z (x, a))]
  have h1 := hκ fun y => φ (b + y)
  rw [integral_add_left_eq_self (fun y => φ y) b] at h1
  have h2 : ∫ z : Fin N → ℝ, φ (fun x a => b x a + g * (WithLp.toLp 2 fun i => z (e i) :
      EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) (x, a)) = κ * ∫ y, φ y := h1
  rw [h2, ← mul_assoc]

end Step

end PCMMassGap
