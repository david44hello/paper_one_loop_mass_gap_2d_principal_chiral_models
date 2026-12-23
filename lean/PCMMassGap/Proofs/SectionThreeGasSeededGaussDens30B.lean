-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Section 3, families with seeds: the density of a Gaussian law

* `seeg_law_density`: the law with an invertible covariance has a density.
* `seeg_law_proj`: a law with frozen coordinates is a projection of a law with an invertible covariance.
* `see_gauss_density`: both together.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal MatrixOrder
open MeasureTheory ProbabilityTheory

/-! ### 1. Densities of finite products -/

lemma seeg_lintegral_pi_fin {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    ∀ {k : ℕ} (f : Fin k → α → ℝ≥0∞), (∀ j, Measurable (f j)) →
      ∫⁻ x : Fin k → α, (∏ j : Fin k, f j (x j)) ∂(Measure.pi fun _ : Fin k => μ) =
        ∏ j : Fin k, ∫⁻ y : α, f j y ∂μ
  | 0, _, _ => by
    have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin 0 => μ) :=
      ⟨by
        have hu : (Set.univ : Set (Fin 0 → α)) = Set.univ.pi (fun _ => Set.univ) := by
          ext; simp
        rw [hu, Measure.pi_pi]; simp⟩
    simp
  | k + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin k => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hrew : (fun p : α × (Fin k → α) => ∏ j : Fin (k + 1), f j (e.symm p j)) =
        fun p => f 0 p.1 * ∏ j : Fin k, f j.succ (p.2 j) := by
      funext p
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [hrew]
    have hmeas2 : Measurable (fun z : Fin k → α => ∏ j : Fin k, f j.succ (z j)) :=
      Finset.measurable_prod _ fun j _ => (hf j.succ).comp (measurable_pi_apply j)
    rw [lintegral_prod_mul (hf 0).aemeasurable hmeas2.aemeasurable,
      seeg_lintegral_pi_fin μ (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

lemma seeg_pi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [SigmaFinite μ] (g : α → ℝ≥0∞) (hg : Measurable g)
    [SigmaFinite (μ.withDensity g)] :
    Measure.pi (fun _ : ι => μ.withDensity g) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x : ι → α => ∏ i : ι, g (x i)) := by
  refine Measure.pi_eq (μ := fun _ : ι => μ.withDensity g) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ι → α => ∏ i : ι, g (x i)) =
      fun x : ι → α => ∏ i : ι, (s i).indicator g (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => by rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      rcases hx with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  rw [hind]
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι)
      (Measure.pi fun _ : Fin (Fintype.card ι) => μ) (Measure.pi fun _ : ι => μ) :=
    measurePreserving_piCongrLeft (fun _ : ι => μ) eι
  rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι).measurableEmbedding]
  have hcomp : (fun z : Fin (Fintype.card ι) → α =>
      ∏ i : ι, (s i).indicator g ((MeasurableEquiv.piCongrLeft (fun _ : ι => α) eι z) i)) =
      fun z => ∏ j : Fin (Fintype.card ι), (s (eι j)).indicator g (z j) := by
    funext z; rw [← Equiv.prod_comp eι]
    refine Finset.prod_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft]
  rw [hcomp, seeg_lintegral_pi_fin μ _ (fun j => hg.indicator (hs (eι j))),
    Equiv.prod_comp eι (fun i => ∫⁻ y : α, (s i).indicator g y ∂μ)]
  refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

/-- Density of the product of standard Gaussian laws. -/
noncomputable def seegRho {J : Type*} [Fintype J] (x : J → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J * Real.exp (-(1 / 2 * ∑ j, x j ^ 2))

lemma seeg_rho_nonneg {J : Type*} [Fintype J] (x : J → ℝ) : 0 ≤ seegRho x := by
  unfold seegRho; positivity

lemma seeg_meas_rho {J : Type*} [Fintype J] : Measurable (seegRho (J := J)) := by
  unfold seegRho; fun_prop

lemma seeg_std_density (J : Type*) [Fintype J] :
    (Measure.pi fun _ : J => gaussianReal 0 1) =
      (volume : Measure (J → ℝ)).withDensity fun x => ENNReal.ofReal (seegRho x) := by
  have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hs : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← h1]; infer_instance
  rw [h1, seeg_pi_withDensity volume _ (measurable_gaussianPDF 0 1), ← volume_pi]
  congr 1
  funext x
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg 0 1 (x j)]
  congr 1
  simp only [gaussianPDFReal, seegRho, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### 2. Linear images -/

/-- The image of the standard Gaussian law under a matrix `B` is the Gaussian law of covariance `B Bᵀ`. -/
lemma seeg_gauss_lin {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (B : Matrix I J ℝ) :
    (Measure.pi fun _ : J => gaussianReal 0 1).map (fun x => WithLp.toLp 2 (B *ᵥ x)) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (B * Bᵀ) := by
  have hB : Measurable fun x : J → ℝ => (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ I) := by fun_prop
  have hS : (B * Bᵀ).PosSemidef := by
    simpa using Matrix.posSemidef_self_mul_conjTranspose B
  have : IsProbabilityMeasure ((Measure.pi fun _ : J => gaussianReal 0 1).map
      (fun x => (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ I))) :=
    ⟨by rw [Measure.map_apply hB MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS, charFun_apply, integral_map hB.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  have h1 : ∀ x : J → ℝ, inner ℝ (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ I) t =
      inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ J) (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp)) := by
    intro x
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  simp_rw [h1]
  have h2 := charFun_stdGaussian (E := EuclideanSpace ℝ J) (WithLp.toLp 2 (Bᵀ *ᵥ t.ofLp))
  rw [← map_pi_eq_stdGaussian, charFun_apply, integral_map (by fun_prop)
    (Measurable.aestronglyMeasurable (by fun_prop))] at h2
  rw [h2]
  congr 1
  rw [inner_zero_right, ← Complex.ofReal_pow, EuclideanSpace.real_norm_sq_eq]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub]
  rw [neg_div]
  congr 2
  have h3 : ∑ i, (Bᵀ *ᵥ t.ofLp) i ^ 2 = t.ofLp ⬝ᵥ (B * Bᵀ) *ᵥ t.ofLp := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact_mod_cast h3

section Root

open scoped Matrix.Norms.L2Operator

lemma seeg_root {T : Type*} [Fintype T] [DecidableEq T] {C : Matrix T T ℝ} (hC : C.PosDef) :
    ∃ B : Matrix T T ℝ, B * Bᵀ = C := by
  refine ⟨CFC.sqrt C, ?_⟩
  have h : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    have := (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [h, CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg]

end Root


/-! ### 3. The density -/

/-- The quadratic form of the inverse covariance on the image of `x` is `|x|²`. -/
lemma seeg_quad {I : Type*} [Fintype I] [DecidableEq I] (B : Matrix I I ℝ) (hB : IsUnit B.det) (x : I → ℝ) :
    (B *ᵥ x) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ x)) = ∑ i, x i ^ 2 := by
  have h2 : Bᵀ * (B * Bᵀ)⁻¹ * B = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hB]
  calc _ = x ⬝ᵥ ((Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ x) := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Bᵀ,
          Matrix.vecMul_transpose]
    _ = _ := by
        rw [h2, Matrix.one_mulVec, dotProduct]
        exact Finset.sum_congr rfl fun w _ => by ring

/-- **Density of a Gaussian law** with an invertible covariance. -/
lemma seeg_law_density {I : Type*} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ} (hC : C.PosDef) :
    ∃ cst : ℝ, 0 < cst ∧ multivariateGaussian (0 : EuclideanSpace ℝ I) C =
      (volume : Measure (EuclideanSpace ℝ I)).withDensity fun Z =>
        ENNReal.ofReal (cst * Real.exp (-(1 / 2 : ℝ) * ((Z : I → ℝ) ⬝ᵥ (C⁻¹ *ᵥ (Z : I → ℝ))))) := by
  obtain ⟨B, rfl⟩ := seeg_root hC
  have hdet : 0 < B.det ^ 2 := by
    have := hC.det_pos
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at this
  have hB0 : B.det ≠ 0 := fun h => by simp [h] at hdet
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB0
  set a : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card I with ha
  have ha0 : 0 < a := by positivity
  have hd0 : 0 < |B.det⁻¹| := abs_pos.mpr (inv_ne_zero hB0)
  refine ⟨|B.det⁻¹| * a, mul_pos hd0 ha0, ?_⟩
  let φ : (I → ℝ) → EuclideanSpace ℝ I := fun x => WithLp.toLp 2 (B *ᵥ x)
  let ρ : EuclideanSpace ℝ I → ℝ := fun Z =>
    a * Real.exp (-(1 / 2 : ℝ) * ((Z : I → ℝ) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (Z : I → ℝ))))
  have hφ : Measurable φ := by fun_prop
  have hρ : Measurable ρ := by
    simp only [ρ, dotProduct, Matrix.mulVec]
    fun_prop
  have hρφ : ∀ x, seegRho x = ρ (φ x) := fun x => by
    simp only [ρ, φ, seegRho, seeg_quad B hB x, ha]
    congr 2; ring
  have hvol : (volume : Measure (I → ℝ)).map φ =
      ENNReal.ofReal |B.det⁻¹| • (volume : Measure (EuclideanSpace ℝ I)) := by
    have h1 : φ = WithLp.toLp 2 ∘ Matrix.toLin' B := by
      funext x; simp [φ]
    rw [h1, ← Measure.map_map (by fun_prop) (Matrix.toLin' B).continuous_of_finiteDimensional.measurable,
      Real.map_matrix_volume_pi_eq_smul_volume_pi hB0, Measure.map_smul, (PiLp.volume_preserving_toLp I).map_eq]
    exact (PiLp.volume_preserving_toLp I).measurable.aemeasurable
  rw [← seeg_gauss_lin, seeg_std_density]
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf hφ, lintegral_withDensity_eq_lintegral_mul _ seeg_meas_rho.ennreal_ofReal
      (show Measurable fun x => f (φ x) from hf.comp hφ),
    lintegral_withDensity_eq_lintegral_mul _ (by simp only [dotProduct, Matrix.mulVec]; fun_prop) hf]
  calc _ = ∫⁻ x, ENNReal.ofReal (ρ (φ x)) * f (φ x) := lintegral_congr fun x => by
        simp only [Pi.mul_apply, hρφ]
    _ = ∫⁻ Z, ENNReal.ofReal (ρ Z) * f Z ∂((volume : Measure (I → ℝ)).map φ) :=
        (lintegral_map (f := fun Z => ENNReal.ofReal (ρ Z) * f Z) (hρ.ennreal_ofReal.mul hf) hφ).symm
    _ = ENNReal.ofReal |B.det⁻¹| * ∫⁻ Z, ENNReal.ofReal (ρ Z) * f Z := by
        rw [hvol, lintegral_smul_measure, smul_eq_mul]
    _ = ∫⁻ Z, ENNReal.ofReal |B.det⁻¹| * (ENNReal.ofReal (ρ Z) * f Z) :=
        (lintegral_const_mul _ (hρ.ennreal_ofReal.mul hf)).symm
    _ = _ := lintegral_congr fun Z => by
        simp only [Pi.mul_apply, ρ]
        rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← mul_assoc]

/-- **Frozen coordinates.** A function that does not read the coordinates of `Hl` does not see whether these are frozen
at zero or independent. -/
lemma seeg_law_proj {I : Type*} [Fintype I] [DecidableEq I] {S D : Matrix I I ℝ} (P : I → ℝ)
    (hD : D.PosDef) (hS : S = Matrix.diagonal P * D * Matrix.diagonal P)
    {F : EuclideanSpace ℝ I → ℝ} (hF : Measurable F)
    (hFP : ∀ x : I → ℝ, F (WithLp.toLp 2 fun i => P i * x i) = F (WithLp.toLp 2 x)) :
    (∫ Z, F Z ∂(multivariateGaussian 0 S) = ∫ Z, F Z ∂(multivariateGaussian 0 D)) ∧
      (Integrable F (multivariateGaussian 0 S) ↔ Integrable F (multivariateGaussian 0 D)) := by
  obtain ⟨B, rfl⟩ := seeg_root hD
  have hS' : S = (Matrix.diagonal P * B) * (Matrix.diagonal P * B)ᵀ := by
    rw [hS, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
  have hpt : (F ∘ fun x : I → ℝ => WithLp.toLp 2 ((Matrix.diagonal P * B) *ᵥ x)) =
      F ∘ fun x : I → ℝ => WithLp.toLp 2 (B *ᵥ x) := by
    funext x
    simp only [Function.comp_apply]
    rw [← hFP (B *ᵥ x)]
    congr 2
    funext i
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  rw [hS', ← seeg_gauss_lin, ← seeg_gauss_lin]
  have h1 : Measurable fun x : I → ℝ => (WithLp.toLp 2 ((Matrix.diagonal P * B) *ᵥ x) : EuclideanSpace ℝ I) := by
    fun_prop
  have h2 : Measurable fun x : I → ℝ => (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ I) := by fun_prop
  constructor
  · rw [integral_map h1.aemeasurable hF.aestronglyMeasurable, integral_map h2.aemeasurable hF.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => congrFun hpt x)
  · rw [integrable_map_measure hF.aestronglyMeasurable h1.aemeasurable,
      integrable_map_measure hF.aestronglyMeasurable h2.aemeasurable, hpt]

section Abstract

open Classical

variable {ι : Type*} [Fintype ι]

/-- **Density.** Let `S` be a covariance that vanishes on the coordinates of `Hl`, and let `S` plus the identity on
`Hl` be positive definite. For functions that do not read `Hl` the law with covariance `S` has the density
`exp (-Z · (S + 1_Hl)⁻¹ Z / 2)`, up to a constant that does not depend on the function. -/
theorem see_gauss_density {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (Hl : Finset ι)
    (h0 : ∀ i j, i ∈ Hl ∨ j ∈ Hl → S i j = 0)
    (hpos : (S + Matrix.diagonal fun i => if i ∈ Hl then (1 : ℝ) else 0).PosDef) :
    ∃ cst : ℝ, 0 < cst ∧ ∀ F : EuclideanSpace ℝ ι → ℝ, Measurable F →
      (∀ Z Z' : EuclideanSpace ℝ ι, (∀ i, i ∉ Hl → Z i = Z' i) → F Z = F Z') →
      (∫ Z, F Z ∂(multivariateGaussian 0 S) = ∫ Z : EuclideanSpace ℝ ι, cst * Real.exp (-(1 / 2 : ℝ) *
        ((Z : ι → ℝ) ⬝ᵥ ((S + Matrix.diagonal fun i => if i ∈ Hl then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : ι → ℝ)))) * F Z) ∧
      (Integrable F (multivariateGaussian 0 S) ↔ Integrable fun Z : EuclideanSpace ℝ ι => cst * Real.exp (-(1 / 2 : ℝ) *
        ((Z : ι → ℝ) ⬝ᵥ ((S + Matrix.diagonal fun i => if i ∈ Hl then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : ι → ℝ)))) * F Z) := by
  obtain ⟨cst, hcst, hlaw⟩ := seeg_law_density hpos
  refine ⟨cst, hcst, fun F hF hFH => ?_⟩
  have hproj := seeg_law_proj (S := S) (fun i => if i ∈ Hl then (0 : ℝ) else 1) hpos (by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases hi : i ∈ Hl
    · simp [hi, h0 i j (Or.inl hi)]
    · by_cases hj : j ∈ Hl
      · simp [hj, h0 i j (Or.inr hj)]
      · simp [hi, hj]) hF fun x => hFH _ _ fun i hi => by simp [hi]
  have hm : Measurable fun Z : EuclideanSpace ℝ ι => ENNReal.ofReal (cst * Real.exp (-(1 / 2 : ℝ) *
      ((Z : ι → ℝ) ⬝ᵥ ((S + Matrix.diagonal fun i => if i ∈ Hl then (1 : ℝ) else 0)⁻¹ *ᵥ (Z : ι → ℝ))))) := by
    simp only [dotProduct, Matrix.mulVec]; fun_prop
  rw [hproj.1, hproj.2, hlaw]
  constructor
  · rw [integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]
  · rw [integrable_withDensity_iff_integrable_smul' hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integrable_congr (Filter.Eventually.of_forall fun Z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity)]

end Abstract

end PCMMassGap
