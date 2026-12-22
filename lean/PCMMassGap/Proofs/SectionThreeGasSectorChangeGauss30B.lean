-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Change of variables on the exterior, part 1: the density of a Gaussian law

The centered Gaussian law on all fine sites with a covariance that vanishes off a set `S` of sites and is positive
definite on `S`, equal for all colors, is a multiple of `exp(-Z · C⁻¹ Z / 2) dZ` on the coordinates over `S`.

* `sech_gauss_lin`: a linear image of the standard Gaussian law is Gaussian.
* `sech_std_density`: the density of the standard Gaussian law.
* `sech_curry`: currying preserves the volume.
* `sech_gauss_change`: the change of variables, jointly with a spectator variable.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal MatrixOrder Kronecker
open MeasureTheory ProbabilityTheory

/-! ### 1. Densities of finite products -/

lemma sech_lintegral_pi_fin {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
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
      sech_lintegral_pi_fin μ (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

lemma sech_pi_withDensity {ι α : Type*} [Fintype ι] [MeasurableSpace α]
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
  rw [hcomp, sech_lintegral_pi_fin μ _ (fun j => hg.indicator (hs (eι j))),
    Equiv.prod_comp eι (fun i => ∫⁻ y : α, (s i).indicator g y ∂μ)]
  refine Finset.prod_congr rfl fun i _ => by rw [lintegral_indicator (hs i), ← withDensity_apply g (hs i)]

/-- Density of the product of standard Gaussian laws. -/
noncomputable def sechRho {J : Type*} [Fintype J] (x : J → ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card J * Real.exp (-(1 / 2 * ∑ j, x j ^ 2))

lemma sech_rho_nonneg {J : Type*} [Fintype J] (x : J → ℝ) : 0 ≤ sechRho x := by
  unfold sechRho; positivity

lemma sech_meas_rho {J : Type*} [Fintype J] : Measurable (sechRho (J := J)) := by
  unfold sechRho; fun_prop

lemma sech_std_density (J : Type*) [Fintype J] :
    (Measure.pi fun _ : J => gaussianReal 0 1) =
      (volume : Measure (J → ℝ)).withDensity fun x => ENNReal.ofReal (sechRho x) := by
  have h1 : gaussianReal 0 1 = (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  have hs : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF 0 1)) := by
    rw [← h1]; infer_instance
  rw [h1, sech_pi_withDensity volume _ (measurable_gaussianPDF 0 1), ← volume_pi]
  congr 1
  funext x
  simp only [gaussianPDF]
  rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => gaussianPDFReal_nonneg 0 1 (x j)]
  congr 1
  simp only [gaussianPDFReal, sechRho, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### 2. Linear images -/

/-- The image of the standard Gaussian law under a matrix `B` is the Gaussian law of covariance `B Bᵀ`. -/
lemma sech_gauss_lin {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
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

/-- Currying preserves the volume. -/
lemma sech_curry (ι κ : Type*) [Fintype ι] [Fintype κ] :
    MeasurePreserving (Function.curry : (ι × κ → ℝ) → ι → κ → ℝ) volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.curry ι κ ℝ).symm volume volume := by
    refine ⟨(MeasurableEquiv.curry ι κ ℝ).symm.measurable, ?_⟩
    symm
    rw [volume_pi]
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (MeasurableEquiv.curry ι κ ℝ).symm.measurable (MeasurableSet.univ_pi hs)]
    have h1 : (MeasurableEquiv.curry ι κ ℝ).symm ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i => Set.univ.pi fun k => s (i, k) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_univ_pi, Prod.forall]
      rfl
    rw [h1, volume_pi, Measure.pi_pi, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ => by rw [volume_pi, Measure.pi_pi]
  exact h.symm

/-! ### 3. The Gaussian law with frozen sites -/

/-- A field over the sites of `S`, extended by zero. -/
noncomputable def sechExt {A : Type*} (S : Finset A) {d : ℕ} [DecidablePred (· ∈ S)]
    (y : {z // z ∈ S} → Fin d → ℝ) : EuclideanSpace ℝ (A × Fin d) :=
  WithLp.toLp 2 fun p => if h : p.1 ∈ S then y ⟨p.1, h⟩ p.2 else 0

lemma sech_meas_ext {A : Type*} [Fintype A] (S : Finset A) {d : ℕ} [DecidablePred (· ∈ S)] :
    Measurable (sechExt S (d := d)) := by
  unfold sechExt
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p => ?_)
  by_cases h : p.1 ∈ S
  · simp only [h, dite_eq_left]; fun_prop
  · simp only [h, dite_eq_right, not_false_eq_true]; fun_prop

section Root

open scoped Matrix.Norms.L2Operator

lemma sech_root {T : Type*} [Fintype T] [DecidableEq T] {C : Matrix T T ℝ} (hC : C.PosDef) :
    ∃ B : Matrix T T ℝ, B * Bᵀ = C := by
  refine ⟨CFC.sqrt C, ?_⟩
  have h : (CFC.sqrt C)ᵀ = CFC.sqrt C := by
    have := (CFC.sqrt_nonneg C).isSelfAdjoint.star_eq
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [h, CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg]

end Root

/-- The linear map with covariance `B Bᵀ` for each color, extended by zero. -/
noncomputable def sechMat {A : Type*} (S : Finset A) (d : ℕ) [DecidablePred (· ∈ S)]
    (B : Matrix {z // z ∈ S} {z // z ∈ S} ℝ) : Matrix (A × Fin d) ({z // z ∈ S} × Fin d) ℝ :=
  Matrix.of fun p q => if p.2 = q.2 then if h : p.1 ∈ S then B ⟨p.1, h⟩ q.1 else 0 else 0

lemma sech_mat_mulVec {A : Type*} [DecidableEq A] (S : Finset A) (d : ℕ)
    (B : Matrix {z // z ∈ S} {z // z ∈ S} ℝ) (x : {z // z ∈ S} × Fin d → ℝ) :
    (WithLp.toLp 2 (sechMat S d B *ᵥ x) : EuclideanSpace ℝ (A × Fin d)) =
      sechExt S (Function.curry (Matrix.toLin' (B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) x)) := by
  unfold sechExt
  congr 1
  funext p
  simp only [Matrix.mulVec, dotProduct, sechMat, Matrix.of_apply, Function.curry_apply,
    Matrix.toLin'_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  by_cases h : p.1 ∈ S
  · simp only [h, dite_eq_left]
    exact Finset.sum_congr rfl fun q _ => by by_cases h2 : p.2 = q.2 <;> simp [h2]
  · simp [h]

lemma sech_mat_mul {A : Type*} [DecidableEq A] (S : Finset A) (d : ℕ)
    (B : Matrix {z // z ∈ S} {z // z ∈ S} ℝ) :
    sechMat S d B * (sechMat S d B)ᵀ = Matrix.of fun p p' : A × Fin d => if p.2 = p'.2 then
      (if hx : p.1 ∈ S then if hy : p'.1 ∈ S then (B * Bᵀ) ⟨p.1, hx⟩ ⟨p'.1, hy⟩ else 0 else 0) else 0 := by
  ext p p'
  simp only [Matrix.mul_apply, sechMat, Matrix.transpose_apply, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases h1 : p.1 ∈ S
  · by_cases h2 : p'.1 ∈ S
    · by_cases h3 : p.2 = p'.2 <;> simp [h1, h2, h3]
    · simp [h1, h2]
  · simp [h1]

/-- The quadratic form of the inverse covariance on the image of `x` is `|x|²`. -/
lemma sech_mat_quad {A : Type*} [DecidableEq A] (S : Finset A) (d : ℕ)
    (B : Matrix {z // z ∈ S} {z // z ∈ S} ℝ) (hB : IsUnit B.det) (x : {z // z ∈ S} × Fin d → ℝ) :
    ∑ s : {z // z ∈ S}, ∑ s' : {z // z ∈ S}, (B * Bᵀ)⁻¹ s s' *
        ∑ a, (WithLp.toLp 2 (sechMat S d B *ᵥ x) : EuclideanSpace ℝ (A × Fin d)) (s.1, a) *
          (WithLp.toLp 2 (sechMat S d B *ᵥ x) : EuclideanSpace ℝ (A × Fin d)) (s'.1, a) =
      ∑ j, x j ^ 2 := by
  have h1 : ∀ (s : {z // z ∈ S}) (a : Fin d),
      (sechMat S d B *ᵥ x) (s.1, a) = (B *ᵥ fun w => x (w, a)) s := by
    intro s a
    simp [Matrix.mulVec, dotProduct, sechMat, Fintype.sum_prod_type]
  simp only [h1]
  have h2 : Bᵀ * (B * Bᵀ)⁻¹ * B = 1 := by
    rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (by rwa [Matrix.det_transpose]),
      Matrix.one_mul, Matrix.nonsing_inv_mul _ hB]
  have h3 : ∀ a : Fin d, ∑ s, ∑ s', (B * Bᵀ)⁻¹ s s' *
      ((B *ᵥ fun w => x (w, a)) s * (B *ᵥ fun w => x (w, a)) s') = ∑ w, x (w, a) ^ 2 := by
    intro a
    calc _ = (B *ᵥ fun w => x (w, a)) ⬝ᵥ ((B * Bᵀ)⁻¹ *ᵥ (B *ᵥ fun w => x (w, a))) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = (fun w => x (w, a)) ⬝ᵥ ((Bᵀ * (B * Bᵀ)⁻¹ * B) *ᵥ fun w => x (w, a)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ Bᵀ,
            Matrix.vecMul_transpose]
      _ = _ := by
          rw [h2, Matrix.one_mulVec, dotProduct]
          exact Finset.sum_congr rfl fun w _ => by ring
  calc _ = ∑ a, ∑ s, ∑ s', (B * Bᵀ)⁻¹ s s' *
      ((B *ᵥ fun w => x (w, a)) s * (B *ᵥ fun w => x (w, a)) s') := by
        simp only [Finset.mul_sum]
        exact (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_congr rfl fun a _ => h3 a, Fintype.sum_prod_type, Finset.sum_comm]

/-- **Density of the Gaussian law with frozen sites.** The weight `exp(Z · C⁻¹ Z / 2)` turns the law into a
multiple of the volume of the coordinates over `S`. The variable in `Ω` is a spectator. -/
lemma sech_gauss_change {A : Type*} [Fintype A] [DecidableEq A] (S : Finset A) (d : ℕ)
    {C : Matrix {z // z ∈ S} {z // z ∈ S} ℝ} (hC : C.PosDef)
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [SigmaFinite ν]
    (F : Ω × EuclideanSpace ℝ (A × Fin d) → ℝ) (hF : Measurable F) :
    ∫ ω, F ω * Real.exp (1 / 2 * ∑ x : {z // z ∈ S}, ∑ y : {z // z ∈ S}, C⁻¹ x y *
        ∑ a, ω.2 (x.1, a) * ω.2 (y.1, a))
        ∂(ν.prod (multivariateGaussian 0 (Matrix.of fun p p' : A × Fin d => if p.2 = p'.2 then
          (if hx : p.1 ∈ S then if hy : p'.1 ∈ S then C ⟨p.1, hx⟩ ⟨p'.1, hy⟩ else 0 else 0) else 0))) =
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ (S.card * d) * (Real.sqrt C.det)⁻¹ ^ d) *
        ∫ ω, F (ω.1, sechExt S ω.2) ∂(ν.prod (volume : Measure ({z // z ∈ S} → Fin d → ℝ))) := by
  obtain ⟨B, rfl⟩ := sech_root hC
  have hdet : 0 < B.det ^ 2 := by
    have := hC.det_pos
    rwa [Matrix.det_mul, Matrix.det_transpose, ← sq] at this
  have hB0 : B.det ≠ 0 := fun h => by simp [h] at hdet
  have hB : IsUnit B.det := isUnit_iff_ne_zero.mpr hB0
  set φ : ({z // z ∈ S} × Fin d → ℝ) → EuclideanSpace ℝ (A × Fin d) :=
    fun x => WithLp.toLp 2 (sechMat S d B *ᵥ x) with hφ
  have hφm : Measurable φ := by fun_prop
  rw [← sech_mat_mul, ← sech_gauss_lin, sech_std_density]
  have hp : MeasurePreserving (Prod.map (id : Ω → Ω) φ)
      (ν.prod ((volume : Measure ({z // z ∈ S} × Fin d → ℝ)).withDensity fun x => ENNReal.ofReal (sechRho x)))
      (ν.prod (((volume : Measure ({z // z ∈ S} × Fin d → ℝ)).withDensity
        fun x => ENNReal.ofReal (sechRho x)).map φ)) := by
    have : IsProbabilityMeasure ((volume : Measure ({z // z ∈ S} × Fin d → ℝ)).withDensity
        fun x => ENNReal.ofReal (sechRho x)) := by
      rw [← sech_std_density]; infer_instance
    exact (MeasurePreserving.id ν).prod ⟨hφm, rfl⟩
  have hwm : Measurable fun ω : Ω × EuclideanSpace ℝ (A × Fin d) =>
      F ω * Real.exp (1 / 2 * ∑ x : {z // z ∈ S}, ∑ y : {z // z ∈ S}, (B * Bᵀ)⁻¹ x y *
        ∑ a, ω.2 (x.1, a) * ω.2 (y.1, a)) := by fun_prop
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hwm.aestronglyMeasurable,
    prod_withDensity_right (sech_meas_rho.ennreal_ofReal)]
  refine (integral_withDensity_eq_integral_toReal_smul
      (f := fun z : Ω × ({z // z ∈ S} × Fin d → ℝ) => ENNReal.ofReal (sechRho z.2))
      ((sech_meas_rho.comp measurable_snd).ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _).trans ?_
  have hpt : ∀ ω : Ω × ({z // z ∈ S} × Fin d → ℝ),
      (ENNReal.ofReal (sechRho ω.2)).toReal • (F (Prod.map id φ ω) *
        Real.exp (1 / 2 * ∑ x : {z // z ∈ S}, ∑ y : {z // z ∈ S}, (B * Bᵀ)⁻¹ x y *
          ∑ a, (Prod.map id φ ω).2 (x.1, a) * (Prod.map id φ ω).2 (y.1, a))) =
        (Real.sqrt (2 * Real.pi))⁻¹ ^ (S.card * d) * F (ω.1, φ ω.2) := by
    intro ω
    rw [ENNReal.toReal_ofReal (sech_rho_nonneg _), smul_eq_mul]
    have h1 := sech_mat_quad S d B hB ω.2
    simp only [Prod.map_apply', id]
    rw [hφ]
    dsimp only
    rw [h1, sechRho, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
    have h2 : Real.exp (-(1 / 2 * ∑ j, ω.2 j ^ 2)) * Real.exp (1 / 2 * ∑ j, ω.2 j ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    linear_combination ((Real.sqrt (2 * Real.pi))⁻¹ ^ (S.card * d) *
      F (ω.1, WithLp.toLp 2 (sechMat S d B *ᵥ ω.2))) * h2
  simp_rw [hpt]
  rw [integral_const_mul, mul_assoc]
  congr 1
  -- the linear change of variables
  let K := B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hK : K.det = B.det ^ d := by simp [K, Matrix.det_kronecker]
  have hK0 : K.det ≠ 0 := by rw [hK]; exact pow_ne_zero _ hB0
  have hψ : MeasurePreserving (fun x : {z // z ∈ S} × Fin d → ℝ => Function.curry (Matrix.toLin' K x))
      volume (ENNReal.ofReal |K.det⁻¹| • (volume : Measure ({z // z ∈ S} → Fin d → ℝ))) := by
    have h1 : MeasurePreserving (Matrix.toLin' K) volume
        (ENNReal.ofReal |K.det⁻¹| • (volume : Measure ({z // z ∈ S} × Fin d → ℝ))) :=
      ⟨(Matrix.toLin' K).continuous_of_finiteDimensional.measurable,
        Real.map_matrix_volume_pi_eq_smul_volume_pi hK0⟩
    exact ((sech_curry {z // z ∈ S} (Fin d)).smul_measure _).comp h1
  have hp2 := (MeasurePreserving.id ν).prod hψ
  rw [Measure.prod_smul_right] at hp2
  have h3 : (∫ ω, F (ω.1, φ ω.2) ∂(ν.prod (volume : Measure ({z // z ∈ S} × Fin d → ℝ)))) =
      ∫ ω, F (ω.1, sechExt S ω.2) ∂(ENNReal.ofReal |K.det⁻¹| •
        ν.prod (volume : Measure ({z // z ∈ S} → Fin d → ℝ))) := by
    rw [← hp2.map_eq, integral_map hp2.measurable.aemeasurable]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [hφ, Prod.map_fst, Prod.map_snd, id]
      rw [sech_mat_mulVec]
    · exact (hF.comp (measurable_fst.prodMk ((sech_meas_ext S).comp measurable_snd))).aestronglyMeasurable
  rw [h3, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  congr 1
  rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self_eq_abs, hK, abs_inv, abs_pow, inv_pow]

end PCMMassGap
