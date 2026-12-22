-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
import Mathlib

/-!
# Section 3, the gas of one step: marginals and independence of product and Gaussian laws

No integrability is assumed: the integral of a product of independent functions is the product of the integrals.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory Classical

/-! ### 1. Product laws -/

section Pi

variable {A κ X : Type*} [Fintype A] [Fintype κ] [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Marginal of a power along an injective map of the indices. -/
lemma exa_pi_marginal {f : κ → A} (hf : Function.Injective f) :
    (Measure.pi fun _ : A => μ).map (fun x k => x (f k)) = Measure.pi fun _ : κ => μ := by
  have h1 : iIndepFun (fun (i : A) (ω : A → X) => ω i) (Measure.pi fun _ : A => μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.precomp hf
  have h3 := (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply (f k)).aemeasurable)).1 h2
  refine h3.trans ?_
  congr 1
  funext k
  exact (measurePreserving_eval (fun _ : A => μ) (f k)).map_eq

/-- Restrictions to disjoint sets of indices are independent. -/
lemma exa_pi_indep {κ' : Type*} [Fintype κ'] {f : κ → A} {g : κ' → A} (hfg : ∀ k l, f k ≠ g l) :
    IndepFun (fun (x : A → X) k => x (f k)) (fun x l => x (g l)) (Measure.pi fun _ : A => μ) := by
  have h1 : iIndepFun (fun (i : A) (ω : A → X) => ω i) (Measure.pi fun _ : A => μ) :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 := h1.indepFun_finset (Finset.univ.image f) (Finset.univ.image g) (by
    rw [Finset.disjoint_left]
    rintro a ha hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hb
    exact hfg k l hl.symm) fun i => measurable_pi_apply i
  refine h2.comp (φ := fun y k => y ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k)⟩)
    (ψ := fun y l => y ⟨g l, Finset.mem_image_of_mem g (Finset.mem_univ l)⟩) ?_ ?_
  · exact measurable_pi_iff.2 fun k => measurable_pi_apply _
  · exact measurable_pi_iff.2 fun k => measurable_pi_apply _

end Pi

/-- Independence on two factors gives independence on the product. -/
lemma exa_prod_indep {Ω₁ Ω₂ X₁ X₂ Y₁ Y₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace X₁]
    [MeasurableSpace X₂] [MeasurableSpace Y₁] [MeasurableSpace Y₂] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f₁ : Ω₁ → X₁} {g₁ : Ω₁ → Y₁} {f₂ : Ω₂ → X₂} {g₂ : Ω₂ → Y₂}
    (hf₁ : Measurable f₁) (hg₁ : Measurable g₁) (hf₂ : Measurable f₂) (hg₂ : Measurable g₂)
    (h₁ : IndepFun f₁ g₁ μ) (h₂ : IndepFun f₂ g₂ ν) :
    IndepFun (fun ω : Ω₁ × Ω₂ => (f₁ ω.1, f₂ ω.2)) (fun ω => (g₁ ω.1, g₂ ω.2)) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hF : Measurable fun ω : Ω₁ × Ω₂ => (f₁ ω.1, f₂ ω.2) := (hf₁.comp measurable_fst).prodMk (hf₂.comp measurable_snd)
  have hG : Measurable fun ω : Ω₁ × Ω₂ => (g₁ ω.1, g₂ ω.2) := (hg₁.comp measurable_fst).prodMk (hg₂.comp measurable_snd)
  let φ : X₁ → ℝ≥0∞ := fun x => (ν.map f₂) (Prod.mk x ⁻¹' s)
  let ψ : Y₁ → ℝ≥0∞ := fun y => (ν.map g₂) (Prod.mk y ⁻¹' t)
  have hpf : IsProbabilityMeasure (ν.map f₂) := inferInstance
  have hpg : IsProbabilityMeasure (ν.map g₂) := inferInstance
  have hφ : Measurable φ := measurable_measure_prodMk_left hs
  have hψ : Measurable ψ := measurable_measure_prodMk_left ht
  have e1 : ∀ a, ν (Prod.mk a ⁻¹' ((fun ω : Ω₁ × Ω₂ => (f₁ ω.1, f₂ ω.2)) ⁻¹' s)) = φ (f₁ a) := fun a => by
    change _ = (ν.map f₂) _
    rw [Measure.map_apply hf₂ (measurable_prodMk_left hs)]; rfl
  have e2 : ∀ a, ν (Prod.mk a ⁻¹' ((fun ω : Ω₁ × Ω₂ => (g₁ ω.1, g₂ ω.2)) ⁻¹' t)) = ψ (g₁ a) := fun a => by
    change _ = (ν.map g₂) _
    rw [Measure.map_apply hg₂ (measurable_prodMk_left ht)]; rfl
  have e3 : ∀ a, ν (Prod.mk a ⁻¹' ((fun ω : Ω₁ × Ω₂ => (f₁ ω.1, f₂ ω.2)) ⁻¹' s ∩
      (fun ω : Ω₁ × Ω₂ => (g₁ ω.1, g₂ ω.2)) ⁻¹' t)) = φ (f₁ a) * ψ (g₁ a) := fun a => by
    have h3 := (indepFun_iff_measure_inter_preimage_eq_mul.1 h₂) (Prod.mk (f₁ a) ⁻¹' s) (Prod.mk (g₁ a) ⁻¹' t)
      (measurable_prodMk_left hs) (measurable_prodMk_left ht)
    rw [← e1, ← e2]
    exact h3
  rw [Measure.prod_apply ((hF hs).inter (hG ht)), Measure.prod_apply (hF hs), Measure.prod_apply (hG ht)]
  simp only [e1, e2, e3]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (hφ.comp hf₁).aemeasurable (hψ.comp hg₁).aemeasurable
    (h₁.comp hφ hψ)

/-! ### 2. Gaussian laws -/

section Gauss

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Marginal of a centered Gaussian law. -/
lemma exa_gauss_marginal {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (f : κ → ι) :
    (multivariateGaussian 0 S).map (fun Z : EuclideanSpace ℝ ι => WithLp.toLp 2 fun k => Z (f k)) =
      multivariateGaussian 0 (S.submatrix f f) := by
  have hmeas : Measurable fun Z : EuclideanSpace ℝ ι => WithLp.toLp 2 fun k => Z (f k) := by fun_prop
  have hS' : (S.submatrix f f).PosSemidef := hS.submatrix f
  have : IsProbabilityMeasure ((multivariateGaussian 0 S).map
      (fun Z : EuclideanSpace ℝ ι => WithLp.toLp 2 fun k => Z (f k))) := inferInstance
  refine Measure.ext_of_charFun ?_
  funext t
  let s : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => ∑ k, if f k = i then t k else 0
  have hin : ∀ Z : EuclideanSpace ℝ ι, inner ℝ (WithLp.toLp 2 fun k => Z (f k) : EuclideanSpace ℝ κ) t = inner ℝ Z s := by
    intro Z
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s]
    have : ∀ i, (∑ k, if f k = i then t k else 0) * Z i = ∑ k, if f k = i then t k * Z i else 0 := fun i => by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_comm]
    simp
  have h1 : charFun ((multivariateGaussian 0 S).map (fun Z : EuclideanSpace ℝ ι => WithLp.toLp 2 fun k => Z (f k))) t =
      charFun (multivariateGaussian 0 S) s := by
    rw [charFun_apply, charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
    simp only [hin]
  rw [h1, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  have h2 : s.ofLp ⬝ᵥ S *ᵥ s.ofLp = t.ofLp ⬝ᵥ (S.submatrix f f) *ᵥ t.ofLp := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, s]
    have key : ∀ g : ι → ℝ, ∑ i, (∑ k, if f k = i then t k else 0) * g i = ∑ k, t k * g (f k) := by
      intro g
      have : ∀ i, (∑ k, if f k = i then t k else 0) * g i = ∑ k, if f k = i then t k * g i else 0 := fun i => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      simp only [this]
      rw [Finset.sum_comm]
      simp
    rw [key fun i => ∑ j, S i j * ∑ k, if f k = j then t k else 0]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have h3 := key fun j => S (f k) j
    simp only [mul_comm] at h3 ⊢
    exact h3
  rw [h2]
  simp

/-- Coordinates without covariance are independent. -/
lemma exa_gauss_indep {κ' : Type*} [Fintype κ'] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {f : κ → ι} {g : κ' → ι}
    (h0 : ∀ k l, S (f k) (g l) = 0) :
    IndepFun (fun (Z : EuclideanSpace ℝ ι) k => Z (f k)) (fun Z l => Z (g l)) (multivariateGaussian 0 S) := by
  refine HasGaussianLaw.indepFun_of_covariance_eval (X := fun k (Z : EuclideanSpace ℝ ι) => Z (f k))
    (Y := fun l (Z : EuclideanSpace ℝ ι) => Z (g l)) ?_ fun k l => ?_
  · have hid : HasGaussianLaw (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (multivariateGaussian 0 S) := by
      refine ⟨aemeasurable_id, ?_⟩
      rw [Measure.map_id]
      infer_instance
    let L : EuclideanSpace ℝ ι →L[ℝ] (κ → ℝ) × (κ' → ℝ) :=
      (ContinuousLinearMap.pi fun k => EuclideanSpace.proj (f k)).prod
        (ContinuousLinearMap.pi fun l => EuclideanSpace.proj (g l))
    exact hid.map L
  · rw [covariance_eval_multivariateGaussian hS]
    exact h0 k l

end Gauss

/-! ### 3. Integrals that read marginals only -/

/-- Two functions that are the same function of two random variables with the same law have the same integral. -/
lemma exa_integral_law {Ω Ω' W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace W] {ν : Measure Ω}
    {ν' : Measure Ω'} {r : Ω → W} {r' : Ω' → W} (hr : Measurable r) (hr' : Measurable r')
    (hlaw : ν.map r = ν'.map r') {G : Ω → ℝ} {G' : Ω' → ℝ} (hG : Measurable G) {e : W → Ω} (he : Measurable e)
    (her : ∀ ω, G (e (r ω)) = G ω) (her' : ∀ ω', G (e (r' ω')) = G' ω') : ∫ ω, G ω ∂ν = ∫ ω', G' ω' ∂ν' := by
  have hg : Measurable fun w => G (e w) := hG.comp he
  calc ∫ ω, G ω ∂ν = ∫ ω, G (e (r ω)) ∂ν := by simp only [her]
    _ = ∫ w, G (e w) ∂(ν.map r) := (integral_map hr.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ w, G (e w) ∂(ν'.map r') := by rw [hlaw]
    _ = ∫ ω', G (e (r' ω')) ∂ν' := integral_map hr'.aemeasurable hg.aestronglyMeasurable
    _ = _ := by simp only [her']

/-- Functions of independent variables have uncorrelated integrals. -/
lemma exa_integral_indep {Ω W₁ W₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace W₁] [MeasurableSpace W₂] {ν : Measure Ω}
    {r₁ : Ω → W₁} {r₂ : Ω → W₂} (hind : IndepFun r₁ r₂ ν) (hr₁ : Measurable r₁) (hr₂ : Measurable r₂)
    {G₁ G₂ : Ω → ℝ} (hG₁ : Measurable G₁) (hG₂ : Measurable G₂)
    {e₁ : W₁ → Ω} {e₂ : W₂ → Ω} (he₁ : Measurable e₁) (he₂ : Measurable e₂) (h₁ : ∀ ω, G₁ (e₁ (r₁ ω)) = G₁ ω)
    (h₂ : ∀ ω, G₂ (e₂ (r₂ ω)) = G₂ ω) : ∫ ω, G₁ ω * G₂ ω ∂ν = (∫ ω, G₁ ω ∂ν) * ∫ ω, G₂ ω ∂ν := by
  have h3 : IndepFun (fun ω => G₁ (e₁ (r₁ ω))) (fun ω => G₂ (e₂ (r₂ ω))) ν :=
    hind.comp (φ := fun w => G₁ (e₁ w)) (ψ := fun w => G₂ (e₂ w)) (hG₁.comp he₁) (hG₂.comp he₂)
  have h4 := h3.integral_fun_mul_eq_mul_integral (hG₁.comp (he₁.comp hr₁)).aestronglyMeasurable
    (hG₂.comp (he₂.comp hr₂)).aestronglyMeasurable
  simpa only [h₁, h₂] using h4

end PCMMassGap
