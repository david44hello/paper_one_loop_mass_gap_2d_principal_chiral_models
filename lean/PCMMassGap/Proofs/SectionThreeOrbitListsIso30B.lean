-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitInv30B
public import PCMMassGap.Proofs.GroupBlockGeometry30B
import Mathlib

/-!
# Section 3, the canonical orbit: tensors of degree one and two that are invariant under the adjoint action

`lst_iso_one`: an invariant vector is zero. `lst_iso_two`: an invariant bilinear form is a multiple of the scalar product.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}

/-- The pairing with a fixed matrix as a linear map. -/
noncomputable def lst_pair {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ where
  toFun B := frobInner A B
  map_add' B C := by unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' c B := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; rfl

/-- Generator of the adjoint action in coordinates. -/
noncomputable def lst_gen (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (y v : Fin M.dim → ℝ) (a : Fin M.dim) : ℝ :=
  ∑ b, frobInner (T a) (matAd (lieElt T y) (T b)) * v b

section Deriv

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Derivative of the adjoint action at the identity. -/
lemma lst_deriv_adCoord (hT : IsLieFrame M T) (y : Fin M.dim → ℝ) (a b : Fin M.dim) :
    HasDerivAt (fun s : ℝ => adCoord M T (expG M T (s • y)) a b)
      (frobInner (T a) (matAd (lieElt T y) (T b))) 0 := by
  have hskew : (lieElt T y)ᴴ = -lieElt T y := by
    unfold lieElt
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_smul, hT.skew, Complex.star_def, Complex.conj_ofReal, smul_neg]
  have h0 : ∀ s : ℝ, M.ρ (expG M T (s • y)) = NormedSpace.exp (s • lieElt T y) := fun s => by
    rw [hT.rho_expG]
    congr 1
    unfold lieElt
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Complex.coe_smul, smul_smul]
    simp
  have h0' : ∀ s : ℝ, (M.ρ (expG M T (s • y)))ᴴ = NormedSpace.exp (s • -lieElt T y) := fun s => by
    rw [h0, ← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hskew]
    simp
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lieElt T y) 0
  have h3 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-lieElt T y) 0
  have h4 := (h2.mul_const (T b)).mul h3
  have h5 := (LinearMap.toContinuousLinearMap (lst_pair (T a))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  rw [zero_smul, zero_smul, NormedSpace.exp_zero, one_mul, one_mul, one_mul, mul_one] at h5
  have h6 : (fun s : ℝ => adCoord M T (expG M T (s • y)) a b) =
      (LinearMap.toContinuousLinearMap (lst_pair (T a))) ∘
        ((fun s : ℝ => NormedSpace.exp (s • lieElt T y) * T b) * fun s : ℝ => NormedSpace.exp (s • -lieElt T y)) := by
    funext s
    unfold adCoord
    rw [h0', h0]; rfl
  rw [h6]
  refine h5.congr_deriv ?_
  change frobInner (T a) _ = _
  congr 1
  unfold matAd
  rw [mul_neg, ← sub_eq_add_neg]

end Deriv

lemma lst_deriv_adAct (hT : IsLieFrame M T) (y v : Fin M.dim → ℝ) (a : Fin M.dim) :
    HasDerivAt (fun s : ℝ => adAct T (expG M T (s • y)) v a) (lst_gen T y v a) 0 := by
  unfold adAct lst_gen
  exact HasDerivAt.fun_sum fun b _ => (lst_deriv_adCoord hT y a b).mul_const (v b)

lemma lst_adAct_zero (hT : IsLieFrame M T) (y v : Fin M.dim → ℝ) : adAct T (expG M T ((0 : ℝ) • y)) v = v := by
  funext a
  unfold adAct adCoord
  rw [zero_smul, expG_zero]
  simp [hT.orth]

/-- Coordinates of a matrix. -/
noncomputable def lst_co (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (a : Fin M.dim) : ℝ := frobInner (T a) X

lemma lst_co_lieElt (hT : IsLieFrame M T) (v : Fin M.dim → ℝ) : lst_co T (lieElt T v) = v := by
  funext a
  change lst_pair (T a) (lieElt T v) = v a
  unfold lieElt
  rw [map_sum]
  have h1 : ∀ b, lst_pair (T a) ((v b : ℂ) • T b) = v b * if a = b then 1 else 0 := fun b => by
    rw [Complex.coe_smul, map_smul, smul_eq_mul, ← hT.orth]; rfl
  rw [Finset.sum_congr rfl fun b _ => h1 b]
  simp

lemma lst_lieElt_mem (v : Fin M.dim → ℝ) : lieElt T v ∈ Submodule.span ℝ (Set.range T) := by
  unfold lieElt
  refine Submodule.sum_mem _ fun a _ => ?_
  rw [Complex.coe_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- The generator is the commutator. -/
lemma lst_gen_co (hT : IsLieFrame M T) {X V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) (hV : V ∈ Submodule.span ℝ (Set.range T)) :
    lst_gen T (lst_co T X) (lst_co T V) = lst_co T (matAd X V) := by
  have hX' : lieElt T (lst_co T X) = X := lieElt_of_mem_span hT.orth hX
  have hV' : lieElt T (lst_co T V) = V := lieElt_of_mem_span hT.orth hV
  funext a
  unfold lst_gen
  rw [hX']
  change _ = lst_pair (T a) (matAd X V)
  conv_rhs => rw [← hV']
  have h3 : matAd X (lieElt T (lst_co T V)) = ∑ b, lst_co T V b • matAd X (T b) := by
    unfold matAd lieElt
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  rw [h3, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]; rfl

/-- **An invariant vector is zero.** -/
theorem lst_iso_one (hT : IsLieFrame M T) (c : Fin M.dim → ℝ)
    (h : ∀ (u : M.G) (v : Fin M.dim → ℝ), ∑ a, c a * adAct T u v a = ∑ a, c a * v a) : c = 0 := by
  let ℓ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ := ∑ a, c a • lst_pair (T a)
  have hℓ : ∀ X, ℓ X = ∑ a, c a * lst_co T X a := fun X => by
    simp only [ℓ, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]; rfl
  have h0 := ad_invariant_linear_form_eq_zero M T hT.skew hT.orth hT.closed hT.simple hT.casimir ℓ fun X hX Y hY => by
    rw [hℓ, ← lst_gen_co hT hX hY]
    have h1 : HasDerivAt (fun s : ℝ => ∑ a, c a * adAct T (expG M T (s • lst_co T X)) (lst_co T Y) a)
        (∑ a, c a * lst_gen T (lst_co T X) (lst_co T Y) a) 0 :=
      HasDerivAt.fun_sum fun a _ => (lst_deriv_adAct hT _ _ a).const_mul (c a)
    simp only [h] at h1
    exact h1.unique (hasDerivAt_const _ _)
  funext a
  have h1 := h0 (T a) (Submodule.subset_span ⟨a, rfl⟩)
  rw [hℓ] at h1
  unfold lst_co at h1
  simpa [hT.orth] using h1

/-- **An invariant bilinear form is a multiple of the scalar product.** -/
theorem lst_iso_two (hT : IsLieFrame M T) (b : Fin M.dim → Fin M.dim → ℝ)
    (h : ∀ (u : M.G) (v w : Fin M.dim → ℝ), ∑ a, ∑ a', b a a' * (adAct T u v a * adAct T u w a') =
      ∑ a, ∑ a', b a a' * (v a * w a')) : ∃ c : ℝ, ∀ a a', b a a' = if a = a' then c else 0 := by
  let Q : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] Matrix (Fin M.repDim) (Fin M.repDim) ℂ →ₗ[ℝ] ℝ :=
    ∑ a, ∑ a', b a a' • (LinearMap.mul ℝ ℝ).compl₁₂ (lst_pair (T a)) (lst_pair (T a'))
  have hQ : ∀ X Y, Q X Y = ∑ a, ∑ a', b a a' * (lst_co T X a * lst_co T Y a') := fun X Y => by
    simp only [Q, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.compl₁₂_apply, LinearMap.mul_apply']
    rfl
  obtain ⟨c, hc⟩ := ad_invariant_bilinear_eq_smul_frobInner M T hT.skew hT.orth hT.closed hT.simple hT.casimir Q
    fun X hX Y hY Z hZ => by
      rw [hQ, hQ, ← lst_gen_co hT hX hY, ← lst_gen_co hT hX hZ]
      have h1 : HasDerivAt (fun s : ℝ => ∑ a, ∑ a', b a a' * (adAct T (expG M T (s • lst_co T X)) (lst_co T Y) a *
          adAct T (expG M T (s • lst_co T X)) (lst_co T Z) a'))
          (∑ a, ∑ a', b a a' * (lst_gen T (lst_co T X) (lst_co T Y) a * lst_co T Z a' +
            lst_co T Y a * lst_gen T (lst_co T X) (lst_co T Z) a')) 0 := by
        refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun a' _ => ?_
        have h2 := ((lst_deriv_adAct hT (lst_co T X) (lst_co T Y) a).mul
          (lst_deriv_adAct hT (lst_co T X) (lst_co T Z) a')).const_mul (b a a')
        rw [lst_adAct_zero hT, lst_adAct_zero hT] at h2
        exact h2
      simp only [h] at h1
      have h3 := h1.unique (hasDerivAt_const _ _)
      rw [← h3, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a' _ => by ring
  refine ⟨c, fun a a' => ?_⟩
  have h1 := hc (T a) (Submodule.subset_span ⟨a, rfl⟩) (T a') (Submodule.subset_span ⟨a', rfl⟩)
  rw [hQ, hT.orth] at h1
  unfold lst_co at h1
  simp only [hT.orth] at h1
  simpa using h1

end PCMMassGap
