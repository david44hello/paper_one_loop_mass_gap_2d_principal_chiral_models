-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitComp30B
public import PCMMassGap.Proofs.SectionThreeStep30B
import Mathlib

/-!
# Section 3, the canonical orbit: the smooth maps in the vertices

* `contDiff_expMat`: the entries of `exp(∑ x_a T_a)`.
* `contDiff_tangentError`: the orthogonality of the error to the tangent space is a smooth equation. The nearest-point
  projection near the identity is its implicit function (`v1.tex` lines 845-852).
* `contDiffAt_logHaar`: the logarithm of the Haar density.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### Bilinearity of the Frobenius product -/

section Bilinear

variable {N : ℕ}

lemma frobInner_add_right_oc (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B + C) = frobInner A B + frobInner A C := by
  simp [frobInner, Matrix.mul_add, Matrix.trace_add]

lemma frobInner_sub_right_oc (A B C : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B - C) = frobInner A B - frobInner A C := by
  simp [frobInner, Matrix.mul_sub, Matrix.trace_sub]

lemma frobInner_smul_right_oc (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  simp [frobInner, Matrix.trace_smul]

lemma frobInner_comm_oc (A B : Matrix (Fin N) (Fin N) ℂ) : frobInner A B = frobInner B A := by
  unfold frobInner
  have h : (Aᴴ * B)ᴴ = Bᴴ * A := by simp [Matrix.conjTranspose_mul]
  rw [← h, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

lemma frobInner_smul_left_oc (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  rw [frobInner_comm_oc, frobInner_smul_right_oc, frobInner_comm_oc]

lemma frobInner_sum_right_oc {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : ι → Matrix (Fin N) (Fin N) ℂ) : frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frobInner_add_right_oc, ih]

lemma frobInner_sum_left_oc {ι : Type*} (s : Finset ι) (A : Matrix (Fin N) (Fin N) ℂ)
    (B : ι → Matrix (Fin N) (Fin N) ℂ) : frobInner (∑ i ∈ s, B i) A = ∑ i ∈ s, frobInner (B i) A := by
  rw [frobInner_comm_oc, frobInner_sum_right_oc]
  exact Finset.sum_congr rfl fun i _ => frobInner_comm_oc _ _

lemma frobNormSq_sub_oc (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A - B) = frobNormSq A - 2 * frobInner B A + frobNormSq B := by
  have h1 : ∀ C : Matrix (Fin N) (Fin N) ℂ, frobNormSq C = frobInner C C := fun C => rfl
  rw [h1, h1, h1, frobInner_sub_right_oc, frobInner_comm_oc (A - B) A, frobInner_comm_oc (A - B) B,
    frobInner_sub_right_oc, frobInner_sub_right_oc, frobInner_comm_oc A B]
  ring

end Bilinear

/-- The Lie algebra element with coordinates `x`. -/
def lieElt {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a, (x a : ℂ) • T a

/-- The group element with coordinates `x`, as a matrix. -/
noncomputable def expMat {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    Matrix (Fin N) (Fin N) ℂ := NormedSpace.exp (lieElt T x)

lemma IsLieFrame.rho_expG_eq {M : PCMGroupRep}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hT : IsLieFrame M T)
    (y : Fin M.dim → ℝ) : M.ρ (expG M T y) = expMat T y := hT.rho_expG y

lemma expMat_zero {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) : expMat T 0 = 1 := by
  unfold expMat lieElt; simp

section Norm

open scoped Matrix.Norms.Operator

/-- The exponential chart is smooth. -/
lemma contDiff_expMat {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (expMat T) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (lieElt T) := by
    let f : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
      { toFun := lieElt T
        map_add' := fun x y => by
          unfold lieElt
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ => by
            rw [Pi.add_apply, Complex.ofReal_add, add_smul]
        map_smul' := fun c x => by
          unfold lieElt
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by ext i j; simp [mul_assoc] }
    exact (LinearMap.toContinuousLinearMap f).contDiff
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : Matrix (Fin N) (Fin N) ℂ → _) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
  exact h2.comp h1

/-- An entry of a matrix is a smooth function of the matrix. -/
lemma contDiff_entry {N : ℕ} (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
  let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (LinearMap.toContinuousLinearMap f).contDiff

lemma frobInner_eq_sum {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B = ∑ i, ∑ j, ((A j i).re * (B j i).re + (A j i).im * (B j i).im) := by
  unfold frobInner
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma contDiff_frobInner {N : ℕ} : ContDiff ℝ (⊤ : ℕ∞)
    (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => frobInner p.1 p.2) := by
  simp only [frobInner_eq_sum]
  have h1 : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.1 j i) := fun i j =>
    (contDiff_entry j i).comp contDiff_fst
  have h2 : ∀ i j, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.2 j i) := fun i j =>
    (contDiff_entry j i).comp contDiff_snd
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  exact ((Complex.reCLM.contDiff.comp (h1 i j)).mul (Complex.reCLM.contDiff.comp (h2 i j))).add
    ((Complex.imCLM.contDiff.comp (h1 i j)).mul (Complex.imCLM.contDiff.comp (h2 i j)))

lemma contDiff_frobInner_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {f g : E → Matrix (Fin N) (Fin N) ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) fun x => frobInner (f x) (g x) := by
  simp only [frobInner_eq_sum]
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x => f x j i := (contDiff_entry j i).comp hf
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x => g x j i := (contDiff_entry j i).comp hg
  exact ((Complex.reCLM.contDiff.comp h1).mul (Complex.reCLM.contDiff.comp h2)).add
    ((Complex.imCLM.contDiff.comp h1).mul (Complex.imCLM.contDiff.comp h2))

/-! ### The nearest-point projection -/

/-- Real coordinates of a complex matrix. -/
abbrev MatIdx (N : ℕ) := Fin N × Fin N × Bool

/-- The matrix with real coordinates `x`. -/
def matOf {N : ℕ} (x : MatIdx N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ⟨x (i, j, false), x (i, j, true)⟩

/-- The real coordinates of a matrix. -/
def matCoord {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (k : MatIdx N) : ℝ :=
  if k.2.2 then (A k.1 k.2.1).im else (A k.1 k.2.1).re

lemma matOf_matCoord {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : matOf (matCoord A) = A := by
  ext i j
  simp [matOf, matCoord]

lemma matOf_zero {N : ℕ} : matOf (0 : MatIdx N → ℝ) = 0 := by
  ext i j; simp [matOf]; rfl

lemma contDiff_matOf {N : ℕ} : ContDiff ℝ (⊤ : ℕ∞) (matOf (N := N)) := by
  let f : (MatIdx N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := matOf
      map_add' := fun x y => by ext i j; apply Complex.ext <;> simp [matOf]
      map_smul' := fun c x => by ext i j; apply Complex.ext <;> simp [matOf] }
  exact (LinearMap.toContinuousLinearMap f).contDiff

/-- The error of a point `exp(ξ)` near `1 + matOf x` in the tangent directions at this point. -/
noncomputable def tangentError {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ)
    (p : (MatIdx N → ℝ) × (Fin d → ℝ)) (a : Fin d) : ℝ :=
  frobInner (T a * expMat T p.2) (1 + matOf p.1 - expMat T p.2)

set_option maxHeartbeats 800000 in
lemma contDiff_tangentError {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (tangentError T) := by
  refine contDiff_pi.mpr fun a => ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : (MatIdx N → ℝ) × (Fin d → ℝ) => expMat T p.2 :=
    (contDiff_expMat T).comp contDiff_snd
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun p : (MatIdx N → ℝ) × (Fin d → ℝ) => matOf p.1 :=
    contDiff_matOf.comp contDiff_fst
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun p : (MatIdx N → ℝ) × (Fin d → ℝ) => T a * expMat T p.2 :=
    contDiff_const.mul h1
  have h4 : ContDiff ℝ (⊤ : ℕ∞) fun p : (MatIdx N → ℝ) × (Fin d → ℝ) =>
      1 + matOf p.1 - expMat T p.2 := (contDiff_const.add h2).sub h1
  exact contDiff_frobInner_comp h3 h4

lemma tangentError_zero {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) :
    tangentError T (0, 0) = 0 := by
  funext a
  unfold tangentError
  simp only [expMat_zero, matOf_zero, add_zero, sub_self, Pi.zero_apply]
  unfold frobInner; simp

lemma hasDerivAt_expMat {d N : ℕ} (T : Fin d → Matrix (Fin N) (Fin N) ℂ) (x : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => expMat T (t • x)) (lieElt T x) 0 := by
  have h : ∀ t : ℝ, expMat T (t • x) = NormedSpace.exp (t • lieElt T x) := fun t => by
    unfold expMat lieElt
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ext i j; simp [mul_assoc]
  simp only [h]
  have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (lieElt T x) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
  exact h1

lemma frobInner_lieElt {d N : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) (a : Fin d) (x : Fin d → ℝ) :
    frobInner (T a) (lieElt T x) = x a := by
  unfold lieElt
  rw [frobInner_sum_right_oc]
  simp only [frobInner_smul_right_oc, horth]
  simp

/-- The partial derivative of the tangential error in the group coordinates is `-1`. -/
lemma fderiv_tangentError_inr {d N : ℕ} {T : Fin d → Matrix (Fin N) (Fin N) ℂ}
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) :
    fderiv ℝ (tangentError T) (0, 0) ∘L ContinuousLinearMap.inr ℝ (MatIdx N → ℝ) (Fin d → ℝ) =
      -ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  refine ContinuousLinearMap.ext fun η => ?_
  have hF : HasFDerivAt (tangentError T) (fderiv ℝ (tangentError T) (0, 0)) (0, 0) :=
    ((contDiff_tangentError T).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => ((0, t • η) : (MatIdx N → ℝ) × (Fin d → ℝ))) (0, η) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => t • η) η 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const η
    exact (hasDerivAt_const (0 : ℝ) (0 : MatIdx N → ℝ)).prodMk h1
  have h0 : ((0, (0 : ℝ) • η) : (MatIdx N → ℝ) × (Fin d → ℝ)) = (0, 0) := by simp
  have h2 : HasDerivAt (fun t : ℝ => tangentError T (0, t • η))
      (fderiv ℝ (tangentError T) (0, 0) (0, η)) 0 := by
    have hF' : HasFDerivAt (tangentError T) (fderiv ℝ (tangentError T) (0, 0))
        ((0, (0 : ℝ) • η) : (MatIdx N → ℝ) × (Fin d → ℝ)) := by rw [h0]; exact hF
    exact hF'.comp_hasDerivAt (0 : ℝ) hline
  -- the same derivative, computed directly
  have h3 : HasDerivAt (fun t : ℝ => tangentError T (0, t • η)) (-η) 0 := by
    refine hasDerivAt_pi.mpr fun a => ?_
    have hE := hasDerivAt_expMat T η
    have hB : HasFDerivAt (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
        frobInner p.1 p.2) (fderiv ℝ (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ =>
          frobInner p.1 p.2) (T a, 0)) (T a, 0) :=
      (contDiff_frobInner.differentiable (by simp)).differentiableAt.hasFDerivAt
    -- expand by hand: both factors are differentiable and the second one vanishes at zero
    have hval : ∀ t : ℝ, tangentError T (0, t • η) a =
        ∑ i, ∑ j, (((T a * expMat T (t • η)) j i).re * ((1 - expMat T (t • η)) j i).re +
          ((T a * expMat T (t • η)) j i).im * ((1 - expMat T (t • η)) j i).im) := fun t => by
      unfold tangentError
      rw [matOf_zero, add_zero, frobInner_eq_sum]
    have hent : ∀ (D : ℝ → Matrix (Fin N) (Fin N) ℂ) (D' : Matrix (Fin N) (Fin N) ℂ),
        HasDerivAt D D' 0 → ∀ i j, HasDerivAt (fun t => (D t i j).re) (D' i j).re 0 ∧
          HasDerivAt (fun t => (D t i j).im) (D' i j).im 0 := fun D D' hD i j => by
      let f : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
        { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have h4 : HasDerivAt (fun t => D t i j) (D' i j) 0 :=
        (LinearMap.toContinuousLinearMap f).hasFDerivAt.comp_hasDerivAt 0 hD
      exact ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h4,
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h4⟩
    have hA := hent _ _ (hE.const_mul (T a))
    have hC := hent _ _ ((hasDerivAt_const (0 : ℝ) (1 : Matrix (Fin N) (Fin N) ℂ)).sub hE)
    have hsum : HasDerivAt (fun t : ℝ => ∑ i, ∑ j,
        (((T a * expMat T (t • η)) j i).re * ((1 - expMat T (t • η)) j i).re +
          ((T a * expMat T (t • η)) j i).im * ((1 - expMat T (t • η)) j i).im))
        (∑ i, ∑ j, ((T a j i).re * ((0 - lieElt T η) j i).re +
          (T a j i).im * ((0 - lieElt T η) j i).im)) 0 := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      have h5 := ((hA j i).1.mul (hC j i).1).add ((hA j i).2.mul (hC j i).2)
      convert h5 using 1
      simp [expMat_zero]
    have h6 : (∑ i, ∑ j, ((T a j i).re * ((0 - lieElt T η) j i).re +
          (T a j i).im * ((0 - lieElt T η) j i).im)) = (-η) a := by
      rw [← frobInner_eq_sum, zero_sub, Pi.neg_apply, ← frobInner_lieElt horth a η]
      have := frobInner_smul_right_oc (-1) (T a) (lieElt T η)
      simpa using this
    rw [← h6]
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hval)
  have := h2.unique h3
  simpa using this

end Norm

end PCMMassGap
