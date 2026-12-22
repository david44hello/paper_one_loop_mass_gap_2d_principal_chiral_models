-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourFreshExpect30B
import Mathlib

/-!
# Section 4: the covariance of one layer as a Gram matrix

In the multi-layer Gaussian field the colors are independent and share one covariance. On each layer
this covariance is the Gram matrix of a field with values in the Hilbert space `L²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Inverses of color-diagonal matrices are color-diagonal. -/
lemma colorDiagMat_mul_eq_one_sff {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {d N : ℕ}
    (e : ι_f × Fin d ≃ Fin N) (A C : Matrix ι_f ι_f ℝ) (hAC : A * C = 1) :
    colorDiagMat e A * colorDiagMat e C = 1 := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp e (fun r => colorDiagMat e A p r * colorDiagMat e C r q),
    Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (e.symm p).2]
  · by_cases hcol : (e.symm p).2 = (e.symm q).2
    · have hsum : (∑ i : ι_f, colorDiagMat e A p (e (i, (e.symm p).2)) *
          colorDiagMat e C (e (i, (e.symm p).2)) q) =
          (A * C) (e.symm p).1 (e.symm q).1 := by
        simp only [Matrix.mul_apply, colorDiagMat, Equiv.symm_apply_apply, ↓reduceIte, hcol]
      rw [hsum, hAC, Matrix.one_apply]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : (e.symm p).1 ≠ (e.symm q).1 := by
          intro h1
          apply hpq
          exact e.symm.injective (Prod.ext h1 hcol)
        simp [hpq, hne]
    · have hpq : p ≠ q := fun h => hcol (congrArg (fun x => (e.symm x).2) h)
      simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [colorDiagMat, hcol]
  · intro b _ hbp
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [colorDiagMat, Ne.symm hbp]
  · intro h; exact absurd (Finset.mem_univ _) h

variable {M : PCMGroupRep} {L : ℕ} [NeZero L]

/-- Second moments of the multi-layer Gaussian field: different colors are uncorrelated, and all
colors have the same covariance. -/
lemma multiLayer_color_cov_sff (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) :
    ∃ G : TorusSite (torusDim m L r.val) → TorusSite (torusDim m L r.val) → ℝ,
      ∀ (x y : TorusSite (torusDim m L r.val)) (a b : Fin M.dim),
        HasE (centeredGaussProb (multiLayerFullMatrix spec m s eIdx))
          (fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) r x *
            extendPinnedScalar (fun p => z (eIdx (p, b))) r y) (if a = b then G x y else 0) := by
  let A := multiLayerScalarMatrix spec m s
  obtain ⟨c, hc, hlo⟩ := multiLayerScalarMatrix_posDef spec m s
  have hA : IsUnit A := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have h0 : A *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hvw
    have h1 := hlo (v - w)
    rw [h0, dotProduct_zero] at h1
    have h2 : ∑ p, (v - w) p ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (Finset.sum_nonneg fun p _ => sq_nonneg _)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).mp h2
    funext p
    have h4 := pow_eq_zero_iff (two_ne_zero) |>.mp (h3 p (Finset.mem_univ p))
    exact sub_eq_zero.mp h4
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)
  obtain ⟨cQ, hcQ, hQlo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hinv : multiLayerFullMatrix spec m s eIdx * colorDiagMat eIdx A⁻¹ = 1 := by
    rw [multiLayerFullMatrix_eq_colorDiagMat]; exact colorDiagMat_mul_eq_one_sff eIdx A _ hAA
  have hw := (centeredGaussProb_wick_moments _ _ (multiLayerFullMatrix_isHermitian spec m s eIdx)
    cQ hcQ hQlo hinv).2.1
  refine ⟨fun x y => if hx : r = 0 ∧ x = 0 then 0 else if hy : r = 0 ∧ y = 0 then 0 else
    A⁻¹ ⟨⟨r, x⟩, hx⟩ ⟨⟨r, y⟩, hy⟩, fun x y a b => ?_⟩
  unfold extendPinnedScalar
  by_cases hx : r = 0 ∧ x = 0
  · simp [hx, HasE]
  by_cases hy : r = 0 ∧ y = 0
  · simp [hy, HasE]
  simp only [hx, hy, dite_false]
  have h1 := hw (eIdx (⟨⟨r, x⟩, hx⟩, a)) (eIdx (⟨⟨r, y⟩, hy⟩, b))
  refine ⟨h1.1, h1.2.trans ?_⟩
  simp [colorDiagMat]

/-- On one layer, the common covariance is a Gram matrix in `L²`. -/
lemma multiLayer_gram_sff (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin (s + 1)) (a₀ : Fin M.dim) :
    ∃ F : TorusSite (torusDim m L r.val) → Lp ℝ 2 (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)),
      ∀ (x y : TorusSite (torusDim m L r.val)) (a b : Fin M.dim),
        HasE (centeredGaussProb (multiLayerFullMatrix spec m s eIdx))
          (fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) r x *
            extendPinnedScalar (fun p => z (eIdx (p, b))) r y)
          (if a = b then inner ℝ (F x) (F y) else 0) := by
  obtain ⟨G, hG⟩ := multiLayer_color_cov_sff spec m s eIdx r
  let f : TorusSite (torusDim m L r.val) → (Fin D → ℝ) → ℝ :=
    fun x z => extendPinnedScalar (fun p => z (eIdx (p, a₀))) r x
  have hmeas : ∀ x, Measurable (f x) := fun x => by
    dsimp only [f]; unfold extendPinnedScalar
    by_cases hx : r = 0 ∧ x = 0
    · simp only [hx, and_self, dite_true]; exact measurable_const
    · simp only [hx, dite_false]; exact measurable_pi_apply _
  have hmem : ∀ x, MemLp (f x) 2 (centeredGaussProb (multiLayerFullMatrix spec m s eIdx)) := fun x => by
    refine (memLp_two_iff_integrable_sq (hmeas x).aestronglyMeasurable).mpr ?_
    simpa only [sq] using (hG x x a₀ a₀).1
  refine ⟨fun x => (hmem x).toLp, fun x y a b => ?_⟩
  have hval : inner ℝ ((hmem x).toLp) ((hmem y).toLp) = G x y := by
    have h1 := (hG x y a₀ a₀).2
    simp only [ite_true] at h1
    rw [L2.inner_def, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [(hmem x).coeFn_toLp, (hmem y).coeFn_toLp] with z hz₁ hz₂
    rw [hz₁, hz₂]
    simp [f, mul_comm]
  rw [hval]; exact hG x y a b

end PCMMassGap
