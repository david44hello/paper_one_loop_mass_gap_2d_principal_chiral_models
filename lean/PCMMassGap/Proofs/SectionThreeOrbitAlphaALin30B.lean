-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaAKer30B
import Mathlib

/-!
# Section 3, the canonical orbit: the exact action, the affine rows

The rows `lin ξ + aff` at `ξ = μ + b^(-1/2) Z`. The predicted angles `μ` solve the normal equation, so the cross term
vanishes and the squares split into those at `μ` and the exponent of the fluctuation (`ala_squares`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) {σ : ℝ} (h : ℕ) (l : CanonLists M σ)
  (n : ℕ) [NeZero n]

lemma ala_linF_sum (hL : 6 ≤ L) (ξ η : TorusSite (n * L) → Fin M.dim → ℝ) (a : Fin M.dim) :
    ∑ f, (fullModel T fam spec h l).linF n ξ f a * (fullModel T fam spec h l).linF n η f a =
      ∑ x, ∑ y, torusK fam h (n * L) x y * (ξ x a * η y a) := by
  set 𝒮 := fullModel T fam spec h l with h𝒮
  have hk : ∀ x y, ∑ f, 𝒮.kerX n f x * 𝒮.kerX n f y = torusK fam h (n * L) x y := 𝒮.ala_XX n
  rw [← ala_core hk (fTurnE n L) (fun g x y => ala_torusK_act hL h (n * L) _ g x y) fun x y => ξ x a * η y a]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold StepModel.linF
  rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  change _ = 𝒮.kerX n f.2 x * 𝒮.kerX n f.2 y * (ξ (fineTurn n L f.1 x) a * η (fineTurn n L f.1 y) a)
  ring

omit T fam spec l h in
lemma ala_linO_sum (ξ η : TorusSite (n * L) → Fin M.dim → ℝ) (a : Fin M.dim) :
    ∑ o, StepModel.linO (M := M) (L := L) n ξ o a * StepModel.linO (M := M) (L := L) n η o a =
      ∑ x, ∑ y, torusQstarQ L n x y * (ξ x a * η y a) := by
  have h1 := ala_core_obs (cTurnE n) fun Y => (∑ x, torusQ smoothL5Profile1D L n Y x * ξ x a) *
    ∑ y, torusQ smoothL5Profile1D L n Y y * η y a
  have h2 : ∑ o, StepModel.linO (M := M) (L := L) n ξ o a * StepModel.linO (M := M) (L := L) n η o a =
      ∑ Y, (∑ x, torusQ smoothL5Profile1D L n Y x * ξ x a) * ∑ y, torusQ smoothL5Profile1D L n Y y * η y a := by
    rw [← h1]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold StepModel.linO
    rw [neg_mul_neg, mul_mul_mul_comm]
    rfl
  rw [h2]
  rw [Finset.sum_congr rfl fun Y _ => Finset.sum_mul_sum _ _ _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold torusQstarQ
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun Y _ => by ring

/-- The rows together: `D* D = K_h + Q* Q`. -/
lemma ala_lin_sum (hL : 6 ≤ L) (ξ η : TorusSite (n * L) → Fin M.dim → ℝ) (a : Fin M.dim) :
    ∑ f, (fullModel T fam spec h l).linF n ξ f a * (fullModel T fam spec h l).linF n η f a +
      ∑ o, StepModel.linO (M := M) (L := L) n ξ o a * StepModel.linO (M := M) (L := L) n η o a =
      ∑ x, ∑ y, torusCondPrec fam h n x y * (ξ x a * η y a) := by
  rw [ala_linF_sum T fam spec h l n hL, ala_linO_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by unfold torusCondPrec; ring

/-- `affGrad` is `D* aff`. -/
lemma ala_grad (V : TorusConfig M n) (η : TorusSite (n * L) → Fin M.dim → ℝ) (a : Fin M.dim) :
    ∑ f, (fullModel T fam spec h l).linF n η f a * (fullModel T fam spec h l).affF n V f a +
      ∑ o, StepModel.linO (M := M) (L := L) n η o a * (fullModel T fam spec h l).affO n V o a =
      ∑ x, η x a * (fullModel T fam spec h l).affGrad n V x a := by
  set 𝒮 := fullModel T fam spec h l
  have h1 : ∑ x, η x a * ∑ f : FineRow n L, ∑ y : TorusSite (n * L),
      (if fineTurn n L f.1 y = x then 𝒮.kerX n f.2 y * 𝒮.affF n V f a else 0) =
      ∑ f : FineRow n L, (∑ y, 𝒮.kerX n f.2 y * η (fineTurn n L f.1 y) a) * 𝒮.affF n V f a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (fineTurn n L f.1 y)]
    · rw [ite_eq_left rfl]; ring
    · intro x _ hx; rw [ite_eq_right (Ne.symm hx), mul_zero]
    · intro hx; exact absurd (Finset.mem_univ _) hx
  have h2 : ∑ x, η x a * ∑ o : ObsRow n, torusQ smoothL5Profile1D L n (coarseTurn n o.1 o.2) x * 𝒮.affO n V o a =
      ∑ o : ObsRow n, (∑ x, torusQ smoothL5Profile1D L n (coarseTurn n o.1 o.2) x * η x a) * 𝒮.affO n V o a := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  have h3 : ∑ x, η x a * 𝒮.affGrad n V x a = StepModel.rowWeight * ∑ x, η x a * ∑ f : FineRow n L,
      ∑ y : TorusSite (n * L), (if fineTurn n L f.1 y = x then 𝒮.kerX n f.2 y * 𝒮.affF n V f a else 0) -
      StepModel.rowWeight * ∑ x, η x a * ∑ o : ObsRow n,
        torusQ smoothL5Profile1D L n (coarseTurn n o.1 o.2) x * 𝒮.affO n V o a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold StepModel.affGrad
    ring
  rw [h3, h1, h2, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun f _ => ?_
    unfold StepModel.linF
    ring
  · refine Finset.sum_congr rfl fun o _ => ?_
    unfold StepModel.linO
    ring

/-- The normal equation `(K_h + Q* Q) μ = -D* aff`. -/
lemma ala_normal (hL : 6 ≤ L) (V : TorusConfig M n) (x : TorusSite (n * L)) (a : Fin M.dim) :
    ∑ y, torusCondPrec fam h n x y * (fullModel T fam spec h l).predMean n V y a =
      -(fullModel T fam spec h l).affGrad n V x a := by
  set 𝒮 := fullModel T fam spec h l
  have hcov : ∀ y z, 𝒮.cov n y z = torusC fam h n y z := fun y z => dite_eq_right (NeZero.ne n)
  have hinv : ∀ z, ∑ y, torusCondPrec fam h n x y * torusC fam h n y z = if x = z then 1 else 0 := fun z => by
    have h1 := congrFun (congrFun (torusCondPrec_mul hL fam h n) x) z
    rwa [Matrix.mul_apply, Matrix.one_apply] at h1
  unfold StepModel.predMean
  simp only [hcov, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  calc ∑ z, ∑ y, torusCondPrec fam h n x y * (torusC fam h n y z * 𝒮.affGrad n V z a)
      = ∑ z, (if x = z then 1 else 0) * 𝒮.affGrad n V z a := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← hinv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ = 𝒮.affGrad n V x a := by simp

/-- **The affine rows.** Their squares at `ξ = μ + b^(-1/2) Z` are those at `μ` plus the exponent of the fluctuation. -/
theorem ala_squares (hL : 6 ≤ L) {b : ℝ} (hb : 0 < b) (V : TorusConfig M n)
    (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) :
    ∑ f, ∑ a, ((fullModel T fam spec h l).linF n ((fullModel T fam spec h l).angle n b V Z) f a +
        (fullModel T fam spec h l).affF n V f a) ^ 2 +
      ∑ o, ∑ a, (StepModel.linO (M := M) (L := L) n ((fullModel T fam spec h l).angle n b V Z) o a +
        (fullModel T fam spec h l).affO n V o a) ^ 2 =
    ∑ f, ∑ a, ((fullModel T fam spec h l).linF n ((fullModel T fam spec h l).predMean n V) f a +
        (fullModel T fam spec h l).affF n V f a) ^ 2 +
      ∑ o, ∑ a, (StepModel.linO (M := M) (L := L) n ((fullModel T fam spec h l).predMean n V) o a +
        (fullModel T fam spec h l).affO n V o a) ^ 2 +
      b⁻¹ * (2 * alpGauss fam h n fun x a => Z (x, a)) := by
  set 𝒮 := fullModel T fam spec h l with h𝒮
  set μ := 𝒮.predMean n V with hμ
  set ζ : TorusSite (n * L) → Fin M.dim → ℝ := fun x a => Z (x, a) with hζ
  set s := Real.sqrt b⁻¹ with hs
  have hs2 : s * s = b⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hb.le)
  have e1 : ∀ f a, 𝒮.linF n (𝒮.angle n b V Z) f a = 𝒮.linF n μ f a + s * 𝒮.linF n ζ f a := fun f a => by
    unfold StepModel.linF StepModel.angle
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by ring
  have e2 : ∀ o a, StepModel.linO (M := M) (L := L) n (𝒮.angle n b V Z) o a =
      StepModel.linO (M := M) (L := L) n μ o a + s * StepModel.linO (M := M) (L := L) n ζ o a := fun o a => by
    unfold StepModel.linO StepModel.angle
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, neg_add, mul_neg]
    congr 2
    exact Finset.sum_congr rfl fun y _ => by ring
  have cross : ∀ a, (∑ f, 𝒮.linF n ζ f a * 𝒮.linF n μ f a + ∑ o, StepModel.linO (M := M) (L := L) n ζ o a *
      StepModel.linO (M := M) (L := L) n μ o a) + (∑ f, 𝒮.linF n ζ f a * 𝒮.affF n V f a +
      ∑ o, StepModel.linO (M := M) (L := L) n ζ o a * 𝒮.affO n V o a) = 0 := fun a => by
    rw [ala_lin_sum T fam spec h l n hL ζ μ a, ala_grad T fam spec h l n V ζ a, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    have h1 : ∑ y, torusCondPrec fam h n x y * (ζ x a * μ y a) =
        ζ x a * ∑ y, torusCondPrec fam h n x y * μ y a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [h1, ala_normal T fam spec h l n hL V x a]
    ring
  have quad : 2 * alpGauss fam h n ζ = ∑ a, (∑ f, 𝒮.linF n ζ f a * 𝒮.linF n ζ f a +
      ∑ o, StepModel.linO (M := M) (L := L) n ζ o a * StepModel.linO (M := M) (L := L) n ζ o a) := by
    unfold alpGauss
    rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
    exact Finset.sum_congr rfl fun a _ => (ala_lin_sum T fam spec h l n hL ζ ζ a).symm
  have key : ∀ a, ∑ f, (𝒮.linF n (𝒮.angle n b V Z) f a + 𝒮.affF n V f a) ^ 2 +
      ∑ o, (StepModel.linO (M := M) (L := L) n (𝒮.angle n b V Z) o a + 𝒮.affO n V o a) ^ 2 =
      ∑ f, (𝒮.linF n μ f a + 𝒮.affF n V f a) ^ 2 +
        ∑ o, (StepModel.linO (M := M) (L := L) n μ o a + 𝒮.affO n V o a) ^ 2 +
      b⁻¹ * (∑ f, 𝒮.linF n ζ f a * 𝒮.linF n ζ f a +
        ∑ o, StepModel.linO (M := M) (L := L) n ζ o a * StepModel.linO (M := M) (L := L) n ζ o a) := fun a => by
    have h1 : ∀ f, (𝒮.linF n (𝒮.angle n b V Z) f a + 𝒮.affF n V f a) ^ 2 =
        (𝒮.linF n μ f a + 𝒮.affF n V f a) ^ 2 + (2 * s) * (𝒮.linF n ζ f a * 𝒮.linF n μ f a) +
          (2 * s) * (𝒮.linF n ζ f a * 𝒮.affF n V f a) + b⁻¹ * (𝒮.linF n ζ f a * 𝒮.linF n ζ f a) := fun f => by
      rw [e1, ← hs2]; ring
    have h2 : ∀ o, (StepModel.linO (M := M) (L := L) n (𝒮.angle n b V Z) o a + 𝒮.affO n V o a) ^ 2 =
        (StepModel.linO (M := M) (L := L) n μ o a + 𝒮.affO n V o a) ^ 2 +
          (2 * s) * (StepModel.linO (M := M) (L := L) n ζ o a * StepModel.linO (M := M) (L := L) n μ o a) +
          (2 * s) * (StepModel.linO (M := M) (L := L) n ζ o a * 𝒮.affO n V o a) +
          b⁻¹ * (StepModel.linO (M := M) (L := L) n ζ o a * StepModel.linO (M := M) (L := L) n ζ o a) := fun o => by
      rw [e2, ← hs2]; ring
    simp only [h1, h2, Finset.sum_add_distrib, ← Finset.mul_sum]
    linear_combination (2 * s) * cross a
  rw [quad, Finset.mul_sum, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (ObsRow n)))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (FineRow n L))) (f := fun f a => (𝒮.linF n μ f a + 𝒮.affF n V f a) ^ 2),
    Finset.sum_comm (s := (Finset.univ : Finset (ObsRow n)))
      (f := fun o a => (StepModel.linO (M := M) (L := L) n μ o a + 𝒮.affO n V o a) ^ 2)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => key a

end PCMMassGap
