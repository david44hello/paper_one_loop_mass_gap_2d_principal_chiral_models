-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGood30B
import Mathlib

/-!
# Sector identity: the Gaussian square

`v1.tex` lines 1023-1035, `[SharpO4, (5.19)]`. The affine squares of the selected rows at the angles `μ + b^{-1/2} Z` are
the squares at the prediction, a linear term, and the quadratic form of `A = D* D`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m] {Pt : Finset (Seed m 𝒟.L)}
  {V : TorusConfig M m}

/-- The linear parts of the rows in matrix form. -/
lemma sec_linRow_eq (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (i : Row m 𝒟.L) (a : Fin M.dim) :
    𝒟.linRow m ξ i a = ∑ x, 𝒟.rowMat m i x * ξ x a := by
  rcases i with f | o
  · simp only [linRow, rowMat, StepModel.linF]
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (fineTurn m 𝒟.L f.1 y)]
    · rw [ite_eq_left rfl]
    · intro x _ hx
      rw [ite_eq_right (Ne.symm hx), zero_mul]
    · exact fun hn => absurd (Finset.mem_univ _) hn
  · simp only [linRow, rowMat, StepModel.linO]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

/-- The window covariance vanishes on the frozen sites. -/
lemma sec_winCov_hole {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt) (y : TorusSite (m * 𝒟.L)) :
    𝒟.winCov m Pt x y = 0 := by
  unfold winCov extend
  simp only [Matrix.of_apply]
  exact dite_eq_right (by simp [holeExteriorSites, hx])

lemma sec_mean_hole (u : TorusConfig M (m * 𝒟.L)) {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt)
    (a : Fin M.dim) : 𝒟.mean m Pt V u x a = 0 := by
  unfold mean
  simp [sec_winCov_hole hx]

/-- The angles as one sum. -/
lemma sec_ang_eq (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    𝒟.ang m Pt V u Z x a = 𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a +
      Real.sqrt 𝒟.b⁻¹ * if x ∈ 𝒟.hole m Pt then 0 else Z (x, a) := by
  unfold ang
  by_cases hx : x ∈ 𝒟.hole m Pt
  · rw [ite_eq_left hx, ite_eq_left hx, sec_mean_hole u hx]; ring
  · have h0 : 𝒟.holeAngle m Pt V u x a = 0 := by unfold holeAngle; exact ite_eq_right hx
    rw [ite_eq_right hx, ite_eq_right hx, h0]; ring

/-- **The Gaussian square.** -/
theorem sec_gauss_square (hb : 0 < 𝒟.b) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) :
    𝒟.b / 2 * ∑ i, ∑ a, (if 𝒟.selRow m Pt i then
        (𝒟.linRow m (𝒟.ang m Pt V u Z) i a + 𝒟.affRow m V i a) ^ 2 else 0) =
      𝒟.b / 2 * (∑ i, ∑ a, 𝒟.statRow m Pt V u i a ^ 2) +
        (∑ x, Real.sqrt 𝒟.b * ∑ a, Z (x, a) *
          if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a) +
        1 / 2 * ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a) := by
  set g := Real.sqrt 𝒟.b⁻¹ with hg
  set s := 𝒟.statRow m Pt V u with hs
  let D : Row m 𝒟.L → TorusSite (m * 𝒟.L) → ℝ := fun i x => if x ∈ 𝒟.hole m Pt then 0 else 𝒟.rowMat m i x
  let c : Row m 𝒟.L → Fin M.dim → ℝ := fun i a => ∑ x, D i x * Z (x, a)
  have hg2 : 𝒟.b * g ^ 2 = 1 := by
    rw [hg, Real.sq_sqrt (inv_nonneg.2 hb.le), mul_inv_cancel₀ hb.ne']
  have hg1 : 𝒟.b * g = Real.sqrt 𝒟.b := by
    have h1 : 0 < Real.sqrt 𝒟.b := Real.sqrt_pos.2 hb
    rw [hg, Real.sqrt_inv]
    nth_rewrite 1 [← Real.mul_self_sqrt hb.le]
    rw [mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]
  have hrow : ∀ i a, (if 𝒟.selRow m Pt i then
      (𝒟.linRow m (𝒟.ang m Pt V u Z) i a + 𝒟.affRow m V i a) ^ 2 else 0) =
      s i a ^ 2 + 2 * g * (s i a * c i a) + g ^ 2 * (if 𝒟.selRow m Pt i then c i a ^ 2 else 0) := by
    intro i a
    by_cases hi : 𝒟.selRow m Pt i
    · have h1 : 𝒟.linRow m (𝒟.ang m Pt V u Z) i a + 𝒟.affRow m V i a = s i a + g * c i a := by
        have h2 : s i a = 𝒟.affRow m V i a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) i a +
            𝒟.linRow m (𝒟.mean m Pt V u) i a := by rw [hs]; unfold statRow; exact ite_eq_left hi
        rw [h2]
        simp only [sec_linRow_eq, sec_ang_eq, c, D]
        rw [Finset.mul_sum]
        have h3 : ∀ x, 𝒟.rowMat m i x * (𝒟.holeAngle m Pt V u x a + 𝒟.mean m Pt V u x a +
            Real.sqrt 𝒟.b⁻¹ * if x ∈ 𝒟.hole m Pt then 0 else Z (x, a)) =
            𝒟.rowMat m i x * 𝒟.holeAngle m Pt V u x a + 𝒟.rowMat m i x * 𝒟.mean m Pt V u x a +
              g * ((if x ∈ 𝒟.hole m Pt then 0 else 𝒟.rowMat m i x) * Z (x, a)) := by
          intro x; rw [← hg]; split_ifs <;> ring
        simp_rw [h3, Finset.sum_add_distrib]
        ring
      rw [ite_eq_left hi, ite_eq_left hi, h1]; ring
    · have h0 : s i a = 0 := by rw [hs]; unfold statRow; exact ite_eq_right hi
      rw [ite_eq_right hi, ite_eq_right hi, h0]; ring
  have hlin : ∑ i, ∑ a, s i a * c i a =
      ∑ x, ∑ a, Z (x, a) * if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m s x a := by
    simp only [c, D, Finset.mul_sum]
    have h1 : ∑ i, ∑ a, ∑ x, s i a * ((if x ∈ 𝒟.hole m Pt then 0 else 𝒟.rowMat m i x) * Z (x, a)) =
        ∑ x, ∑ a, ∑ i, s i a * ((if x ∈ 𝒟.hole m Pt then 0 else 𝒟.rowMat m i x) * Z (x, a)) := by
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
    unfold gradRow
    split_ifs
    · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  have hquad : ∑ i, ∑ a, (if 𝒟.selRow m Pt i then c i a ^ 2 else 0) =
      ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a) := by
    have h1 : ∀ x y, 𝒟.quadMat m Pt x y = ∑ i, if 𝒟.selRow m Pt i then D i x * D i y else 0 := by
      intro x y
      unfold quadMat
      simp only [Matrix.of_apply, D]
      by_cases hx : x ∈ 𝒟.hole m Pt
      · simp [hx]
      · by_cases hy : y ∈ 𝒟.hole m Pt
        · simp [hy]
        · simp [hx, hy]
    have h2 : ∀ i a, (if 𝒟.selRow m Pt i then c i a ^ 2 else 0) =
        ∑ x, ∑ y, (if 𝒟.selRow m Pt i then D i x * D i y else 0) * (Z (x, a) * Z (y, a)) := by
      intro i a
      split_ifs
      · simp only [c]
        rw [sq, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      · simp
    simp_rw [h2, h1, Finset.sum_mul, Finset.mul_sum]
    calc ∑ i, ∑ a, ∑ x, ∑ y, (if 𝒟.selRow m Pt i then D i x * D i y else 0) * (Z (x, a) * Z (y, a))
        = ∑ i, ∑ x, ∑ y, ∑ a, (if 𝒟.selRow m Pt i then D i x * D i y else 0) * (Z (x, a) * Z (y, a)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x, ∑ i, ∑ y, ∑ a, (if 𝒟.selRow m Pt i then D i x * D i y else 0) * (Z (x, a) * Z (y, a)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun x _ => Finset.sum_comm
  simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hlin, hquad, ← hg1]
  linear_combination (1 / 2 * ∑ x, ∑ y, 𝒟.quadMat m Pt x y * ∑ a, Z (x, a) * Z (y, a)) * hg2

end GasData

end PCMMassGap
