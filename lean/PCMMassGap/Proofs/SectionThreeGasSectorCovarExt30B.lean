-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
import Mathlib

/-!
# Sector identity: matrices on the exterior, extended by zero

`v1.tex` lines 1017-1042. `GasData.extend` respects products, sums and traces, and `(1 + E)⁻¹ - 1` of an extension is
the extension of the same expression on the exterior.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- The restriction to all sites changes nothing. -/
theorem secr_cut_univ {A : Type*} [Fintype A] (B : Matrix A A ℝ) : cutMat Finset.univ B = B := by
  ext x y; simp [cutMat]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The exterior sites of a hole. -/
abbrev SecrOut (Hole : Finset (TorusSite (m * 𝒟.L))) := {z // z ∈ holeExteriorSites m 𝒟.L Hole}

variable {Hole : Finset (TorusSite (m * 𝒟.L))}

theorem secr_mem_ext {x : TorusSite (m * 𝒟.L)} : x ∈ holeExteriorSites m 𝒟.L Hole ↔ x ∉ Hole := by
  simp [holeExteriorSites]

theorem secr_extend_in (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) (x y : 𝒟.SecrOut m Hole) :
    𝒟.extend m Hole B x.1 y.1 = B x y := by
  simp only [extend, Matrix.of_apply, x.2, y.2, dite_true, Subtype.coe_eta]

theorem secr_extend_left (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) {x : TorusSite (m * 𝒟.L)}
    (hx : x ∈ Hole) (y : TorusSite (m * 𝒟.L)) : 𝒟.extend m Hole B x y = 0 := by
  have h : x ∉ holeExteriorSites m 𝒟.L Hole := fun h => (𝒟.secr_mem_ext m).mp h hx
  simp only [extend, Matrix.of_apply, h, dite_false]

theorem secr_extend_right (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) (x : TorusSite (m * 𝒟.L))
    {y : TorusSite (m * 𝒟.L)} (hy : y ∈ Hole) : 𝒟.extend m Hole B x y = 0 := by
  have h : y ∉ holeExteriorSites m 𝒟.L Hole := fun h => (𝒟.secr_mem_ext m).mp h hy
  simp only [extend, Matrix.of_apply, h, dite_false, dite_eq_ite, ite_self]

/-- A matrix that vanishes on the frozen rows and columns is the extension of its exterior part. -/
theorem secr_eq_extend (B : Matrix (TorusSite (m * 𝒟.L)) (TorusSite (m * 𝒟.L)) ℝ)
    (C : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) (hin : ∀ x y : 𝒟.SecrOut m Hole, B x.1 y.1 = C x y)
    (hl : ∀ x ∈ Hole, ∀ y, B x y = 0) (hr : ∀ x, ∀ y ∈ Hole, B x y = 0) : B = 𝒟.extend m Hole C := by
  ext x y
  by_cases hx : x ∈ Hole
  · rw [hl x hx, 𝒟.secr_extend_left m C hx]
  by_cases hy : y ∈ Hole
  · rw [hr x y hy, 𝒟.secr_extend_right m C x hy]
  have h := hin ⟨x, (𝒟.secr_mem_ext m).mpr hx⟩ ⟨y, (𝒟.secr_mem_ext m).mpr hy⟩
  rw [← 𝒟.secr_extend_in m C] at h
  exact h

/-- Sums of functions that vanish on the frozen sites. -/
theorem secr_sum_ext (f : TorusSite (m * 𝒟.L) → ℝ) (hf : ∀ x ∈ Hole, f x = 0) :
    ∑ x, f x = ∑ x : 𝒟.SecrOut m Hole, f x.1 := by
  rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L Hole) f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hf x ?_).symm
  by_contra h
  exact hx ((𝒟.secr_mem_ext m).mpr h)

theorem secr_extend_mul (B C : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) :
    𝒟.extend m Hole B * 𝒟.extend m Hole C = 𝒟.extend m Hole (B * C) := by
  refine 𝒟.secr_eq_extend m _ _ (fun x y => ?_) (fun x hx y => ?_) fun x y hy => ?_
  · rw [Matrix.mul_apply, 𝒟.secr_sum_ext m _ fun z hz => by rw [𝒟.secr_extend_right m B _ hz, zero_mul],
      Matrix.mul_apply]
    exact Finset.sum_congr rfl fun z _ => by rw [𝒟.secr_extend_in, 𝒟.secr_extend_in]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [𝒟.secr_extend_left m B hx, zero_mul]
  · rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [𝒟.secr_extend_right m C _ hy, mul_zero]

theorem secr_extend_add (B C : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) :
    𝒟.extend m Hole B + 𝒟.extend m Hole C = 𝒟.extend m Hole (B + C) := by
  refine 𝒟.secr_eq_extend m _ _ (fun x y => ?_) (fun x hx y => ?_) fun x y hy => ?_
  · rw [Matrix.add_apply, 𝒟.secr_extend_in, 𝒟.secr_extend_in, Matrix.add_apply]
  · rw [Matrix.add_apply, 𝒟.secr_extend_left m B hx, 𝒟.secr_extend_left m C hx, add_zero]
  · rw [Matrix.add_apply, 𝒟.secr_extend_right m B _ hy, 𝒟.secr_extend_right m C _ hy, add_zero]

theorem secr_extend_smul (s : ℝ) (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) :
    s • 𝒟.extend m Hole B = 𝒟.extend m Hole (s • B) := by
  refine 𝒟.secr_eq_extend m _ _ (fun x y => ?_) (fun x hx y => ?_) fun x y hy => ?_
  · rw [Matrix.smul_apply, 𝒟.secr_extend_in, Matrix.smul_apply]
  · rw [Matrix.smul_apply, 𝒟.secr_extend_left m B hx, smul_zero]
  · rw [Matrix.smul_apply, 𝒟.secr_extend_right m B _ hy, smul_zero]

theorem secr_extend_sub (B C : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) :
    𝒟.extend m Hole B - 𝒟.extend m Hole C = 𝒟.extend m Hole (B - C) := by
  refine 𝒟.secr_eq_extend m _ _ (fun x y => ?_) (fun x hx y => ?_) fun x y hy => ?_
  · rw [Matrix.sub_apply, 𝒟.secr_extend_in, 𝒟.secr_extend_in, Matrix.sub_apply]
  · rw [Matrix.sub_apply, 𝒟.secr_extend_left m B hx, 𝒟.secr_extend_left m C hx, sub_zero]
  · rw [Matrix.sub_apply, 𝒟.secr_extend_right m B _ hy, 𝒟.secr_extend_right m C _ hy, sub_zero]

theorem secr_extend_trace (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) :
    (𝒟.extend m Hole B).trace = B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [𝒟.secr_sum_ext m _ fun x hx => 𝒟.secr_extend_left m B hx x]
  exact Finset.sum_congr rfl fun x _ => 𝒟.secr_extend_in m B x x

/-- Double sums against an extension. -/
theorem secr_extend_sum (B : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ)
    (f : TorusSite (m * 𝒟.L) → TorusSite (m * 𝒟.L) → ℝ) :
    ∑ x, ∑ y, 𝒟.extend m Hole B x y * f x y =
      ∑ x : 𝒟.SecrOut m Hole, ∑ y : 𝒟.SecrOut m Hole, B x y * f x.1 y.1 := by
  rw [𝒟.secr_sum_ext m _ fun x hx => Finset.sum_eq_zero fun y _ => by rw [𝒟.secr_extend_left m B hx, zero_mul]]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [𝒟.secr_sum_ext m _ fun y hy => by rw [𝒟.secr_extend_right m B _ hy, zero_mul]]
  exact Finset.sum_congr rfl fun y _ => by rw [𝒟.secr_extend_in]

/-- The identity of the exterior. -/
theorem secr_extend_one (Pt : Finset (Seed m 𝒟.L)) : 𝒟.extId m Pt = 𝒟.extend m (𝒟.hole m Pt) 1 := by
  refine 𝒟.secr_eq_extend m _ _ (fun x y => ?_) (fun x hx y => ?_) fun x y hy => ?_
  · have hx := (𝒟.secr_mem_ext m).mp x.2
    by_cases h : x = y
    · subst h
      simp [extId, hx]
    · have h' : x.1 ≠ y.1 := fun h' => h (Subtype.ext h')
      simp [extId, h, h']
  · by_cases h : x = y
    · subst h; simp [extId, hx]
    · simp [extId, h]
  · by_cases h : x = y
    · subst h; simp [extId, hy]
    · simp [extId, h]

/-- `(1 + E)⁻¹ - 1` of an extension. -/
theorem secr_extend_inv (E : Matrix (𝒟.SecrOut m Hole) (𝒟.SecrOut m Hole) ℝ) (h : IsUnit (1 + E).det) :
    (1 + 𝒟.extend m Hole E)⁻¹ - 1 = 𝒟.extend m Hole ((1 + E)⁻¹ - 1) := by
  have h1 : (1 + 𝒟.extend m Hole E) * (1 + 𝒟.extend m Hole ((1 + E)⁻¹ - 1)) = 1 := by
    have h2 : E + ((1 + E)⁻¹ - 1) + E * ((1 + E)⁻¹ - 1) = 0 := by
      have h3 : (1 + E) * (1 + E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ h
      rw [Matrix.add_mul, Matrix.one_mul] at h3
      rw [Matrix.mul_sub, Matrix.mul_one]
      calc _ = ((1 + E)⁻¹ + E * (1 + E)⁻¹) - 1 := by abel
        _ = 0 := by rw [h3, sub_self]
    have h4 : 𝒟.extend m Hole E + 𝒟.extend m Hole ((1 + E)⁻¹ - 1) +
        𝒟.extend m Hole E * 𝒟.extend m Hole ((1 + E)⁻¹ - 1) = 0 := by
      rw [𝒟.secr_extend_mul, 𝒟.secr_extend_add, 𝒟.secr_extend_add, h2]
      ext x y
      simp [extend]
    calc _ = 1 + (𝒟.extend m Hole E + 𝒟.extend m Hole ((1 + E)⁻¹ - 1) +
          𝒟.extend m Hole E * 𝒟.extend m Hole ((1 + E)⁻¹ - 1)) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
          abel
      _ = 1 := by rw [h4, add_zero]
  rw [Matrix.inv_eq_right_inv h1, add_sub_cancel_left]

/-! ### The matrices of a pattern as extensions -/

variable (Pt : Finset (Seed m 𝒟.L))

/-- The exterior quadratic `A = D* D` on the exterior sites. -/
noncomputable def secrQuad : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ :=
  Matrix.of fun x y => 𝒟.quadMat m Pt x.1 y.1

theorem secr_quad_left {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt) (y : TorusSite (m * 𝒟.L)) :
    𝒟.quadMat m Pt x y = 0 := by simp [quadMat, hx]

theorem secr_quad_right (x : TorusSite (m * 𝒟.L)) {y : TorusSite (m * 𝒟.L)} (hy : y ∈ 𝒟.hole m Pt) :
    𝒟.quadMat m Pt x y = 0 := by simp [quadMat, hy]

theorem secr_quad_symm (x y : TorusSite (m * 𝒟.L)) : 𝒟.quadMat m Pt x y = 𝒟.quadMat m Pt y x := by
  unfold quadMat
  simp only [Matrix.of_apply, or_comm (a := x ∈ 𝒟.hole m Pt), mul_comm (𝒟.rowMat m _ x)]

theorem secr_quad_extend : 𝒟.quadMat m Pt = 𝒟.extend m (𝒟.hole m Pt) (𝒟.secrQuad m Pt) :=
  𝒟.secr_eq_extend m _ _ (fun _ _ => rfl) (fun _ hx y => 𝒟.secr_quad_left m Pt hx y)
    fun x _ hy => 𝒟.secr_quad_right m Pt x hy

theorem secr_cov_extend : 𝒟.winCov m Pt = 𝒟.extend m (𝒟.hole m Pt) (𝒟.exCov m Pt) :=
  𝒟.secr_eq_extend m _ _ (fun _ _ => rfl) (fun _ hx y => 𝒟.secr_extend_left m _ hx y)
    fun x _ hy => 𝒟.secr_extend_right m _ x hy

/-- The window inverses of `C_s + u` on the exterior. -/
noncomputable def secrRes (u : ℝ) : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ :=
  principalWindowInvMat (𝒟.exCov m Pt + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ))
    (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (𝒟.R : ℝ))

theorem secr_res_extend (u : ℝ) : 𝒟.resWin m Pt u = 𝒟.extend m (𝒟.hole m Pt) (𝒟.secrRes m Pt u) := by
  have h : (Matrix.of fun x y : 𝒟.SecExt m Pt => 𝒟.winCov m Pt x.1 y.1 + if x = y then u else 0) =
      𝒟.exCov m Pt + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ) := by
    ext x y
    simp [exCov, Matrix.one_apply]
  unfold resWin secrRes
  rw [h]

end GasData

end PCMMassGap
