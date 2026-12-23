-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
import Mathlib

/-!
# Section 3, families with seeds: what the core and the letters read

`v1.tex` lines 1060-1078, 1088-1098, `[SharpO4, (C.1), Appendix C.2]`.

* `see_ang_reads`, `see_reads`: the angles, the core and the letters read the frozen spins on the holes and the field on the
  exterior only.
* `see_attached`: every exterior site whose spin is held fixed carries a cutoff of its angle.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- If the row `x` of `E` and of `B` vanishes, so does the row `x` of `((1 + E)⁻¹ - 1) B`. -/
lemma seem_inv_row {S : Type*} [Fintype S] [DecidableEq S] {E B : Matrix S S ℝ} {x : S} (hE : ∀ y, E x y = 0)
    (hB : ∀ y, B x y = 0) (y : S) : (((1 + E)⁻¹ - 1) * B) x y = 0 := by
  by_cases h : IsUnit (1 + E).det
  · have h1 : ∀ z, (1 + E)⁻¹ x z = (1 : Matrix S S ℝ) x z := fun z => by
      have h2 := congrFun (congrFun (Matrix.mul_nonsing_inv (1 + E) h) x) z
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply] at h2
      simpa [hE] using h2
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun z _ => by rw [Matrix.sub_apply, h1 z, sub_self, zero_mul]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ h, zero_sub, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply, hB,
      neg_zero]

lemma seem_cutMat_zero {A : Type*} (I : Finset A) {B : Matrix A A ℝ} {x y : A} (h : B x y = 0) :
    cutMat I B x y = 0 := by
  unfold cutMat
  rw [Matrix.of_apply, h, ite_self]

/-- Where a cutoff does not vanish the angle is below `√2 ρ`. -/
lemma seem_cut_lt {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) {ξ : Fin d → ℝ} (h : StepModel.angleCut ρ ξ ≠ 0) :
    ∑ a, ξ a ^ 2 < 2 * ρ ^ 2 := by
  by_contra hc
  refine h ?_
  unfold StepModel.angleCut
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 ≤ (∑ a, ξ a ^ 2) / ρ ^ 2 := (le_div_iff₀ (by positivity)).2 (not_lt.1 hc)
  linarith

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### 1. Angles and spins -/

section Reads

variable {Pt : Finset (Seed m 𝒟.L)} {u u' : TorusConfig M (m * 𝒟.L)} {Z Z' : Field M m 𝒟.L}

lemma seem_reads_hole (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x) :
    𝒟.holeAngle m Pt V u = 𝒟.holeAngle m Pt V u' := by
  funext x a
  unfold holeAngle
  by_cases h : x ∈ 𝒟.hole m Pt
  · rw [hu x h]
  · simp only [h, ite_false]

lemma seem_reads_mean (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x) :
    𝒟.mean m Pt V u = 𝒟.mean m Pt V u' := by
  funext x a
  unfold mean
  rw [seem_reads_hole V hu]

lemma seem_reads_stat (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x) :
    𝒟.statRow m Pt V u = 𝒟.statRow m Pt V u' := by
  funext i a
  unfold statRow
  rw [seem_reads_hole V hu, seem_reads_mean V hu]

lemma seem_reads_ang (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x)
    (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) : 𝒟.ang m Pt V u Z = 𝒟.ang m Pt V u' Z' := by
  funext x a
  unfold ang
  rw [seem_reads_hole V hu, seem_reads_mean V hu]
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true]
  · simp only [h, ite_false, hZ x h a]

lemma seem_reads_spins (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x)
    (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) : 𝒟.spins m Pt V u Z = 𝒟.spins m Pt V u' Z' := by
  funext x
  unfold spins
  rw [seem_reads_ang V hu hZ]
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true, hu x h]
  · simp only [h, ite_false]

/-! ### 2. The quadratic letter -/

lemma seem_quadMat_left {x : TorusSite (m * 𝒟.L)} (hx : x ∈ 𝒟.hole m Pt) (y : TorusSite (m * 𝒟.L)) :
    𝒟.quadMat m Pt x y = 0 := ite_eq_left (Or.inl hx)

lemma seem_quadMat_right {y : TorusSite (m * 𝒟.L)} (hy : y ∈ 𝒟.hole m Pt) (x : TorusSite (m * 𝒟.L)) :
    𝒟.quadMat m Pt x y = 0 := ite_eq_left (Or.inr hy)

/-- The matrices of the quadratic letters vanish on the frozen sites. -/
lemma seem_ratio_zero (I : Finset (TorusSite (m * 𝒟.L))) {x y : TorusSite (m * 𝒟.L)}
    (h : x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt) : 𝒟.ratioMat m Pt I x y = 0 := by
  unfold ratioMat
  rcases h with hx | hy
  · refine seem_inv_row (fun z => ?_) (fun z => ?_) y
    · have h1 : (𝒟.quadMat m Pt * 𝒟.winCov m Pt - 𝒟.extId m Pt) x z = 0 := by
        rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_zero fun w _ => by
          rw [seem_quadMat_left hx, zero_mul], zero_sub, neg_eq_zero]
        unfold extId
        by_cases hxz : x = z
        · subst hxz; rw [Matrix.diagonal_apply_eq]; exact ite_eq_left hx
        · exact Matrix.diagonal_apply_ne _ hxz
      exact seem_cutMat_zero I h1
    · exact seem_cutMat_zero I (seem_quadMat_left hx z)
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [seem_cutMat_zero I (seem_quadMat_right hy z), mul_zero]

lemma seem_reads_quad (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a))
    (J : Finset (TorusSite (m * 𝒟.L))) : 𝒟.quadAt m Pt Z J = 𝒟.quadAt m Pt Z' J := by
  unfold quadAt
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_)
  by_cases h : x ∈ 𝒟.hole m Pt ∨ y ∈ 𝒟.hole m Pt
  · have h1 : moeb (fun I => 𝒟.ratioMat m Pt I x y) J = 0 := by
      unfold moeb
      exact Finset.sum_eq_zero fun I _ => mul_eq_zero_of_right _ (seem_ratio_zero I h)
    rw [h1, zero_mul, zero_mul]
  · obtain ⟨hx, hy⟩ := not_or.1 h
    simp only [hZ x hx, hZ y hy]

/-- The linear letter reads the field on the exterior only. -/
lemma seem_reads_lin (V : TorusConfig M m) (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x)
    (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) (x : TorusSite (m * 𝒟.L)) :
    (∑ a, Z (x, a) * if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u) x a) =
      ∑ a, Z' (x, a) * if x ∈ 𝒟.hole m Pt then 0 else 𝒟.gradRow m (𝒟.statRow m Pt V u') x a := by
  rw [seem_reads_stat V hu]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : x ∈ 𝒟.hole m Pt
  · simp only [h, ite_true, mul_zero]
  · rw [hZ x h a]

end Reads

/-! ### 3. Cutoffs -/

/-- Where the alignment profile of a set does not vanish, the exterior angles of the set are small. -/
lemma seem_attach_lt (hRt : 0 < 𝒟.R * 𝒟.t) {Pt : Finset (Seed m 𝒟.L)}
    {ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ} {B : Finset (TorusSite (m * 𝒟.L))} (h : 𝒟.attach m Pt ξ B ≠ 0)
    {x : TorusSite (m * 𝒟.L)} (hx : x ∈ B) (hx0 : x ∉ 𝒟.hole m Pt) : ∑ a, ξ x a ^ 2 < 2 * (𝒟.R * 𝒟.t) ^ 2 := by
  unfold attach cutOn at h
  exact seem_cut_lt hRt (Finset.prod_ne_zero_iff.1 h x (Finset.mem_sdiff.2 ⟨hx, hx0⟩))

end GasData

section

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ}

lemma SeeReg.seem_Rt_pos (h : SeeReg K 𝒟) : 0 < 𝒟.R * 𝒟.t := by
  have h1 : 0 < 𝒟.ell := by linarith [h.ell_ge]
  have h2 : (0 : ℝ) < 𝒟.R := lt_of_lt_of_le (by positivity) h.R_lo
  have h3 : 0 < 𝒟.p := lt_of_lt_of_le (by positivity) h.p_lo
  have h4 : 0 < 𝒟.t := by rw [h.t_eq]; positivity
  exact mul_pos h2 h4

/-- The angles do not read the field on the frozen sites. -/
lemma see_ang_reads (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m)
    {u u' : TorusConfig M (m * 𝒟.L)} {Z Z' : GasData.Field M m 𝒟.L} (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x)
    (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) : 𝒟.ang m Pt V u Z = 𝒟.ang m Pt V u' Z' :=
  GasData.seem_reads_ang V hu hZ

/-- The core factor and the letters read the frozen spins on the holes and the field on the exterior only. -/
theorem see_reads (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (τ : ℝ) (Pt : Finset (Seed m 𝒟.L))
    (cb : Finset (TorusBond (m * 𝒟.L))) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    {u u' : TorusConfig M (m * 𝒟.L)} {Z Z' : GasData.Field M m 𝒟.L} (hu : ∀ x ∈ 𝒟.hole m Pt, u x = u' x)
    (hZ : ∀ x, x ∉ 𝒟.hole m Pt → ∀ a, Z (x, a) = Z' (x, a)) :
    𝒟.coreVal m τ Pt cb V u tag Z = 𝒟.coreVal m τ Pt cb V u' tag Z' ∧
      ∀ α, 𝒟.atomVal m τ Pt V u tag Z α = 𝒟.atomVal m τ Pt V u' tag Z' α := by
  have h1 := GasData.seem_reads_ang V hu hZ
  have h2 := GasData.seem_reads_spins V hu hZ
  have h3 := GasData.seem_reads_mean (𝒟 := 𝒟) V hu
  have h4 := GasData.seem_reads_stat (𝒟 := 𝒟) V hu
  constructor
  · unfold GasData.coreVal
    rw [h1, h2, h4]
  · intro α
    cases α with
    | lin x =>
      show Real.exp (-(Real.sqrt 𝒟.b * _)) - 1 = Real.exp (-(Real.sqrt 𝒟.b * _)) - 1
      rw [GasData.seem_reads_lin V hu hZ x]
    | quad J =>
      show Real.exp (𝒟.quadAt m Pt Z J) - 1 = Real.exp (𝒟.quadAt m Pt Z' J) - 1
      rw [GasData.seem_reads_quad hZ J]
    | _ => simp only [GasData.atomVal, h1, h2, h3]

/-- Every site whose spin is held fixed carries a cutoff of its angle. -/
theorem see_attached (h : SeeReg K 𝒟) (m : ℕ) [NeZero m] (τ : ℝ) {Γ : Finset (Atom m 𝒟.L)}
    (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (Z : GasData.Field M m 𝒟.L)
    (hne : 𝒟.coreVal m τ (patOf Γ) (covBonds Γ) V u tag Z * ∏ α ∈ Γ, 𝒟.atomVal m τ (patOf Γ) V u tag Z α ≠ 0) :
    ∀ x ∈ 𝒟.seeRd m Γ, ∑ a, 𝒟.ang m (patOf Γ) V u Z x a ^ 2 < 2 * (𝒟.R * 𝒟.t) ^ 2 := by
  have hRt := h.seem_Rt_pos
  have hc := left_ne_zero_of_mul hne
  have ha := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne)
  intro x hx
  obtain ⟨-, hx0, hx1⟩ := Finset.mem_filter.1 hx
  rcases hx1 with h24 | ⟨α, hα, hxα⟩
  · unfold GasData.coreVal at hc
    exact GasData.seem_attach_lt hRt
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hc))))
      (Finset.mem_filter.2 ⟨Finset.mem_univ x, h24⟩) hx0
  · have h1 := ha α hα
    cases α with
    | inTail f J far => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | theta y => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | oldB y X s => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | oldW y X => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | covB y X D s g => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | covW X D => exact GasData.seem_attach_lt hRt (left_ne_zero_of_mul h1) hxα hx0
    | _ => exact absurd hxα (Finset.notMem_empty x)

end

end PCMMassGap
