-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededMean30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMeas30B
public import PCMMassGap.Proofs.SectionThreeGasSeededOff30B
import Mathlib

/-!
# Section 3, families with seeds: crude domination under the integral

The density of the change of variables contains the Gaussian weight of the new field. It beats the inverse weight of the
reference law, the growth factors and all polynomials, uniformly in the output spins. The Haar density of the chart is
bounded below on the compact set of small angles.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory ProbabilityTheory Classical

/-- Polynomials against the Gaussian weight that is left. -/
lemma seew_dom_poly {ℓ y : ℝ} (hℓ : 1 ≤ ℓ) (hy : 0 ≤ y) :
    (1 + y) ^ 8 * (1 + ℓ ^ 2 * y) ^ 8 * Real.exp (-(1 / (8 * ℓ) * y)) ≤
      (ℓ ^ 2) ^ 8 * (((16 : ℕ).factorial : ℝ) * (8 * ℓ) ^ 16 * Real.exp (1 / (8 * ℓ))) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 := seew_pow_exp (y := 1 + y) (a := 8 * ℓ) (by linarith) (by positivity) 16
  have h2 : 1 + ℓ ^ 2 * y ≤ ℓ ^ 2 * (1 + y) := by nlinarith [one_le_pow₀ (n := 2) hℓ]
  have h3 : Real.exp (1 / (8 * ℓ) * (1 + y)) * Real.exp (-(1 / (8 * ℓ) * y)) = Real.exp (1 / (8 * ℓ)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (1 + y) ^ 8 * (ℓ ^ 2 * (1 + y)) ^ 8 * Real.exp (-(1 / (8 * ℓ) * y)) := by gcongr
    _ = (ℓ ^ 2) ^ 8 * ((1 + y) ^ 16 * Real.exp (-(1 / (8 * ℓ) * y))) := by ring
    _ ≤ (ℓ ^ 2) ^ 8 * ((((16 : ℕ).factorial : ℝ) * (8 * ℓ) ^ 16 * Real.exp (1 / (8 * ℓ) * (1 + y))) *
          Real.exp (-(1 / (8 * ℓ) * y))) := by gcongr
    _ = _ := by rw [mul_assoc (_ * _) (Real.exp _) (Real.exp _), h3]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- Sum of the squares of all coordinates of the field. -/
noncomputable def seewSq (Z : Field M m 𝒟.L) : ℝ := ∑ x, ∑ a, Z (x, a) ^ 2

lemma seew_sq_nonneg (Z : Field M m 𝒟.L) : 0 ≤ 𝒟.seewSq (m := m) Z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The inverse Haar density is bounded at small angles. -/
lemma seew_det_bound (h : SeeReg K 𝒟) (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ξ : Fin M.dim → ℝ,
    ∑ a, ξ a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2 →
      0 ≤ ((dexpBasisMat 𝒟.T (∑ a, (ξ a : ℂ) • 𝒟.T a) 1).det)⁻¹ ∧
        ((dexpBasisMat 𝒟.T (∑ a, (ξ a : ℂ) • 𝒟.T a) 1).det)⁻¹ ≤ C := by
  set S : Set (Fin M.dim → ℝ) := {y | ∑ a, y a ^ 2 ≤ 2 * (𝒟.R * 𝒟.t) ^ 2} with hS
  have hball : S ⊆ Metric.ball 0 𝒟.chart.r₀ := fun y hy =>
    seeh_mem_ball 𝒟.chart.r₀_pos (seeh_chart_small h hr) hy
  have hclosed : IsClosed S := isClosed_le (by fun_prop) continuous_const
  have hcomp : IsCompact S := (isCompact_closedBall (0 : Fin M.dim → ℝ) 𝒟.chart.r₀).of_isClosed_subset hclosed
    (hball.trans Metric.ball_subset_closedBall)
  have hpos : ∀ ξ ∈ S, 0 < (dexpBasisMat 𝒟.T (∑ a, (ξ a : ℂ) • 𝒟.T a) 1).det := fun ξ hξ =>
    𝒟.chart.det_pos ξ (hball hξ)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    ((seem_haar_cont 𝒟.T).continuousOn.inv₀ fun ξ hξ => (hpos ξ hξ).ne')
  refine ⟨max C 1, le_max_right _ _, fun ξ hξ => ⟨(inv_pos.2 (hpos ξ hξ)).le, ?_⟩⟩
  have h1 : ‖((dexpBasisMat 𝒟.T (∑ a, (ξ a : ℂ) • 𝒟.T a) 1).det)⁻¹‖ ≤ C := hC ξ hξ
  rw [Real.norm_of_nonneg (inv_pos.2 (hpos ξ hξ)).le] at h1
  exact h1.trans (le_max_left _ _)

/-- The quadratic form of the density controls all coordinates. -/
lemma seew_quad_lower (hl : 1 ≤ 𝒟.ell) {Pt : Finset (Seed m 𝒟.L)} (hc : 𝒟.SeewCov m Pt) (Z : Field M m 𝒟.L) :
    (2 * 𝒟.ell)⁻¹ * 𝒟.seewSq (m := m) Z ≤ 𝒟.seeQuad m Pt Z := by
  have hl0 : 0 < 𝒟.ell := by linarith
  have h1 : 𝒟.seeQuad m Pt Z =
      ∑ a, (fun x => Z (x, a)) ⬝ᵥ ((𝒟.seeCovP m Pt)⁻¹ *ᵥ fun x => Z (x, a)) := by
    unfold seeQuad; rw [Finset.sum_comm]; rfl
  have h2 : 𝒟.seewSq (m := m) Z = ∑ a, ∑ x, Z (x, a) ^ 2 := by unfold seewSq; exact Finset.sum_comm
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => seew_inv_lower (seew_covP_symm hc) (inv_pos.2 hl0) (seew_covP_lower hl hc)
    (by positivity) (seew_covP_upper hl hc) fun x => Z (x, a)

/-- The score is at most `ell²` times the sum of the squares. -/
lemma seew_score_le (hl : 1 ≤ 𝒟.ell) {Pt : Finset (Seed m 𝒟.L)} (hc : 𝒟.SeewCov m Pt)
    (A : Finset (TorusSite (m * 𝒟.L))) (Z : Field M m 𝒟.L) :
    𝒟.seeScore m Pt A Z ≤ 𝒟.ell ^ 2 * 𝒟.seewSq (m := m) Z := by
  have hl0 : 0 < 𝒟.ell := by linarith
  have h1 : 𝒟.seeScore m Pt A Z ≤ ∑ x, ∑ a, 𝒟.seePrec m Pt Z x a ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
      Finset.sum_nonneg fun a _ => sq_nonneg _
  have h2 : 𝒟.seewSq (m := m) Z = ∑ a, ∑ x, Z (x, a) ^ 2 := by unfold seewSq; exact Finset.sum_comm
  refine h1.trans ?_
  rw [Finset.sum_comm, h2, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h3 := seew_inv_sq (inv_pos.2 hl0) (seew_covP_lower hl hc) fun x => Z (x, a)
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h3
  exact h3

/-- The part of the field over a set of blocks. -/
lemma seew_fldOn_le (X : Finset (TorusSite m)) (Z : Field M m 𝒟.L) :
    𝒟.seeFldOn m X Z ≤ 𝒟.seewSq (m := m) Z :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The growth exponent against the sum of the squares. -/
lemma seew_growSum_le (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hf : 𝒟.HitFacts) (hb : 10 ^ 9 ≤ 𝒟.ell)
    {Γ : Finset (Atom m 𝒟.L)} (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) (Z : Field M m 𝒟.L) :
    𝒟.seeGrowSum m Γ Z ≤ 1 / (32 * 𝒟.ell) * 𝒟.seewSq (m := m) Z := by
  rw [seew_growSum_eq, Fintype.sum_prod_type]
  unfold seewSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (seew_rate_le h hm hf hb hΓ x) (sq_nonneg _)

/-- Off the frozen and the prescribed sites the field is not changed. -/
lemma seew_free_le (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L))) (V : TorusConfig M m)
    (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L) :
    ∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2 ≤ 𝒟.seewSq (m := m) (𝒟.seeFld m Pt A V u Z) := by
  have h1 : ∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2 =
      ∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, 𝒟.seeFld m Pt A V u Z (x, a) ^ 2 := by
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun a _ => ?_
    have h2 := (Finset.mem_sdiff.1 hx).2
    rw [Finset.mem_union, not_or] at h2
    change _ = (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then
      Real.sqrt 𝒟.b * (𝒟.chart.psi (𝒟.seeSpin m V u x) a - 𝒟.mean m Pt V u x a) else Z (x, a)) ^ 2
    rw [ite_eq_right h2.2, ite_eq_right h2.1]
  rw [h1]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
    Finset.sum_nonneg fun a _ => sq_nonneg _

/-- **Crude domination** at one period. -/
lemma seew_dom (h : SeeReg K 𝒟) (hm : 𝒟.Period m) (hf : 𝒟.HitFacts) (hb : 10 ^ 9 ≤ 𝒟.ell)
    (hr : 𝒟.chart.r₀⁻¹ ≤ 𝒟.ell) {Γ : Finset (Atom m 𝒟.L)} {Pt : Finset (Seed m 𝒟.L)} (hPt : Pt = patOf Γ)
    (hc : 𝒟.SeewCov m Pt) (hΓ : ∀ α ∈ Γ, 𝒟.maj m α ≠ 0) (A : Finset (TorusSite (m * 𝒟.L))) (hA : A = 𝒟.seeRd m Γ) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : Field M m 𝒟.L),
      𝒟.SeeOnA m A V u → 0 ≤ 𝒟.seeWgt m Pt A V u Z ∧
        𝒟.seeWgt m Pt A V u Z * 𝒟.seeTail m Γ (𝒟.seeFld m Pt A V u Z) ≤ M₁ := by
  have hl : 1 ≤ 𝒟.ell := by linarith
  have hl0 : 0 < 𝒟.ell := by linarith
  obtain ⟨C, hC1, hC⟩ := seew_det_bound h hr
  have hC0 : 0 ≤ C := by linarith
  set P : ℝ := (𝒟.ell ^ 2) ^ 8 * (((16 : ℕ).factorial : ℝ) * (8 * 𝒟.ell) ^ 16 * Real.exp (1 / (8 * 𝒟.ell))) with hP
  refine ⟨C ^ A.card * P, by positivity, fun V u Z hon => ?_⟩
  set W := 𝒟.seeFld m Pt A V u Z with hW
  set y := 𝒟.seewSq (m := m) W with hy
  have hy0 : 0 ≤ y := seew_sq_nonneg W
  -- the Haar density
  set δ : ℝ := (∏ x ∈ A, (dexpBasisMat 𝒟.T (∑ a, (𝒟.chart.psi (𝒟.seeSpin m V u x) a : ℂ) • 𝒟.T a) 1).det)⁻¹
    with hδ
  have hδ0 : 0 ≤ δ := by
    rw [hδ, ← Finset.prod_inv_distrib]
    exact Finset.prod_nonneg fun x hx => (hC _ (hon x hx).2).1
  have hδC : δ ≤ C ^ A.card := by
    rw [hδ, ← Finset.prod_inv_distrib, ← Finset.prod_const]
    exact prod_le_prod_nonneg _ (fun x hx => (hC _ (hon x hx).2).1) fun x hx => (hC _ (hon x hx).2).2
  have hwgt : 𝒟.seeWgt m Pt A V u Z = δ * Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt W +
      (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell)) := by
    unfold seeWgt
    rw [ite_eq_left fun x hx => (hon x hx).1]
  refine ⟨by rw [hwgt]; exact mul_nonneg hδ0 (Real.exp_pos _).le, ?_⟩
  -- the exponent
  have hexp : -(1 / 2 : ℝ) * 𝒟.seeQuad m Pt W +
      (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell) + 2 * 𝒟.seeGrowSum m Γ W ≤
      -(1 / (8 * 𝒟.ell) * y) := by
    have h1 := seew_quad_lower hl hc W
    have h2 := seew_free_le Pt A V u Z
    have h3 := seew_growSum_le h hm hf hb hΓ W
    have h4 : (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell) ≤ y / (16 * 𝒟.ell) := by
      gcongr
    have h5 : y / (16 * 𝒟.ell) = 1 / 16 * (𝒟.ell⁻¹ * y) := by field_simp
    have h6 : 1 / (32 * 𝒟.ell) * y = 1 / 32 * (𝒟.ell⁻¹ * y) := by field_simp
    have h7 : (2 * 𝒟.ell)⁻¹ * y = 1 / 2 * (𝒟.ell⁻¹ * y) := by field_simp
    have h8 : 1 / (8 * 𝒟.ell) * y = 1 / 8 * (𝒟.ell⁻¹ * y) := by field_simp
    rw [h5] at h4
    change 𝒟.seeGrowSum m Γ W ≤ 1 / (32 * 𝒟.ell) * y at h3
    change (2 * 𝒟.ell)⁻¹ * y ≤ _ at h1
    rw [h6] at h3
    rw [h7] at h1
    rw [h8]
    linarith
  -- the polynomials
  have hF : 𝒟.seeFldOn m (𝒟.hull m Γ) W ≤ y := seew_fldOn_le _ W
  have hS : 𝒟.seeScore m Pt A W ≤ 𝒟.ell ^ 2 * y := seew_score_le hl hc A W
  have hF0 : 0 ≤ 𝒟.seeFldOn m (𝒟.hull m Γ) W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS0 : 0 ≤ 𝒟.seeScore m Pt A W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have htail : 𝒟.seeTail m Γ W = (1 + 𝒟.seeFldOn m (𝒟.hull m Γ) W) ^ 8 * (1 + 𝒟.seeScore m Pt A W) ^ 8 *
      Real.exp (2 * 𝒟.seeGrowSum m Γ W) := by rw [hPt, hA]; rfl
  rw [hwgt, htail]
  calc _ = δ * ((1 + 𝒟.seeFldOn m (𝒟.hull m Γ) W) ^ 8 * (1 + 𝒟.seeScore m Pt A W) ^ 8 *
        Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt W +
          (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell) +
          2 * 𝒟.seeGrowSum m Γ W)) := by rw [Real.exp_add _ (2 * 𝒟.seeGrowSum m Γ W)]; ring
    _ ≤ C ^ A.card * ((1 + y) ^ 8 * (1 + 𝒟.ell ^ 2 * y) ^ 8 * Real.exp (-(1 / (8 * 𝒟.ell) * y))) := by
        refine mul_le_mul hδC ?_ (by positivity) (by positivity)
        refine mul_le_mul ?_ (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (seew_dom_poly hl hy0) (by positivity)

end GasData

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ}

include hT in
/-- **Crude domination.** Against the reference law the density times the polynomial and growth factors is bounded, uniformly
in the output spins. -/
theorem see_dom : GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ Γ : Finset (Atom m 𝒟.L), (∀ α ∈ Γ, 𝒟.maj m α ≠ 0) → ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L),
        𝒟.SeeOnA m (𝒟.seeRd m Γ) V u →
        0 ≤ 𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V u Z ∧
        𝒟.seeWgt m (patOf Γ) (𝒟.seeRd m Γ) V u Z *
          𝒟.seeTail m Γ (𝒟.seeFld m (patOf Γ) (𝒟.seeRd m Γ) V u Z) ≤ M₁ := by
  refine (seew_regime M hM T hT ch K).mono ?_
  rintro 𝒟 ⟨h1, h2, h3, h5, h4⟩ m _ hm Γ hΓ
  have hd0 : (0 : ℝ) ≤ M.dim := Nat.cast_nonneg _
  exact GasData.seew_dom h1 hm h2 (by nlinarith) h5 rfl (h4 m hm (patOf Γ)) hΓ _ rfl

end

end PCMMassGap
