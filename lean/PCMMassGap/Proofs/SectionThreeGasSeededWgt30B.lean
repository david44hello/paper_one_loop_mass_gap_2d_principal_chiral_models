-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededFld30B
public import PCMMassGap.Proofs.SectionThreeGasSeededSup30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
import PCMMassGap.Proofs.SectionThreeOrbitProj30B
import Mathlib

/-!
# Section 3, families with seeds: the density of the change of variables

The logarithm of the density is a quadratic form in the field. The field moves on `A` only, so its derivatives bring the
linear form `C⁻¹ Z` at the sites of `A`, whose squares are collected in `seeScore`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-! ### 1. The Haar density of the chart -/

open scoped Matrix.Norms.Operator in
/-- The inverse of the Haar density at small angles, with constants that depend on the chart only. -/
theorem see_haar_jet {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (ch : LieChart M T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {r : ℕ} {f : (Fin r → ℝ) → Fin M.dim → ℝ} {D : ℝ}, SeeJet f 1 D → 0 ≤ D →
      ‖f 0‖ ≤ ch.r₀ / 2 →
      0 < ((dexpBasisMat T (∑ a, (f 0 a : ℂ) • T a) 1).det)⁻¹ ∧
      SeeJet (fun θ => ((dexpBasisMat T (∑ a, (f θ a : ℂ) • T a) 1).det)⁻¹)
        ((dexpBasisMat T (∑ a, (f 0 a : ℂ) • T a) 1).det)⁻¹ (C * D) := by
  let h : (Fin M.dim → ℝ) → ℝ := fun ξ => (dexpBasisMat T (∑ a, (ξ a : ℂ) • T a) 1).det
  have hr₀ := ch.r₀_pos
  have hsm : ContDiff ℝ (⊤ : ℕ∞) h :=
    contDiff_det.comp ((contDiff_dexpSeries M.dim).comp (contDiff_adBasisMat M T))
  have hpos : ∀ ξ ∈ Metric.ball (0 : Fin M.dim → ℝ) ch.r₀, 0 < h ξ := ch.det_pos
  have hKU : Metric.closedBall (0 : Fin M.dim → ℝ) (ch.r₀ / 2) ⊆ Metric.ball 0 ch.r₀ :=
    Metric.closedBall_subset_ball (by linarith)
  have hG : ContDiffOn ℝ 8 (fun ξ => (h ξ)⁻¹) (Metric.ball (0 : Fin M.dim → ℝ) ch.r₀) :=
    (hsm.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn.inv fun ξ hξ => (hpos ξ hξ).ne'
  obtain ⟨C₁, hC₁0, hC₁⟩ := see_comp_compact Metric.isOpen_ball hG (isCompact_closedBall _ _) hKU
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : Fin M.dim → ℝ) (ch.r₀ / 2)).exists_bound_of_continuousOn
    hsm.continuous.continuousOn
  set C₃ : ℝ := max C₂ 1 with hC₃
  have hC₃1 : 1 ≤ C₃ := le_max_right _ _
  refine ⟨1 + 80640 * C₁ * C₃ + 80640, by nlinarith [mul_nonneg hC₁0 (zero_le_one.trans hC₃1)], ?_⟩
  intro r f D hf hD h0
  have hK : f 0 ∈ Metric.closedBall (0 : Fin M.dim → ℝ) (ch.r₀ / 2) := by rwa [mem_closedBall_zero_iff]
  have hp : 0 < h (f 0) := hpos _ (hKU hK)
  refine ⟨inv_pos.mpr hp, ?_⟩
  have h1 := hC₁ hf zero_le_one hD hK
  have h2 : C₃⁻¹ ≤ (h (f 0))⁻¹ := by
    refine inv_anti₀ hp ?_
    have := hC₂ _ hK
    rw [Real.norm_of_nonneg hp.le] at this
    exact this.trans (le_max_left _ _)
  have hC₁3 : 0 ≤ C₁ * C₃ := mul_nonneg hC₁0 (by linarith)
  refine h1.resize (a := (h (f 0))⁻¹) ?_ hC₁0 (by positivity) ?_ ?_
  · exact (Real.norm_of_nonneg (inv_pos.mpr hp).le).le
  · calc C₁ * (40320 * (1 + 1) * D) = C₃⁻¹ * (80640 * C₁ * C₃ * D) := by field_simp; ring
      _ ≤ (h (f 0))⁻¹ * (80640 * C₁ * C₃ * D) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hD) (inv_pos.mpr hp).le
          linarith
  · refine mul_le_mul_of_nonneg_right ?_ hD
    linarith

/-! ### 2. The completed covariance -/

section Cov

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} (m : ℕ) [NeZero m] {Pt : Finset (Seed m 𝒟.L)}

/-- Bounds of the completed covariance and of its inverse. -/
lemma see_covP (hl : 1 ≤ 𝒟.ell) (hs : (𝒟.winCov m Pt).IsSymm)
    (hb : ∀ w : TorusSite (m * 𝒟.L) → ℝ, 𝒟.ell⁻¹ * ∑ x ∈ Finset.univ \ 𝒟.hole m Pt, w x ^ 2 ≤
          w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ∧ w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) ≤ 𝒟.ell * ∑ x, w x ^ 2) :
    ((𝒟.seeCovP m Pt)⁻¹).IsSymm ∧ IsUnit (𝒟.seeCovP m Pt).det ∧ ∀ x y, |(𝒟.seeCovP m Pt)⁻¹ x y| ≤ 𝒟.ell := by
  have hl0 : 0 < 𝒟.ell := by linarith
  have hsym : (𝒟.seeCovP m Pt).IsSymm := by
    unfold GasData.seeCovP
    exact hs.add (Matrix.isSymm_diagonal _)
  have hco : Coercive (𝒟.seeCovP m Pt) 𝒟.ell⁻¹ := by
    intro w
    have h1 := (hb w).1
    have h2 : ∑ x, ∑ y, w x * 𝒟.seeCovP m Pt x y * w y =
        w ⬝ᵥ (𝒟.winCov m Pt *ᵥ w) + ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 := by
      have h3 : ∀ x, ∑ y, w x * 𝒟.seeCovP m Pt x y * w y =
          w x * (𝒟.winCov m Pt *ᵥ w) x + if x ∈ 𝒟.hole m Pt then w x ^ 2 else 0 := by
        intro x
        have h4 : ∀ y, w x * 𝒟.seeCovP m Pt x y * w y =
            w x * (𝒟.winCov m Pt x y * w y) + if x = y then (if x ∈ 𝒟.hole m Pt then w x ^ 2 else 0) else 0 := by
          intro y
          unfold GasData.seeCovP
          rw [Matrix.add_apply, Matrix.diagonal_apply]
          by_cases hxy : x = y
          · subst hxy
            simp only [ite_true]
            split_ifs <;> ring
          · simp only [hxy, ite_false]; ring
        simp_rw [h4, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
        rfl
      simp_rw [h3, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h2, ← Finset.sum_sdiff (Finset.subset_univ (𝒟.hole m Pt)), mul_add]
    have h5 : 𝒟.ell⁻¹ * ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 ≤ ∑ x ∈ 𝒟.hole m Pt, w x ^ 2 :=
      mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (inv_le_one_of_one_le₀ hl)
    linarith
  refine ⟨?_, hco.isUnit_det (inv_pos.mpr hl0), fun x y => ?_⟩
  · unfold Matrix.IsSymm
    rw [Matrix.transpose_nonsing_inv, hsym.eq]
  · have h6 := hco.abs_inv_le (inv_pos.mpr hl0) x y
    rwa [inv_inv] at h6

/-- The quadratic form after a change of the field on `A`. -/
lemma see_quad_move (hs : ((𝒟.seeCovP m Pt)⁻¹).IsSymm) {A : Finset (TorusSite (m * 𝒟.L))}
    {Z Z' : GasData.Field M m 𝒟.L} (h : ∀ x, x ∉ A → ∀ a, Z' (x, a) = Z (x, a)) :
    𝒟.seeQuad m Pt Z' = 𝒟.seeQuad m Pt Z + 2 * ∑ x ∈ A, ∑ a, (Z' (x, a) - Z (x, a)) * 𝒟.seePrec m Pt Z x a +
      ∑ x ∈ A, ∑ a, ∑ y ∈ A, (𝒟.seeCovP m Pt)⁻¹ x y * ((Z' (x, a) - Z (x, a)) * (Z' (y, a) - Z (y, a))) := by
  set Q := (𝒟.seeCovP m Pt)⁻¹ with hQ
  set δ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ := fun x a => Z' (x, a) - Z (x, a) with hδ
  have hδ0 : ∀ x, x ∉ A → ∀ a, δ x a = 0 := fun x hx a => by simp only [hδ, h x hx a, sub_self]
  have hZ' : ∀ x a, Z' (x, a) = Z (x, a) + δ x a := fun x a => by simp only [hδ]; ring
  have hsum : ∀ f : TorusSite (m * 𝒟.L) → ℝ, (∀ x, x ∉ A → f x = 0) → ∑ x, f x = ∑ x ∈ A, f x := fun f hf =>
    (Finset.sum_subset (Finset.subset_univ A) fun x _ hx => hf x hx).symm
  unfold GasData.seeQuad GasData.seePrec
  simp only [← hQ]
  rw [← hsum (fun x => ∑ a, δ x a * ∑ y, Q x y * Z (y, a)) fun x hx => by simp [hδ0 x hx]]
  rw [← hsum (fun x => ∑ a, ∑ y ∈ A, Q x y * (δ x a * δ y a)) fun x hx => by simp [hδ0 x hx]]
  have h2 : ∀ x a, ∑ y ∈ A, Q x y * (δ x a * δ y a) = δ x a * ∑ y, Q x y * δ y a := fun x a => by
    rw [← hsum (fun y => Q x y * (δ x a * δ y a)) fun y hy => by simp [hδ0 y hy], Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  -- the mixed term is symmetric
  have h3 : ∑ x, ∑ a, Z (x, a) * ∑ y, Q x y * δ y a = ∑ x, ∑ a, δ x a * ∑ y, Q x y * Z (y, a) := by
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x a => δ x a * ∑ y, Q x y * Z (y, a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hs.apply x y]; ring
  have h4 : ∀ x a, Z' (x, a) * ∑ y, Q x y * Z' (y, a) = Z (x, a) * ∑ y, Q x y * Z (y, a) +
      Z (x, a) * ∑ y, Q x y * δ y a + δ x a * ∑ y, Q x y * Z (y, a) + δ x a * ∑ y, Q x y * δ y a := by
    intro x a
    simp_rw [hZ', mul_add, Finset.sum_add_distrib]
    ring
  simp_rw [h4, h2, Finset.sum_add_distrib]
  rw [h3]; ring

end Cov

/-! ### 3. The density -/

/-- The rate of the density. -/
lemma see_wgt_arith {E B N S ℓ d n : ℝ} (hE : 10 ^ 6 ≤ E) (hB : 1 ≤ B) (hS : 1 ≤ S) (hℓ1 : 1 ≤ ℓ) (hℓE : ℓ ≤ E)
    (hd0 : 0 ≤ d) (hd : d ≤ ℓ) (hn : 0 ≤ n) (hN : N = 1 + n) :
    n * (ℓ * (E * B)) + 40320 * (1 + (2 * E * (n * d + (S - 1)) + 1 / 2 * (n * (d * (n * (ℓ * (2 * E * (2 * E)))))))) *
      (E * B + E * B) ≤ (E * B * N) ^ 7 * S := by
  have hE1 : 1 ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hnN : n ≤ N := by linarith
  have hdE : d ≤ E := hd.trans hℓE
  have hX : 1 + (2 * E * (n * d + (S - 1)) + 1 / 2 * (n * (d * (n * (ℓ * (2 * E * (2 * E))))))) ≤ 7 * (E ^ 4 * N ^ 2 * S) := by
    have p1 : 1 ≤ E ^ 4 * N ^ 2 * S :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE1) (one_le_pow₀ hN1)) hS
    have p2 : E * (n * d) ≤ E ^ 4 * N ^ 2 * S := by
      calc E * (n * d) ≤ E * (N * E) := by gcongr
        _ = E ^ 2 * N ^ 1 * 1 := by ring
        _ ≤ E ^ 4 * N ^ 2 * S := by gcongr <;> norm_num
    have p3 : E * (S - 1) ≤ E ^ 4 * N ^ 2 * S := by
      calc E * (S - 1) ≤ E ^ 1 * 1 * S := by nlinarith
        _ ≤ E ^ 4 * N ^ 2 * S := by
            gcongr
            · norm_num
            · exact one_le_pow₀ hN1
    have p4 : n * (d * (n * (ℓ * (2 * E * (2 * E))))) ≤ 4 * (E ^ 4 * N ^ 2 * S) := by
      calc n * (d * (n * (ℓ * (2 * E * (2 * E))))) ≤ N * (E * (N * (E * (2 * E * (2 * E))))) := by gcongr
        _ = 4 * (E ^ 4 * N ^ 2 * 1) := by ring
        _ ≤ _ := by gcongr
    linarith
  have hEB : 1 ≤ E * B := one_le_mul_of_one_le_of_one_le hE1 hB
  have q1 : n * (ℓ * (E * B)) ≤ E ^ 6 * B * N ^ 2 * S := by
    calc n * (ℓ * (E * B)) ≤ N * (E * (E * B)) := by gcongr
      _ = E ^ 2 * B * N ^ 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> norm_num
  have q2 : 40320 * (1 + (2 * E * (n * d + (S - 1)) + 1 / 2 * (n * (d * (n * (ℓ * (2 * E * (2 * E)))))))) *
      (E * B + E * B) ≤ 564480 * (E ^ 5 * B * N ^ 2 * S) := by
    calc _ ≤ 40320 * (7 * (E ^ 4 * N ^ 2 * S)) * (E * B + E * B) := by gcongr
      _ = _ := by ring
  have q3 : 564480 * (E ^ 5 * B * N ^ 2 * S) ≤ (E - 1) * (E ^ 5 * B * N ^ 2 * S) := by gcongr; linarith
  have q4 : E ^ 6 * B * N ^ 2 * S + (E - 1) * (E ^ 5 * B * N ^ 2 * S) ≤ 2 * (E ^ 6 * B * N ^ 2 * S) := by
    have : 0 ≤ E ^ 5 * B * N ^ 2 * S := by positivity
    nlinarith
  have q5 : 2 * (E ^ 6 * B * N ^ 2 * S) ≤ E * (E ^ 6 * B * N ^ 2 * S) := by gcongr; linarith
  have q6 : E * (E ^ 6 * B * N ^ 2 * S) ≤ (E * B * N) ^ 7 * S := by
    calc E * (E ^ 6 * B * N ^ 2 * S) = E ^ 7 * B ^ 1 * N ^ 2 * S := by ring
      _ ≤ E ^ 7 * B ^ 7 * N ^ 7 * S := by gcongr <;> norm_num
      _ = _ := by ring
  linarith

section

variable (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
  (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
  (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)

include hM hT hd0 hd0_lt hσ in
/-- **The density.** Its logarithm is a quadratic form in the field, so each derivative brings the linear form
`C⁻¹ Z` on `A`. -/
theorem see_wgt_jet : ∃ k : ℕ, GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
    ∀ (X : Finset (TorusSite m)) (V : TorusConfig M m) (B : ℝ) (r : ℕ) (v : Fin r → TorusSite m → Fin M.dim → ℝ),
      𝒟.SeeMoveOk m X V B v → ∀ (Pt : Finset (Seed m 𝒟.L)) (A : Finset (TorusSite (m * 𝒟.L)))
      (u : TorusConfig M (m * 𝒟.L)) (Z : GasData.Field M m 𝒟.L), (∀ x ∈ A, x ∉ 𝒟.hole m Pt) →
      (∀ x ∈ A, ∀ Y, torusSiteDist m (blockOfFine m 𝒟.L x) Y ≤ 𝒟.R' / 2 → Y ∈ X) → 𝒟.SeeOnA m A V u →
      SeeJet (fun θ : Fin r → ℝ => 𝒟.seeWgt m Pt A (moveCfg M 𝒟.T v θ V) u Z) (𝒟.seeWgt m Pt A V u Z)
        ((Real.exp 𝒟.p * B * (1 + A.card)) ^ k * (1 + 𝒟.seeScore m Pt A (𝒟.seeFld m Pt A V u Z))) := by
  let c₁ : GasData M σ → ℝ := fun 𝒟 => (see_haar_jet 𝒟.chart).choose
  refine ⟨7, (((see_exc_jet M hM T hT ch K).and (see_fld_jet M hM T hT ch K hd0 hd0_lt hσ)).and
    (((see_reg hT).and (see_winCov_bounds M hM T hT ch K)).and (((see_const c₁ fun _ _ _ _ _ _ _ => rfl).and
      (see_const (fun 𝒟 => 2 * 𝒟.chart.r₀⁻¹) fun _ _ _ _ _ _ _ => rfl)).and
      (see_const (fun _ => (M.dim : ℝ)) fun _ _ _ _ _ _ _ => rfl)))).mono ?_⟩
  rintro 𝒟 ⟨⟨h1, h2⟩, ⟨hreg, h3⟩, ⟨h4, h5⟩, hdim⟩ m _ hm X V B r v hv Pt A u Z hAh hAX hon
  obtain ⟨hl, -, hp1, hR1, hR3, ht0, ht'0, hpe, hRt⟩ := see_nums hreg
  have hl1 : (1 : ℝ) ≤ 𝒟.ell := by linarith
  have hB1 := hv.one_le
  have hEl : 𝒟.ell ≤ Real.exp 𝒟.p := by
    have := see_ell_pow hreg (n := 0) (by norm_num); rw [pow_zero, mul_one] at this; linarith
  have hEB : 0 ≤ Real.exp 𝒟.p * B := by positivity
  obtain ⟨hC, hhaar⟩ := (see_haar_jet 𝒟.chart).choose_spec
  change (see_haar_jet 𝒟.chart).choose ≤ 𝒟.ell at h4
  set C := (see_haar_jet 𝒟.chart).choose
  obtain ⟨hsym, -, hbd⟩ := h3 m hm Pt
  obtain ⟨hQs, -, hQb⟩ := see_covP m hl1 hsym hbd
  have hmv0 : moveCfg M 𝒟.T v 0 V = V := moveCfg_zero v V
  have hblk : ∀ x ∈ A, blockOfFine m 𝒟.L x ∈ X := fun x hx =>
    hAX x hx _ (by rw [torusSiteDist_self]; exact Nat.zero_le _)
  have hon1 : ∀ x ∈ A, 𝒟.SeeOnA m {x} V u := fun x hx y hy => by rw [Finset.mem_singleton.mp hy]; exact hon x hx
  have hexc := fun x (hx : x ∈ A) => h1 m hm X V B r v hv u x (hblk x hx) (hon1 x hx)
  -- the factors of the Haar density
  have hRt4 : 4 * 𝒟.R * 𝒟.t ≤ 1 := by
    have h6 : 𝒟.R * 𝒟.t * 4 ≤ 𝒟.R * 𝒟.t * 𝒟.ell ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith
  have hsmall : ∀ x ∈ A, ‖𝒟.chart.psi (𝒟.seeSpin m V u x)‖ ≤ 𝒟.chart.r₀ / 2 := by
    intro x hx
    have hr₀ := 𝒟.chart.r₀_pos
    have h7 : 4 * (𝒟.R * 𝒟.t) ≤ 𝒟.chart.r₀ := by
      have h8 : 2 ≤ 𝒟.ell * 𝒟.chart.r₀ := by
        have := mul_le_mul_of_nonneg_right h5 hr₀.le
        rwa [mul_assoc, inv_mul_cancel₀ hr₀.ne', mul_one] at this
      have h9 : 4 * (𝒟.R * 𝒟.t) * 𝒟.ell ≤ 1 := by
        have : 𝒟.R * 𝒟.t * 𝒟.ell * 4 ≤ 𝒟.R * 𝒟.t * 𝒟.ell * 𝒟.ell :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < 𝒟.ell)
      linarith
    refine le_trans ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => ?_)
      (by linarith : 2 * (𝒟.R * 𝒟.t) ≤ _)
    rw [Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h10 := Finset.single_le_sum (f := fun a => 𝒟.chart.psi (𝒟.seeSpin m V u x) a ^ 2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ a)
    nlinarith [(hon x hx).2, sq_nonneg (𝒟.R * 𝒟.t)]
  let hd : TorusSite (m * 𝒟.L) → (Fin r → ℝ) → ℝ := fun x θ =>
    ((dexpBasisMat 𝒟.T (∑ a, (𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v θ V) u x) a : ℂ) • 𝒟.T a) 1).det)⁻¹
  have jhaar : ∀ x ∈ A, 0 < hd x 0 ∧ SeeJet (hd x) (hd x 0) (𝒟.ell * (Real.exp 𝒟.p * B)) := by
    intro x hx
    obtain ⟨h11, h12⟩ := hhaar ((hexc x hx).2.mono (by positivity) hRt4 hEB le_rfl) hEB (by
      show ‖𝒟.chart.psi (𝒟.seeSpin m (moveCfg M 𝒟.T v 0 V) u x)‖ ≤ _
      rw [hmv0]; exact hsmall x hx)
    exact ⟨h11, h12.mono h11.le le_rfl (by positivity) (mul_le_mul_of_nonneg_right h4 hEB)⟩
  have jprod := SeeJet.prod A (fun x hx => (jhaar x hx).2) (fun x hx => (jhaar x hx).1.le) fun x _ => by positivity
  rw [Finset.sum_const, nsmul_eq_mul] at jprod
  -- the change of the quadratic form
  set Z₀ := 𝒟.seeFld m Pt A V u Z with hZ₀
  let δ : TorusSite (m * 𝒟.L) → Fin M.dim → (Fin r → ℝ) → ℝ := fun x a θ =>
    𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z (x, a) - Z₀ (x, a)
  have jδ : ∀ x ∈ A, ∀ a, SeeJet (δ x a) (2 * Real.exp 𝒟.p) (Real.exp 𝒟.p * B) := by
    intro x hx a
    have h13 := h2 m hm X V B r v hv Pt A u Z x hx (hAh x hx) (hAX x hx) (hon1 x hx) a
    by_cases hr : r ≤ 8
    · have h14 : ‖Z₀ (x, a)‖ ≤ Real.exp 𝒟.p := by
        have := h13.norm_le hr
        rwa [hmv0] at this
      have := h13.sub (SeeJet.const (Z₀ (x, a)) hEB h14)
      rwa [← two_mul] at this
    · exact ⟨h13.1.sub contDiffAt_const, fun h => absurd h hr⟩
  have jlin : SeeJet (fun θ => ∑ x ∈ A, ∑ a, δ x a θ * 𝒟.seePrec m Pt Z₀ x a)
      (2 * Real.exp 𝒟.p * (A.card * M.dim + 𝒟.seeScore m Pt A Z₀)) (Real.exp 𝒟.p * B) := by
    have h15 : ∀ x ∈ A, SeeJet (fun θ => ∑ a, δ x a θ * 𝒟.seePrec m Pt Z₀ x a)
        (∑ a, 2 * Real.exp 𝒟.p * (1 + 𝒟.seePrec m Pt Z₀ x a ^ 2)) (Real.exp 𝒟.p * B) := fun x hx =>
      SeeJet.sum _ fun a _ => by
        have h16 := (jδ x hx a).mul (SeeJet.const (𝒟.seePrec m Pt Z₀ x a) le_rfl
          (show ‖𝒟.seePrec m Pt Z₀ x a‖ ≤ 1 + 𝒟.seePrec m Pt Z₀ x a ^ 2 by
            rw [Real.norm_eq_abs]
            nlinarith [sq_nonneg (|𝒟.seePrec m Pt Z₀ x a| - 1), sq_abs (𝒟.seePrec m Pt Z₀ x a)])) (by positivity) hEB
        rwa [add_zero] at h16
    refine (SeeJet.sum A h15).mono (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      (le_of_eq ?_) hEB le_rfl
    unfold GasData.seeScore
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    simp
  have jsq : SeeJet (fun θ => ∑ x ∈ A, ∑ a, ∑ y ∈ A, (𝒟.seeCovP m Pt)⁻¹ x y * (δ x a θ * δ y a θ))
      (A.card * (M.dim * (A.card * (𝒟.ell * (2 * Real.exp 𝒟.p * (2 * Real.exp 𝒟.p))))))
      (Real.exp 𝒟.p * B + Real.exp 𝒟.p * B) := by
    have h17 : ∀ x ∈ A, SeeJet (fun θ => ∑ a, ∑ y ∈ A, (𝒟.seeCovP m Pt)⁻¹ x y * (δ x a θ * δ y a θ))
        (∑ _a : Fin M.dim, ∑ _y ∈ A, 𝒟.ell * (2 * Real.exp 𝒟.p * (2 * Real.exp 𝒟.p)))
        (Real.exp 𝒟.p * B + Real.exp 𝒟.p * B) := fun x hx => SeeJet.sum _ fun a _ => SeeJet.sum _ fun y hy => by
      refine (((jδ x hx a).mul (jδ y hy a) (by positivity) hEB).const_mul _).mono (by positivity)
        (mul_le_mul_of_nonneg_right (hQb x y) (by positivity)) (by positivity) le_rfl
    refine (SeeJet.sum A h17).mono (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity) (le_of_eq ?_) (by positivity) le_rfl
    simp
  let q : (Fin r → ℝ) → ℝ := fun θ => -((∑ x ∈ A, ∑ a, δ x a θ * 𝒟.seePrec m Pt Z₀ x a) +
    1 / 2 * ∑ x ∈ A, ∑ a, ∑ y ∈ A, (𝒟.seeCovP m Pt)⁻¹ x y * (δ x a θ * δ y a θ))
  have hscore : 0 ≤ 𝒟.seeScore m Pt A Z₀ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have jq := ((jlin.mono (by positivity) le_rfl hEB (by linarith : _ ≤ Real.exp 𝒟.p * B + Real.exp 𝒟.p * B)).add
    (jsq.const_mul (1 / 2))).neg
  have hδ0 : ∀ x a, δ x a 0 = 0 := fun x a => by simp only [δ, hmv0, ← hZ₀, sub_self]
  have hq0 : q 0 = 0 := by simp [q, hδ0]
  have jexp := SeeJet.exp (f := q) jq (by positivity) (by positivity)
  rw [hq0, Real.exp_zero] at jexp
  -- the density for small parameters
  set e₀ : ℝ := Real.exp (-(1 / 2 : ℝ) * 𝒟.seeQuad m Pt Z₀ +
    (∑ x ∈ Finset.univ \ (A ∪ 𝒟.hole m Pt), ∑ a, Z (x, a) ^ 2) / (16 * 𝒟.ell)) with he₀
  have heq : (fun θ : Fin r → ℝ => 𝒟.seeWgt m Pt A (moveCfg M 𝒟.T v θ V) u Z) =ᶠ[𝓝 0]
      fun θ => (∏ x ∈ A, hd x θ) * (e₀ * Real.exp (q θ)) := by
    filter_upwards [(Finset.eventually_all A).mpr fun x hx => (hexc x hx).1] with θ hθ
    unfold GasData.seeWgt
    rw [ite_eq_left hθ]
    have h18 := see_quad_move m hQs (A := A) (Z := Z₀)
      (Z' := 𝒟.seeFld m Pt A (moveCfg M 𝒟.T v θ V) u Z) fun x hx a => by
        have h21 : ∀ V' : TorusConfig M m, 𝒟.seeFld m Pt A V' u Z (x, a) =
            if x ∈ 𝒟.hole m Pt then (0 : ℝ) else Z (x, a) := fun V' => by
          show (if x ∈ 𝒟.hole m Pt then (0 : ℝ) else if x ∈ A then _ else Z (x, a)) = _
          simp only [hx, ite_false]
        rw [hZ₀, h21, h21]
    rw [h18, ← Finset.prod_inv_distrib, he₀, ← Real.exp_add]
    congr 2
    simp only [q, δ]
    ring
  have hval : (∏ x ∈ A, hd x 0) * (e₀ * 1) = 𝒟.seeWgt m Pt A V u Z := by
    have h19 := heq.eq_of_nhds
    simp only [hq0, Real.exp_zero, hmv0] at h19
    exact h19.symm
  have he₀0 : 0 ≤ e₀ := (Real.exp_pos _).le
  have jall := jprod.mul (jexp.const_mul e₀) (Finset.prod_nonneg fun x hx => (jhaar x hx).1.le) (by positivity)
  rw [abs_of_nonneg he₀0, hval] at jall
  refine (jall.congr heq).mono ?_ le_rfl (by positivity) ?_
  · rw [← hval]; exact mul_nonneg (Finset.prod_nonneg fun x hx => (jhaar x hx).1.le) (by linarith)
  -- the rate
  have h20 := see_wgt_arith (E := Real.exp 𝒟.p) (B := B) (N := 1 + (A.card : ℝ)) (S := 1 + 𝒟.seeScore m Pt A Z₀)
    (ℓ := 𝒟.ell) (d := M.dim) (n := A.card) (hl.trans hEl) hB1 (by linarith) hl1 hEl (Nat.cast_nonneg _) hdim
    (Nat.cast_nonneg _) rfl
  refine le_trans (le_of_eq ?_) h20
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  ring

end

end PCMMassGap
