-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumShortExpBadCount30B
public import PCMMassGap.Proofs.SectionThreeVacuumLawPolCum30B
public import Mathlib.Probability.Moments.SubGaussian
import Mathlib

/-!
# Section 3, the vacuum part: bad fields are rare

* `vacb_tail`: a coordinate of a centered Gaussian vector with variance at most `K` passes `a` with probability at most
  `2 exp(-a² / (2 K))`.
* `vacx_bad_proof`: the fields that pass `(log H')^P` on `regTor` have probability at most `H'^(-40)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix NNReal
open MeasureTheory ProbabilityTheory Classical Filter

/-! ### 1. The Gaussian tail -/

/-- A coordinate of a centered Gaussian vector is sub-Gaussian. -/
lemma vacb_subgauss {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) {K : ℝ≥0}
    (hK : S i i ≤ K) : HasSubgaussianMGF (fun Z : EuclideanSpace ℝ ι => Z i) K (multivariateGaussian 0 S) := by
  have h1 := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hS (i := i)
  have h2 : HasSubgaussianMGF id K (gaussianReal ((0 : EuclideanSpace ℝ ι) i) (S i i).toNNReal) :=
    { integrable_exp_mul := fun t => integrable_exp_mul_gaussianReal t
      mgf_le := fun t => by
        rw [mgf_id_gaussianReal]
        refine Real.exp_le_exp.mpr ?_
        have h3 : ((S i i).toNNReal : ℝ) ≤ K := by
          rw [Real.coe_toNNReal']; exact max_le hK K.2
        have h4 : (0 : EuclideanSpace ℝ ι) i = 0 := rfl
        rw [h4, zero_mul, zero_add]
        have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg t)
        linarith }
  rw [← h1.map_eq] at h2
  exact HasSubgaussianMGF.of_map h1.measurable.aemeasurable h2

/-- **The Gaussian tail.** -/
lemma vacb_tail {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : S i i ≤ K) {a : ℝ} (ha : 0 ≤ a) :
    (multivariateGaussian 0 S).real {Z : EuclideanSpace ℝ ι | a < |Z i|} ≤ 2 * Real.exp (-a ^ 2 / (2 * K)) := by
  have h1 := vacb_subgauss hS i (K := ⟨K, hK0⟩) hK
  have h2 := h1.measure_ge_le ha
  have h3 := h1.neg.measure_ge_le ha
  have h4 : {Z : EuclideanSpace ℝ ι | a < |Z i|} ⊆ {Z | a ≤ Z i} ∪ {Z | a ≤ (-fun Z : EuclideanSpace ℝ ι => Z i) Z} := by
    intro Z hZ
    rcases lt_abs.mp (show a < |Z i| from hZ) with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  refine (measureReal_mono h4).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add h2 h3

variable {M : PCMGroupRep} {σ : ℝ}

/-! ### 2. Bad fields -/

/-- The union bound. -/
lemma vacb_union {𝒟 : VacData M σ} (hN : 𝒟.Nums) (m : ℕ) [NeZero m] (O : TorusSite m) {K : ℝ} (hK0 : 0 ≤ K)
    (hS : (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)).PosSemidef)
    (hK : ∀ x y, |windowCov 𝒟.fam 𝒟.h m 𝒟.R x y| ≤ K) :
    (𝒟.model.law m).real (𝒟.goodZ m O)ᶜ ≤
      18 * 𝒟.L ^ 2 * M.dim * (𝒟.R' : ℝ) ^ 2 * Real.exp (-𝒟.pn ^ 2 / (2 * K)) := by
  rw [vacq_law_short]
  set μ := multivariateGaussian 0 (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)) with hμ
  set E := Real.exp (-𝒟.pn ^ 2 / (2 * K)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : (𝒟.goodZ m O)ᶜ ⊆ ⋃ p ∈ 𝒟.regTor m O ×ˢ (Finset.univ : Finset (Fin M.dim)),
      {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) | 𝒟.pn < |Z p|} := by
    intro Z hZ
    have h2 : ¬ ∀ p : TorusSite (m * 𝒟.L) × Fin M.dim, p.1 ∈ 𝒟.regTor m O → |Z p| ≤ 𝒟.pn := hZ
    push Not at h2
    obtain ⟨p, hp, hlt⟩ := h2
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, hlt⟩
  have h2 : ∀ p ∈ 𝒟.regTor m O ×ˢ (Finset.univ : Finset (Fin M.dim)),
      μ.real {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) | 𝒟.pn < |Z p|} ≤ 2 * E := fun p _ => by
    refine vacb_tail hS p hK0 ?_ hN.pn_pos.le
    have h3 : vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R) p p = windowCov 𝒟.fam 𝒟.h m 𝒟.R p.1 p.1 := by
      simp [vacq_col]
    rw [h3]
    exact (le_abs_self _).trans (hK _ _)
  have hR : (1 : ℝ) ≤ 𝒟.R' := by exact_mod_cast hN.one_le_R'
  have h4 : ((𝒟.regTor m O ×ˢ (Finset.univ : Finset (Fin M.dim))).card : ℝ) ≤
      9 * (𝒟.R' : ℝ) ^ 2 * 𝒟.L ^ 2 * M.dim := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have h5 : ((𝒟.regTor m O).card : ℝ) ≤ (2 * (𝒟.R' : ℝ) + 1) ^ 2 * 𝒟.L ^ 2 := by exact_mod_cast vacb_card_reg 𝒟 m O
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith
  calc μ.real (𝒟.goodZ m O)ᶜ ≤ _ := measureReal_mono h1 (measure_ne_top _ _)
    _ ≤ ∑ p ∈ 𝒟.regTor m O ×ˢ (Finset.univ : Finset (Fin M.dim)),
        μ.real {Z : EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) | 𝒟.pn < |Z p|} := measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum h2
    _ = ((𝒟.regTor m O ×ˢ (Finset.univ : Finset (Fin M.dim))).card : ℝ) * (2 * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (9 * (𝒟.R' : ℝ) ^ 2 * 𝒟.L ^ 2 * M.dim) * (2 * E) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by ring

/-- For `P ≥ 1` the tail at `(log H)^P` is smaller than every power. -/
lemma vacb_exp_small {K : ℝ} (hK : 0 < K) (q : ℝ) {P : ℝ} (hP : 1 ≤ P) :
    ∀ᶠ H : ℝ in atTop, Real.exp (-(Real.log H ^ P) ^ 2 / (2 * K)) ≤ H ^ (-q) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2 * K * q)), eventually_gt_atTop 0] with H h1 h2
  have h3 : 1 ≤ Real.log H := (le_max_left _ _).trans h1
  have h4 : 2 * K * q ≤ Real.log H := (le_max_right _ _).trans h1
  have h5 : Real.log H ≤ Real.log H ^ P := by
    calc Real.log H = Real.log H ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h3 hP
  rw [Real.rpow_def_of_pos h2]
  refine Real.exp_le_exp.mpr ?_
  rw [div_le_iff₀ (by positivity)]
  have h6 : Real.log H ^ 2 ≤ (Real.log H ^ P) ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
  have h7 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ Real.log H)
  nlinarith

/-- **Bad fields are rare.** -/
theorem vacx_bad_proof (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    CoefRegime M hM T K d0 σ fun 𝒟 _ => ∃ m₁ : ℕ, ∀ (m : ℕ) [NeZero m], m₁ ≤ m → ∀ O : TorusSite m,
      (𝒟.model.law m).real (𝒟.goodZ m O)ᶜ ≤ 𝒟.H' ^ (-(40 : ℝ)) := by
  refine ⟨0, fun fr hfr β hβ τ B r H hB hr hr1 hτσ => ⟨1, fun Cadm P hP => ?_⟩⟩
  obtain ⟨Kc, c, r₀, hKc, hc, hcov⟩ := vacq_window_cov H.six fr.fam H.hhist
  have hKc0 : 0 < Kc := by linarith
  filter_upwards [nums_of_frame hfr hβ Cadm (zero_le_one.trans hP), eventually_le_levelRad r₀,
    vacb_exp_small hKc0 41 hP, eventually_polylog_mul_le (18 * (fr.L : ℝ) ^ 2 * M.dim) 2 0
      (show (-(41 : ℝ)) < -(40 : ℝ) by norm_num), eventually_gt_atTop 0]
    with H' h1 h2 h3 h4 hH0 h b lists lists' al ka hD V hV
  set 𝒟 := fr.data Cadm P H' h b lists lists' al ka with h𝒟
  have hN : 𝒟.Nums := h1 h b lists lists' al ka hD
  refine ⟨0, fun m _ _ O => ?_⟩
  have hRR : (𝒟.R' : ℝ) ≤ 𝒟.R := by exact_mod_cast hN.R'_le
  have hr₀ : r₀ ≤ (𝒟.R : ℝ) := h2.trans hRR
  obtain ⟨⟨Q, c', hQ⟩, hw, -, -⟩ := hcov h m 𝒟.R hr₀
  have hQw : IsPrec (vacq_col M.dim (windowCov 𝒟.fam 𝒟.h m 𝒟.R)) _ c' := vacq_isPrec_color hQ M.dim
  refine (vacb_union hN m O hKc0.le hQw.posSemidef hw).trans ?_
  have h5 : Real.exp (-𝒟.pn ^ 2 / (2 * Kc)) ≤ H' ^ (-(41 : ℝ)) := h3
  simp only [Real.rpow_zero, one_pow, mul_one] at h4
  calc _ ≤ 18 * (𝒟.L : ℝ) ^ 2 * M.dim * (𝒟.R' : ℝ) ^ 2 * H' ^ (-(41 : ℝ)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ ≤ _ := h4

end PCMMassGap
