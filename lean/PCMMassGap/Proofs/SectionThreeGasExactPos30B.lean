-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.NumericalWindowCombesThomasAndPolarization30B
import Mathlib

/-!
# Section 3, the gas of one step: positivity of the window covariance

The symmetrized window covariance of every pattern is positive semidefinite, if `R` is large in terms of `L` and
of the operators. So the law of every pattern has this covariance.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

lemma exa_exp_small {κ η r : ℝ} (hκ : 0 < κ) (hη : 0 < η) (h : |Real.log η| / κ ≤ r) : Real.exp (-(κ * r)) ≤ η := by
  rw [← Real.le_log_iff_exp_le hη]
  rw [div_le_iff₀ hκ] at h
  have := neg_abs_le (Real.log η)
  linarith

section Scalar

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

/-- Rate used for the numerical window. -/
noncomputable def exa_rate : ℝ := holeCTRate fam / 4

/-- Bound of the residual without its exponential factor. -/
noncomputable def exa_resConst : ℝ :=
  (famKExpConst fam + Real.exp 1 + holePrecLowerConst L / 8) *
    (2 * (2 / (1 - Real.exp (-(exa_rate fam / 2)))) ^ 2 / (holePrecLowerConst L / 2))

/-- Admissible size of the residual. -/
noncomputable def exa_resGoal : ℝ :=
  holePrecLowerConst L / 2 / (2 * (holePrecUpperConst fam + holePrecLowerConst L / 8)) / exa_resConst fam

/-- The kernel range has to be at least this number. -/
noncomputable def exa_rangeMin : ℝ :=
  |Real.log (holePrecLowerConst L / 8 / famKExpConst fam)| / (2 * fam.m_op) +
    |Real.log (exa_resGoal fam)| / (exa_rate fam / 4)

lemma exa_famK_pos : 0 < famKExpConst fam :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

variable (hL : 6 ≤ L)
include hL

lemma exa_rate_pos : 0 < exa_rate fam := by
  have := holeCTRate_pos hL fam
  unfold exa_rate; positivity

lemma exa_resConst_pos : 0 < exa_resConst fam := by
  have h1 := exa_rate_pos fam hL
  have h2 := exa_famK_pos fam
  have h3 := holePrecLowerConst_pos hL
  have h4 : 0 < 1 - Real.exp (-(exa_rate fam / 2)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  unfold exa_resConst
  positivity

lemma exa_resGoal_pos : 0 < exa_resGoal fam := by
  have h1 := exa_resConst_pos fam hL
  have h3 := holePrecLowerConst_pos hL
  have h4 := holePrecUpperConst_pos fam
  unfold exa_resGoal
  positivity

/-- Weighted distance of the cut precision from the complete one. -/
lemma exa_cut_row (h m R : ℕ) [NeZero m] (hR : exa_rangeMin fam ≤ kernelRange R) (x : TorusSite (m * L)) :
    ∑ y, |cutPrec fam h m R x y - torusCondPrec fam h m x y| * Real.exp (exa_rate fam * torusL1Dist (m * L) x y) ≤
      holePrecLowerConst L / 8 := by
  have hc := holePrecLowerConst_pos hL
  have hK0 := exa_famK_pos fam
  have hβ := exa_rate_pos fam hL
  have hβm : exa_rate fam ≤ fam.m_op / 2 := by
    have h1 : holeCTRate fam ≤ fam.m_op / 2 := min_le_left _ _
    have h2 := holeCTRate_pos hL fam
    unfold exa_rate; linarith
  obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h (liftSite x) le_rfl
  have hw : ∀ S : Finset LatticeSite,
      ∑ z ∈ S, |fam.K h (liftSite x) z| * Real.exp (fam.m_op * latDist (liftSite x) z) ≤ famKExpConst fam :=
    fun S => (hs.sum_le_tsum S fun z _ => by positivity).trans hb
  have hK : AbsLe (fam.K h (liftSite x)) (famKExpConst fam) :=
    AbsLe.of_exp fam.hm_op.le (fun z => latDist_nonneg' _ _) hw
  have heq : ∀ y, cutPrec fam h m R x y - torusCondPrec fam h m x y =
      foldT (m * L) (fun z => (if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
        fam.K h (liftSite x) z else 0) - fam.K h (liftSite x) z) y := fun y => by
    rw [← foldT_sub hK.of_cut hK y]
    unfold cutPrec torusCondPrec torusK foldT
    ring
  rw [Finset.sum_congr rfl fun y _ => by rw [heq y]]
  set r : ℝ := (kernelRange R : ℝ) with hr
  have hsmall : famKExpConst fam * Real.exp (-(2 * fam.m_op * r)) ≤ holePrecLowerConst L / 8 := by
    have h1 : |Real.log (holePrecLowerConst L / 8 / famKExpConst fam)| / (2 * fam.m_op) ≤ r := by
      refine le_trans ?_ hR
      unfold exa_rangeMin
      have := exa_rate_pos fam hL
      exact le_add_of_nonneg_right (by positivity)
    have h2 := exa_exp_small (by have := fam.hm_op; positivity) (by positivity) h1
    rwa [le_div_iff₀ hK0, mul_comm] at h2
  refine (foldT_weighted (w := fun y => Real.exp (exa_rate fam * torusL1Dist (m * L) x y))
    (fun y => (Real.exp_pos _).le) (C := famKExpConst fam * Real.exp (-(2 * fam.m_op * r))) fun S => ?_).trans hsmall
  rw [mul_comm (famKExpConst fam)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw S) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  have hd0 : 0 ≤ latDist (liftSite x) z := latDist_nonneg' _ _
  by_cases hz : latDist (liftSite x) z ≤ 4 * r
  · rw [ite_eq_left hz, sub_self, abs_zero, zero_mul]
    positivity
  · rw [ite_eq_right hz, zero_sub, abs_neg]
    have hd : torusL1Dist (m * L) x (projTorus (m * L) z) ≤ latDist (liftSite x) z := by
      have h1 := torusSiteDist_proj_le (n := m * L) 0 (liftSite x) z
      have h2 : projTorus (m * L) (liftSite x) = x := by
        refine Prod.ext ?_ ?_ <;> simp [projTorus, liftSite]
      rw [zero_add, zero_add, h2] at h1
      have h3 : torusL1Dist (m * L) x (projTorus (m * L) z) = (torusSiteDist (m * L) x (projTorus (m * L) z) : ℝ) := by
        unfold torusL1Dist torusSiteDist; push_cast; rfl
      have h4 : latDist (liftSite x) z = (latDistNat (liftSite x) z : ℝ) := by
        unfold latDist; rw [← latDistNat_cast]; simp
      rw [h3, h4]; exact_mod_cast h1
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left hd hβ.le
    have h6 := mul_le_mul_of_nonneg_right hβm hd0
    push Not at hz
    have h7 := mul_le_mul_of_nonneg_left hz.le (half_pos fam.hm_op).le
    nlinarith

end Scalar

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- The window covariance is positive semidefinite. -/
theorem exa_winCov_psd (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hR : exa_rangeMin 𝒟.fam ≤ kernelRange 𝒟.R) (Pt : Finset (Seed m 𝒟.L)) : (𝒟.winCov m Pt).PosSemidef := by
  have hc := holePrecLowerConst_pos hL
  have hCh := holePrecUpperConst_pos 𝒟.fam
  have hβ := exa_rate_pos 𝒟.fam hL
  set Hole := 𝒟.hole m Pt
  let A : Matrix {z // z ∈ holeExteriorSites m 𝒟.L Hole} {z // z ∈ holeExteriorSites m 𝒟.L Hole} ℝ :=
    fun x y => 𝒟.prec m x.1 y.1
  have hA : A.IsHermitian := by
    ext x y
    exact cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y.1 x.1
  have hΔ : ∀ x : {z // z ∈ holeExteriorSites m 𝒟.L Hole},
      ∑ y, |(A - holeExteriorMatrix 𝒟.fam 𝒟.h m Hole) x y| *
        Real.exp (exa_rate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ holePrecLowerConst 𝒟.L / 8 := by
    intro x
    refine le_trans ?_ (exa_cut_row 𝒟.fam hL 𝒟.h m 𝒟.R hR x.1)
    exact (Finset.sum_coe_sort (holeExteriorSites m 𝒟.L Hole) fun y =>
      |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y - torusCondPrec 𝒟.fam 𝒟.h m x.1 y| *
        Real.exp (exa_rate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y)).trans_le
      (Finset.sum_le_univ_sum_of_nonneg fun y => by positivity)
  obtain ⟨h1, h2, -, h3⟩ := numerical_gram_recomputed_window_ct_and_residual hL 𝒟.fam hhist 𝒟.h m Hole
    (kernelRange 𝒟.R : ℝ) (Nat.cast_nonneg _) A hA hβ le_rfl (by positivity) le_rfl hΔ
  obtain ⟨-, -, -, -, -, h4, h5⟩ := h3 0 le_rfl
  set Pi0 := principalWindowInvMat A (holeExtWindow m 𝒟.L Hole (kernelRange 𝒟.R : ℝ)) with hPi
  simp only [zero_smul, add_zero] at h4 h5
  set ρ : ℝ := (famKExpConst 𝒟.fam + Real.exp 1 + holePrecLowerConst 𝒟.L / 8) *
    (2 * (2 / (1 - Real.exp (-(exa_rate 𝒟.fam / 2)))) ^ 2 / (holePrecLowerConst 𝒟.L / 2)) *
      Real.exp (-(exa_rate 𝒟.fam / 4) * (kernelRange 𝒟.R : ℝ)) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg (exa_resConst_pos 𝒟.fam hL).le (Real.exp_pos _).le
  have hstrip : ∀ a b : {z // z ∈ holeExteriorSites m 𝒟.L Hole}, ∀ v : ℝ,
      |v| ≤ |v| * Real.exp (exa_rate 𝒟.fam / 4 * torusL1Dist (m * 𝒟.L) a.1 b.1) := fun a b v =>
    le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg (by positivity) (torusL1Dist_nonneg _ _ _)))
  have hrow : ∀ x, ∑ y, |(A * Pi0 - 1) x y| ≤ ρ := fun x =>
    (Finset.sum_le_sum fun y _ => hstrip x y _).trans (h4 x)
  have hcol : ∀ y, ∑ x, |(A * Pi0 - 1) x y| ≤ ρ := fun y =>
    (Finset.sum_le_sum fun x _ => hstrip x y _).trans (h5 y)
  have hres : ∀ v, ∑ i, ((A * Pi0 - 1) *ᵥ v) i ^ 2 ≤ ρ ^ 2 * ∑ i, v i ^ 2 := by
    intro v
    have hsc := schur_l2_op_le_of_row_col_l1 (A * Pi0 - 1) hρ0 hρ0 hrow hcol v
    simpa only [sq] using hsc
  have hsmall : ρ ≤ holePrecLowerConst 𝒟.L / 2 / (2 * (holePrecUpperConst 𝒟.fam + holePrecLowerConst 𝒟.L / 8)) := by
    have h6 : |Real.log (exa_resGoal 𝒟.fam)| / (exa_rate 𝒟.fam / 4) ≤ (kernelRange 𝒟.R : ℝ) := by
      refine le_trans ?_ hR
      unfold exa_rangeMin
      have := 𝒟.fam.hm_op
      exact le_add_of_nonneg_left (by positivity)
    have h7 := exa_exp_small (by positivity) (exa_resGoal_pos 𝒟.fam hL) h6
    have h8 := mul_le_mul_of_nonneg_left h7 (exa_resConst_pos 𝒟.fam hL).le
    have h9 : exa_resConst 𝒟.fam * exa_resGoal 𝒟.fam =
        holePrecLowerConst 𝒟.L / 2 / (2 * (holePrecUpperConst 𝒟.fam + holePrecLowerConst 𝒟.L / 8)) := by
      unfold exa_resGoal
      have := (exa_resConst_pos 𝒟.fam hL).ne'
      field_simp
    rw [h9] at h8
    rw [hρ, neg_mul]
    exact h8
  have hfin := one_residual_symm_window_cov_and_precision_diff A Pi0 hA (half_pos hc) (by positivity) hρ0 hsmall h1 h2 hres
  obtain ⟨hCs, -, hlo, -⟩ := hfin
  have hcov : ∀ x y, 𝒟.winCov m Pt x y = if hx : x ∈ holeExteriorSites m 𝒟.L Hole then
      if hy : y ∈ holeExteriorSites m 𝒟.L Hole then ((1 / 2 : ℝ) • (Pi0 + Pi0ᵀ)) ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0 :=
    fun x y => rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial]
    rw [hcov, hcov]
    by_cases hx : x ∈ holeExteriorSites m 𝒟.L Hole <;> by_cases hy : y ∈ holeExteriorSites m 𝒟.L Hole <;>
      simp only [hx, hy, dite_true, dite_false]
    exact hCs.apply ⟨x, hx⟩ ⟨y, hy⟩
  · let w : {z // z ∈ holeExteriorSites m 𝒟.L Hole} → ℝ := fun a => v a.1
    have h10 : star v ⬝ᵥ 𝒟.winCov m Pt *ᵥ v = w ⬝ᵥ ((1 / 2 : ℝ) • (Pi0 + Pi0ᵀ)) *ᵥ w := by
      have hred : ∀ f : TorusSite (m * 𝒟.L) → ℝ, (∀ z, z ∉ holeExteriorSites m 𝒟.L Hole → f z = 0) →
          ∑ z, f z = ∑ a : {z // z ∈ holeExteriorSites m 𝒟.L Hole}, f a.1 := fun f hf => by
        rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L Hole) f,
          ← Finset.sum_subset (Finset.subset_univ (holeExteriorSites m 𝒟.L Hole))]
        exact fun z _ hz => hf z hz
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      rw [hred _ fun z hz => ?_]
      · refine Finset.sum_congr rfl fun a _ => ?_
        congr 1
        rw [hred _ fun z hz => ?_]
        · refine Finset.sum_congr rfl fun b _ => ?_
          rw [hcov, dite_eq_left a.2, dite_eq_left b.2]
        · rw [hcov]; simp [hz]
      · rw [Finset.sum_eq_zero, mul_zero]
        intro b _
        rw [hcov]; simp [hz]
    rw [h10]
    refine le_trans ?_ (hlo w)
    positivity

end GasData

end PCMMassGap
