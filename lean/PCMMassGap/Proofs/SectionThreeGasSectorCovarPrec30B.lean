-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorCovarExt30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCovarFacts30B
public import PCMMassGap.Proofs.SectionThreeGasSectorGram30B
import Mathlib

/-!
# Sector identity: the cut precision on the exterior

`v1.tex` lines 1017-1035. The cut precision has an exponential moment and a lower bound that depend only on `L` and
the operators. So the facts of `secr_facts` hold for the window covariance of every pattern at every period, if the
numerical range is above a number that depends only on `L` and the operators.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

section Moment

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m R : ℕ) [NeZero m]

/-- Exponential moment of the rows of the cut precision. -/
theorem secr_prec_moment (hL : 6 ≤ L) (x : TorusSite (m * L)) :
    ∑ y, |cutPrec fam h m R x y| * Real.exp (holeCTRate fam * torusL1Dist (m * L) x y) ≤
      famKExpConst fam + Real.exp 1 := by
  set α := holeCTRate fam with hα
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hα_m : α ≤ fam.m_op := le_trans (min_le_left _ _) (by linarith [fam.hm_op])
  have hα_L : α ≤ 1 / (2 * (L : ℝ)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  obtain ⟨hQ0, -, hQd, hQ1⟩ := torusQstarQ_props hL m
  set F : LatticeSite → ℝ := fun z => if latDist (liftSite x) z ≤ 4 * (kernelRange R : ℝ) then
    fam.K h (liftSite x) z else 0 with hF
  have hK : ∑ y : TorusSite (m * L), |foldT (m * L) F y| * Real.exp (α * torusL1Dist (m * L) x y) ≤
      famKExpConst fam := by
    obtain ⟨hs, hb⟩ := fam_K_exp_rate_sfs fam h (liftSite x) le_rfl
    refine foldT_weighted (w := fun y => Real.exp (α * torusL1Dist (m * L) x y)) (fun y => (Real.exp_pos _).le)
      fun Λ => ?_
    refine (Finset.sum_le_sum fun z _ => ?_).trans ((hs.sum_le_tsum Λ fun z _ => by positivity).trans hb)
    have h1 : |F z| ≤ |fam.K h (liftSite x) z| := by
      simp only [hF]
      split_ifs
      · exact le_rfl
      · simp
    have h2 := torusL1Dist_projTorus_le (n := m * L) (liftSite x) z
    rw [projTorus_lift] at h2
    refine mul_le_mul h1 (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left h2 hα_pos.le).trans
      (mul_le_mul_of_nonneg_right hα_m ((torusL1Dist_nonneg _ _ _).trans h2))
  have hQ : ∑ y : TorusSite (m * L), torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y) ≤ Real.exp 1 := by
    calc _ ≤ ∑ y, torusQstarQ L m x y * Real.exp 1 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : torusQstarQ L m x y = 0
          · simp [hy]
          · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hQ0 x y)
            calc α * torusL1Dist (m * L) x y ≤ (1 / (2 * (L : ℝ))) * (2 * (L : ℝ)) :=
                  mul_le_mul hα_L (hQd x y hy) (torusL1Dist_nonneg _ _ _) (by positivity)
              _ = 1 := by field_simp
      _ ≤ 1 * Real.exp 1 := by
          rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hQ1 x) (Real.exp_pos _).le
      _ = Real.exp 1 := one_mul _
  calc ∑ y, |cutPrec fam h m R x y| * Real.exp (α * torusL1Dist (m * L) x y)
      ≤ ∑ y, (|foldT (m * L) F y| * Real.exp (α * torusL1Dist (m * L) x y) +
          torusQstarQ L m x y * Real.exp (α * torusL1Dist (m * L) x y)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← add_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : cutPrec fam h m R x y = foldT (m * L) F y + torusQstarQ L m x y := rfl
        rw [h1]
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (hQ0 x y)])
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add hK hQ

end Moment

/-- Bound of the exponential sums on every torus. -/
noncomputable def secrSum (l : ℝ) : ℝ := (2 / (1 - Real.exp (-l))) ^ 2

theorem secr_sum_pos (l : ℝ) (hl : 0 < l) : 0 < secrSum l := by
  have h : 0 < 1 - Real.exp (-l) := by linarith [Real.exp_lt_one_iff.mpr (show -l < 0 by linarith)]
  unfold secrSum
  positivity

/-- Window inverses do not depend on the decision procedure of equality. -/
theorem secr_window_inst {V : Type*} [Fintype V] (i j : DecidableEq V) (B : Matrix V V ℝ) {W W' : V → Finset V}
    (h : ∀ x, W x = W' x) : @principalWindowInvMat V _ i B W = @principalWindowInvMat V _ j B W' := by
  obtain rfl := Subsingleton.elim i j
  rw [funext h]

/-- The numbers `r₀`, `η` are thresholds for the constants `c`, `K`, `μ`, `S`, see `secr_facts`. -/
def SecrThr (c K μ : ℝ) (S : ℝ → ℝ) (r₀ η : ℝ) : Prop :=
  0 ≤ r₀ ∧ 0 < η ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (d : A → A → ℝ), SecrDist d S →
    ∀ B A' : Matrix A A ℝ, B.IsHermitian → Coercive B c → (∀ y, ∑ z, |B y z| * Real.exp (μ * d y z) ≤ K) →
    SecrNorm (A' - B) η → ∀ r, r₀ ≤ r → SecrFacts (secrCov d B r) A' ∧
      ∀ r', r₀ ≤ r' → ∀ u : ℝ, 0 < u → IsUnit ((secrCov d B r + u • (1 : Matrix A A ℝ)) *
        principalWindowInvMat (secrCov d B r + u • (1 : Matrix A A ℝ)) (secrBall d r')).det

/-- Thresholds that depend only on `L` and the operators. -/
theorem secr_thr {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hL : 6 ≤ L) :
    ∃ r₀ η : ℝ, SecrThr (holePrecLowerConst L / 2) (famKExpConst fam + Real.exp 1) (holeCTRate fam) secrSum r₀ η := by
  have hK : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  exact secr_facts (half_pos (holePrecLowerConst_pos hL)) (by positivity) (holeCTRate_pos hL fam) secr_sum_pos

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L))

/-- Distance on the exterior. -/
noncomputable def secrD (x y : 𝒟.SecExt m Pt) : ℝ := torusL1Dist (m * 𝒟.L) x.1 y.1

/-- The cut precision on the exterior. -/
noncomputable def secrPrec : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ := Matrix.of fun x y => 𝒟.prec m x.1 y.1

theorem secr_dist : SecrDist (𝒟.secrD m Pt) secrSum where
  self x := torusL1Dist_self _ _
  symm x y := torusL1Dist_symm _ _ _
  tri x y z := torusL1Dist_triangle _ _ _ _
  nonneg x y := torusL1Dist_nonneg _ _ _
  sum l hl x := by
    refine le_trans ?_ (torus_exp_l1_sum_le (m * 𝒟.L) x.1 hl)
    change ∑ y : 𝒟.SecExt m Pt, Real.exp (-l * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) fun y => Real.exp (-l * torusL1Dist (m * 𝒟.L) x.1 y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => (Real.exp_pos _).le

/-- The windows of the exterior are balls. -/
theorem secr_ball (r : ℝ) (x : 𝒟.SecExt m Pt) :
    holeExtWindow m 𝒟.L (𝒟.hole m Pt) r x = secrBall (𝒟.secrD m Pt) r x := by
  ext y
  unfold holeExtWindow secrBall
  rw [Finset.mem_filter, Finset.mem_filter]
  rfl

/-- The window covariance on the exterior is the symmetrized window inverse of the cut precision. -/
theorem secr_ex_cov : 𝒟.exCov m Pt = secrCov (𝒟.secrD m Pt) (𝒟.secrPrec m Pt) (kernelRange 𝒟.R : ℝ) := by
  have h : principalWindowInvMat (𝒟.secrPrec m Pt) (holeExtWindow m 𝒟.L (𝒟.hole m Pt) (kernelRange 𝒟.R : ℝ)) =
      @principalWindowInvMat _ _ (fun a b => Classical.propDecidable (a = b)) (𝒟.secrPrec m Pt)
        (secrBall (𝒟.secrD m Pt) (kernelRange 𝒟.R : ℝ)) :=
    secr_window_inst _ _ _ (𝒟.secr_ball m Pt _)
  unfold secrCov
  rw [← h]
  ext x y
  exact 𝒟.secr_extend_in m _ x y

/-- The exterior quadratic is close to the cut precision. -/
theorem secr_quad_close (hL : 6 ≤ 𝒟.L) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)) {η : ℝ}
    (hη : (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ η) :
    SecrNorm (𝒟.secrQuad m Pt - 𝒟.secrPrec m Pt) η := by
  refine secr_norm_of_symm ?_ fun x => ?_
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, star_trivial, secrQuad, secrPrec, Matrix.of_apply]
    rw [𝒟.secr_quad_symm m Pt y.1 x.1]
    exact congrArg _ (cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y.1 x.1)
  · refine le_trans ?_ ((sec_gram_close hL hr Pt x.1).trans hη)
    have hx := (𝒟.secr_mem_ext m).mp x.2
    rw [𝒟.secr_sum_ext m _ fun y (hy : y ∈ 𝒟.hole m Pt) => by
      rw [𝒟.secr_quad_right m Pt x.1 hy, ite_eq_left (Or.inr hy), sub_zero, abs_zero]]
    refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
    have hy := (𝒟.secr_mem_ext m).mp y.2
    rw [ite_eq_right (by tauto)]
    rfl

/-- **The facts for the window covariance of every pattern.** -/
theorem secr_pattern (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ))
    {r₀ η : ℝ} (hthr : SecrThr (holePrecLowerConst 𝒟.L / 2) (famKExpConst 𝒟.fam + Real.exp 1) (holeCTRate 𝒟.fam)
      secrSum r₀ η)
    (hη : (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ η)
    (hr₀ : r₀ ≤ (kernelRange 𝒟.R : ℝ)) :
    SecrFacts (𝒟.exCov m Pt) (𝒟.secrQuad m Pt) ∧
      ∀ u : ℝ, 0 < u → IsUnit ((𝒟.exCov m Pt + u • (1 : Matrix (𝒟.SecExt m Pt) (𝒟.SecExt m Pt) ℝ)) *
        𝒟.secrRes m Pt u).det := by
  have hsymm : (𝒟.secrPrec m Pt).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, secrPrec, Matrix.of_apply]
    exact cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y.1 x.1
  have hlow : Coercive (𝒟.secrPrec m Pt) (holePrecLowerConst 𝒟.L / 2) :=
    (cutPrec_coercive 𝒟.fam 𝒟.h m 𝒟.R hL hhist hprec).submatrix Subtype.val_injective
  have hmom : ∀ x, ∑ y, |𝒟.secrPrec m Pt x y| * Real.exp (holeCTRate 𝒟.fam * 𝒟.secrD m Pt x y) ≤
      famKExpConst 𝒟.fam + Real.exp 1 := fun x => by
    refine le_trans ?_ (secr_prec_moment 𝒟.fam 𝒟.h m 𝒟.R hL x.1)
    change ∑ y : 𝒟.SecExt m Pt, |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y.1| *
      Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m Pt)) fun y => |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y| *
      Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by positivity
  have hRr : (kernelRange 𝒟.R : ℝ) ≤ (𝒟.R : ℝ) := by exact_mod_cast Nat.div_le_self _ _
  obtain ⟨h1, h2⟩ := hthr.2.2 (𝒟.SecExt m Pt) (𝒟.secrD m Pt) (𝒟.secr_dist m Pt) (𝒟.secrPrec m Pt)
    (𝒟.secrQuad m Pt) hsymm hlow hmom (𝒟.secr_quad_close m Pt hL hr hη) (kernelRange 𝒟.R : ℝ) hr₀
  rw [← 𝒟.secr_ex_cov m Pt] at h1 h2
  refine ⟨h1, fun u hu => ?_⟩
  have h3 := h2 (𝒟.R : ℝ) (hr₀.trans hRr) u hu
  unfold secrRes
  rwa [secr_window_inst _ _ _ (𝒟.secr_ball m Pt _)]

end GasData

end PCMMassGap
