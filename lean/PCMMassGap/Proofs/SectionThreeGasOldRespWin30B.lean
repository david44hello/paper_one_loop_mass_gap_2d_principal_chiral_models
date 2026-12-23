-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasOldRespCore30B
import Mathlib

/-!
# The window covariance of the empty pattern, and the estimate of the linear response
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Decay rate of the window inverse. -/
noncomputable def oldlRate {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  secRate (holePrecLowerConst L / 2) (famKExpConst fam + Real.exp 1) (holeCTRate fam) / 2

/-- Bound of the rows of the window covariance. -/
noncomputable def oldlG {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  2 / (holePrecLowerConst L / 2) * secrSum (oldlRate fam)

lemma oldl_famK_nonneg {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 ≤ famKExpConst fam :=
  le_trans (sq_nonneg fam.C_M) (le_max_right _ _)

lemma oldl_rate_pos {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 < oldlRate fam :=
  half_pos (secw_rate_pos (half_pos (holePrecLowerConst_pos hL))
    (by have := oldl_famK_nonneg fam; positivity) (holeCTRate_pos hL fam))

lemma oldl_G_pos {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : 0 < oldlG fam := by
  have h1 := holePrecLowerConst_pos hL
  have h2 := secr_sum_pos _ (oldl_rate_pos hL fam)
  unfold oldlG; positivity

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Error of the window inverse. -/
noncomputable def oldlE : ℝ :=
  (1 + (famKExpConst 𝒟.fam + Real.exp 1) * oldlG 𝒟.fam) *
    (oldlG 𝒟.fam * (famKExpConst 𝒟.fam + Real.exp 1) * Real.exp (-oldlRate 𝒟.fam * (kernelRange 𝒟.R : ℝ)))

/-- **The window covariance of the empty pattern**: bounded rows, symmetric, and an inverse of the cut precision up to
an exponentially small error. -/
lemma oldl_window (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) :
    (∀ x, ∑ y, |𝒟.winCov m ∅ x y| ≤ oldlG 𝒟.fam) ∧ (∀ x y, 𝒟.winCov m ∅ x y = 𝒟.winCov m ∅ y x) ∧
      ∀ y, ∑ x, |(∑ z, 𝒟.prec m x z * 𝒟.winCov m ∅ z y) - if x = y then 1 else 0| ≤ 𝒟.oldlE := by
  have hsymm : (𝒟.secrPrec m ∅).IsHermitian := by
    ext x y
    simp only [Matrix.conjTranspose_apply, star_trivial, secrPrec, Matrix.of_apply]
    exact cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y.1 x.1
  have hlow : Coercive (𝒟.secrPrec m ∅) (holePrecLowerConst 𝒟.L / 2) :=
    (cutPrec_coercive 𝒟.fam 𝒟.h m 𝒟.R hL hhist hprec).submatrix Subtype.val_injective
  have hmom : ∀ x, ∑ y, |𝒟.secrPrec m ∅ x y| * Real.exp (holeCTRate 𝒟.fam * 𝒟.secrD m ∅ x y) ≤
      famKExpConst 𝒟.fam + Real.exp 1 := fun x => by
    refine le_trans ?_ (secr_prec_moment 𝒟.fam 𝒟.h m 𝒟.R hL x.1)
    change ∑ y : 𝒟.SecExt m ∅, |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y.1| *
      Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m 𝒟.L (𝒟.hole m ∅)) fun y => |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x.1 y| *
      Real.exp (holeCTRate 𝒟.fam * torusL1Dist (m * 𝒟.L) x.1 y)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => by positivity
  have hc := half_pos (holePrecLowerConst_pos hL)
  have hK : 0 < famKExpConst 𝒟.fam + Real.exp 1 := by have := oldl_famK_nonneg 𝒟.fam; positivity
  obtain ⟨h1, -, h2⟩ := secr_window (𝒟.secr_dist m ∅) hsymm hc hK (holeCTRate_pos hL 𝒟.fam) hlow hmom
    (Nat.cast_nonneg (kernelRange 𝒟.R)) (secr_sum_pos _ (oldl_rate_pos hL 𝒟.fam)).le
  rw [← 𝒟.secr_ex_cov m ∅] at h1 h2
  have hmem : ∀ x : TorusSite (m * 𝒟.L), x ∈ holeExteriorSites m 𝒟.L (𝒟.hole m ∅) := fun x => by
    simp [holeExteriorSites, hole, near]
  let e : TorusSite (m * 𝒟.L) ≃ 𝒟.SecExt m ∅ := (Equiv.subtypeUnivEquiv hmem).symm
  have he : ∀ x, (e x).1 = x := fun x => rfl
  refine ⟨fun x => ?_, fun x y => ?_, fun y => ?_⟩
  · refine le_trans ?_ (h1 (e x))
    rw [← e.sum_comp fun y => |𝒟.exCov m ∅ (e x) y| * Real.exp (_ * 𝒟.secrD m ∅ (e x) y)]
    refine Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp ?_)
    exact mul_nonneg (oldl_rate_pos hL 𝒟.fam).le (torusL1Dist_nonneg _ _ _)
  · have h3 : (𝒟.exCov m ∅).IsHermitian := by
      rw [𝒟.secr_ex_cov m ∅]; exact secr_cov_symm _ _
    have h4 : 𝒟.exCov m ∅ (e x) (e y) = 𝒟.exCov m ∅ (e y) (e x) := by
      simpa only [Matrix.conjTranspose_apply, star_trivial] using congrFun (congrFun h3 (e y)) (e x)
    exact h4
  · refine le_trans (le_of_eq ?_) (h2.2 (e y))
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (e.sum_comp _)
    rw [Matrix.sub_apply, Matrix.mul_apply, ← e.sum_comp]
    refine congrArg abs (congrArg₂ (· - ·) rfl ?_)
    change _ = @ite ℝ (e x = e y) (Classical.propDecidable _) 1 0
    split_ifs with h3 h4 h4
    · rfl
    · exact absurd (congrArg e h3) h4
    · exact absurd (e.injective h4) h3
    · rfl

/-- **The estimate of the linear response.** -/
theorem oldl_core (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hprec : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) {w : TorusSite m → ℝ} {B : ℝ}
    (hw : ∀ Y, |w Y| ≤ B) (x : TorusSite (m * 𝒟.L)) :
    |w (blockOfFine m 𝒟.L x) - (∑ y, 𝒟.winCov m ∅ x y * ∑ i, 𝒟.rowMat m i y * 𝒟.oldlRow m w i) -
        ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y| ≤
      (𝒟.oldlE * (1 + 𝒟.fam.C0) + oldlG 𝒟.fam * (cutPrecErr 𝒟.fam 𝒟.R * (1 + 𝒟.fam.C0)) +
        oldlG 𝒟.fam * (𝒟.oldlGradC * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L)) * B := by
  obtain ⟨hC, hsym, hE⟩ := 𝒟.oldl_window m hL hhist hprec
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw (blockOfFine m 𝒟.L x))
  set C := 𝒟.winCov m ∅ with hCdef
  set S : TorusSite (m * 𝒟.L) → ℝ := fun y => ∑ i, 𝒟.rowMat m i y * 𝒟.oldlRow m w i with hSdef
  set ξ : TorusSite (m * 𝒟.L) → ℝ := fun y => w (blockOfFine m 𝒟.L y) - ∑ Y, torusP 𝒟.fam 𝒟.h m y Y * w Y with hξ
  let Kb : TorusSite (m * 𝒟.L) → ℝ := fun y => ∑ z, torusK 𝒟.fam 𝒟.h (m * 𝒟.L) y z * w (blockOfFine m 𝒟.L z)
  have hC0 : 0 ≤ 𝒟.fam.C0 := 𝒟.fam.hC0
  have hX : ∀ y, |ξ y| ≤ (1 + 𝒟.fam.C0) * B := fun y => by
    have h1 := oldl_abs_sum (torusP_row_abs_sum_le 𝒟.fam 𝒟.h m y) hB hw
    calc |ξ y| ≤ |w (blockOfFine m 𝒟.L y)| + |∑ Y, torusP 𝒟.fam 𝒟.h m y Y * w Y| := abs_sub _ _
      _ ≤ B + 𝒟.fam.C0 * B := add_le_add (hw _) h1
      _ = _ := by ring
  have hXB : 0 ≤ (1 + 𝒟.fam.C0) * B := by positivity
  have hex : ∀ z, ∑ y, torusCondPrec 𝒟.fam 𝒟.h m z y * ξ y = Kb z := fun z => 𝒟.oldl_exact m hL w z
  -- the three errors
  have h1 : |∑ y, ((∑ z, 𝒟.prec m y z * C z x) - if y = x then 1 else 0) * ξ y| ≤ 𝒟.oldlE * ((1 + 𝒟.fam.C0) * B) :=
    oldl_abs_sum (hE x) hXB hX
  have h2 : |∑ z, C x z * ∑ y, (𝒟.prec m z y - torusCondPrec 𝒟.fam 𝒟.h m z y) * ξ y| ≤
      oldlG 𝒟.fam * (cutPrecErr 𝒟.fam 𝒟.R * ((1 + 𝒟.fam.C0) * B)) := by
    have h3 : ∀ z, |∑ y, (𝒟.prec m z y - torusCondPrec 𝒟.fam 𝒟.h m z y) * ξ y| ≤
        cutPrecErr 𝒟.fam 𝒟.R * ((1 + 𝒟.fam.C0) * B) := fun z =>
      oldl_abs_sum (cutPrec_sub_row 𝒟.fam 𝒟.h m 𝒟.R z) hXB hX
    exact oldl_abs_sum (hC x) ((abs_nonneg _).trans (h3 x)) h3
  have h3 : |∑ z, C x z * (S z - Kb z)| ≤
      oldlG 𝒟.fam * (𝒟.oldlGradC * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L * B) := by
    have h4 := fun z => 𝒟.oldl_grad m hL hB hw z
    exact oldl_abs_sum (hC x) ((abs_nonneg _).trans (h4 x)) h4
  have h4 : ∑ y, (∑ z, 𝒟.prec m y z * C z x) * ξ y = ∑ z, C x z * ∑ y, 𝒟.prec m z y * ξ y := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    rw [hsym z x, show 𝒟.prec m y z = 𝒟.prec m z y from cutPrec_symm 𝒟.fam 𝒟.h m 𝒟.R hL y z]; ring
  have hkey : w (blockOfFine m 𝒟.L x) - (∑ y, C x y * S y) - ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y =
      -(∑ y, ((∑ z, 𝒟.prec m y z * C z x) - if y = x then 1 else 0) * ξ y) +
        (∑ z, C x z * ∑ y, (𝒟.prec m z y - torusCondPrec 𝒟.fam 𝒟.h m z y) * ξ y) - ∑ z, C x z * (S z - Kb z) := by
    have h5 : ∑ y, (if y = x then (1 : ℝ) else 0) * ξ y = ξ x := by simp
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hex]
    rw [h4, h5]
    simp only [hξ]; ring
  rw [hkey]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (le_of_eq (abs_neg _)) le_rfl)) le_rfl).trans ?_)
  refine (add_le_add (add_le_add h1 h2) h3).trans (le_of_eq ?_)
  ring

end GasData

end PCMMassGap
