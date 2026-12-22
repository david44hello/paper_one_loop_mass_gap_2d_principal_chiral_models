-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
public import PCMMassGap.Proofs.SectionFourScalarWinding30B
public import PCMMassGap.Proofs.SectionFourScalarQuad30B
import Mathlib

/-!
# Section 4: the scalar terms of one integration step

The scalar produced by one step is the coarse volume times a number that does not depend on the period,
up to an exponentially small error (`v1.tex` lines 1506-1530).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- The fresh scalar `stepSchurConst` is proportional to the coarse volume, up to a winding error. -/
theorem stepSchurConst_bulk_cmp (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4) :
    ∃ (A : ℕ → ℝ) (C : ℝ), 0 ≤ C ∧ ∀ (m : ℕ) [NeZero m] (s : ℕ) (r : Fin s),
      |stepSchurConst M T fam m s r -
        ((torusDim m L r.castSucc.val : ℕ) : ℝ) ^ 2 * A (s - 1 - r.val)| ≤
        C * ((torusDim m L r.castSucc.val : ℕ) : ℝ) ^ 2 *
          Real.exp (-lam * ((torusDim m L r.castSucc.val : ℕ) : ℝ)) := by
  have hH := covEnvConst_nonneg fam
  have hK : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
  refine ⟨freshBulkScalar_sfs fam (lieCasimirSqNorm T) (lieAnticommSqSum T),
    (L : ℝ) ^ 2 * ((|lieCasimirSqNorm T| / 8 + |lieAnticommSqSum T| / 16) *
        (2 * covEnvConst fam ^ 2 * famKExpConst fam) +
        |lieAnticommSqSum T| / 8 * covEnvConst fam) +
      (|lieCasimirSqNorm T| / 8 + |lieAnticommSqSum T| / 16) *
        (14 * covEnvConst fam ^ 2 * Real.exp (2 * lam * (L : ℝ))), by positivity,
    fun m _ s r => ?_⟩
  exact freshScalar_sub_le_sfs hL fam (lieCasimirSqNorm T) (lieAnticommSqSum T) (s - 1 - r.val)
    (torusDim m L r.castSucc.val) hlam_pos hlam_C (by linarith [fam.hm_op])

/-- Integrating one layer out of an incoming compensated quadratic list, in one color: the result is the
raw evaluation of the substituted list on the coarse layer, plus the coarse volume times a number that
depends only on the history and the list, up to a winding error. -/
theorem evalTorusQuadComp_schur_step_cmp (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 2) :
    ∃ (A : ℕ → FullQuadCoeffSpace (fam.m_op / 2) → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
        (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) (r : Fin s) (a : Fin M.dim)
        (c : FullQuadCoeffSpace (fam.m_op / 2)),
        (∀ uu, (fullQuadSubstOp L (fam.P (s - 1 - r.val)) (0, 0) (fun _ => c)).coeff uu =
          fullQuadSubstCoeff L (fam.P (s - 1 - r.val)) (0, 0) (fun _ => c) uu) →
        let Q := multiLayerFullMatrix spec m s eIdx
        let m_c := torusDim m L r.castSucc.val
        let h := s - 1 - r.val
        let f_fine : (Fin D → ℝ) → TorusSite (m_c * L) → ℝ :=
          fun z x => extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ x
        let f_coarse : (Fin D → ℝ) → TorusSite m_c → ℝ :=
          fun z Y => extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
        let c_next := fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => c)
        Integrable (fun z => evalTorusQuadComp (m_c * L) c (f_fine z)) (centeredGaussProb Q) ∧
        Integrable (fun z => evalTorusQuadRaw m_c c_next (f_coarse z)) (centeredGaussProb Q) ∧
        |(∫ z, evalTorusQuadComp (m_c * L) c (f_fine z) ∂(centeredGaussProb Q)) -
          (∫ z, evalTorusQuadRaw m_c c_next (f_coarse z) ∂(centeredGaussProb Q)) -
          (m_c : ℝ) ^ 2 * A h c| ≤
          C * weightedL1Norm c * (m_c : ℝ) ^ 2 * Real.exp (-lam * (m_c : ℝ)) := by
  have hH := covEnvConst_nonneg fam
  refine ⟨fun h c => bulkQuadScalar_sfs fam h c, 4 * (L : ℝ) ^ 2 * covEnvConst fam, by positivity, ?_⟩
  intro m _ s D eIdx r a c hcoeff Q m_c h f_fine f_coarse c_next
  have hσ : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  let Φ := quadCovForm_sfs hσ (m_c * L) c
  have hfine : (fun z => evalTorusQuadComp (m_c * L) c (f_fine z)) = fun z =>
      Φ (fun p => layerVal_sfs M m s eIdx a r.succ p.1 z * layerVal_sfs M m s eIdx a r.succ p.2 z) :=
    funext fun z => evalTorusQuadComp_eq_form_sfs hσ (m_c * L) c (f_fine z)
  have hcoarse : (fun z => evalTorusQuadRaw m_c c_next (f_coarse z)) = fun z =>
      Φ (fun p => predVal_sfs M m s eIdx a fam r p.1 z * predVal_sfs M m s eIdx a fam r p.2 z) :=
    funext fun z => (evalTorusQuadComp_subst_eq hL fam h m_c c hcoeff (f_coarse z)).symm.trans
      (evalTorusQuadComp_eq_form_sfs hσ (m_c * L) c _)
  have hsplit := layer_cov_split_sfs M spec m s eIdx a hL fam hbwt r
  have e1 := linearForm_expect_sfs (centeredGaussProb Q) Φ
    (fun z p => layerVal_sfs M m s eIdx a r.succ p.1 z * layerVal_sfs M m s eIdx a r.succ p.2 z)
    (fun p => layerVal_mul_integrable_sfs M spec m s eIdx a r.succ r.succ p.1 p.2)
  have e2 := linearForm_expect_sfs (centeredGaussProb Q) Φ
    (fun z p => predVal_sfs M m s eIdx a fam r p.1 z * predVal_sfs M m s eIdx a fam r p.2 z)
    (fun p => (hsplit p.1 p.2).1)
  rw [hfine, hcoarse]
  refine ⟨e1.1, e2.1, ?_⟩
  have hdiff : (∫ z, Φ (fun p => layerVal_sfs M m s eIdx a r.succ p.1 z *
          layerVal_sfs M m s eIdx a r.succ p.2 z) ∂(centeredGaussProb Q)) -
        (∫ z, Φ (fun p => predVal_sfs M m s eIdx a fam r p.1 z *
          predVal_sfs M m s eIdx a fam r p.2 z) ∂(centeredGaussProb Q)) =
      Φ (fun p => torusC fam h m_c p.1 p.2) := by
    rw [e1.2, e2.2, ← map_sub]
    congr 1
    funext p
    rw [Pi.sub_apply, sub_eq_iff_eq_add']
    exact (hsplit p.1 p.2).2
  rw [hdiff]
  exact quadCovForm_torusC_sub_le_sfs hL fam h m_c hσ hlam_pos hlam_C hlam_op c

end PCMMassGap
