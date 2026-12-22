-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaEFresh30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaETrace30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the mean of the second order

The mean over the fluctuation is a constant, a quadratic form and the next quartic list. The trace of the quadratic form over
the colors is the source of Section 4 plus the old packets at the interpolated field, up to a winding error.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The mean of the second order.** -/
theorem alp_mean (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ : 0 < σ) (h : ℕ) (l : CanonLists M σ)
    (hP : AlpSame T H.six fam h l.P4) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (n : ℕ) [NeZero n], ∃ (c₀ : ℝ) (Q : (TorusSite n → Fin M.dim → ℝ) → ℝ),
      (∀ (t : ℝ) Y, Q (fun x a => t * Y x a) = t ^ 2 * Q Y) ∧
      (∀ Y, alpMean T fam spec h l n Y =
        c₀ + Q Y + evalTorusQuart n (liftColorQuart T (V4_bulk H.six fam (h + 1))) Y) ∧
      ∀ (f : TorusSite n → ℝ) (F : ℝ), (∀ x, |f x| ≤ F) →
        |∑ a, Q (fun x b => if b = a then f x else 0) - M.dim * (evalTorusQuadRaw n (sectionFourSource M T H.six fam h) f +
          evalTorusQuadComp (n * L) l.I2 fun x => ∑ y, torusP fam h n x y * f y)| ≤
            C * ((n : ℝ) ^ 4 * F ^ 2 * Real.exp (-c * n)) := by
  have hmo := fam.hm_op
  have hmC := fam.hm_C
  have hσ4 : 0 ≤ fam.m_op / 4 := by linarith
  set lam : ℝ := min (fam.m_C / 2) (fam.m_op / 4) with hlam
  have hlam_pos : 0 < lam := lt_min (by linarith) (by linarith)
  obtain ⟨C₂, hC₂, hcmp⟩ := ale_contr_cmp H.six T fam h (V4_bulk H.six fam h) hlam_pos (min_le_left _ _) (min_le_right _ _)
  set C₁ : ℝ := freshCmpConst fam (lieCasimirSqNorm T) (lieAnticommSqSum T) lam with hC₁
  have hC₁_nn : 0 ≤ C₁ := freshCmpConst_nonneg fam _ _ lam
  have hstep := (hrates.quartic_step h (0, 0) (fun _ => V4_bulk H.six fam h) (fun _ => V4_bulk H.six fam h) _
    (weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le) _) (fun _ _ => le_rfl)).1
  refine ⟨C₁ + C₂, lam, by positivity, hlam_pos, fun n _ => ?_⟩
  let e := Fintype.equivFin (TorusSite (n * L) × Fin M.dim)
  obtain ⟨c₄, hq4⟩ := ale_quart_mean (T := T) (h := h) (n := n) (fam := fam) e hσ4 H.six H.hhist (V4_bulk H.six fam h)
  obtain ⟨c₂, hq2⟩ := ale_two_mean (h := h) (n := n) (fam := fam) (M := M) e hσ.le H.six H.hhist l.I2
  refine ⟨stepSchurConst M T fam n (h + 1) 0 + c₄ + c₂, fun Y => aleFresh T fam h n Y +
    aleContr T fam h n (V4_bulk H.six fam h) (alpPred fam h n Y) +
    ∑ a, evalTorusQuadComp (n * L) l.I2 fun x => alpPred fam h n Y x a, fun t Y => ?_, fun Y => ?_, fun f F hf => ?_⟩
  · -- homogeneity
    have h1 : alpPred fam h n (fun x a => t * Y x a) = fun x a => t * alpPred fam h n Y x a := by
      funext x a
      unfold alpPred
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    dsimp only
    rw [h1, ale_fresh_smul, ale_contr_smul]
    simp only [ale_comp_smul, ← Finset.mul_sum]
    ring
  · -- the mean
    have h1 := ((ale_delta_mean H h n e Y).add (hq4 (alpPred fam h n Y))).add (hq2 (alpPred fam h n Y))
    unfold alpMean
    rw [ale_law (h := h) T spec l H.six H.hhist e fun Z => alpAct T fam h l n Y fun x a => alpPred fam h n Y x a + Z x a]
    have h2 : ∀ z, alpAct T fam h l n Y (fun x a => alpPred fam h n Y x a + aleZ n e z x a) =
        stepSchurDelta M fam n (h + 1) 0 (fun y => colMat T (Y y))
            (fun x => colMat T (fun a => alpPred fam h n Y x a + aleZ n e z x a)) +
          evalTorusQuart (n * L) (liftColorQuart T (V4_bulk H.six fam h)) (fun x b => alpPred fam h n Y x b + aleZ n e z x b) +
          ∑ a, evalTorusQuadComp (n * L) l.I2 fun x => alpPred fam h n Y x a + aleZ n e z x a := fun z => by
      unfold alpAct
      rw [hP (n * L)]
    simp only [h2]
    rw [h1.2, ale_quart_subst H.six h n _ hstep Y,
      evalTorusQuart_lift_add_sfq hσ4 T n (V4_bulk H.six fam (h + 1)) _ (S4_fresh H.six fam h) (fun _ => rfl) Y]
    ring
  · -- the trace over the colors
    have hF : 0 ≤ F := (abs_nonneg _).trans (hf 0)
    have b₁ := ale_fresh_trace H.six T fam h hlam_pos (min_le_left _ _) (min_le_right _ _) n f F hf
    have b₂ := hcmp n f F hf
    have e₃ : ∑ b : Fin M.dim, ∑ a : Fin M.dim, evalTorusQuadComp (n * L) l.I2
        (fun x => alpPred fam h n (fun x b' => if b' = b then f x else 0) x a) =
        M.dim * evalTorusQuadComp (n * L) l.I2 fun x => ∑ y, torusP fam h n x y * f y := by
      have h0 : evalTorusQuadComp (n * L) l.I2 (fun _ => 0) = 0 := by
        simp [evalTorusQuadComp, torusSquareAvgQuadPacket]
      have h1 : ∀ b a : Fin M.dim, evalTorusQuadComp (n * L) l.I2
          (fun x => alpPred fam h n (fun x b' => if b' = b then f x else 0) x a) =
          if a = b then evalTorusQuadComp (n * L) l.I2 (fun x => ∑ y, torusP fam h n x y * f y) else 0 := fun b a => by
        unfold alpPred
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ite_false, mul_zero, Finset.sum_const_zero, h0]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hsrc : evalTorusQuadRaw n (sectionFourSource M T H.six fam h) f = evalTorusQuadRaw n (S2_fresh M T H.six fam h) f +
        evalTorusQuadRaw n (quarticToQuadContr M T H.six fam h (V4_bulk H.six fam h)) f :=
      evalTorusQuadRaw_add_sfq (by linarith) (by linarith) n (sectionFourSource M T H.six fam h)
        (S2_fresh M T H.six fam h) (quarticToQuadContr M T H.six fam h (V4_bulk H.six fam h)) (fun _ => rfl) f
    simp only [Finset.sum_add_distrib]
    rw [e₃, hsrc]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
    have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
    have hE : (n : ℝ) ^ 2 * F ^ 2 * Real.exp (-lam * n) ≤ (n : ℝ) ^ 4 * F ^ 2 * Real.exp (-lam * n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn24 (sq_nonneg F)) (Real.exp_pos _).le
    have m₁ := mul_le_mul_of_nonneg_left hE hC₁_nn
    have m₂ := mul_le_mul_of_nonneg_left hE hC₂
    have a₁ := abs_le.mp b₁
    have a₂ := abs_le.mp b₂
    rw [abs_le]
    constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]

end PCMMassGap
