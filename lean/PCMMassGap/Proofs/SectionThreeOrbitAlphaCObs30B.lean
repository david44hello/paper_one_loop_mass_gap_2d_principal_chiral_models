-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaCKin30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the observation term through order four

Expansion of the chord between the output spin and the projected block mean of the input spins.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {spec : GroupObsSpec M L}

/-- The site `p` of the block `y`. -/
def alcPt (n L : ℕ) (y : TorusSite n) (p : Fin L × Fin L) : TorusSite (n * L) :=
  (((y.1.val * L + p.1.val : ℕ) : ZMod (n * L)), ((y.2.val * L + p.2.val : ℕ) : ZMod (n * L)))

/-- The quartic form of the observation term. -/
noncomputable def alcO4 (spec : GroupObsSpec M L) (n : ℕ) [NeZero n] {N : ℕ} (V : TorusSite n → Matrix (Fin N) (Fin N) ℂ)
    (X : TorusSite (n * L) → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ y : TorusSite n, obsChordQuarticPoly spec.b_wt (V y) fun p => X (alcPt n L y p)

/-- **The observation term through order four.** -/
theorem alc_obs (hT : IsLieFrame M T) (hL : 6 ≤ L) (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) (n : ℕ) [NeZero n] :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 < r ∧ ∀ R : ℝ, 0 ≤ R → R ≤ r → ∀ (η : TorusSite n → Fin M.dim → ℝ)
      (ξ : TorusSite (n * L) → Fin M.dim → ℝ), ‖η‖ ≤ R → ‖ξ‖ ≤ R →
      |(1 / 2 : ℝ) * ∑ y, M.chordDist (cfgOf T η y)
            (spec.proj (blockMatrixMean M spec (readTorusBlock n L y (cfgOf T ξ)))) ^ 2 -
          (1 / 2) * ∑ a, ∑ y, (η y a - ∑ x, torusQ smoothL5Profile1D L n y x * ξ x a) ^ 2 -
          alcO4 spec n (fun y => colMat T (η y)) (fun x => colMat T (ξ x))| ≤ C * R ^ 5 := by
  obtain ⟨R₀, C₅, hR₀, hC₅, hobs⟩ :=
    physicalObsChord_taylor4_uniform_ball M spec T hT.skew hT.orth hT.exp_mem hT.mem_span
  have hd : (0 : ℝ) < M.dim + 1 := by positivity
  refine ⟨(1 / 2) * ∑ _y : TorusSite n, C₅ * (M.dim + 1) ^ 5, R₀ / (M.dim + 1), by positivity, by positivity,
    fun R hR hRr η ξ hη hξ => ?_⟩
  have hmem : ∀ v : Fin M.dim → ℝ, colMat T v ∈ Submodule.span ℝ (Set.range T) := fun v => by
    unfold colMat
    refine Submodule.sum_mem _ fun a _ => ?_
    have h1 : (v a : ℂ) • T a = v a • T a := by ext i j; simp
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have hRR : (M.dim + 1) * R ≤ R₀ := by rw [mul_comm]; exact (le_div_iff₀ hd).mp hRr
  have key : ∀ y, |M.chordDist (cfgOf T η y)
        (spec.proj (blockMatrixMean M spec (readTorusBlock n L y (cfgOf T ξ)))) ^ 2 -
      (∑ a, (η y a - ∑ x, torusQ smoothL5Profile1D L n y x * ξ x a) ^ 2 +
        obsChordQuarticPoly spec.b_wt (colMat T (η y)) fun p => colMat T (ξ (alcPt n L y p)))| ≤
      C₅ * (M.dim + 1) ^ 5 * R ^ 5 := fun y => by
    have h1 := (hobs ((M.dim + 1) * R) (by positivity) hRR (colMat T (η y)) (cfgOf T η y)
      (fun p => colMat T (ξ (alcPt n L y p))) (readTorusBlock n L y (cfgOf T ξ)) (hmem _)
      (alc_size hT ((norm_le_pi_norm η y).trans hη)) (hT.rho_expG _) (fun p => hmem _)
      (fun p => alc_size hT ((norm_le_pi_norm ξ _).trans hξ)) fun p => hT.rho_expG _).2
    have h2 : frobNormSq (colMat T (η y) - ∑ p, (spec.b_wt p : ℂ) • colMat T (ξ (alcPt n L y p))) =
        ∑ a, (η y a - ∑ x, torusQ smoothL5Profile1D L n y x * ξ x a) ^ 2 := by
      rw [← colMat_sum_sff T Finset.univ spec.b_wt fun p => ξ (alcPt n L y p), ← colMat_sub_sff, alc_colMat,
        frobNormSq_lieElt hT.orth]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [torusQ_apply_eq hL n y fun x => ξ x a]
      congr 2
      exact Finset.sum_congr rfl fun p _ => by rw [hw p]; rfl
    rw [h2] at h1
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow]; ring
  unfold alcO4
  rw [Finset.sum_comm (f := fun a y => (η y a - ∑ x, torusQ smoothL5Profile1D L n y x * ξ x a) ^ 2), ← mul_sub, ← mul_sub,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [sub_sub]
  exact key y

end PCMMassGap
