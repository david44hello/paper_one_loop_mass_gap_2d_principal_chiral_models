-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaALin30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaAEn30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α_h`, the exact action

The vertices of the step plus the exponent of the fluctuation are the action of the block step, the old lists and the Haar
density, in the chart `q = exp(ξ) V`. The affine rows are in `ala_squares`, the energy rows in `ala_energy`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The exact action.** -/
theorem alp_action (H : TorCtx M T L fam spec τ) (h : ℕ) (l : CanonLists M σ) (n : ℕ) [NeZero n] {b : ℝ} (hb : 0 < b)
    (W : TorusConfig M n) (Z : EuclideanSpace ℝ (TorusSite (n * L) × Fin M.dim)) :
    (fullModel T fam spec h l).totalVertex n b W Z + alpGauss fam h n (fun x a => Z (x, a)) =
      b * alpAction fam spec h n W ((fullModel T fam spec h l).spin n b W Z) +
        ∑ x, listsAt T l b (fun _ => True) (anchoredCfg ((fullModel T fam spec h l).spin n b W Z) x) +
        ∑ x, logHaar M T ((fullModel T fam spec h l).angle n b W Z x) := by
  set 𝒮 := fullModel T fam spec h l with h𝒮
  have h1 := ala_squares T fam spec h l n H.six hb W Z
  have h2 := ala_energy T fam spec h l n H.six H.wt W (𝒮.spin n b W Z)
  have h3 : b / 2 * (b⁻¹ * (2 * alpGauss fam h n fun x a => Z (x, a))) = alpGauss fam h n fun x a => Z (x, a) := by
    field_simp
  rw [← h𝒮] at h1 h2
  have e : 𝒮.totalVertex n b W Z =
      (∑ f, 𝒮.vertex n b W Z (.inl (.inl f)) + ∑ o, 𝒮.vertex n b W Z (.inl (.inr o))) +
        (∑ E, 𝒮.vertex n b W Z (.inr (.inl E)) +
          ((∑ f, 𝒮.vertex n b W Z (.inr (.inr (.inl (.inl f)))) +
            ∑ o, 𝒮.vertex n b W Z (.inr (.inr (.inl (.inr o))))) +
          (∑ x, 𝒮.vertex n b W Z (.inr (.inr (.inr (.inl x)))) +
            ∑ x, 𝒮.vertex n b W Z (.inr (.inr (.inr (.inr x))))))) := by
    unfold StepModel.totalVertex
    simp only [Fintype.sum_sum_type]
  have eL : ∑ x, 𝒮.vertex n b W Z (.inr (.inr (.inr (.inl x)))) =
      ∑ x, listsAt T l b (fun _ => True) (anchoredCfg (𝒮.spin n b W Z) x) := rfl
  have eH : ∑ x, 𝒮.vertex n b W Z (.inr (.inr (.inr (.inr x)))) = ∑ x, logHaar M T (𝒮.angle n b W Z x) := rfl
  rw [e, eL, eH]
  simp only [StepModel.vertex, ← Finset.mul_sum, Finset.sum_sub_distrib]
  linear_combination (b / 2) * h2 - (b / 2) * h1 - h3

end PCMMassGap
