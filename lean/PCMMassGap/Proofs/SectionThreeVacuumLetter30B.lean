-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumMeas30B
public import PCMMassGap.Proofs.SectionThreeVacuumLoc30B
public import PCMMassGap.Proofs.SectionThreeVacuumSpinLaw30B
public import PCMMassGap.Proofs.SectionThreeVacuumSmall30B
public import PCMMassGap.Proofs.SectionThreeVacuumPlane30B
import Mathlib

/-!
# Section 3, the vacuum part: the facts on single letters

`letter_facts` collects measurability, bounds, locality, size and invariance of the vertices.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- The facts hold in the regime. -/
theorem letter_facts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ => 𝒟.LetterFacts := by
  refine ((letter_meas M hM T hT K d0 hσ).and ((letter_bdd M hM T hT K d0 hσ).and ((letter_loc M hM T hT K d0 hσ).and
    ((letter_small M hM T hT K d0 hσ).and ((letter_spin M hM T hT K d0 hσ).and
      (letter_plane M hM T hT K d0 hσ)))))).mono ?_
  rintro 𝒟 ε - ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end PCMMassGap
