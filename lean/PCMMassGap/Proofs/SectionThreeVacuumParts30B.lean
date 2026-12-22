-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumClose30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeVacuumAnchor30B
import Mathlib

/-!
# Section 3, the vacuum part: all parts hold in the regime
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Filter
open VacData (ballLoad)

/-- All parts of the proof hold in the regime. -/
theorem vacuum_parts (G_kp : KoteckyPreissFacts) (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    VacRegime M hM T K d0 σ fun 𝒟 ε => 𝒟.Parts ε := by
  refine (VacData.scales.and ((period_short M hM T K d0).and ((vac_family M hM T hT K d0 hσ).and
    ((lowRest_shape G_kp M hM T hT K d0 hσ).and ((lowAnchor_exact G_kp M hM T hT K d0 hσ).and
      ((low_match G_kp M hM T hT K d0 hσ).and ((low_split G_kp M hM T hT K d0 hσ).and
        ((kin_split M hM T hT K hd0 hd0_lt hσ).and (list_split M hM T hT K d0 hσ))))))))).mono ?_
  rintro 𝒟 ε - ⟨h1, h2, h3, h4, ⟨-, -, -, -, h5⟩, h6, h7, h8, h9⟩
  exact ⟨h1, fun m hm => ⟨(h2 m hm).1, short_of_period (h2 m hm).2⟩, h3, h4, h5, h6, h7, h8, h9⟩

end PCMMassGap
