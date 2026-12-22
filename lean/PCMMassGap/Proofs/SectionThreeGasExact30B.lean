-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeGasExactWeights30B
public import PCMMassGap.Proofs.SectionThreeGasExactHop30B
import Mathlib

/-!
# Section 3, the gas of one step: shape and symmetries of the polymers

`v1.tex` lines 1151-1156, `[SharpO4, Appendix C.4, C.5, Lemma C.2]`. No estimate enters, except that a quadratic
or determinant letter vanishes unless its sites are joined by steps of length `2 R`. This is part of the envelope of
the letters (`letter_envelope`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G2b. Shape, symmetries and independence of the period.** The three weights built from `phi` have the exact
properties that are needed to lift them: a nonzero weight has a connected support with a record of its
load, it depends on the spins of its support only, and for short loads it is invariant under left and
right multiplication, translations and the square group, and does not depend on the period.

TeX: 1151-1165. O4: pp. 39-41, (5.4), Appendix C.4.
Idea: the symmetries permute the atoms and preserve `coreVal` and `atomVal`. A short family lies in a part of
the torus that lifts to `ℤ²`, and all kernels are cut far below the period. The `far` letters and the old
winding labels have loads that are never short.
Existing tools: `vac_vertex_turn`, `vac_connected_map`, `vac_blockOf_turn` and the other turns in
`SectionThreeVacuumTurn30B`, `SectionThreeVacuumLaw30B`, `SectionThreeVacuumSquare30B`,
`LatRecord.union`, `TorusRecord.union`, `LatRecord.image_torus`, `torusK_quad_nonneg_and_d4_invariant`,
`isAdmittedPeriodAt_step_transfer`. -/
theorem weights_exact (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 =>
      𝒟.oldW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' ∧ 𝒟.restW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' ∧ 𝒟.seedW.Exact 𝒟.L 𝒟.Cadm 𝒟.H' := by
  refine ((exa_regime_spin M hM T hT ch K d0 σ).and (exa_regime_hop M hM T hT ch K hd0 hd0_lt hσ)).mono ?_
  rintro 𝒟 ⟨⟨h1, h2, h3⟩, h4⟩
  have hF : exa_Facts 𝒟 := ⟨h1, h2, h3, h4⟩
  exact ⟨exa_oldW_exact hF, exa_restW_exact hF, exa_seedW_exact hF⟩

end PCMMassGap
