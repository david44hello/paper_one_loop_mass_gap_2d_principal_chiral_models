-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNew30B
public import PCMMassGap.Proofs.SectionThreeOrbitNewAlphaP30B
import Mathlib

/-!
# Section 3, the canonical orbit: `α` of the orbit

The affine coefficient of the step is `sectionFourAlpha`, and the new quartic list continues the recursion of `V4_bulk`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The coefficient `α` and the quartic list of the next depth.** -/
theorem nxt_alpha (H : TorCtx M T L fam spec τ) (hrates : SectionFourRates fam) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ)
    (hσ : 7 * τ ≤ σ * L) (h : ℕ) {l : CanonLists M σ} (hl : l.IsInvariant T) (hP : AlpSame T H.six fam h l.P4) :
    nxtA T fam spec τ h l = sectionFourAlpha M T H.six fam h ∧
      AlpSame T H.six fam (h + 1) (nxt T fam spec τ h l).P4 :=
  nxt_alpha_proof H hrates hσ0 hστ hσ h hl hP

end PCMMassGap
