-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.PinnedCellExternalDefs

/-!
# The moment bound for currents as a separate hypothesis

`LiuMomentBound` is the statement of the field `LiuPinnedCellInputs.liu_prop_5_1` alone (Liu,
Proposition 5.1). The transverse current bound is proved from it, so the lemmas on which that proof
rests take this hypothesis and not the whole record.
-/

@[expose] public section

namespace PCMMassGap

/-- The moment bound for currents on a pinned square, Liu, Proposition 5.1. -/
def LiuMomentBound : Prop :=
  ∀ (M : PCMGroupRep), IsSimpleNonAbelianModel M →
  ∀ (p : ℕ), 1 ≤ p →
    ∃ C_p : ℝ, 0 < C_p ∧
      ∀ (β : ℝ), 0 < β → ∀ (S : ℕ), 1 ≤ S →
      ∀ (C : PinnedCellData M β S)
        (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M (F₁ e)) →
        (∀ e, IsInLieAlg M (F₂ e)) →
        (pinnedCellExpect M C (fun ω => |pinnedCellCurrentOfField M C F₁ F₂ ω| ^ p)) ^
            (1 / (p : ℝ)) ≤
          C_p * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (S : ℝ)) *
            staggeredCellC1Norm S F₁ F₂

end PCMMassGap
