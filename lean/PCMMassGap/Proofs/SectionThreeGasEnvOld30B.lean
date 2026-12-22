-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvOldBulk30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOldWind30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOldTheta30B
public import PCMMassGap.Proofs.SectionThreeGasEnvOldTail30B
import Mathlib

/-!
# Section 3, the gas of one step: envelopes of tails, theta term and old errors

`v1.tex` lines 1067-1110. One class of letters of `letter_envelope`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

/-- **Tails, theta term, old errors.** All are regular functions of physical spins, composed with the fine
spins: `spins_along` and `C8Bound.along` give the derivatives. An old error is bounded by its norm times powers
of `R` and of the load. A tail is paid by `exp(-c d)` at the distance `d` of the sites that it reads. A tail
that winds has the extra load `m / R' + 1`, and no more can be paid.

TeX: 1067-1110. O4: (5.23)-(5.25), Appendix D.1. -/
theorem env_old (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      (∀ f J far, 𝒟.LetterBound m (.inTail f J far)) ∧ (∀ E J far, 𝒟.LetterBound m (.outTail E J far)) ∧
      (∀ x, 𝒟.LetterBound m (.theta x)) ∧ (∀ x X s, 𝒟.LetterBound m (.oldB x X s)) ∧
      ∀ x X, 𝒟.LetterBound m (.oldW x X) := by
  refine ((((envo_inTail M hM T hT ch K hd0 hd0_lt hσ).and (envo_outTail M hM T hT ch K hd0 hd0_lt hσ)).and
    ((envo_theta M hM T hT ch K hd0 hd0_lt hσ).and (envo_oldB M hM T hT ch K hd0 hd0_lt hσ))).and
      (envo_oldW M hM T hT ch K hd0 hd0_lt hσ)).mono fun 𝒟 h m _ hm => ?_
  exact ⟨h.1.1.1 m hm, h.1.1.2 m hm, h.1.2.1 m hm, h.1.2.2 m hm, h.2 m hm⟩

end PCMMassGap
