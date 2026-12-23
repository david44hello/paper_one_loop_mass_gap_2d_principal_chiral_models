-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumData30B
import Mathlib

/-!
# Section 3, the vacuum part: the family of the smooth polymers

* `VacData.IsFamily`: an activity pair that represents `vacActivity`. Its norm shows that every letter gains almost
  one power of `g`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-- An activity pair that represents the polymers of the smooth part. The load of a label is the number of its
letters. -/
structure VacData.IsFamily {M : PCMGroupRep} {σ : ℝ} (𝒟 : VacData M σ) (P : ActPair M) : Prop where
  str : P.Str 𝒟.R' 𝒟.Per
  plain : P.Plain 𝒟.Per
  smooth : P.Smooth 𝒟.T 𝒟.t' 𝒟.R' 𝒟.Per 𝒟.bigExp 1
  total : ∀ m [NeZero m], 𝒟.Per m → ∀ V X, GoodOnTorus M m 𝒟.t' X V →
    ∑' s : ℕ, P.tor m ((X, ∅), s) V = 𝒟.model.vacActivity m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V X
  low : ∀ m [NeZero m], 𝒟.Per m → ∀ V X s, s ≤ 4 → GoodOnTorus M m 𝒟.t' X V →
    P.tor m ((X, ∅), s) V = 𝒟.model.vacActS m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V s X

end PCMMassGap
