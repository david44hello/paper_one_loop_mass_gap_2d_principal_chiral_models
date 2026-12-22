-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGood30B
import PCMMassGap.Proofs.SectionThreeGasSectorDensParts30B
import Mathlib

/-!
# Sector identity: the density of one sector is measurable and bounded

The factors are finite products of bounded measurable functions of the fine spins, and the sums over the load converge.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-- The density of a sector is measurable. -/
theorem sec_dens_measurable (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    Measurable (𝒟.secDens m Pt C V tag) :=
  (seci_dens h hm Pt C V tag).1

/-- The density of a sector is bounded. -/
theorem sec_dens_bounded (h : 𝒟.SecOK) (hm : 𝒟.Period m) (Pt : Finset (Seed m 𝒟.L)) (C : Finset (Atom m 𝒟.L))
    (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L) :
    ∃ B, ∀ q, |𝒟.secDens m Pt C V tag q| ≤ B :=
  (seci_dens h hm Pt C V tag).2

end GasData

end PCMMassGap
