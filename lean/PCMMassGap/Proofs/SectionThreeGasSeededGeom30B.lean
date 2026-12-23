-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGeomFacts30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGeomRead30B
import Mathlib

/-!
# Section 3, families with seeds: geometry of a family

Number of sites and diameter of the complete support, the sites read by hard factors lie well inside it, and small
output spins stay small under small moves.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {K : O4Consts} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

end GasData

end PCMMassGap
