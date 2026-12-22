-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededSup30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMeasAtom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededReads30B
public import PCMMassGap.Proofs.SectionThreeGasSeededChange30B
import Mathlib

/-!
# Section 3, families with seeds: change of variables, measurability

`v1.tex` lines 1088-1098, `[SharpO4, (5.28)]`. The Gaussian angles of the sites of `A` are replaced by their physical spins, in
the exponential chart with its Haar density. All other coordinates of the field are kept, with an independent reference
law. No global chart is needed.

The change of variables is `see_swap` in `SectionThreeGasSeededChange30B`. This file collects the parts.
-/
