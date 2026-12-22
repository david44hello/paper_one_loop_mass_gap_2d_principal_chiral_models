-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededSup30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMeanMom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededMeanDom30B
import Mathlib

/-!
# Section 3, families with seeds: moments of the score

The polynomials in the field that come from eight derivatives, together with the growth factors. The first lemma gives the
Gaussian mean, which enters the bound. The second one is a crude domination, used only to differentiate under the integral.

`see_tail_meas` is in `SectionThreeGasSeededMean30B`, `see_moment` in `SectionThreeGasSeededMeanMom30B`, `see_dom` in
`SectionThreeGasSeededMeanDom30B`.
-/
