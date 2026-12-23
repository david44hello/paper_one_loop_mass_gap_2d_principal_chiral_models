-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededBase30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGaussMom30B
public import PCMMassGap.Proofs.SectionThreeGasSeededGaussDens30B
import Mathlib

/-!
# Section 3, families with seeds: Gaussian integrals

* `see_gauss_exp`: the mean of `exp (∑ λ Z²)` for a centered Gaussian field with covariance at most `C`.
* `see_gauss_sq`: the same for the square of one linear form.
* `see_gauss_density`: the law with an invertible covariance has a density, and the law with some frozen coordinates is
  its projection.

The first two are in `SectionThreeGasSeededGaussMom30B`, the third is in `SectionThreeGasSeededGaussDens30B`.
-/
