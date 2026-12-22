-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSeededWgt30B
public import PCMMassGap.Proofs.SectionThreeGasSeededLast30B
public import PCMMassGap.Proofs.SectionThreeGasSeededCoreJet30B
import Mathlib

/-!
# Section 3, families with seeds: the field and the density along moved output spins

The spins `u` on `A` are fixed. The angle at `x ∈ A` is the logarithm of `u x (V [x])⁻¹`, so it moves with `V`, and so does the
field there. Each derivative costs a power of `exp p`, and that is enough, since the core pays `exp (-c p²)`.

* `see_exc_jet`, `see_fld_jet`, `see_wgt_jet`: the angle of a fixed spin, the field, the density (parts `Exc`, `Fld`, `Wgt`).
* `see_core_jet`: the core factor (part `CoreJet`).
* `see_atom_jet`: the letters (part `Last`).
-/
