-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.All
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# The statements of `[Liu]`

`LiuStatements` is defined in `Defs/All.lean`. It has three fields. The first is `[Liu, Prop. 5.1]` for fields that are `C¹` on the plane,
with `κ` replaced by the dimension of the representation. The form for arbitrary
values on the edges with a discrete norm, the first field of `LiuPinnedCellInputs`, is proved from it in
`Proofs/LiuInterpolation.lean`. The other two fields are those of `LiuPinnedCellInputs`.
-/

