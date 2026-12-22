-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
public import PCMMassGap.Proofs.SectionThreeGasOldSum30B
import Mathlib

/-!
# Section 3, the gas of one step: the isolated response of an old error

`v1.tex` lines 1118-1122 and 1230-1254, `[SharpO4, Lemma 5.5]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G4. Contraction of old errors.** The single old errors, anchored at the block of their old anchor, have
norm at most `ε` times the output cap at support exponent `gasExponent`, if `L` is large. The leading constant is
`C / L` with `C` independent of `L`, and there is no factor `R` or `p` in it. This is the only place where a
bound of this precision is needed.

1. Old labels with `s ≤ L^{1/4}`: Taylor expansion through order two. The value and the first derivative
   vanish at the identity, the affine Hessian vanishes by `Normalized`. The anchors of one block give `L²`,
   each contributes `C / L³ + o(1)`. The new load is at most `64`, so the exponential is a constant.
2. Labels with `s > L^{1/4}` and all winding labels: the direct composition bound `C (1 + s)^D` without a
   power of `R`. It is paid by `exp(64 s)` against `exp(gasExponent (32 s / L + 32))`.
3. The Gaussian guard `|Z| ≤ c p` costs `exp(-c p²)`, the omitted fluctuation `R^D / p²`, the attached profile
   nothing on the guard.

TeX: 1118-1122, 1230-1254. O4: Lemma 5.5, (5.34)-(5.37).
Existing tools: `short_label_low_order_bilinear_and_taylor_bounds`, `even_guard_centered_second_diff_le`,
`lemma_5_5_old_error_contraction_closure`, `ad_invariant_spatial_quad_isotropic`.
Uses from O4 Lemma 4.1: the bounds of `P_h` and of its first and second fine differences. -/
theorem old_response (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ)
    {ε : ℝ} (hε : 0 < ε) :
    GasRegime M hM T ch K d0 σ fun 𝒟 =>
      𝒟.oldW.Bound 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') :=
  old_sum M hM T hT ch K hd0 hd0_lt hσ hε

end PCMMassGap
