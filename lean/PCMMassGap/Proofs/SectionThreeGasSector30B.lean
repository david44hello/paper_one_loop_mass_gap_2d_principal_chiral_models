-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasDefs30B
import PCMMassGap.Proofs.SectionThreeGasSectorFixed30B
import PCMMassGap.Proofs.SectionThreeGasSectorRegime30B
import PCMMassGap.Proofs.SectionThreeGasSectorCovar30B
import PCMMassGap.Proofs.SectionThreeGasSpins30B
import Mathlib

/-!
# Section 3, the gas of one step: the exact sector identity

`v1.tex` lines 1013-1066, `[SharpO4, (5.15), (5.19), (5.20), Section 5.3, Appendix C.1-C.4]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- **G1. The sector identity.** For every output configuration the integrated density is a constant times
the output kinetic factor times the sum over all families of atoms whose output seeds are exactly the bad
output bonds. The constant does not depend on `V`.

This is algebra and change of variables. Estimates enter only through: the numerical range is far below `R`,
all angles of a full sector are below `R t`, `C_s` is positive, and the opened Gaussian ratios are integrable.

Order of the proof:
1. tags: `torusOneStepObsDensity_eq_tag_sum`;
2. `rows_sum` for the numerical kernels, tails for the rest of both energies;
3. insert `G + (1 - G)` at every input bond and block; the output seeds are the bad output bonds;
4. expand the cover, all its bonds are input seeds; replace a bulk label by its eight copies;
5. on the full sector all cutoffs, gates and attached profiles are `1`;
6. exterior chart `LieChart.haar`, then `shifted_window_affine_square_and_exact_linear_residual` with
   `P₀ = C_s`;
7. `C_s⁻¹ - A = ((1 + E)⁻¹ - 1) A` and the trace formula for `log det C_s`; cut both with `moeb`;
8. expand the product of `1 + letter`.

TeX: 1013-1066. O4: (5.15), (5.19), (5.20), Section 5.3, Appendix C.1-C.4.
Existing tools: `rows_sum`, `torusOneStepObsDensity_eq_tag_sum`, `exterior_right_product_haar_chart`,
`shifted_window_affine_square_and_exact_linear_residual`, `one_residual_symm_window_cov_and_precision_diff`,
`holeWindowSymmTensorPrec_props`, `gaussZ_exact_formula`, `exterior_frozen_angle_product_haar_chart`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `M_translation`. -/
theorem sector_identity (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16) (hσ : 0 < σ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.Period m →
      ∃ c : ℝ, 0 < c ∧ ∀ V : TorusConfig M m,
        oneStepPushforwardWeight M 𝒟.spec m 𝒟.b
            (classWeight 𝒟.T 𝒟.fam 𝒟.d0 𝒟.lists 𝒟.P 𝒟.h 𝒟.H 𝒟.b 𝒟.S (m * 𝒟.L)) V =
          c * Real.exp (-𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V) *
            ∑ Γ : Finset (Atom m 𝒟.L), if outInv Γ = badBonds M m 𝒟.t' V then 𝒟.phi m 𝒟.t' Γ V else 0 := by
  refine ((sec_regime_ok M hM T hT ch K d0 σ).and (sec_regime_win M hM T ch K d0 σ)).mono ?_
  exact fun 𝒟 h m _ hm => GasData.sec_identity h.1 (h.2 m) hm

end PCMMassGap
