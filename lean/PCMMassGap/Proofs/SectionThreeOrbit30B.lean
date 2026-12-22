-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitEnd30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: the canonical orbit

`v1.tex` lines 1167-1228, `[SharpO4, Section 5.5, Lemma 5.4]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- For a small rate `σ` and every large dyadic `L` the canonical orbit exists: seven invariant
lists at each depth, bounded in the norm of rate `σ`, related by the canonical step with the
coefficients `α_h = sectionFourAlpha` and some `κ_h`, and `κ_h` converges exponentially.

The rate is chosen from the constants `K` only. It has to lie below the decay rate of `C_h` in coarse
units, which the field `C_decay` does not give uniformly in `L`; derive it from the lower bound
`C_h⁻¹ ≥ c L⁻²` by conjugation with `exp(ε |x| / L)`.

TeX: 1167-1228. O4: Section 5.5, Appendix B. Existing tools: `fullTensorHigherSubst_sum_contraction`,
`fullCanonical7Slot_orbit_converges_in_norm`, `slotList_orbit_in_caps_and_exp_cauchy`,
`exists_inductive_caps_of_triangular_growth`, `slotList_precomp_readout_exp_conv`,
`stationary_prediction_residual_4_9`, `cubic_cancellation_three_parts`,
`ad_invariant_linear_form_eq_zero`, `ad_invariant_spatial_quad_isotropic`,
`tubeProj_tangent_taylor3_uniform_ball`, `zero_output_kinetic_and_obs_even`.
For the value of `α_h`: `sectionFourAlpha`, `order2_canonical_recursion`,
`stepSchurFreshQuart_eq_evalTorusQuart_S4_fresh`, `sectionFourAlpha_converges`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `ell_history`, `N_col_moment`, `MN_history`,
`M_translation`, `N_translation`. -/
theorem canonical_orbit_exists (S4 : SharpO4ClusterBlockInputs) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT : IsLieFrame M T) (K : O4Consts) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ K.m_op / 4 ∧ ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∀ (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2),
        Nonempty (CanonOrbit T hL fam (groupSpec M hM L hL δ hδ hδ_le) σ) :=
  canonical_orbit_exists_proof S4 M hM T hT K

end PCMMassGap
