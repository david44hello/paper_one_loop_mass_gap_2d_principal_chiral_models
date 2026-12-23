-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeReserve30B
public import PCMMassGap.Proofs.SectionThreeGasClose30B
import Mathlib

/-!
# Section 3, the gas of one step: the integrated step as a polymer gas

`v1.tex` lines 1013-1130 and the first half of 1132-1165, `[SharpO4, Sections 5.2-5.4, Appendices C, D]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- For every state of the class the integrated step is, up to a constant, the output
kinetic factor times a gas of polymers with disjoint supports on the output torus:

* a polymer without bad output bonds has the weight `vacActivity` of the smooth part plus a remainder
  `Fr`, which has eight normalized derivatives and norm at most `ε` times the output cap;
* a polymer with a nonempty inventory of bad output bonds has weight in `Gs`, of site-hit norm at most
  `exp(-p^{3/10})`;
* the inventories partition the bad output bonds.

The remainder `Fr` collects the isolated response of the old errors, which contracts by `C / L`, the
number `theta`, the nonisolated uses of old errors, and everything of exceptional size: components with
input or noise seeds and no output seed, determinant and ratio chains, kernel tails, and opened defaults.
The lists of the density already stop at path length `R`, as in `shortModel`. The families do not depend on the period.

Order of choice: `ε` and the tube radius `δ`, then `L`, then `Cadm` and `P`, then `H'`.

TeX: 1013-1130, 1132-1152, 1230-1254. O4: Sections 5.2-5.4, Lemmas 5.3, 5.5, C.1, C.2, D.1, D.2.
Existing tools: `core_reserve`, `exterior_right_product_haar_chart`,
`exterior_haar_to_centeredGaussProb_factorization`, `holeWindowSymmTensorPrec_props`,
`shifted_window_affine_square_and_exact_linear_residual`, `one_residual_symm_window_cov_and_precision_diff`,
`eight_class_prepared_factor_product_bound`,
`appD_verify_D1_and_D2_from_hop_hits`, `appD_gaussian_product_from_hop_hits`,
`gauss_simultaneous_failure_tail_le`, `profile_opening_overlapping_failure_bound`,
`protected_chart_log_density_deriv`, `gaussian_quad_score_L4_bound`,
`primary_pattern_torus_geometry`, `prepared_factor_opening_component_bijection`,
`connected_subset_weight_sum_le`, `short_label_low_order_bilinear_and_taylor_bounds`,
`even_guard_centered_second_diff_le`, `lemma_5_5_old_error_contraction_closure`.
Uses from O4 Lemma 4.2: `X_direct`, `X_aux`, `ell_moment`, `N_col_moment`, `M_translation`,
`N_translation`, and `c0` before `L`. -/
theorem step_gas (S4 : SharpO4ClusterBlockInputs) (M : PCMGroupRep)
    (hM : IsSimpleNonAbelianModel M) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT : IsLieFrame M T) (K : O4Consts) {d0 σ : ℝ} (hd0 : 0 < d0) (hd0_lt : d0 < K.c0 / 16)
    (hσ : 0 < σ) {ε : ℝ} (hε : 0 < ε)
    (δ : ℝ) (hδ : 0 < δ) (hδ_le : δ ≤ generalTubeMaxRadius M hM / 2) :
    ∃ L₀ : ℕ, 16 ≤ L₀ ∧
      ∀ (L : ℕ) (hL : 6 ≤ L) [NeZero L], L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → SectionFourRates fam →
      ∀ B : ℝ,
      ∃ Cadm₀ P₀ : ℝ, ∀ Cadm P : ℝ, Cadm₀ ≤ Cadm → P₀ ≤ P → ∃ H₀ : ℝ, ∀ H' : ℝ, H₀ ≤ H' →
        let H := H' + blockGamma M L
        ∀ (h : ℕ) (lists : CanonLists M σ), lists.CapLe B → lists.IsInvariant T →
        ∀ b : ℝ, H / 2 ≤ b → b ≤ 2 * H → ∀ S : ClassState M, InClass T L Cadm P H S →
        ∃ (Fr : ErrFamily M) (Gs : CovFamily M),
          Fr.Reg T L Cadm P H' gasExponent (ε * errCap H') ∧
          Gs.Reg L Cadm H' gasExponent (seedCap P H') ∧
          ∀ (m : ℕ) [NeZero m], LevelPeriod M L Cadm H' m → ∃ c : ℝ, 0 < c ∧
            ∀ V : TorusConfig M m,
              oneStepPushforwardWeight M (groupSpec M hM L hL δ hδ hδ_le) m b
                  (classWeight T fam d0 lists P h H b S (m * L)) V =
                c * Real.exp (-b * kinEnergy fam d0 (h + 1) m (terminalCutoff P H') V) *
                  gasSum
                    (maskedReg M m (terminalCutoff P H') V fun X =>
                      (shortModel T fam (groupSpec M hM L hL δ hδ hδ_le) h lists
                        (levelRad H)).vacActivity m (levelRad H) (levelRad H') (terminalCutoff P H) b V X +
                      Fr.setWeight (levelRad H') m V X)
                    (Gs.torusWeight (levelRad H') m V)
                    (badBonds M m (terminalCutoff P H') V) := by
  obtain ⟨ch⟩ := exists_lieChart hT
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨W, D, -, h⟩ := (sector_identity M hM T hT ch K hd0 hd0_lt hσ).and
    ((phi_exact M hM T hT ch K hd0 hd0_lt hσ).and ((weights_exact M hM T hT ch K hd0 hd0_lt hσ).and
      ((smooth_family_bound S4 M hM T hT ch K hd0 hd0_lt hσ).and
        ((seeded_family_bound S4 M hM T hT ch K hd0 hd0_lt hσ).and
          ((old_response M hM T hT ch K hd0 hd0_lt hσ hε4).and
            ((atom_hits M hM T hT ch K hd0 hd0_lt hσ).and
              (gas_scales M hM T ch K d0 σ hε4)))))))
  obtain ⟨L₀, h16, h⟩ := h W D le_rfl le_rfl δ hδ hδ_le
  refine ⟨L₀, h16, fun L hL neL hLL hdy fam hfam hr B => ?_⟩
  obtain ⟨Cadm₀, P₀, h⟩ := h L hL neL hLL hdy fam hfam hr B
  refine ⟨Cadm₀, P₀, fun Cadm P hC hP => ?_⟩
  obtain ⟨H₀, h⟩ := h Cadm P hC hP
  refine ⟨H₀, fun H' hH' => ?_⟩
  intro H depth lists hcap hinv b hb1 hb2 S hS
  obtain ⟨N, hN⟩ := exists_classNorms hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h H' hH' depth lists hcap hinv b hb1 hb2 S hS N hN
  exact GasData.gas_of_data _ (le_trans (by norm_num) hL)
    ⟨hN.errB_nonneg, hN.errW_nonneg, hN.covB_nonneg, hN.covW_nonneg⟩ hε h1 h2 h3 h4 h5 h6 h7 h8

end PCMMassGap
