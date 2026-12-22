# Kernel axiom audit

Lean reported dependencies for 34 distinct declarations in 34 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `PCMMassGap.bch_fourth_order_chord_identity` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.cor_2_2_infinite_screening` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.cor_3_2_terminal_density` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.doubling_cancellation_and_winding_sum` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.effective_action_kernel` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.group_block_geometry_checks` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.lemma_4_1_pinned_torus` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.lemma_5_1_terminal_entropy` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.lemma_5_2_effective_types` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.liu_prop_6_4_sqrt_correction` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.model_block_pinned_and_drift_application` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.model_rpstate_and_effective_types_application` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.model_screening_application` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.nonvacuity_su2_physical_sanity` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.nonvacuity_torus_green_4` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.ordered_dual2_and_five_term` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.os_contraction_and_spectral_bounds` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.prop_2_1_screening` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.prop_3_1_block_closure` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.prop_4_2_drift` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.ricci_one_loop_relation` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.scalar_block_operators` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.screening_variance_and_telescoping` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.suN_adjoint_casimir` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.suN_is_simple_nonabelian_model` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_a_invariance` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_b_charged_gap` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_c_sector_occurrence_and_gap` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_d_sector_log_law` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_e_complement_log_law` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_model_from_general_facts` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_suN_defining` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.thm_1_1_suN_from_general_facts` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `PCMMassGap.torus_green_determinant_identity` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
