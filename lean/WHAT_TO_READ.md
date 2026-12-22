# What to read

## The short way

1. `PCMMassGap/Paper/Statements.lean` holds the 34 statements. The two main ones are at the end: `thm_1_1_model_from_general_facts` (Theorem 1.1 for every group of the paper) and `thm_1_1_suN_from_general_facts` (the case `SU(N)`).
2. `PCMMassGap/Defs/` holds every definition that the statements use. The only outside hypothesis is `LiuStatements` (`Defs/LiuStatements.lean`).
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, or `PROVED-GIVEN` hypotheses) and a note on its form.

`PCMMassGap/Proofs/` holds the proofs.

## Theorem 1.1, clause by clause

The hypotheses of `thm_1_1_model_from_general_facts` are a model `M : PCMGroupRep`, `IsSimpleNonAbelianModel M` and `LiuStatements`. The case `SU(N)` has only `2 ≤ N` and `LiuStatements`.

| Paper | Lean | Remark |
| --- | --- | --- |
| Compact connected group with simple non-Abelian Lie algebra, faithful unitary representation | `PCMGroupRep`, `IsSimpleNonAbelianModel` | The Lie algebra is the set of all skew matrices `X` with `exp(tX)` in the image of the representation. The number `c_G` is fixed by the total of the squared norms of `[T_a, T_b]` over `a` and `b`, which is `c_G` times the dimension. That the sum over `a` is `c_G` for every single `b` is proved. |
| Translation-invariant Gibbs states with reflection positivity through sites and bonds | `RPState` | See the first point under "Known differences". |
| These states are invariant under `G_eff` | clause 1, `IsGeffInvariant` | For every `β > 0`. |
| The norm of `T` is below one on the complement of the invariant vectors | clause 2, `H_charged` | `T` is `transferOp` on the completed reflection space. |
| The isotypic space of every nontrivial type is nonzero, and its gap is positive and finite | clause 3, `H_sector` | Stated as `0 < norm < 1`, so no logarithm of zero enters. |
| The limit `8π/c_G` for a fixed type, uniform in the states | clause 4, `TendstoUniformlyAtTop` | For every `ε` one threshold holds for all states. The type is fixed before `ε`. |
| The same limit on the whole nontrivial subspace | clause 5, `chargedGap` | |
| The same limit on the complement of the left-invariant vectors (end of Section 5) | clause 6, `leftChargedGap` | Not part of the printed Theorem 1.1. |
| `SU(N)`: the limit `4π/N` | `thm_1_1_suN_from_general_facts` | Lists the three limits. Clauses 1 to 3 for `SU(N)` follow from the first theorem with `suN_is_simple_nonabelian_model`. |

The statement is not empty: `model_rpstate_and_effective_types_application` gives such a state for every `β > 0`, as a limit along a subsequence of the even periodic squares, without any outside hypothesis.

## The outside hypothesis

`LiuStatements` is a definition of type `Prop`, not an axiom. It has three fields.

| Field | Source | What the paper adds |
| --- | --- | --- |
| `LiuStatements.liu_prop_5_1` | D. Z. Liu, Definition 4.1 and Proposition 5.1, for `C¹` fields on the unit square | Nothing. The form for arbitrary values on the edges is proved (`Proofs/LiuInterpolation.lean`). |
| `LiuStatements.liu_short_step` | D. Z. Liu, Section 6.9, "Short steps", with Proposition 6.6 in the short regime. This is a step printed in the proof of Theorem 6.1 there, not a numbered result | One short remark (Section 2.1, last sentences). The short step is taken as Liu states it. The paper corrects a weight in the proof of Liu's Proposition 6.4. Lean proves the corrected bound for the long steps (`Proofs/TransverseBoundMain.lean`), not for the short ones. |
| `LiuStatements.liu_prop_7_5` | D. Z. Liu, Proposition 7.5 | One short remark (Section 2.4). Liu states it for the side `R_*` of Theorem 6.1 there. Here it stands for every side with the two properties (6.1), because Liu's Section 7 uses only these. This is not formalized. |

The source is recent, a Zenodo record.

**Hypotheses of the theorems for single sections.** The theorems for single sections take records as hypotheses. The records for the screening, the block kernels, the pinned torus, the drift and the effective types are no further assumptions: the three model applications `model_screening_application`, `model_block_pinned_and_drift_application` and `model_rpstate_and_effective_types_application` construct them, the first one from `LiuStatements`, the other two without any outside hypothesis. The record `LiuWeightedSumInputs` in `liu_prop_6_4_sqrt_correction` is different. That theorem is about finite sums, with the numerical bounds of the record as hypotheses. The record is not constructed for a model, and the final theorems do not use it. For the currents themselves the bound for the long steps is deduced from Liu's Proposition 5.1 in `Proofs/TransverseBoundMain.lean`.

**Proved here although a source or a textbook has it:** Lemmas 4.1 and 4.2 on scalar block operators of OpenAI, *Sharp mass bounds for the two-dimensional O(4) model* (manuscript, 2026), in the form that the paper uses: `a = 1`, the identities (4.7) to (4.10) and (B.6), exponential decay (`scalar_block_operators`, `Proofs/BlockOpsMain.lean`). Also Lemmas B.1 and D.1 of the same manuscript, the cluster expansion of a finite polymer gas (Kotecký and Preiss), the first correction in the method of Laplace with Gaussian moments, the Green function of the square torus at the origin, a lower bound for the volume of small balls in the groups of the paper, and the theorem that every irreducible representation occurs in a tensor power of a faithful one that is closed under conjugation (all joined in `Proofs/OutsideFacts.lean`). Also Schur's lemma for `c_G` (`Proofs/CasimirOfSimple.lean`), the iteration of the short steps (`Proofs/ShortStepIteration.lean`) and the case of right averages in Proposition 2.1 (`Proofs/InversionSymmetry.lean`).

## Known differences between the paper and Lean

- **States.** `RPState` asks for the real part of the two reflection forms to be at least zero, and for invariance under the site reflection. In the paper this invariance follows from positivity for all complex functions. The class of states is the same.
- **The Ricci constant.** The abstract also writes the law as `2π/λ`. In Lean `λ` (`ricciCoeff`) is defined as `c_G/4`. The curvature formula itself is not formalized. The theorem uses only `8π/c_G`.
- **The constant `κ`** in Liu's inequalities is replaced by the dimension of the representation, which is at least as large. The hypotheses say less by this, not more.
- **Values that Lean fills in.** A real supremum of an unbounded set, a sum that does not converge and the logarithm of zero are `0` in Lean. The supremum of the cell Hessian is over a nonempty bounded set. The sums over block operators converge by the stated exponential bounds. By clause 2 the norm on the complement of the invariant vectors is below one. It is positive, because this space contains the isotypic space of a nontrivial type, where clause 3 gives a positive norm. The complement of the left-invariant vectors lies between such an isotypic space and the complement of the invariant vectors, so its norm is between zero and one too.
- **References** such as `v1.tex:1013` in comments are to the TeX source of version 1 of the paper. Some comments in `Proofs/` count the subsections of Section 2 one too low: there 2.2 and 2.3 can stand for Sections 2.3 and 2.4 of the paper. The TeX lines are the exact reference.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the 34 declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 34 statements from a file with open proofs and checks that the library proves exactly these statements from the three standard axioms. See [the comparator folder](../comparator/README.md).
- `lake env lean PrintAxioms.lean` prints the 34 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/` with the paper.

Most proof files import all of Mathlib in their private part. One Lean process then needs about 5 GB of memory.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
