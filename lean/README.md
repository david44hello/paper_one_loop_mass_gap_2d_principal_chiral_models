<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000034](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000034&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and a short step of this paper's own proof (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again for the theorems in its entry | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one_loop_mass_gap_2d_principal_chiral_models/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization

The paper is named on the [front page of this repository](../README.md).

Theorem 1.1 of the paper and its case `SU(N)` in the defining representation are proved here for the objects of the paper itself: Haar measure on a compact group, the nearest-neighbour weight, Gibbs states in infinite volume with reflection positivity, the reflection Hilbert space, its transfer operator and its symmetry sectors.

**Both have one hypothesis from another work, `LiuStatements`,** three statements based on D. Z. Liu, *Exponential decay of charged correlations at all temperatures in two-dimensional lattice sigma models with non-Abelian symmetry* (Zenodo, 2026): Proposition 5.1, one short step printed in Section 6.9, and Proposition 7.5. Lean does not prove them. Proposition 7.5 is taken for every side of the squares with the two properties that Liu's proof uses, as the paper remarks in Section 2.4. The short step is taken as Liu states it. The remark at the end of Section 2.1 that a corrected weight applies there is not formalized. [WHAT_TO_READ.md](WHAT_TO_READ.md) has the details. The lemmas that the paper takes over unchanged from OpenAI, *Sharp mass bounds for the two-dimensional O(4) model* (manuscript, 2026), are proved here in the form that the paper uses: Lemmas 4.1, 4.2, B.1 and D.1.

## The compared theorems

Ten theorems of the namespace `PCMMassGap` are compared with [RegistryChallenge.lean](RegistryChallenge.lean), which has every definition that they use and imports only Mathlib.

| Theorem | Content | Hypothesis from another work |
| --- | --- | --- |
| `thm_1_1_model_from_general_facts` | Theorem 1.1 | `LiuStatements` |
| `thm_1_1_suN_from_general_facts` | the limits `4π/N` for `SU(N)` in its defining representation | `LiuStatements` |
| `suN_is_simple_nonabelian_model` | `SU(N)`, `N ≥ 2`, is one of the groups, with `c_G = 2N` | none |
| `exists_rpState` | for every group of Theorem 1.1 and every `β > 0` there is a Gibbs state as in the theorem | none |
| `shiftPosObs_contraction` | used in `transferOp`: the time shift does not increase the seminorm | none |
| `geffActPosObs_norm` | used in `geffOp`: the symmetry group keeps the seminorm | none |
| `embedPosObs_congr` | used in both: linear maps that do not increase the seminorm respect the classes of observables | none |
| `reflectionForm_sesquilinear` | used in `reflectionCore`: the algebraic properties of the reflection form | none |
| `suN_compactSpace`, `suN_exists_ne_one` | used in `suNGroupRep`: `SU(N)` is compact and has more than one element | none |

## The files

- `PCMMassGap/Defs/All.lean` has every definition of the ten statements, with the proofs of the six lemmas. `RegistryChallenge.lean` repeats the definitions word for word.
- `PCMMassGap/Paper/Statements.lean` has 35 results of the paper, among them the first four theorems of the table.
- `PCMMassGap/Defs/` has further definitions, used by the results on single sections of the paper. `PCMMassGap/Proofs/` has the proofs.

The [claim map](CLAIM_MAP.tsv) gives the Lean name and the hypotheses for each result of the paper.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3.10 or newer. In this directory run

```sh
lake exe cache get
./scripts/check.sh
```

The first command downloads the compiled Mathlib. The second one checks the stored hashes, scans the sources for open proofs, added axioms and unsafe constructs, builds the library and the two comparison files, and compares Lean's axiom report for the 41 declarations of the claim map with [AUDIT.md](AUDIT.md). The ten open proofs in `RegistryChallenge.lean` are deliberate. A successful run ends with

```text
Audited 41 distinct declarations across 41 mapped rows (0 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To compare the library with the ten statements, run in the same directory

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake comparator --config=comparator.json
```

It ends with `Your solution is okay!`. The `export` line puts `nanoda_bin`, a checker that comes with Lean, on the `PATH`. `lake comparator` also needs `bubblewrap`.

A list of axioms does not show hypotheses. The two main theorems have `LiuStatements` as a hypothesis, and their statements say so.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
