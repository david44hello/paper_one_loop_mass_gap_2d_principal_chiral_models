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

# One-Loop Mass-Gap Law in 2D Principal Chiral Models: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models).

This folder proves Theorem 1.1 of the paper and its case `SU(N)` in Lean 4, for the objects of the paper itself: Haar measure on a compact group, the nearest-neighbor weight, Gibbs states in infinite volume with reflection positivity, the reflection Hilbert space, its transfer operator and its symmetry sectors.

One group of outside results is not proved here. It is written as an explicit hypothesis of the theorems that use it: `LiuStatements`, three statements based on D. Z. Liu, *Exponential decay of charged correlations at all temperatures in two-dimensional lattice sigma models with non-Abelian symmetry* (Zenodo, 2026): Proposition 5.1 as printed, one short step printed in Section 6.9, and Proposition 7.5. The lemmas that the paper takes over unchanged from OpenAI, *Sharp mass bounds for the two-dimensional O(4) model* (manuscript, 2026), are proved here: Lemmas 4.1, 4.2, B.1 and D.1, in the form that the paper uses.

No main argument of the paper is assumed. Two short remarks of the paper on how Liu's statements are used are part of this hypothesis. [WHAT_TO_READ.md](WHAT_TO_READ.md) names them, explains the statements and lists the known differences between the paper and Lean.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 34 distinct declarations across 34 mapped rows (0 unmapped).
PASS Published AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
