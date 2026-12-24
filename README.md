# One-Loop Mass-Gap Law Proven in Every Charged Sector of 2D Principal Chiral Models

**Author:** Dave Goel
**Version:** v3 (35 pages)
**Zenodo DOI (latest version):** https://doi.org/10.5281/zenodo.25459697
**Version 3 (v3):** https://doi.org/10.5281/zenodo.25553611 (2026-12-23, 05:45 UTC)
**Version 2 (v2):** https://doi.org/10.5281/zenodo.25532519 (December 22, 2026)
**First version (v1):** https://doi.org/10.5281/zenodo.25459698 (December 20, 2026)
**MathPreprints:** https://mathpreprints.org/DRXMD.POGKP
**Hexagon:** https://hexagonmath.org/2612.06061
**Timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps)

## Abstract

We determine the leading rate at which the mass gap of the two-dimensional lattice principal chiral model closes at low temperature, in every charged sector. The spins take values in a compact connected Lie group with simple non-Abelian Lie algebra, and neighboring spins U, V carry the weight exp(β Re Tr(U*V)) in a faithful unitary representation. Exponential decay of charged correlations at every temperature is due to Liu. We consider all translation-invariant Gibbs states that are reflection positive through sites and bonds, and we prove that for each fixed nontrivial type σ of the left-right symmetry the gap m_σ of the transfer operator satisfies -(1/β) log m_σ → 2π/λ as β → ∞, uniformly over these states. Here the Ricci tensor of the trace metric is λ times the metric. This is the rate predicted by the one-loop renormalization group, and for SU(N) with the standard trace it equals 4π/N. In particular, we cover symmetry types that do not appear in functions of a single spin.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorem 1.1 and its SU(N) case, both for the objects of this paper, are proved given three statements based on Liu (Zenodo, 2026), which stand in Lean as an explicit hypothesis of the two theorems (not as custom axioms): Proposition 5.1, one short step printed in Section 6.9 and taken as it is printed there, and Proposition 7.5, taken for every side with the two properties in Lemma 2.6, as remarked after that lemma. Everything else in the two proofs is proved in Lean, including Lemmas 4.1 and 4.2 of the O(4) manuscript of OpenAI in the form used here. That SU(N) with N ≥ 2 is one of the groups of the theorem and that the states exist for every β > 0 are proved without this hypothesis. These four theorems and six lemmas used in the definitions are the ten compared statements. Not formalized: the three statements from Liu (Zenodo, 2026), the corrected weight for the short steps at the end of Appendix A.1, the curvature formula behind 2π/λ (Lean defines λ as c_G/4), the rows of Table 1 other than SU(N) and Appendix D. Lean also lists invariance under the site reflection among the properties of the states. It follows from reflection positivity for complex functions.

Theorem numbers as in version 3 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000034&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_one_loop_mass_gap_2d_principal_chiral_models/

## Contents

- `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf`: the paper (35 pages)
- `one_loop_mass_gap_2d_principal_chiral_models_v3.tex`: LaTeX source
- `lean/`: Lean 4 formalization
- `timestamps/`: RFC 3161 and OpenTimestamps proofs

## Rights

- **The paper (PDF and TeX files at the root):** Copyright (C) Dave Goel 2026–now. All rights reserved.
- **Lean 4 formalization (`lean/`):** Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:50:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
