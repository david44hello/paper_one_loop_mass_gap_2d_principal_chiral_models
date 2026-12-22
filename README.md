# One-Loop Mass-Gap Law Proven in Every Charged Sector of 2D Principal Chiral Models

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))
**Version:** v2 (22 pages)
**Zenodo DOI (latest version):** https://doi.org/10.5281/zenodo.25459697
**Version 2 (v2):** https://doi.org/10.5281/zenodo.25532519 (December 22, 2026)
**First version (v1):** https://doi.org/10.5281/zenodo.25459698 (December 20, 2026)
**MathPreprints:** https://mathpreprints.org/DRXMD.POGKP
**Timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps)

## Abstract

We prove the one-loop law for every nontrivial left-right symmetry sector of the two-dimensional lattice principal chiral model on a compact connected group with simple non-Abelian Lie algebra. Use any faithful unitary representation, nearest-neighbor weight exp(beta Re Tr(U*V)) and the induced trace metric with Ricci tensor lambda times the metric. In every translation-invariant Gibbs state with site and bond reflection positivity, the transfer spectrum outside the invariant subspace has a positive gap at every finite positive beta. Each fixed nontrivial irreducible representation of the effective symmetry group occurs and the negative logarithm of its gap divided by beta converges uniformly over these states to 2 pi / lambda. This includes sectors invisible to a single spin. For SU(N) with the standard trace the answer is 4 pi / N. The proof uses noncommuting rotations, a lattice flow calibrated by a finite-volume calculation, and separated charged probes.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 16 of 34 checked statements (including Lemmas 4.1 and 4.2 of the O(4) manuscript of OpenAI in the form used here, not in full generality) are proved unconditionally, and 18 (3 — Theorem 1.1, its SU(N) case, and the screening properties they use, all for the objects of this paper — from one unformalized group of cited results based on D. Z. Liu (Zenodo, 2026): Proposition 5.1, one short step printed in Section 6.9, and Proposition 7.5, together with two short remarks of this paper on their use: the corrected weight for the short steps at the end of Section 2.1 (`liu_short_step`), and that Section 7 of Liu holds for every side with the two properties in (6.1) of Liu, in Section 2.4 (`liu_prop_7_5`), and 15 intermediate statements taking their section properties as inputs, with those used by Theorem 1.1 proved in Lean and the screening properties proved from the same Liu group) are proved from explicit hypotheses passed as theorem inputs (not custom Lean axioms, with the Liu group and the two short remarks not formalized in Lean). The curvature formula behind 2π/λ (where λ is defined as c_G/4) is not formalized in Lean.

## Contents

- `one_loop_mass_gap_2d_principal_chiral_models_v2.pdf` — compiled preprint (22 pages)
- `one_loop_mass_gap_2d_principal_chiral_models_v2.tex` — standalone LaTeX source
- `lean/` — Lean 4 formalization
- `comparator/` — `lake comparator` verification harness
- `timestamps/` — RFC 3161 and OpenTimestamps cryptographic proofs

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-20 18:33:06 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980967** (`2026-12-20 18:45:50 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-22 15:51:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981196** (`2026-12-22 17:27:13 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
