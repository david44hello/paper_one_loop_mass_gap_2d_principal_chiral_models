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

Lean 4 source: https://github.com/david44hello/paper_one_loop_mass_gap_2d_principal_chiral_models/tree/v2/lean (checked with lake comparator using nanoda 0.4.32). 16 of 34 checked statements are proved without outside results, among them Lemmas 4.1 and 4.2 of the O(4) manuscript of OpenAI in the form used here. Some of the 16 are general lemmas with premises, which are proved in Lean where Theorem 1.1 needs them. The other 18 are proved from explicit hypotheses passed as theorem inputs (not custom Lean axioms). Three of these 18, namely Theorem 1.1 and its SU(N) case, both for the objects of this paper, and the existence of the screening data that they use, are proved from Propositions 5.1 and 7.5 of Liu (Zenodo, 2026), one short step printed in Section 6.9 of Liu (Zenodo, 2026), and two short remarks of this paper on their use. The remarks are the corrected weight for the short steps at the end of Appendix A.1, and the remark after Lemma 2.6 that Section 7 of Liu (Zenodo, 2026) applies to every side with the two properties in that lemma. The other 15 are intermediate statements that take the properties of their sections as inputs, and the inputs that Theorem 1.1 uses are proved in Lean as well. The hypotheses from Liu (Zenodo, 2026), the two remarks, the curvature formula behind 2π/λ (Lean defines λ as c_G/4), the rows of Table 1 other than SU(N) and Appendix D are not formalized in Lean. Lean also lists invariance under the site reflection among the properties of the states. It follows from reflection positivity for complex functions.

The Lean files have not changed since version 2. Their comments cite the numbering of the earlier versions of the paper.

## Contents

- `one_loop_mass_gap_2d_principal_chiral_models_v3.pdf`: the paper (35 pages)
- `one_loop_mass_gap_2d_principal_chiral_models_v3.tex`: LaTeX source
- `lean/`: Lean 4 formalization
- `comparator/`: files for `lake comparator`
- `timestamps/`: RFC 3161 and OpenTimestamps proofs

## Rights

All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:50:03 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
