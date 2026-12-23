# The one-loop mass-gap law of 2D principal chiral models: Lean proofs, given three statements based on Liu

Dave Goel

Put a spin from a compact connected group `G` with a simple Lie algebra on every site of the square lattice and let neighbours interact with strength `β`. How fast does the mass gap of this model close as `β → ∞`? This repository contains Lean 4 proofs for the paper *One-Loop Mass-Gap Law Proven in Every Charged Sector of 2D Principal Chiral Models* ([doi:10.5281/zenodo.25459697](https://doi.org/10.5281/zenodo.25459697)). For every nontrivial type `π` of the symmetry group, the gap `m_π` satisfies `-log(m_π) / β → 8π / c_G`, where `c_G` is the adjoint Casimir number in the trace metric of the representation. For `SU(N)` with `N ≥ 2` in its defining representation the limit is `4π / N`.

**Theorem 1.1 of the paper is proved here from one hypothesis, `LiuStatements`.** It consists of three statements based on D. Z. Liu, *Exponential decay of charged correlations at all temperatures in two-dimensional lattice sigma models with non-Abelian symmetry* ([Zenodo, 2026](https://zenodo.org/records/23849842)). Lean does not prove these three. Everything else in the theorem is proved.

## The compared theorems

`lake comparator` checks ten theorems against [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean), a file that states them with all their definitions and imports only Mathlib.

1. **Theorem 1.1** (`thm_1_1_model_from_general_facts`), given `LiuStatements`. `G` is a compact connected group with a simple non-Abelian Lie algebra, with any faithful unitary representation `ρ`, and the interaction is `Re Tr(ρ(x)* ρ(y))`. The states are the Gibbs states on `ℤ²` that are invariant under translations and under the time reflection and reflection-positive through sites and bonds. For each of them and each `β > 0`:
   - the state is invariant under `G_eff`, the group of left and right multiplications;
   - the transfer operator has norm below one on the orthogonal complement of the invariant vectors;
   - every nontrivial type `π` occurs, and its gap `m_π` is positive and finite.

   As `β → ∞`, `-log(m_π) / β` tends to `8π / c_G`, uniformly in the states, for every nontrivial `π`. The same limit holds on the whole complement of the invariant vectors, and on the complement of the left-invariant ones (this last one is proved at the end of Section 5 of the paper).
2. **The case `SU(N)`** (`thm_1_1_suN_from_general_facts`), given `LiuStatements`: the three limits are `4π / N`, for `N ≥ 2` in the defining representation.
3. **`SU(N)` with `N ≥ 2` belongs to these groups** (`suN_is_simple_nonabelian_model`), with `c_G = 2N`. No hypothesis from another work.
4. **Such Gibbs states exist** for each of these groups and every `β > 0` (`exists_rpState`). No hypothesis from another work.

The other six are lemmas that a definition needs, for example that the time shift is a contraction, without which there is no transfer operator. They have no hypothesis from another work.

Nothing is claimed about the invariant sector, about ratios of masses or about uniqueness of the states. The paper also writes the limit as `2π/λ` with the Ricci constant `λ = c_G/4`. The curvature formula behind this is not part of the Lean proof.

## The hypothesis

`LiuStatements` is a definition of type `Prop`, not an axiom. It stands among the hypotheses of the two theorems.

| Field | Source | What this paper adds |
| --- | --- | --- |
| `liu_prop_5_1` | Liu, Proposition 5.1: moments of the current of a `C¹` field in a pinned square. Lean has the dimension of the representation in the place of Liu's constant `κ`, which is at most as large. So the hypothesis says no more than Liu | nothing |
| `liu_short_step` | Liu, Section 6.9, "Short steps", a printed step in the proof of Theorem 6.1 there, not a numbered result | The paper corrects a weight in the proof of Liu's Proposition 6.4. Lean proves the corrected bound for the long steps. The paper remarks at the end of Section 2.1 that the same correction applies to the short steps. This remark is not formalized, and the short step is taken as Liu states it. |
| `liu_prop_7_5` | Liu, Proposition 7.5: exponential decay of charged observables | It is taken for every side of the squares with the two properties that Liu's Section 7 uses, not only for the side `R_*` of Theorem 6.1 there. The paper remarks this in Section 2.4. |

The library in `lean/` states 31 further results on single sections of the paper. They are not compared. The [claim map](lean/CLAIM_MAP.tsv) lists them with their hypotheses.

## Files

- [lean/RegistryChallenge.lean](lean/RegistryChallenge.lean): the ten statements with all their definitions. It leaves the proofs open.
- [lean/RegistrySolution.lean](lean/RegistrySolution.lean) and [lean/comparator.json](lean/comparator.json): the proofs from the library, and the configuration for `lake comparator`. It permits only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
- [lean/README.md](lean/README.md): the library, a guide to its files, and how to check the proofs. Lean and Mathlib have version `v4.35.0`.
- [lean/formalization.yaml](lean/formalization.yaml): the description for the registry.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).
