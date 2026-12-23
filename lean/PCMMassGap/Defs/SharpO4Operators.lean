-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.SharpO4Defs

/-!
# The scalar block operators of `[SharpO4]`

The statement of `[SharpO4, Lemmas 4.1 and 4.2]`. It is proved in `Proofs/BlockOpsMain.lean`. The other two results of `[SharpO4]` in
`SharpO4ClusterBlockInputs`, Lemma B.1 and Lemma D.1, are proved in `Proofs/LinearSubstitutionProof.lean` and
`Proofs/GaussianProductProof.lean`.
-/

@[expose] public section

namespace PCMMassGap

/-- **`[SharpO4, Lemmas 4.1 and 4.2]`: the scalar block operators.** For every bump as in `SmoothL5Profile1D` (smooth,
even, nonnegative, zero for `|t| ≥ 1/5`, positive for `|t| ≤ 1/10`) there are a block size `L₀` and constants, such
that for every dyadic `L ≥ L₀` the block operators of all depths exist, with these constants. No target manifold enters. -/
structure SharpO4ScalarOperators : Prop where
  sharpO4_scalar_operators :
    ∀ (prof : SmoothL5Profile1D),
      ∃ L₀ : ℕ, 16 ≤ L₀ ∧
        ∃ m_op C0 C1 C2 C_M C_hist : ℝ,
          0 < m_op ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C_M ∧ 0 ≤ C_hist ∧
          ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧
          ∀ (L : ℕ), L₀ ≤ L → (∃ k : ℕ, L = 2 ^ k) →
            ∃ fam : ScalarBlockOperatorFamily prof L,
              fam.m_op = m_op ∧ fam.C0 = C0 ∧ fam.C1 = C1 ∧ fam.C2 = C2 ∧
              fam.C_M = C_M ∧ fam.C_hist = C_hist ∧ fam.c0 = c₀

end PCMMassGap
