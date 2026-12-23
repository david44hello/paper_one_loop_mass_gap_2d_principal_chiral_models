-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewCaps30B
public import PCMMassGap.Proofs.SectionThreeOrbitNewId30B
import Mathlib

/-!
# Section 3, the canonical orbit: the lists of the next depth

`v1.tex` lines 1190-1225. The coefficients `Pkd h l k d` of the anchored logarithm, minus what the lists found before already contribute through
their Taylor expansion, are written as lists: `nxtR5`, `nxtR3`, `nxtR6`, `nxtR4` are the functionals of the later slots, `nxt h l` are the seven lists, `nxtA h l` and
`nxtK h l` the coefficients `α` and `κ`.

* `nxt_identity`: the coefficients on `ℤ²` are constants plus the coefficients of the right side.
* `nxt_inv`: the new lists are invariant.
* `nxt_caps`: the orbit of `nxt` is bounded in the pair norms with the parameters `2 ^ h`, together with `nxtK`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section Statements

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **The coefficients are constants plus the right side.** The rate `σ` leaves room for three uses of a list in a Taylor coefficient. -/
theorem nxt_identity (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    {l : CanonLists M σ} (hl : l.IsInvariant T) {U : CLeg M.dim → ℝ} (hU : ∃ R : ℝ, ∀ y, |U y| ≤ R)
    (h0 : ∀ a, U ((0, 0), a) = 0) (j : Fin 4) :
    Pk T fam spec τ h l ((j : ℕ) + 1) U = Pkd T fam spec τ h l ((j : ℕ) + 1) 0 U +
      rhsC fam h T (nxt T fam spec τ h l) (nxtA T fam spec τ h l) (nxtK T fam spec τ h l) j U :=
  nxt_identity_proof H hσ0 hστ hσ h hl hU h0 j

/-- The new lists are invariant. -/
theorem nxt_inv (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ)
    {l : CanonLists M σ} (hl : l.IsInvariant T) : (nxt T fam spec τ h l).IsInvariant T :=
  nxt_inv_proof H hσ0 hστ hσ h hl

end Statements

/-- **Bounds of the orbit.** Contraction slot by slot, with a constant that depends on the earlier slots. The number `L₀` depends on the
constants `K` and on the rates only. -/
theorem nxt_caps (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {τ σ : ℝ} (hσ0 : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hστ : 200000 * σ ≤ τ) : ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 7 * τ ≤ σ * L →
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep)
      (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (spec : GroupObsSpec M L), TorCtx M T L fam spec τ →
      (∀ h, (nxtOrb T fam spec τ h : CanonLists M σ).IsInvariant T) →
      (∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, PairCap (2 ^ h) β (nxtOrb T fam spec τ h) (nxtOrb T fam spec τ (h + 1) : CanonLists M σ)) ∧
        ∃ G : ℝ, ∀ h : ℕ, pairNorm (2 ^ h) (nxtK T fam spec τ h (nxtOrb T fam spec τ h : CanonLists M σ),
          nxtK T fam spec τ (h + 1) (nxtOrb T fam spec τ (h + 1) : CanonLists M σ)) ≤ G :=
  nxt_caps_proof S4 K hσ0 hσK hστ

end PCMMassGap
