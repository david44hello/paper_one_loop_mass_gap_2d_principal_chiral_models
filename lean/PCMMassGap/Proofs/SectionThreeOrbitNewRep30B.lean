-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitNewDef30B
public import PCMMassGap.Proofs.SectionThreeOrbitNewRepP30B
import Mathlib

/-!
# Section 3, the canonical orbit: the part of each new list that comes from the earlier slots

`nxtF s h l` is the functional of the slot `s` with the lists from the slot `s` on set to zero, minus the contributions of the new lists of the
earlier slots. `nxt_rep`: for two consecutive depths it is one family in the pair norm, with a bound that depends on the bounds of the earlier
slots only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) {σ : ℝ}

/-- The functional of the slot `s` without the substituted list of the slot itself. -/
noncomputable def nxtF (s : Fin 7) (h : ℕ) (l : CanonLists M σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  match s with
  | 0 => Pkd T fam spec τ h (slt_cut 0 l) 2 4 Y
  | 1 => Pkd T fam spec τ h (slt_cut 1 l) 2 2 Y
  | 2 => Pkd T fam spec τ h (slt_cut 2 l) 3 5 Y - tc (nxtC T (nxtP4 T fam spec τ h l)) 5 Y
  | 3 => Pkd T fam spec τ h (slt_cut 3 l) 3 3 Y - tc (nxtQ T (nxtI2 T fam spec τ h l)) 3 Y -
      nxtA T fam spec τ h l * tc (orbKin fam h T) 3 Y
  | 4 => Pkd T fam spec τ h (slt_cut 4 l) 4 6 Y - tc (nxtC T (nxtP4 T fam spec τ h l)) 6 Y -
      tc (nxtC T (nxtP5 T fam spec τ h l)) 6 Y
  | 5 => Pkd T fam spec τ h (slt_cut 5 l) 4 4 Y - tc (nxtQ T (nxtI2 T fam spec τ h l)) 4 Y -
      tc (nxtC T (nxtI3 T fam spec τ h l)) 4 Y -
        nxtA T fam spec τ h l * (tc (orbKin fam h T) 4 Y + tc (nxtC T (nxtP4 T fam spec τ h l)) 4 Y)
  | 6 => Pkd T fam spec τ h (slt_cut 6 l) 4 2 Y

variable {T fam spec τ}

/-- **Representation in the pair norm.** The bound `B` does not depend on the depth. -/
theorem nxt_rep (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (s : Fin 7) {β : ℝ}
    (hβ : 0 ≤ β) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 →
      ∀ l l' : CanonLists M σ, l.IsInvariant T → l'.IsInvariant T → (∀ t < s, slt_cap A β l l' t) →
        LstRep (Finset.range 7) A (2 * σ) B (nxtF T fam spec τ s h l) (nxtF T fam spec τ s (h + 1) l') :=
  nxt_rep_proof H hσ0 hστ hσ s hβ

end PCMMassGap
