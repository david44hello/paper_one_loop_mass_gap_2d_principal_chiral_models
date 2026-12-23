-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCoarseQ30B
public import PCMMassGap.Proofs.SectionThreeOrbitListsDef30B
import Mathlib

/-!
# Section 3, the canonical orbit: the slots of the canonical lists

`v1.tex` lines 1190-1225. The seven lists are ordered as `P₄, I₂, P₅, I₃, P₆, I₄, J₂`. A list enters its own coefficient only through
the substitution of the interpolated field `P_h Y`, summed over the sites of one block.

* `slt_col fam h c`, `slt_qua fam h c`: the substituted list as a functional of the coarse field.
* `slt_cut s l`: the lists before the slot `s`; the slot `s` and all later ones are zero.
* `slt_cap A β l l' s`: the bound of the slot `s` in the pair norm. `PairCap A β l l'` says this for all slots.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Substitution

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) {d : ℕ}

/-- The interpolated field `P_h Y` at a fine site. -/
noncomputable def slt_fld (Y : CLeg d → ℝ) (x : LatticeSite) (a : Fin d) : ℝ := ∑' y : LatticeSite, fam.P h x y * Y (y, a)

/-- Its difference between `x + r` and `x`. -/
noncomputable def slt_dif (Y : CLeg d → ℝ) (x r : LatticeSite) (a : Fin d) : ℝ :=
  slt_fld fam h Y (latAdd x r) a - slt_fld fam h Y x a

/-- **Substitution in a color list**, summed over the anchors of the block over `0`. -/
noncomputable def slt_col {M : PCMGroupRep} {n : ℕ} {σ : ℝ} (c : ColorList M n σ) (Y : CLeg M.dim → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, ∑' q : (Fin n → Fin M.dim) × (Fin n → LatticeSite),
    c.coeff q * ∏ i, slt_dif fam h Y (bSite L 0 p) (q.2 i) (q.1 i)

/-- The compensated quadratic form of a packet in the interpolated field. -/
noncomputable def slt_form (Y : CLeg d → ℝ) (x : LatticeSite) (rs : LatticeSite × LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, slt_dif fam h Y x (squareSym g rs.1) a * slt_dif fam h Y x (squareSym g rs.2) a -
    dotP rs * ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, ∑ a, slt_dif fam h Y x e a ^ 2)

/-- **Substitution in a list of packets**, summed over the anchors of the block over `0`. -/
noncomputable def slt_qua {σ : ℝ} (c : FullQuadCoeffSpace σ) (Y : CLeg d → ℝ) : ℝ :=
  ∑ p : Fin L × Fin L, ∑' rs : LatticeSite × LatticeSite, c.coeff rs * slt_form fam h Y (bSite L 0 p) rs

end Substitution

section Slots

variable {M : PCMGroupRep} {σ : ℝ}

/-- **The lists before the slot `s`.** The slot `s` and all later slots are set to zero. -/
noncomputable def slt_cut (s : ℕ) (l : CanonLists M σ) : CanonLists M σ where
  P4 := if 0 < s then l.P4 else weightedL1Zero
  I2 := if 1 < s then l.I2 else weightedL1Zero
  P5 := if 2 < s then l.P5 else weightedL1Zero
  I3 := if 3 < s then l.I3 else weightedL1Zero
  P6 := if 4 < s then l.P6 else weightedL1Zero
  I4 := if 5 < s then l.I4 else weightedL1Zero
  J2 := if 6 < s then l.J2 else weightedL1Zero

/-- Bound of a color list and of its successor in the pair norm. -/
def slt_capC {n : ℕ} (A β : ℝ) (c c' : ColorList M n σ) : Prop :=
  ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * pathWeight σ (pathParam p.2) ≤ β

/-- Bound of a list of packets and of its successor in the pair norm. -/
def slt_capQ (A β : ℝ) (c c' : FullQuadCoeffSpace σ) : Prop :=
  ∀ S, ∑ p ∈ S, pairNorm A (c.coeff p, c'.coeff p) * quadPacketWeight σ p ≤ β

/-- **Bound of the slot `s`** in the pair norm. -/
def slt_cap (A β : ℝ) (l l' : CanonLists M σ) : Fin 7 → Prop
  | ⟨0, _⟩ => slt_capC A β l.P4 l'.P4
  | ⟨1, _⟩ => slt_capQ A β l.I2 l'.I2
  | ⟨2, _⟩ => slt_capC A β l.P5 l'.P5
  | ⟨3, _⟩ => slt_capC A β l.I3 l'.I3
  | ⟨4, _⟩ => slt_capC A β l.P6 l'.P6
  | ⟨5, _⟩ => slt_capC A β l.I4 l'.I4
  | ⟨6, _⟩ => slt_capQ A β l.J2 l'.J2

end Slots

end PCMMassGap
