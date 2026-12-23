-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitStepRed30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlots30B
public import PCMMassGap.Proofs.SectionThreeOrbitGrow30B
import Mathlib

/-!
# Section 3, the canonical orbit: the lists of the next depth

`v1.tex` lines 1190-1225. The coefficients `Pkd h l k d` of the anchored logarithm, minus what the lists found before already contribute through
their Taylor expansion, are written as lists: `nxtR5`, `nxtR3`, `nxtR6`, `nxtR4` are the functionals of the later slots, `nxt h l` are the seven lists, `nxtA h l` and
`nxtK h l` the coefficients `α` and `κ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

section New

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) {σ : ℝ}

/-- Value of a color list as a function of the coarse field. -/
noncomputable def nxtC {n : ℕ} (c : ColorList M n σ) (Y : CLeg M.dim → ℝ) : ℝ := evalColor T c (fun _ => True) (cfgC T Y)

/-- Value of a list of packets as a function of the coarse field. -/
noncomputable def nxtQ (c : FullQuadCoeffSpace σ) (Y : CLeg M.dim → ℝ) : ℝ := evalQuad T c (fun _ => True) (cfgC T Y)

variable (h : ℕ) (l : CanonLists M σ)

/-- New quartic list, order `g²`. -/
noncomputable def nxtP4 : ColorList M 4 σ := lst_color M 4 σ (Pkd T fam spec τ h l 2 4)

/-- The coefficient `α`, order `g²`. -/
noncomputable def nxtA : ℝ := lst_aff M (Pkd T fam spec τ h l 2 2)

/-- New packets, order `g²`. -/
noncomputable def nxtI2 : FullQuadCoeffSpace σ := lst_pack M σ (lst_kin M fam (h + 1)) (Pkd T fam spec τ h l 2 2)

/-- Functional of the new list of degree five, order `g³`. -/
noncomputable def nxtR5 (Y : CLeg M.dim → ℝ) : ℝ := Pkd T fam spec τ h l 3 5 Y - tc (nxtC T (nxtP4 T fam spec τ h l)) 5 Y

/-- New list of degree five. -/
noncomputable def nxtP5 : ColorList M 5 σ := lst_color M 5 σ (nxtR5 T fam spec τ h l)

/-- Functional of the new list of degree three, order `g³`. -/
noncomputable def nxtR3 (Y : CLeg M.dim → ℝ) : ℝ :=
  Pkd T fam spec τ h l 3 3 Y - tc (nxtQ T (nxtI2 T fam spec τ h l)) 3 Y - nxtA T fam spec τ h l * tc (orbKin fam h T) 3 Y

/-- New list of degree three. -/
noncomputable def nxtI3 : ColorList M 3 σ := lst_color M 3 σ (nxtR3 T fam spec τ h l)

/-- Functional of the new list of degree six, order `g⁴`. -/
noncomputable def nxtR6 (Y : CLeg M.dim → ℝ) : ℝ :=
  Pkd T fam spec τ h l 4 6 Y - tc (nxtC T (nxtP4 T fam spec τ h l)) 6 Y - tc (nxtC T (nxtP5 T fam spec τ h l)) 6 Y

/-- New list of degree six. -/
noncomputable def nxtP6 : ColorList M 6 σ := lst_color M 6 σ (nxtR6 T fam spec τ h l)

/-- Functional of the new list of degree four, order `g⁴`. -/
noncomputable def nxtR4 (Y : CLeg M.dim → ℝ) : ℝ :=
  Pkd T fam spec τ h l 4 4 Y - tc (nxtQ T (nxtI2 T fam spec τ h l)) 4 Y - tc (nxtC T (nxtI3 T fam spec τ h l)) 4 Y -
    nxtA T fam spec τ h l * (tc (orbKin fam h T) 4 Y + tc (nxtC T (nxtP4 T fam spec τ h l)) 4 Y)

/-- New list of degree four, order `g⁴`. -/
noncomputable def nxtI4 : ColorList M 4 σ := lst_color M 4 σ (nxtR4 T fam spec τ h l)

/-- The coefficient `κ`, order `g⁴`. -/
noncomputable def nxtK : ℝ := lst_aff M (Pkd T fam spec τ h l 4 2)

/-- New packets, order `g⁴`. -/
noncomputable def nxtJ2 : FullQuadCoeffSpace σ := lst_pack M σ (lst_kin M fam (h + 1)) (Pkd T fam spec τ h l 4 2)

/-- **The lists of the next depth.** -/
noncomputable def nxt : CanonLists M σ where
  P4 := nxtP4 T fam spec τ h l
  I2 := nxtI2 T fam spec τ h l
  P5 := nxtP5 T fam spec τ h l
  I3 := nxtI3 T fam spec τ h l
  P6 := nxtP6 T fam spec τ h l
  I4 := nxtI4 T fam spec τ h l
  J2 := nxtJ2 T fam spec τ h l

/-- The orbit of the lists, from zero. -/
noncomputable def nxtOrb : ℕ → CanonLists M σ
  | 0 => CanonLists.zero M σ
  | h + 1 => nxt T fam spec τ h (nxtOrb h)

end New

end PCMMassGap
