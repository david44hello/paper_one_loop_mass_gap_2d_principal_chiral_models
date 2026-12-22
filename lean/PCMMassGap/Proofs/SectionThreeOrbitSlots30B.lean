-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSlotsVal30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsColor30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsPack30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsBook30B
public import PCMMassGap.Proofs.SectionThreeOrbitLists30B
public import PCMMassGap.Proofs.SectionThreeCommon30B
import Mathlib

/-!
# Section 3, the canonical orbit: the slots and the contraction

`v1.tex` lines 1190-1225, `[SharpO4, Lemma B.1, Lemma 5.4]`. The proofs are in the parts:

* `SlotsLead`, `SlotsVert`, `SlotsOne`, `SlotsVal`: values, the triangular structure.
* `SlotsBook`: bounds for all depths.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Values -/

section Values

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ : ℝ}

/-- **Triangular structure.** The coefficient of the slot `s` is its value with the slots from `s` on set to zero, plus the substituted list
of the slot `s`. Later slots do not enter. -/
theorem slt_val (H : TorCtx M T L fam spec τ) (hσ : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) {Y : CLeg M.dim → ℝ}
    (hY : ∃ R : ℝ, ∀ y, |Y y| ≤ R) :
    Pkd T fam spec τ h l 2 4 Y = Pkd T fam spec τ h (slt_cut 0 l) 2 4 Y + slt_col fam h l.P4 Y ∧
    Pkd T fam spec τ h l 2 2 Y = Pkd T fam spec τ h (slt_cut 1 l) 2 2 Y + slt_qua fam h l.I2 Y ∧
    Pkd T fam spec τ h l 3 5 Y = Pkd T fam spec τ h (slt_cut 2 l) 3 5 Y + slt_col fam h l.P5 Y ∧
    Pkd T fam spec τ h l 3 3 Y = Pkd T fam spec τ h (slt_cut 3 l) 3 3 Y + slt_col fam h l.I3 Y ∧
    Pkd T fam spec τ h l 4 6 Y = Pkd T fam spec τ h (slt_cut 4 l) 4 6 Y + slt_col fam h l.P6 Y ∧
    Pkd T fam spec τ h l 4 4 Y = Pkd T fam spec τ h (slt_cut 5 l) 4 4 Y + slt_col fam h l.I4 Y ∧
    Pkd T fam spec τ h l 4 2 Y = Pkd T fam spec τ h (slt_cut 6 l) 4 2 Y + slt_qua fam h l.J2 Y :=
  slt_val_proof H hσ h l hY

end Values

/-! ### 2. Contraction for two consecutive depths -/

/-- **Contraction of a color list.** The number `L₀` depends on the constants `K` and the rate only, `D` also on `L`. The functionals `P`, `P'`
are the coefficients at the depths `h`, `h + 1`, and `F`, `F'` their parts from the earlier slots. For `A = 0` the last term vanishes. -/
theorem slt_color_step (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {σ ρ : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hσρ : σ < ρ) : ∃ (L₀ : ℕ) (C : ℝ), 16 ≤ L₀ ∧ 1 ≤ C ∧ ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 ≤ D ∧
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep) (n : ℕ), 3 ≤ n → n ≤ 6 →
    ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ (c c' : ColorList M n σ) (β ν : ℝ), slt_capC A β c c' →
      slt_capC 0 ν c c' → ∀ (Dg : Finset ℕ), (∀ k ∈ Dg, k ≤ 6) → ∀ (B : ℝ) (P P' F F' : (CLeg M.dim → ℝ) → ℝ),
      LstRep Dg A ρ B F F' → (∀ Y, LstFld Y → P Y = F Y + slt_col fam h c Y) →
      (∀ Y, LstFld Y → P' Y = F' Y + slt_col fam (h + 1) c' Y) →
      slt_capC A (β / 4 + C * B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lst_color M n σ P) (lst_color M n σ P') :=
  slt_color_step_proof S4 K hσ hσK hσρ

/-- **Contraction of a list of packets.** The substituted list has affine trace zero, so the affine trace comes from the earlier slots. -/
theorem slt_quad_step (S4 : SharpO4ClusterBlockInputs) (K : O4Consts) {σ ρ : ℝ} (hσ : 0 < σ) (hσK : σ ≤ K.m_op / 2)
    (hσρ : σ < ρ) : ∃ (L₀ : ℕ) (C : ℝ), 16 ≤ L₀ ∧ 1 ≤ C ∧ ∀ L : ℕ, L₀ ≤ L → ∃ D : ℝ, 0 ≤ D ∧
    ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L, K.For fam → ∀ (M : PCMGroupRep)
      (h : ℕ) (A : ℝ), 0 ≤ A → A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ (c c' : FullQuadCoeffSpace σ) (β ν : ℝ), slt_capQ A β c c' →
      slt_capQ 0 ν c c' → ∀ (Dg Dk : Finset ℕ), (∀ k ∈ Dg, k ≤ 6) → (∀ k ∈ Dk, k ≤ 6) → ∀ (B B' : ℝ)
      (P P' F F' Kin Kin' : (CLeg M.dim → ℝ) → ℝ),
      LstRep Dg A ρ B F F' → LstRep Dk A ρ B' Kin Kin' → (∀ Y, LstFld Y → P Y = F Y + slt_qua fam h c Y) →
      (∀ Y, LstFld Y → P' Y = F' Y + slt_qua fam (h + 1) c' Y) →
      lst_aff M P = lst_aff M F ∧ lst_aff M P' = lst_aff M F' ∧ pairNorm A (lst_aff M P, lst_aff M P') ≤ C * B ∧
        slt_capQ A (β / 4 + C * B * (1 + C * B') + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lst_pack M σ Kin P)
          (lst_pack M σ Kin' P') :=
  slt_quad_step_proof S4 K hσ hσK hσρ

/-! ### 3. Bookkeeping -/

section Book

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {σ : ℝ}

/-- All slots together are the bound `PairCap`. -/
theorem slt_cap_iff {A β : ℝ} {l l' : CanonLists M σ} : PairCap A β l l' ↔ ∀ s, slt_cap A β l l' s :=
  slt_cap_iff_proof

/-- Bounds of the slots before `s` bound the lists that are cut at `s`. -/
theorem slt_cut_cap {A β : ℝ} (hβ : 0 ≤ β) {l l' : CanonLists M σ} (s : Fin 7) (hs : ∀ t < s, slt_cap A β l l' t) :
    PairCap A β (slt_cut s l) (slt_cut s l') :=
  slt_cut_cap_proof hβ s hs

/-- The cut lists are invariant. -/
theorem slt_cut_inv {l : CanonLists M σ} (hl : l.IsInvariant T) (s : ℕ) : (slt_cut s l).IsInvariant T :=
  slt_cut_inv_proof hl s

/-- **Bounds for a whole orbit of lists.** For each slot the step contracts by `1/4` up to a constant that depends on the bounds of the earlier
slots only, and up to a history term with the plain norm of the slot itself. Then all slots are bounded for all depths, in the pair norms with
the parameters `2 ^ h`. The earlier slots may be used at both depths `h` and `h + 1`. -/
theorem slt_orbit_caps {L : ℕ} (hL : 16 ≤ L) (lists : ℕ → CanonLists M σ)
    (hstep : ∀ (s : Fin 7) (β : ℝ), 0 ≤ β → ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ≤ 2 ^ h →
      A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → (∀ t < s, slt_cap A β (lists h) (lists (h + 1)) t) →
      (∀ t < s, slt_cap A β (lists (h + 1)) (lists (h + 2)) t) → ∀ x ν : ℝ, slt_cap A x (lists h) (lists (h + 1)) s →
      slt_cap 0 ν (lists h) (lists (h + 1)) s →
      slt_cap A (x / 4 + B + A * (L : ℝ) ^ (-(h : ℤ)) * D * ν) (lists (h + 1)) (lists (h + 2)) s) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ h : ℕ, PairCap (2 ^ h) β (lists h) (lists (h + 1)) :=
  slt_orbit_caps_proof hL lists hstep

end Book

end PCMMassGap
