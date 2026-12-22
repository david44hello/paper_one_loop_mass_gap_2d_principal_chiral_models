-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCapsVal30B
import Mathlib

/-!
# Section 3, the canonical orbit: representation of the parts from the earlier slots

`nxt_rep_proof` is the statement of `nxt_rep`, with `nca_F` in place of `nxtF` (the same formula). This functional is the slot functional at the
lists before the slot `s`, because the new lists of earlier slots do not see the later slots. So the uniform representations `nca_rep_*` apply to
the pair of cut lists.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

section Def

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) {σ : ℝ}

/-- The functional of the slot `s` without the substituted list of the slot itself. The same formula as `nxtF`. -/
noncomputable def nca_F (s : Fin 7) (h : ℕ) (l : CanonLists M σ) (Y : CLeg M.dim → ℝ) : ℝ :=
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

end Def

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β ρ : ℝ}

/-- A uniform representation of a functional of depth and lists, at the lists before the slot `s`. -/
lemma nca_rep_cut (hρ : 2 * σ ≤ ρ) (hβ : 0 ≤ β) (s : Fin 7) (R F : ℕ → CanonLists M σ → (CLeg M.dim → ℝ) → ℝ)
    (hrep : nca_Rep M L σ β ρ (fun x => R x.h x.l) fun x => R (x.h + 1) x.l')
    (hF : ∀ h l Y, F h l Y = R h (slt_cut s l) Y) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A →
      A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ l l' : CanonLists M σ, (∀ t < s, slt_cap A β l l' t) →
        LstRep (Finset.range 7) A (2 * σ) B (F h l) (F (h + 1) l') := by
  obtain ⟨B, hB, h1⟩ := nca_mono hrep hρ
  exact ⟨B, hB, fun h A hA hh l l' hs => lst_rep_congr (h1 (nca_di hβ h hA hh s hs)) (fun Y _ => hF h l Y)
    fun Y _ => hF (h + 1) l' Y⟩

/-- **Representation in the pair norm.** The statement of `nxt_rep`. -/
theorem nxt_rep_proof (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσ : 7 * τ ≤ σ * L) (s : Fin 7) {β : ℝ}
    (hβ : 0 ≤ β) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 →
      ∀ l l' : CanonLists M σ, l.IsInvariant T → l'.IsInvariant T → (∀ t < s, slt_cap A β l l' t) →
        LstRep (Finset.range 7) A (2 * σ) B (nca_F T fam spec τ s h l) (nca_F T fam spec τ s (h + 1) l') := by
  have key : ∀ (ρ : ℝ) (R : ℕ → CanonLists M σ → (CLeg M.dim → ℝ) → ℝ), 2 * σ ≤ ρ →
      nca_Rep M L σ β ρ (fun x => R x.h x.l) (fun x => R (x.h + 1) x.l') →
      (∀ h l Y, nca_F T fam spec τ s h l Y = R h (slt_cut s l) Y) → ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A →
        A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ l l' : CanonLists M σ, l.IsInvariant T → l'.IsInvariant T →
        (∀ t < s, slt_cap A β l l' t) →
          LstRep (Finset.range 7) A (2 * σ) B (nca_F T fam spec τ s h l) (nca_F T fam spec τ s (h + 1) l') := fun ρ R hρ hrep hF => by
    obtain ⟨B, hB, h1⟩ := nca_rep_cut hρ hβ s R (nca_F T fam spec τ s) hrep hF
    exact ⟨B, hB, fun h A hA hh l l' _ _ hs => h1 h A hA hh l l' hs⟩
  match s with
  | ⟨0, h0⟩ =>
    exact key _ (fun h l => Pkd T fam spec τ h l 2 4) (by linarith) (nca_rep_P H hσ0 hστ hσ 2 (by norm_num) (by norm_num))
      fun h l Y => rfl
  | ⟨1, h0⟩ =>
    exact key _ (fun h l => Pkd T fam spec τ h l 2 2) (by linarith) (nca_rep_P H hσ0 hστ hσ 2 (by norm_num) (by norm_num))
      fun h l Y => rfl
  | ⟨2, h0⟩ =>
    refine key _ (fun h l => nxtR5 T fam spec τ h l) (by linarith) (nca_rep_R5 H hσ0 hστ hσ) fun h l Y => ?_
    change _ = nxtR5 T fam spec τ h (slt_cut 2 l) Y
    unfold nxtR5
    rw [nca_P4 H hσ h l (by norm_num)]; rfl
  | ⟨3, h0⟩ =>
    refine key _ (fun h l => nxtR3 T fam spec τ h l) (by linarith) (nca_rep_R3 H hσ0 hστ hσ) fun h l Y => ?_
    change _ = nxtR3 T fam spec τ h (slt_cut 3 l) Y
    unfold nxtR3
    rw [nca_I2 H hσ h l (by norm_num), nca_A H hσ h l (by norm_num)]; rfl
  | ⟨4, h0⟩ =>
    refine key _ (fun h l => nxtR6 T fam spec τ h l) (by linarith) (nca_rep_R6 H hσ0 hστ hσ) fun h l Y => ?_
    change _ = nxtR6 T fam spec τ h (slt_cut 4 l) Y
    unfold nxtR6
    rw [nca_P4 H hσ h l (by norm_num), nca_P5 H hσ h l (by norm_num)]; rfl
  | ⟨5, h0⟩ =>
    refine key _ (fun h l => nxtR4 T fam spec τ h l) (by linarith) (nca_rep_R4 H hσ0 hστ hσ) fun h l Y => ?_
    change _ = nxtR4 T fam spec τ h (slt_cut 5 l) Y
    unfold nxtR4
    rw [nca_P4 H hσ h l (by norm_num), nca_I2 H hσ h l (by norm_num), nca_I3 H hσ h l (by norm_num),
      nca_A H hσ h l (by norm_num)]; rfl
  | ⟨6, h0⟩ =>
    exact key _ (fun h l => Pkd T fam spec τ h l 4 2) (by linarith) (nca_rep_P H hσ0 hστ hσ 4 (by norm_num) (by norm_num))
      fun h l Y => rfl

end PCMMassGap
