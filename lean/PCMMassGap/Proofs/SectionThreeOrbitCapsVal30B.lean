-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitCapsRep30B
public import PCMMassGap.Proofs.SectionThreeOrbitSlotsBook30B
import Mathlib

/-!
# Section 3, the canonical orbit: the slot functionals

`v1.tex` lines 1190-1225. The seven slot functionals `Pkd 2 4`, `Pkd 2 2`, `nxtR5`, `nxtR3`, `nxtR6`, `nxtR4`, `Pkd 4 2`.

* `nca_val_*`: each functional is its value with the slots from `s` on set to zero, plus the substituted list of the slot `s`.
* `nca_rep_*`: each functional has a uniform representation, with a constant that depends on the bound of the lists only.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ σ β ρ : ℝ}

/-! ### 1. Lists that are cut twice -/

lemma nca_cut_cut {s t : ℕ} (hts : t ≤ s) (l : CanonLists M σ) : slt_cut t (slt_cut s l) = slt_cut t l := by
  have key : ∀ {X : Type} (n : ℕ) (a b : X), (if n < t then (if n < s then a else b) else b) = if n < t then a else b := by
    intro X n a b
    by_cases h1 : n < t
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (h1.trans_le hts)]
    · rw [ite_eq_right h1, ite_eq_right h1]
  unfold slt_cut
  simp only [key]

section Cut

variable (H : TorCtx M T L fam spec τ) (hσL : 7 * τ ≤ σ * L) (h : ℕ) (l : CanonLists M σ) {s : ℕ}
include H hσL

lemma nca_cut0 (hs : 0 < s) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    Pkd T fam spec τ h (slt_cut s l) 2 4 Y = Pkd T fam spec τ h l 2 4 Y := by
  rw [(slt_val H hσL h (slt_cut s l) hY.1).1, (slt_val H hσL h l hY.1).1, nca_cut_cut hs.le]
  have h1 : (slt_cut s l).P4 = l.P4 := ite_eq_left hs
  rw [h1]

lemma nca_cut1 (hs : 1 < s) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    Pkd T fam spec τ h (slt_cut s l) 2 2 Y = Pkd T fam spec τ h l 2 2 Y := by
  rw [(slt_val H hσL h (slt_cut s l) hY.1).2.1, (slt_val H hσL h l hY.1).2.1, nca_cut_cut hs.le]
  have h1 : (slt_cut s l).I2 = l.I2 := ite_eq_left hs
  rw [h1]

lemma nca_cut2 (hs : 2 < s) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    Pkd T fam spec τ h (slt_cut s l) 3 5 Y = Pkd T fam spec τ h l 3 5 Y := by
  rw [(slt_val H hσL h (slt_cut s l) hY.1).2.2.1, (slt_val H hσL h l hY.1).2.2.1, nca_cut_cut hs.le]
  have h1 : (slt_cut s l).P5 = l.P5 := ite_eq_left hs
  rw [h1]

lemma nca_cut3 (hs : 3 < s) {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    Pkd T fam spec τ h (slt_cut s l) 3 3 Y = Pkd T fam spec τ h l 3 3 Y := by
  rw [(slt_val H hσL h (slt_cut s l) hY.1).2.2.2.1, (slt_val H hσL h l hY.1).2.2.2.1, nca_cut_cut hs.le]
  have h1 : (slt_cut s l).I3 = l.I3 := ite_eq_left hs
  rw [h1]

/-! ### 2. The new lists of earlier slots do not see the later slots -/

lemma nca_P4 (hs : 0 < s) : nxtP4 T fam spec τ h (slt_cut s l) = nxtP4 T fam spec τ h l :=
  lst_color_congr (fun _ hY => nca_cut0 H hσL h l hs hY) 4 σ

lemma nca_A (hs : 1 < s) : nxtA T fam spec τ h (slt_cut s l) = nxtA T fam spec τ h l :=
  lst_aff_congr fun _ hY => nca_cut1 H hσL h l hs hY

lemma nca_I2 (hs : 1 < s) : nxtI2 T fam spec τ h (slt_cut s l) = nxtI2 T fam spec τ h l :=
  lst_pack_congr (fun _ hY => nca_cut1 H hσL h l hs hY) (fun _ _ => rfl) σ

lemma nca_P5 (hs : 2 < s) : nxtP5 T fam spec τ h (slt_cut s l) = nxtP5 T fam spec τ h l :=
  lst_color_congr (fun Y hY => by
    unfold nxtR5
    rw [nca_cut2 H hσL h l hs hY, nca_P4 H hσL h l (by omega)]) 5 σ

lemma nca_I3 (hs : 3 < s) : nxtI3 T fam spec τ h (slt_cut s l) = nxtI3 T fam spec τ h l :=
  lst_color_congr (fun Y hY => by
    unfold nxtR3
    rw [nca_cut3 H hσL h l hs hY, nca_I2 H hσL h l (by omega), nca_A H hσL h l (by omega)]) 3 σ

/-! ### 3. Triangular structure of the slot functionals -/

lemma nca_val_R5 {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    nxtR5 T fam spec τ h l Y = nxtR5 T fam spec τ h (slt_cut 2 l) Y + slt_col fam h l.P5 Y := by
  unfold nxtR5
  rw [nca_P4 H hσL h l (by norm_num), (slt_val H hσL h l hY.1).2.2.1]; ring

lemma nca_val_R3 {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    nxtR3 T fam spec τ h l Y = nxtR3 T fam spec τ h (slt_cut 3 l) Y + slt_col fam h l.I3 Y := by
  unfold nxtR3
  rw [nca_I2 H hσL h l (by norm_num), nca_A H hσL h l (by norm_num), (slt_val H hσL h l hY.1).2.2.2.1]; ring

lemma nca_val_R6 {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    nxtR6 T fam spec τ h l Y = nxtR6 T fam spec τ h (slt_cut 4 l) Y + slt_col fam h l.P6 Y := by
  unfold nxtR6
  rw [nca_P4 H hσL h l (by norm_num), nca_P5 H hσL h l (by norm_num), (slt_val H hσL h l hY.1).2.2.2.2.1]; ring

lemma nca_val_R4 {Y : CLeg M.dim → ℝ} (hY : LstFld Y) :
    nxtR4 T fam spec τ h l Y = nxtR4 T fam spec τ h (slt_cut 5 l) Y + slt_col fam h l.I4 Y := by
  unfold nxtR4
  rw [nca_P4 H hσL h l (by norm_num), nca_I2 H hσL h l (by norm_num), nca_I3 H hσL h l (by norm_num),
    nca_A H hσL h l (by norm_num), (slt_val H hσL h l hY.1).2.2.2.2.2.1]; ring

end Cut

/-! ### 4. Uniform representations -/

/-- The pair of depths for the lists before the slot `s`. -/
noncomputable def nca_di {A : ℝ} (hβ : 0 ≤ β) (h : ℕ) (hA : 0 ≤ A) (hh : A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (s : Fin 7)
    {l l' : CanonLists M σ} (hs : ∀ t < s, slt_cap A β l l' t) : DI M L σ β :=
  ⟨h, A, hA, hh, slt_cut s l, slt_cut s l', slt_cut_cap_proof hβ s hs⟩

section Uniform

variable (H : TorCtx M T L fam spec τ) (hσ0 : 0 < σ) (hστ : 200000 * σ ≤ τ) (hσL : 7 * τ ≤ σ * L)
include H hσ0 hστ hσL

/-- Slots zero, one and six, and the first parts of the other slots, at the rate `τ / 193`. -/
lemma nca_rep_P (k : ℕ) {d : ℕ} (hd : d ≤ k + 2) (hd6 : d ≤ 6) :
    nca_Rep M L σ β (τ / 193) (fun x => Pkd T fam spec τ x.h x.l k d) fun x => Pkd T fam spec τ (x.h + 1) x.l' k d :=
  nca_pkd H hσL (by linarith) (by linarith) k hd hd6

lemma nca_rep_A : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : DI M L σ β,
    pairNorm x.A (nxtA T fam spec τ x.h x.l, nxtA T fam spec τ (x.h + 1) x.l') ≤ C :=
  nca_aff (by linarith) (nca_rep_P H hσ0 hστ hσL 2 (d := 2) (by norm_num) (by norm_num))

lemma nca_rep_tcP4 {j : ℕ} (hj : j ≤ 6) : nca_Rep M L σ β (τ / 1400) (fun x => tc (nxtC T (nxtP4 T fam spec τ x.h x.l)) j)
    fun x => tc (nxtC T (nxtP4 T fam spec τ (x.h + 1) x.l')) j :=
  nca_color H.frame hσ0.le (by linarith) (by linarith) (by linarith)
    (nca_rep_P H hσ0 hστ hσL 2 (d := 4) (by norm_num) (by norm_num)) 4 hj

lemma nca_rep_tcI2 {j : ℕ} (hj : j ≤ 6) : nca_Rep M L σ β (τ / 1400) (fun x => tc (nxtQ T (nxtI2 T fam spec τ x.h x.l)) j)
    fun x => tc (nxtQ T (nxtI2 T fam spec τ (x.h + 1) x.l')) j :=
  nca_pack H.frame hσ0.le (by linarith) (by linarith) (by linarith)
    (nca_rep_P H hσ0 hστ hσL 2 (d := 2) (by norm_num) (by norm_num)) (nca_lkin H.toStepCtx (by linarith)) hj

/-- Slot two. -/
lemma nca_rep_R5 : nca_Rep M L σ β (τ / 1400) (fun x => nxtR5 T fam spec τ x.h x.l) fun x => nxtR5 T fam spec τ (x.h + 1) x.l' :=
  nca_sub (by linarith) (nca_mono (nca_rep_P H hσ0 hστ hσL 3 (d := 5) (by norm_num) (by norm_num)) (by linarith))
    (nca_rep_tcP4 H hσ0 hστ hσL (by norm_num))

/-- Slot three. -/
lemma nca_rep_R3 : nca_Rep M L σ β (τ / 1400) (fun x => nxtR3 T fam spec τ x.h x.l) fun x => nxtR3 T fam spec τ (x.h + 1) x.l' :=
  nca_sub (by linarith)
    (nca_sub (by linarith) (nca_mono (nca_rep_P H hσ0 hστ hσL 3 (d := 3) (by norm_num) (by norm_num)) (by linarith))
      (nca_rep_tcI2 H hσ0 hστ hσL (by norm_num)))
    (nca_smul (by linarith) (nca_rep_A H hσ0 hστ hσL) (nca_kin H.toStepCtx (by linarith) (by linarith) (by norm_num)))

lemma nca_rep_tcP5 {j : ℕ} (hj : j ≤ 6) : nca_Rep M L σ β (τ / 10000) (fun x => tc (nxtC T (nxtP5 T fam spec τ x.h x.l)) j)
    fun x => tc (nxtC T (nxtP5 T fam spec τ (x.h + 1) x.l')) j :=
  nca_color H.frame hσ0.le (by linarith) (by linarith) (by linarith) (nca_rep_R5 H hσ0 hστ hσL) 5 hj

lemma nca_rep_tcI3 {j : ℕ} (hj : j ≤ 6) : nca_Rep M L σ β (τ / 10000) (fun x => tc (nxtC T (nxtI3 T fam spec τ x.h x.l)) j)
    fun x => tc (nxtC T (nxtI3 T fam spec τ (x.h + 1) x.l')) j :=
  nca_color H.frame hσ0.le (by linarith) (by linarith) (by linarith) (nca_rep_R3 H hσ0 hστ hσL) 3 hj

/-- Slot four. -/
lemma nca_rep_R6 : nca_Rep M L σ β (τ / 10000) (fun x => nxtR6 T fam spec τ x.h x.l) fun x => nxtR6 T fam spec τ (x.h + 1) x.l' :=
  nca_sub (by linarith)
    (nca_sub (by linarith) (nca_mono (nca_rep_P H hσ0 hστ hσL 4 (d := 6) (by norm_num) (by norm_num)) (by linarith))
      (nca_mono (nca_rep_tcP4 H hσ0 hστ hσL (by norm_num)) (by linarith)))
    (nca_rep_tcP5 H hσ0 hστ hσL (by norm_num))

/-- Slot five. -/
lemma nca_rep_R4 : nca_Rep M L σ β (τ / 10000) (fun x => nxtR4 T fam spec τ x.h x.l) fun x => nxtR4 T fam spec τ (x.h + 1) x.l' :=
  nca_sub (by linarith)
    (nca_sub (by linarith)
      (nca_sub (by linarith) (nca_mono (nca_rep_P H hσ0 hστ hσL 4 (d := 4) (by norm_num) (by norm_num)) (by linarith))
        (nca_mono (nca_rep_tcI2 H hσ0 hστ hσL (by norm_num)) (by linarith)))
      (nca_rep_tcI3 H hσ0 hστ hσL (by norm_num)))
    (nca_smul (by linarith) (nca_rep_A H hσ0 hστ hσL)
      (nca_add (by linarith) (nca_kin H.toStepCtx (by linarith) (by linarith) (by norm_num))
        (nca_mono (nca_rep_tcP4 H hσ0 hστ hσL (by norm_num)) (by linarith))))

end Uniform

end PCMMassGap
