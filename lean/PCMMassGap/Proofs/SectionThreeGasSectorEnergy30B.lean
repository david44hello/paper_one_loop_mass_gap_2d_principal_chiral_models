-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGood30B
public import PCMMassGap.Proofs.SectionThreeStepTests30B
import PCMMassGap.Proofs.SectionThreeExtractKin30B
import Mathlib

/-!
# Sector identity: the energies

`v1.tex` lines 941-957 and 1013-1022, `[SharpO4, (5.15)]`. The input energy and the observation energy are the output
energy plus the rows of the numerical kernels plus the two tails.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

/-! ### Translations -/

section Torus

variable {M : PCMGroupRep} {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma sec_dist_shift (x y c : TorusSite n) : torusSiteDist n (x + c) (y + c) = torusSiteDist n x y := by
  unfold torusSiteDist zmodDist
  simp

omit [NeZero n] in
lemma sec_end2_shift (x : TorusSite n) (d : Bool) (c : TorusSite n) :
    bondEnd2 ((x + c, d) : TorusBond n) = bondEnd2 ((x, d) : TorusBond n) + c := by
  unfold bondEnd2
  exact add_right_comm _ _ _

omit [NeZero n] in
lemma sec_bondDist_shift (x : TorusSite n) (d : Bool) (c : TorusSite n) (f : TorusBond n) :
    symmBondDist n (x + c, d) (f.1 + c, f.2) = symmBondDist n (x, d) f := by
  rcases f with ⟨y, d'⟩
  have h1 : ((x + c, d) : TorusBond n) = (y + c, d') ↔ ((x, d) : TorusBond n) = (y, d') := by
    simp [Prod.ext_iff]
  unfold symmBondDist
  by_cases he : ((x, d) : TorusBond n) = (y, d')
  · rw [ite_eq_left he, ite_eq_left (h1.2 he)]
  · rw [ite_eq_right he, ite_eq_right fun hc => he (h1.1 hc)]
    unfold endpointMinDist
    simp only [sec_end2_shift]
    simp only [bondEnd1, sec_dist_shift]

/-- The mask moves with the configuration. -/
lemma sec_mask_shift (t R : ℝ) (V : TorusConfig M n) (x : TorusSite n) (d : Bool) (c : TorusSite n) :
    printedBondMask M n t R (fun y => V (y + c)) (x, d) = printedBondMask M n t R V (x + c, d) := by
  have hc : ∀ f : TorusBond n, torusBondChord M n (fun y => V (y + c)) f = torusBondChord M n V (f.1 + c, f.2) := by
    intro f
    unfold torusBondChord torusEdgeChord
    simp only [add_right_comm _ _ c]
  unfold printedBondMask
  congr 1
  refine propext ⟨fun h f => ?_, fun h f => ?_⟩
  · have h1 := h (f.1 - c, f.2)
    rw [hc] at h1
    simp only [sub_add_cancel] at h1
    have h2 := sec_bondDist_shift x d c (f.1 - c, f.2)
    simp only [sub_add_cancel] at h2
    rw [← h2] at h1
    exact h1
  · have h1 := h (f.1 + c, f.2)
    rw [sec_bondDist_shift] at h1
    rwa [hc]

/-- The second part of the kernel moves with its row. -/
lemma sec_kernel_shift {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (j : Fin 2)
    (x y c : TorusSite n) :
    torusXAt fam h n (⟨j.1 + 2, by omega⟩, x + c) (y + c) = torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y := by
  have h1 := Extract.fold_row fam h n j (x + c) fun z => if z = y + c then 1 else 0
  have h2 := Extract.fold_row fam h n j x fun z => if z = y then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  rw [h1, h2]
  refine tsum_congr fun z => ?_
  have h3 : Extract.place (x + c) z = y + c ↔ Extract.place x z = y := by
    unfold Extract.place
    rw [add_right_comm, add_left_inj]
  by_cases h4 : Extract.place x z = y
  · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]
  · rw [ite_eq_right h4, ite_eq_right fun hc => h4 (h3.1 hc)]

lemma sec_kernel_sum {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (j : Fin 2)
    (x : TorusSite n) : ∑ y, torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y = 0 := by
  have h1 := Extract.fold_row fam h n j x fun _ => 1
  simp only [mul_one] at h1
  exact h1.trans (Extract.auxKer_sum fam h j)

/-- One row of the second part of the complete kernel. -/
noncomputable def secFull {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (V : TorusConfig M n) (j : Fin 2) (x : TorusSite n) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ y, (torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y : ℂ) • M.ρ (V y)

lemma sec_auxEnergy {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (t : ℝ)
    (V : TorusConfig M n) :
    auxEnergy fam h n t V = ∑ j : Fin 2, ∑ x, if printedBondMask M n t (maskLen fam) V (x, decide (j = 1)) then
      frobNormSq (secFull fam h V j x) / 2 else 0 := by
  unfold auxEnergy
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => ?_
  have h1 : ∑ y, (torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y : ℂ) • (M.ρ (V y) - 1) = secFull fam h V j x := by
    unfold secFull
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, sec_kernel_sum]
    simp
  dsimp only
  rw [h1]
  split_ifs <;> ring

lemma sec_auxEnergy_shift {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (t : ℝ)
    (V : TorusConfig M n) (c : TorusSite n) : auxEnergy fam h n t (fun y => V (y + c)) = auxEnergy fam h n t V := by
  rw [sec_auxEnergy, sec_auxEnergy]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight c) fun x => if printedBondMask M n t (maskLen fam) V (x, decide (j = 1)) then
      frobNormSq (secFull fam h V j x) / 2 else 0]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h1 : secFull fam h (fun y => V (y + c)) j x = secFull fam h V j (x + c) := by
    unfold secFull
    rw [← Equiv.sum_comp (Equiv.addRight c) fun y => (torusXAt fam h n (⟨j.1 + 2, by omega⟩, x + c) y : ℂ) • M.ρ (V y)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Equiv.coe_addRight, sec_kernel_shift]
  rw [h1, sec_mask_shift]
  rfl

/-- The turn may be taken about any point. -/
lemma sec_auxEnergy_turn {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (t : ℝ)
    (V : TorusConfig M n) (κ : ZMod n) (g : Fin 8) :
    auxEnergy fam h n t (fun y => V (squareAct κ g y)) = auxEnergy fam h n t (fun y => V (squareAct 0 g y)) := by
  have hbij : Function.Bijective (squareAct (0 : ZMod n) g) :=
    Finite.injective_iff_bijective.mp (squareAct_injective _ g)
  obtain ⟨c, hc⟩ := hbij.2 (squareAct κ g 0)
  rw [← sec_auxEnergy_shift fam h t (fun y => V (squareAct 0 g y)) c]
  congr 1
  funext y
  have h1 := squareAct_add κ g 0 y
  have h2 := squareAct_add (0 : ZMod n) g c y
  rw [zero_add] at h1
  rw [h1, add_comm y c, h2, hc]

/-- The direct energy as a mean over the turned bonds. -/
lemma sec_direct_turn (c0 d0 t : ℝ) (V : TorusConfig M n) (κ : ZMod n) :
    printedDirectEnergy M c0 d0 n t V = ∑ g : Fin 8, ∑ e : TorusBond n,
      (if torusBondChord M n V (bondTurn κ g e) ≤ t then c0 / 2 * torusBondChord M n V (bondTurn κ g e) ^ 2 else
        d0 * t * torusBondChord M n V (bondTurn κ g e)) / 8 := by
  let S : TorusBond n → ℝ := fun e => if torusBondChord M n V e ≤ t then c0 / 2 * torusBondChord M n V e ^ 2 else
    d0 * t * torusBondChord M n V e
  have h1 : printedDirectEnergy M c0 d0 n t V = ∑ e, S e := by
    rw [sum_torusBond_eq]
    unfold printedDirectEnergy
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [S, torusBondChord, Bool.false_eq_true, ite_false, ite_true]
  have h2 : ∀ g : Fin 8, ∑ e, S (bondTurn κ g e) / 8 = (∑ e, S e) / 8 := by
    intro g
    rw [Finset.sum_div]
    exact Fintype.sum_bijective (bondTurn κ g)
      (Finite.injective_iff_bijective.mp (bondTurn_injective κ g)) _ _ fun _ => rfl
  rw [h1]
  change _ = ∑ g : Fin 8, ∑ e, S (bondTurn κ g e) / 8
  simp_rw [h2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **The energy as a sum over turned rows.** `RE` are the energies of the cut rows and `T` the tails. -/
theorem sec_kin_split {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (d0 t b : ℝ)
    (V : TorusConfig M n) (κ : ZMod n) (RE T : Fin 8 × Fin 4 × TorusSite n → ℝ)
    (hdir : ∀ g (d : Bool) x, RE (g, dirIdx d, x) =
      (if torusBondChord M n V (bondTurn κ g (x, d)) ≤ t then
        fam.c0 / 2 * torusBondChord M n V (bondTurn κ g (x, d)) ^ 2 else
        d0 * t * torusBondChord M n V (bondTurn κ g (x, d))) / 8)
    (hT : ∀ g (d : Bool) x, T (g, dirIdx d, x) = 0)
    (haux : ∀ g (j : Fin 2) x, b * RE (g, ⟨j.1 + 2, by omega⟩, x) + T (g, ⟨j.1 + 2, by omega⟩, x) =
      if printedBondMask M n t (maskLen fam) (fun y => V (squareAct κ g y)) (x, decide (j = 1)) then
        b * (frobNormSq (secFull fam h (fun y => V (squareAct κ g y)) j x) / 16) else 0) :
    b * kinEnergy fam d0 h n t V = b * (∑ f, RE f) + ∑ f, T f := by
  have h1 : b * (∑ f, RE f) + ∑ f, T f = ∑ g : Fin 8, ((∑ e : TorusBond n, b * RE (g, dirIdx e.2, e.1)) +
      ∑ j : Fin 2, ∑ x, (b * RE (g, ⟨j.1 + 2, by omega⟩, x) + T (g, ⟨j.1 + 2, by omega⟩, x))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, sum_bond]
    have e0 : ∀ x, T (g, 0, x) = 0 := fun x => hT g false x
    have e1 : ∀ x, T (g, 1, x) = 0 := fun x => hT g true x
    simp only [e0, e1, add_zero]
    rw [add_assoc]
    rfl
  rw [h1, Finset.sum_add_distrib]
  unfold kinEnergy
  rw [mul_add]
  congr 1
  · rw [sec_direct_turn fam.c0 d0 t V κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [hdir g e.2 e.1]
  · rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← sec_auxEnergy_turn fam h t V κ g, sec_auxEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [haux]
    split_ifs <;> ring

end Torus

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} [NeZero m]

/-! ### The tails -/

lemma sec_smul_sq (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobNormSq (((StepModel.rowWeight : ℝ) : ℂ) • A) = frobNormSq A / 8 := by
  rw [frobNormSq_real_smul_def]
  unfold StepModel.rowWeight
  rw [Real.sq_sqrt (by norm_num)]
  ring

/-- All pieces of a tail add up to the difference of the two squares. -/
lemma sec_pairPart_sum {n n' : ℕ} [NeZero n] [NeZero n'] (k₁ k₂ : TorusSite n → ℝ)
    (site : TorusSite n → TorusSite n') (A : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    ∑ J, pairPart k₁ k₂ site A J =
      (frobNormSq (∑ y, (k₁ y : ℂ) • A y) - frobNormSq (∑ y, (k₂ y : ℂ) • A y)) / 16 := by
  have hsq : ∀ k : TorusSite n → ℝ, frobNormSq (∑ y, (k y : ℂ) • A y) =
      ∑ y, ∑ z, k y * k z * frobInner (A y) (A z) := by
    intro k
    change frobInner _ _ = _
    rw [frobInner_sum_left_t]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [frobInner_sum_right_t]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [frobInner_smul_right_t, frobInner_smul_left_t]; ring
  have hw : StepModel.rowWeight ^ 2 = 1 / 8 := by
    unfold StepModel.rowWeight; rw [Real.sq_sqrt (by norm_num)]
  unfold pairPart
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (TorusSite n'))))]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsq, hsq, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [hw]; ring

omit [NeZero m] in
lemma sec_kerX_full (e : Fin 4 × TorusSite (m * 𝒟.L)) (y : TorusSite (m * 𝒟.L)) :
    (𝒟.cutModel fun _ => True).kerX m e y = torusXAt 𝒟.fam 𝒟.h (m * 𝒟.L) e y := by
  unfold StepModel.kerX torusXAt
  exact tsum_congr fun k => ite_eq_left trivial

omit [NeZero m] in
lemma sec_kerX'_full (e : Fin 4 × TorusSite m) (y : TorusSite m) :
    (𝒟.cutModel fun _ => True).kerX' m e y = torusXAt 𝒟.fam (𝒟.h + 1) m e y := by
  unfold StepModel.kerX' torusXAt
  exact tsum_congr fun k => ite_eq_left trivial

/-- The input tail of one row. -/
lemma sec_inTail_sum (q : TorusConfig M (m * 𝒟.L)) (f : FineRow m 𝒟.L) :
    ∑ J, ∑ far, 𝒟.secInTail m q f J far = if 2 ≤ (f.2.1 : ℕ) ∧ 𝒟.model.fineMask m 𝒟.t q f then
      𝒟.b * ((frobNormSq (∑ y, (torusXAt 𝒟.fam 𝒟.h (m * 𝒟.L) f.2 y : ℂ) • M.ρ (q (fineTurn m 𝒟.L f.1 y))) -
        frobNormSq (∑ y, (𝒟.model.kerX m f.2 y : ℂ) • M.ρ (q (fineTurn m 𝒟.L f.1 y)))) / 16) else 0 := by
  unfold secInTail
  by_cases hc : 2 ≤ (f.2.1 : ℕ) ∧ 𝒟.model.fineMask m 𝒟.t q f
  · simp only [ite_eq_left hc]
    rw [Finset.sum_comm, Fintype.sum_bool, ← Finset.mul_sum, ← Finset.mul_sum, sec_pairPart_sum, sec_pairPart_sum,
      ← mul_add]
    congr 1
    simp only [tailModels, ite_true, Bool.false_eq_true, ite_false, sec_kerX_full]
    ring
  · simp only [ite_eq_right hc, Finset.sum_const_zero]

/-- The output tail of one row. -/
lemma sec_outTail_sum (V : TorusConfig M m) (E : CoarseRow m) :
    ∑ J, ∑ far, 𝒟.outTailAt m 𝒟.t' V E J far = if 2 ≤ (E.2.1 : ℕ) ∧ 𝒟.model.coarseMask m 𝒟.t' V E then
      𝒟.b * ((frobNormSq (∑ y, (torusXAt 𝒟.fam (𝒟.h + 1) m E.2 y : ℂ) • M.ρ (V (coarseTurn m E.1 y))) -
        frobNormSq (∑ y, (𝒟.model.kerX' m E.2 y : ℂ) • M.ρ (V (coarseTurn m E.1 y)))) / 16) else 0 := by
  unfold outTailAt
  by_cases hc : 2 ≤ (E.2.1 : ℕ) ∧ 𝒟.model.coarseMask m 𝒟.t' V E
  · simp only [ite_eq_left hc]
    rw [Finset.sum_comm, Fintype.sum_bool, ← Finset.mul_sum, ← Finset.mul_sum, sec_pairPart_sum, sec_pairPart_sum,
      ← mul_add]
    congr 1
    simp only [tailModels, ite_true, Bool.false_eq_true, ite_false, sec_kerX'_full]
    ring
  · simp only [ite_eq_right hc, Finset.sum_const_zero]

lemma sec_dirIdx_lt (d : Bool) : ((dirIdx d : Fin 4) : ℕ) < 2 := by cases d <;> decide

/-- Square of a direct row in terms of its chord. -/
lemma sec_sq_of_chord (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobNormSq X = 𝒟.fam.c0 / 8 * 𝒟.model.rowChord X ^ 2 := by
  have hc0 := 𝒟.fam.hc0
  rw [← fnorm_sq, 𝒟.model.fnorm_eq_rowChord, mul_pow, Real.sq_sqrt (by change 0 ≤ 𝒟.fam.c0 / 8; positivity)]
  rfl

/-- The input energy is the energy of the numerical rows plus the tails. -/
theorem sec_kin_in (h : 𝒟.SecOK) (q : TorusConfig M (m * 𝒟.L)) :
    𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 𝒟.h (m * 𝒟.L) 𝒟.t q =
      𝒟.b * (∑ f : FineRow m 𝒟.L, 𝒟.model.rowEnergy 𝒟.d0 𝒟.t ((f.2.1 : ℕ) < 2) (𝒟.model.fineMask m 𝒟.t q f)
        (𝒟.model.fineStack m q f)) + ∑ f, ∑ J, ∑ far, 𝒟.secInTail m q f J far := by
  simp_rw [sec_inTail_sum]
  refine sec_kin_split 𝒟.fam 𝒟.h 𝒟.d0 𝒟.t 𝒟.b q (((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L))) _ _ (fun g d x => ?_)
    (fun g d x => ?_) fun g j x => ?_
  · have h1 := sec_rowChord_fine (q := q) h g d x
    unfold StepModel.rowEnergy
    simp only [sec_dirIdx_lt, ite_true]
    rw [sec_sq_of_chord, h1]
    change (if torusBondChord M (m * 𝒟.L) q (bondTurn _ g (x, d)) ≤ 𝒟.t then _ else _) = _
    unfold fBond
    split_ifs <;> ring
  · exact ite_eq_right fun hc => absurd (sec_dirIdx_lt d) (not_lt.2 hc.1)
  · have h2 : ¬(j.1 + 2 < 2) := by omega
    have h3 : 2 ≤ j.1 + 2 := by omega
    have hmask : 𝒟.model.fineMask m 𝒟.t q (g, ⟨j.1 + 2, by omega⟩, x) ↔
        printedBondMask M (m * 𝒟.L) 𝒟.t (maskLen 𝒟.fam)
          (fun y => q (squareAct (((𝒟.L - 1 : ℕ) : ZMod (m * 𝒟.L))) g y)) (x, decide (j = 1)) = true := by
      unfold StepModel.fineMask
      rw [StepModel.aux_index_decide]
      rfl
    unfold StepModel.rowEnergy
    simp only [h2, h3, ite_false, true_and]
    by_cases hc : 𝒟.model.fineMask m 𝒟.t q (g, ⟨j.1 + 2, by omega⟩, x)
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (hmask.1 hc)]
      unfold StepModel.fineStack
      rw [sec_smul_sq]
      unfold secFull fineTurn
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right fun hc' => hc (hmask.2 hc')]
      ring

/-- The output energy is the energy of the numerical rows plus the tails. -/
theorem sec_kin_out (h : 𝒟.SecOK) (V : TorusConfig M m) :
    𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V =
      𝒟.b * (∑ E : CoarseRow m, 𝒟.model.rowEnergy 𝒟.d0 𝒟.t' ((E.2.1 : ℕ) < 2) (𝒟.model.coarseMask m 𝒟.t' V E)
        (𝒟.model.coarseStack m V E)) + ∑ E, ∑ J, ∑ far, 𝒟.outTailAt m 𝒟.t' V E J far := by
  simp_rw [sec_outTail_sum]
  refine sec_kin_split 𝒟.fam (𝒟.h + 1) 𝒟.d0 𝒟.t' 𝒟.b V 0 _ _ (fun g d x => ?_)
    (fun g d x => ?_) fun g j x => ?_
  · have h1 := sec_rowChord_coarse (V := V) h g d x
    unfold StepModel.rowEnergy
    simp only [sec_dirIdx_lt, ite_true]
    rw [sec_sq_of_chord, h1]
    unfold cBond
    split_ifs <;> ring
  · exact ite_eq_right fun hc => absurd (sec_dirIdx_lt d) (not_lt.2 hc.1)
  · have h2 : ¬(j.1 + 2 < 2) := by omega
    have h3 : 2 ≤ j.1 + 2 := by omega
    have hmask : 𝒟.model.coarseMask m 𝒟.t' V (g, ⟨j.1 + 2, by omega⟩, x) ↔
        printedBondMask M m 𝒟.t' (maskLen 𝒟.fam) (fun y => V (squareAct 0 g y)) (x, decide (j = 1)) = true := by
      unfold StepModel.coarseMask
      rw [StepModel.aux_index_decide]
      rfl
    unfold StepModel.rowEnergy
    simp only [h2, h3, ite_false, true_and]
    by_cases hc : 𝒟.model.coarseMask m 𝒟.t' V (g, ⟨j.1 + 2, by omega⟩, x)
    · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left (hmask.1 hc)]
      unfold StepModel.coarseStack
      rw [sec_smul_sq]
      unfold secFull coarseTurn
      ring
    · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right fun hc' => hc (hmask.2 hc')]
      ring

/-- The observation energy, averaged over the turns. -/
theorem sec_action (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) :
    oneLayerTrueObsAction M 𝒟.spec m (m * 𝒟.L) tag q V =
      ∑ o, frobNormSq (𝒟.model.obsStack m V q tag o) := by
  have h1 : oneLayerTrueObsAction M 𝒟.spec m (m * 𝒟.L) tag q V =
      ∑ Y, M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y) ^ 2 := by
    unfold oneLayerTrueObsAction
    refine Finset.sum_congr rfl fun Y _ => ?_
    dsimp only
    congr 2
  have h2 : ∀ o : ObsRow m, frobNormSq (𝒟.model.obsStack m V q tag o) =
      M.chordDist (V (coarseTurn m o.1 o.2)) (𝒟.model.obsCenter m q tag (coarseTurn m o.1 o.2)) ^ 2 / 8 := by
    intro o
    unfold StepModel.obsStack
    rw [sec_smul_sq, chordDist_sq_def]
  rw [h1]
  simp_rw [h2]
  have h3 : ∀ g : Fin 8, ∑ Y, M.chordDist (V (coarseTurn m g Y)) (𝒟.model.obsCenter m q tag (coarseTurn m g Y)) ^ 2 / 8 =
      (∑ Y, M.chordDist (V Y) (𝒟.model.obsCenter m q tag Y) ^ 2) / 8 := by
    intro g
    rw [Finset.sum_div]
    exact Fintype.sum_bijective (coarseTurn m g) (coarseTurn_bijective m g) _ _ fun _ => rfl
  refine Eq.trans ?_ (Fintype.sum_prod_type (α₁ := Fin 8) (α₂ := TorusSite m) _).symm
  refine Eq.trans ?_ (Finset.sum_congr rfl fun g _ => (h3 g).symm)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **The energies.** -/
theorem sec_energy (h : 𝒟.SecOK) (V : TorusConfig M m) (tag : TorusSite m → Fin 𝒟.L × Fin 𝒟.L)
    (q : TorusConfig M (m * 𝒟.L)) :
    𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 𝒟.h (m * 𝒟.L) 𝒟.t q +
        𝒟.b / 2 * oneLayerTrueObsAction M 𝒟.spec m (m * 𝒟.L) tag q V =
      𝒟.secEnergy m V tag q + 𝒟.b * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V := by
  have h1 := 𝒟.model.rows_sum m 𝒟.d0 𝒟.t 𝒟.t' V q tag
  rw [sec_kin_in h, sec_kin_out h, sec_action, secEnergy, secRows, h1, ← Finset.sum_div]
  ring

end GasData

end PCMMassGap
