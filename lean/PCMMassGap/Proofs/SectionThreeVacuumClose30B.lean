-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumScales30B
public import PCMMassGap.Proofs.SectionThreeVacuumAdd30B
public import PCMMassGap.Proofs.SectionThreeVacuumLetters30B
public import PCMMassGap.Proofs.SectionThreeVacuumKin30B
public import PCMMassGap.Proofs.SectionThreeVacuumLists30B
public import PCMMassGap.Proofs.SectionThreeVacuumLowMatch30B
import Mathlib

/-!
# Section 3, the vacuum part: the logarithm of the smooth part from its parts

`log_of_parts`: the logarithm of the smooth part, from what the separate lemmas give for the data of one step.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical
open VacData (ballLoad)

variable {M : PCMGroupRep} {σ : ℝ}

/-- Every load is at least one, so units of exponent may be traded for a small factor. -/
lemma ActPair.Smooth.gain {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {t : ℝ} {R : ℕ}
    {Per : ℕ → Prop} {A A' w : ℝ} {P : ActPair M} (h : P.Smooth T t R Per A w) (hA : A' ≤ A) :
    P.Smooth T t R Per A' (Real.exp (-(A - A')) * w) := by
  have key : ∀ {Site Bond : Type} [DecidableEq Site] {N : CLabel Site Bond → ℝ}, (∀ l, 0 ≤ N l) →
      (∀ l, N l ≠ 0 → 1 ≤ l.2) → HitLe A w N → HitLe A' (Real.exp (-(A - A')) * w) N := by
    intro Site Bond _ N h1 h2 h4 x Λ
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h4 x Λ) (Real.exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    by_cases h5 : N l = 0
    · rw [h5, mul_zero, mul_zero, mul_zero]
    · rw [← mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (h1 l)
      have h6 : (1 : ℝ) ≤ l.2 := by exact_mod_cast h2 l h5
      nlinarith [mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hA)]
  constructor
  · obtain ⟨N, h1, h2, h3, h4⟩ := h.lat
    exact ⟨N, h1, h2, h3, key h1 (fun l hl => (h2 l hl).1) h4⟩
  · intro m _ hm
    obtain ⟨N, h1, h2, h3, h4⟩ := h.tor m hm
    exact ⟨N, h1, h2, h3, key h1 (fun l hl => (h2 l hl).1) h4⟩

/-- The conclusion of `vacuum_log` for the data of one step. -/
def VacData.Log (𝒟 : VacData M σ) (ε : ℝ) : Prop :=
  ∃ Kv F C : ErrFamily M,
    Kv.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (𝒟.H' ^ (-(2 / 5 : ℝ))) ∧
    F.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') ∧
    C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
    ∀ (m : ℕ) [NeZero m], 𝒟.Per m →
      (∀ (V : TorusConfig M m) (X : Finset (TorusSite m)), GoodOnTorus M m 𝒟.t' X V →
        𝒟.model.vacActivity m 𝒟.R 𝒟.R' 𝒟.t 𝒟.b V X = Kv.setWeight 𝒟.R' m V X) ∧
      ∃ c0 : ℝ, ∀ V : TorusConfig M m,
        let Zv := gasSum (Bond := TorusBond m) (maskedReg M m 𝒟.t' V (Kv.setWeight 𝒟.R' m V))
          (fun _ _ => 0) ∅
        0 < Zv ∧ Real.log Zv = c0 -
          (((𝒟.al + 𝒟.ka / 𝒟.b) * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V +
            listsSum 𝒟.T 𝒟.lists' 𝒟.P 𝒟.H' 𝒟.b' m V) +
            F.torusSum 𝒟.R' m 𝒟.t' V + C.bareSum 𝒟.R' m V)

/-- What the separate lemmas give for the data of one step. -/
structure VacData.Parts (𝒟 : VacData M σ) (ε : ℝ) : Prop where
  scales : 𝒟.Scales ε
  period : ∀ m : ℕ, 𝒟.Per m → 4 ≤ m ∧ IsShort m 𝒟.R' ballLoad
  family : ∃ P : ActPair M, 𝒟.IsFamily P
  shape : (ErrFamily.single 𝒟.ball ballLoad 𝒟.lowRest).Str 𝒟.R' 𝒟.Per
  const_le : |𝒟.lowAnchor fun _ => 1| ≤ 𝒟.H' ^ (-(2 / 5 : ℝ))
  match_c8 : C8Bound M 𝒟.T latNorm 𝒟.t' {q | SmallOn M (4 * 𝒟.t') 𝒟.ball q} 𝒟.lowRest
    (𝒟.loss * (3 * 𝒟.H' ^ (-(21 / 10 : ℝ))))
  low : ∃ C : ErrFamily M,
    C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
    ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
      (∑ Y : Finset (TorusSite m), if GoodOnTorus M m 𝒟.t' Y V then 𝒟.lowSum m V Y else 0) =
        (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
          𝒟.lowAnchor (anchoredCfg V o) else 0) + C.bareSum 𝒟.R' m V
  kin : ∃ F C : ErrFamily M,
    F.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') ∧
    C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
    ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
      (𝒟.al + 𝒟.ka / 𝒟.b) * kinEnergy 𝒟.fam 𝒟.d0 (𝒟.h + 1) m 𝒟.t' V =
        (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
          (𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall (anchoredCfg V o) else 0) +
        F.torusSum 𝒟.R' m 𝒟.t' V + C.bareSum 𝒟.R' m V
  lists : ∃ C : ErrFamily M,
    C.IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) ∧
    ∀ (m : ℕ) [NeZero m], 𝒟.Per m → ∀ V : TorusConfig M m,
      listsSum 𝒟.T 𝒟.lists' 𝒟.P 𝒟.H' 𝒟.b' m V =
        (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
          𝒟.listBall (anchoredCfg V o) else 0) + C.bareSum 𝒟.R' m V

/-- The short connected sums of a family are `lowSum` on good supports. -/
lemma VacData.IsFamily.low_eq {𝒟 : VacData M σ} {P : ActPair M} (h : 𝒟.IsFamily P) {m : ℕ} [NeZero m]
    (hm : 𝒟.Per m) (V : TorusConfig M m) (X : Finset (TorusSite m)) (hX : GoodOnTorus M m 𝒟.t' X V) :
    ∑ s ∈ Finset.range 5, (clusAct 1 P).tor m ((X, ∅), s) V = 𝒟.lowSum m V X := by
  unfold VacData.lowSum famLow
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [clusAct, ite_true]
  refine clusG_congr fun X' hX' s' hs' => ?_
  rw [h.low m hm V X' s' (by have := Finset.mem_range.mp hs; omega) (hX.mono hX'), StepModel.vacActS_eq]

/-- **The logarithm of the smooth part from its parts.** -/
theorem log_of_parts (G_kp : KoteckyPreissFacts) {𝒟 : VacData M σ} {ε : ℝ} (h : 𝒟.Parts ε) :
    𝒟.Log (3 * ε) := by
  obtain ⟨hs, hper, ⟨P, hP⟩, hshape, hconst, hmatch, ⟨C₂, hC₂, hlow⟩, ⟨Fk, Ck, hFk, hCk, hkin⟩,
    ⟨Cl, hCl, hlist⟩⟩ := h
  have hR := hs.one_le_R'
  have ht : 0 < terminalCutoff 𝒟.P 𝒟.H' := hs.t'_pos
  have hG : (0 : ℝ) ≤ gasExponent := by unfold gasExponent; positivity
  have hH0 : 0 < 𝒟.H' := by linarith [hs.one_le_H']
  have hPer4 : ∀ m, 𝒟.Per m → 4 ≤ m := fun m hm => (hper m hm).1
  set w₁ := Real.exp (-(𝒟.bigExp - (gasExponent + 1))) with hw₁
  -- the family at the exponent of the statement
  have hsm : P.Smooth 𝒟.T 𝒟.t' 𝒟.R' 𝒟.Per (gasExponent + 1) w₁ := by
    have h1 := hP.smooth.gain hs.exp_le_big
    rwa [mul_one] at h1
  have hsm0 : P.Smooth 𝒟.T 𝒟.t' 𝒟.R' 𝒟.Per gasExponent w₁ := hsm.mono (by linarith) le_rfl
  -- the logarithm of the gas
  obtain ⟨C₁, hC₁, hC₁p, hC₁l, hC₁t, hlog⟩ := log_gas_smooth G_kp hPer4 hG hs.t'_pos (Real.exp_pos _).le
    hs.poly_one hP.str hP.plain hsm
  -- connected sums with a sharper norm
  have hcl : (clusAct 1 P).Smooth 𝒟.T 𝒟.t' 𝒟.R' 𝒟.Per 𝒟.clusExp
      (8 ^ 8 * (17 * (𝒟.R' : ℝ)) ^ 64 * 𝒟.H' ^ (-(1 / 100 : ℝ))) := by
    have h1 : 𝒟.clusExp + 71 ≤ 𝒟.bigExp := by
      unfold VacData.clusExp VacData.bigExp
      have := Real.log_nonneg hs.one_le_H'
      linarith
    have h2 := hP.smooth.gain h1
    have h3 : Real.exp (-(𝒟.bigExp - (𝒟.clusExp + 71))) * 1 = 𝒟.H' ^ (-(1 / 100 : ℝ)) := by
      unfold VacData.clusExp VacData.bigExp
      rw [← VacData.exp_log_mul hH0, mul_one]; congr 1; ring
    rw [h3] at h2
    exact clusAct_smooth G_kp hR hs.t'_pos.le (Real.rpow_nonneg hH0.le _) hs.small_one hP.str h2
  have hclS : (clusAct 1 P).Str 𝒟.R' 𝒟.Per := clusAct_str le_rfl hP.str
  have hclP : (clusAct 1 P).Plain 𝒟.Per := clusAct_plain hP.plain
  have hcl0 : 0 ≤ 𝒟.clusExp := by linarith [hs.exp_le]
  set hi := loadAct (fun s => 5 ≤ s) (clusAct 1 P) with hhi
  have hhiS : hi.Str 𝒟.R' 𝒟.Per := loadAct_str _ hclS
  have hhiP : hi.Plain 𝒟.Per := loadAct_plain _ hclP
  have hhiB : hi.Smooth 𝒟.T 𝒟.t' 𝒟.R' 𝒟.Per gasExponent (ε * errCap 𝒟.H') :=
    (loadAct_smooth hcl (by linarith [hs.exp_le]) (s₀ := 5) fun s h => h).mono le_rfl hs.high
  -- the single labels
  set a₁ := 𝒟.lowAnchor fun _ => 1 with ha₁
  set F₁ := ((hi.vacErr 𝒟.R').neg) with hF₁
  set F₃ := (ErrFamily.single 𝒟.ball ballLoad 𝒟.lowRest).neg with hF₃
  set f₃ : (LatticeSite → M.G) → ℝ := fun q => if GoodOn M 𝒟.t' 𝒟.ball q then 0 else a₁ with hf₃
  have hgoodsq : ∀ (g : Fin 8) q, GoodOn M 𝒟.t' 𝒟.ball (fun x => q (squareSym g x)) ↔
      GoodOn M 𝒟.t' 𝒟.ball q := fun g q => by
    rw [← goodOn_square]
    unfold VacData.ball
    rw [vac_ball_square]
  have hshape₃ : (ErrFamily.single 𝒟.ball ballLoad f₃).Str 𝒟.R' 𝒟.Per := by
    refine single_str _ _ (vac_ball_shape hR) (fun q q' h1 => ?_) ?_ (fun u v q => ?_) (fun g q => ?_)
      fun g => vac_ball_square _ g
    · simp only [hf₃, goodOn_local 𝒟.t' 𝒟.ball h1]
    · exact Measurable.ite (measurableSet_goodOn _ _) measurable_const measurable_const
    · simp only [hf₃, goodOn_mul]
    · simp only [hf₃, hgoodsq]
  have hC₃ : (ErrFamily.single 𝒟.ball ballLoad f₃).IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent
      (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) := by
    refine (single_isCorrection (K := 𝒟.H' ^ (-(2 / 5 : ℝ))) (Real.rpow_nonneg hH0.le _) hshape₃
      (fun q => ?_) fun q hq => ite_eq_left hq).mono hs.const_le
    simp only [hf₃]
    split_ifs
    · rw [abs_zero]; exact Real.rpow_nonneg hH0.le _
    · exact hconst
  have hF₁r : F₁.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') :=
    (toErr_reg hhiS hhiP hhiB).neg
  have hF₃s : (ErrFamily.single 𝒟.ball ballLoad 𝒟.lowRest).Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent
      (ε * errCap 𝒟.H') := by
    have h0 : 0 ≤ 𝒟.loss * (3 * 𝒟.H' ^ (-(21 / 10 : ℝ))) := by
      have h1 : 0 ≤ 𝒟.loss := by unfold VacData.loss; positivity
      exact mul_nonneg h1 (mul_nonneg (by norm_num) (Real.rpow_nonneg hH0.le _))
    have h2 := single_reg (H := 𝒟.H') (P := 𝒟.P) (L := 𝒟.L) (Cadm := 𝒟.Cadm) (A := gasExponent) h0 hshape hmatch
    exact h2.mono hs.match_le
  have hF₃r : F₃.Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (ε * errCap 𝒟.H') := hF₃s.neg
  have hC₁r : (C₁.vacErr 𝒟.R').IsCorrection 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent
      (1 / 8 * 𝒟.H' ^ (-(1 / 4 : ℝ))) :=
    (toErr_isCorrection hC₁ hC₁p hC₁l fun m _ _ => hC₁t m).mono hs.poly_corr
  have hF₁₃ := hF₁r.add hF₃r
  have hFr := hF₁₃.add hFk.neg
  have hCa := hC₁r.neg.add hC₂.neg
  have hCb := hCa.add hC₃
  have hCc := hCb.add hCk.neg
  have hCr := hCc.add hCl.neg
  have hKv : (P.vacErr 𝒟.R').Reg 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H' gasExponent (𝒟.H' ^ (-(2 / 5 : ℝ))) :=
    (toErr_reg hP.str hP.plain hsm0).mono hs.poly
  refine ⟨P.vacErr 𝒟.R', (F₁.add F₃).add Fk.neg, ((((C₁.vacErr 𝒟.R').neg.add C₂.neg).add
    (ErrFamily.single 𝒟.ball ballLoad f₃)).add Ck.neg).add Cl.neg, hKv, ?_, ?_, fun m _ hm => ?_⟩
  · exact hFr.mono (by linarith)
  · have h1 : 0 ≤ 𝒟.H' ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg hH0.le _
    exact hCr.mono (by linarith)
  have hm4 := hPer4 m hm
  have hshort := (hper m hm).2
  have hset : ∀ (V : TorusConfig M m) X, GoodOnTorus M m 𝒟.t' X V →
      (P.vacErr 𝒟.R').setWeight 𝒟.R' m V X = ∑' s : ℕ, P.tor m ((X, ∅), s) V := fun V X hX =>
    toErr_setWeight hR hG ht hP.str hP.plain hsm0 hm hm4 V X hX
  refine ⟨fun V X hX => ?_, (m : ℝ) ^ 2 * a₁, fun V => ?_⟩
  · rw [hset V X hX, hP.total m hm V X hX]
  intro Zv
  have hZv : Zv = gasSum (Bond := TorusBond m)
      (maskedReg M m 𝒟.t' V fun X => ∑' s : ℕ, P.tor m ((X, ∅), s) V) (fun _ _ => 0) ∅ := by
    refine congrArg (fun r : Finset (TorusSite m) → ℝ => gasSum (Bond := TorusBond m) r (fun _ _ => 0) ∅)
      (funext fun X => ?_)
    unfold maskedReg
    split_ifs with hX
    · exact hset V X hX
    · rfl
  obtain ⟨hpos, hL⟩ := hlog m hm V
  rw [← hZv] at hpos hL
  refine ⟨hpos, ?_⟩
  -- the sums on the torus
  have e1 := goodTotal_split hcl0 hs.t'_pos hclS hcl 5 hm V
  have e2 : (∑ X : Finset (TorusSite m), if GoodOnTorus M m 𝒟.t' X V then
      ∑ s ∈ Finset.range 5, (clusAct 1 P).tor m ((X, ∅), s) V else 0) =
      ∑ X : Finset (TorusSite m), if GoodOnTorus M m 𝒟.t' X V then 𝒟.lowSum m V X else 0 := by
    refine Finset.sum_congr rfl fun X _ => ?_
    split_ifs with hX
    · exact hP.low_eq hm V X hX
    · rfl
  have e3 := hlow m hm V
  have e4 := hkin m hm V
  have e5 := hlist m hm V
  have e6 : hi.goodTotal 𝒟.t' m V = -F₁.torusSum 𝒟.R' m 𝒟.t' V := by
    rw [hF₁, ErrFamily.neg_torusSum, neg_neg]
    exact (toErr_torusSum hR hG ht hhiS hhiP hhiB hm hm4 V).symm
  have e7 : C₁.total m V = (C₁.vacErr 𝒟.R').bareSum 𝒟.R' m V := (toErr_bareSum hR hG hC₁ hC₁p hm hm4 V).symm
  have e8 : F₃.torusSum 𝒟.R' m 𝒟.t' V =
      -∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then 𝒟.lowRest (anchoredCfg V o) else 0 := by
    rw [hF₃, ErrFamily.neg_torusSum, single_torusSum hshort]
  have e9 : (ErrFamily.single 𝒟.ball ballLoad f₃).bareSum 𝒟.R' m V =
      ∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then 0 else a₁ := single_bareSum hshort V
  have e10 : (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
        𝒟.lowAnchor (anchoredCfg V o) else 0) =
      (m : ℝ) ^ 2 * a₁ - (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then 0 else a₁) +
      (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then 𝒟.lowRest (anchoredCfg V o) else 0) -
      (∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then
        (𝒟.al + 𝒟.ka / 𝒟.b) * 𝒟.kinBall (anchoredCfg V o) else 0) -
      ∑ o : TorusSite m, if GoodOn M 𝒟.t' 𝒟.ball (anchoredCfg V o) then 𝒟.listBall (anchoredCfg V o) else 0 := by
    have hcard : ((m : ℝ)) ^ 2 * a₁ = ∑ _o : TorusSite m, a₁ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
      push_cast; ring
    rw [hcard, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    split_ifs
    · unfold VacData.lowRest; ring
    · ring
  set S₃ := ErrFamily.single 𝒟.ball ballLoad f₃ with hS₃
  set E₁ := (C₁.vacErr 𝒟.R').neg with hE₁
  have t1 : ((F₁.add F₃).add Fk.neg).torusSum 𝒟.R' m 𝒟.t' V =
      (F₁.add F₃).torusSum 𝒟.R' m 𝒟.t' V + Fk.neg.torusSum 𝒟.R' m 𝒟.t' V :=
    hF₁₃.torusSum_add hFk.neg hG ht hm V
  have t2 : (F₁.add F₃).torusSum 𝒟.R' m 𝒟.t' V = F₁.torusSum 𝒟.R' m 𝒟.t' V + F₃.torusSum 𝒟.R' m 𝒟.t' V :=
    hF₁r.torusSum_add hF₃r hG ht hm V
  have t3 : Fk.neg.torusSum 𝒟.R' m 𝒟.t' V = -Fk.torusSum 𝒟.R' m 𝒟.t' V := ErrFamily.neg_torusSum Fk _ m _ V
  have b1 : ((((E₁.add C₂.neg).add S₃).add Ck.neg).add Cl.neg).bareSum 𝒟.R' m V =
      (((E₁.add C₂.neg).add S₃).add Ck.neg).bareSum 𝒟.R' m V + Cl.neg.bareSum 𝒟.R' m V :=
    hCc.bdd.bareSum_add hCl.neg.bdd hG hm V
  have b2 : (((E₁.add C₂.neg).add S₃).add Ck.neg).bareSum 𝒟.R' m V =
      ((E₁.add C₂.neg).add S₃).bareSum 𝒟.R' m V + Ck.neg.bareSum 𝒟.R' m V :=
    hCb.bdd.bareSum_add hCk.neg.bdd hG hm V
  have b3 : ((E₁.add C₂.neg).add S₃).bareSum 𝒟.R' m V =
      (E₁.add C₂.neg).bareSum 𝒟.R' m V + S₃.bareSum 𝒟.R' m V := hCa.bdd.bareSum_add hC₃.bdd hG hm V
  have b4 : (E₁.add C₂.neg).bareSum 𝒟.R' m V = E₁.bareSum 𝒟.R' m V + C₂.neg.bareSum 𝒟.R' m V :=
    hC₁r.neg.bdd.bareSum_add hC₂.neg.bdd hG hm V
  have n1 : E₁.bareSum 𝒟.R' m V = -(C₁.vacErr 𝒟.R').bareSum 𝒟.R' m V := ErrFamily.neg_bareSum _ _ m V
  have n2 : C₂.neg.bareSum 𝒟.R' m V = -C₂.bareSum 𝒟.R' m V := ErrFamily.neg_bareSum _ _ m V
  have n3 : Ck.neg.bareSum 𝒟.R' m V = -Ck.bareSum 𝒟.R' m V := ErrFamily.neg_bareSum _ _ m V
  have n4 : Cl.neg.bareSum 𝒟.R' m V = -Cl.bareSum 𝒟.R' m V := ErrFamily.neg_bareSum _ _ m V
  rw [hL]
  linarith only [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, t1, t2, t3, b1, b2, b3, b4, n1, n2, n3, n4]

end PCMMassGap
