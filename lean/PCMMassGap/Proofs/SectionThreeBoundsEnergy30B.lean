-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeCommon30B
public import PCMMassGap.Proofs.SectionThreeTests30B
public import PCMMassGap.Proofs.SectionThreeCoverMask30B
import Mathlib

/-!
# Section 3, bounds of the parts: bounds of the retained energy

`v1.tex` lines 875-882 and 1335-1338. The energy is measurable, and on the small ball it is at most a constant
times `n² / H`, uniformly in the depth.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

variable {M : PCMGroupRep}

/-! ### 1. Measurability -/

lemma measurable_torusBondChord_bd {n : ℕ} [NeZero n] (e : TorusBond n) :
    Measurable fun V : TorusConfig M n => torusBondChord M n V e :=
  measurable_chordDist_cov M (measurable_pi_apply _) (measurable_pi_apply _)

lemma measurableSet_printedBondMask {n : ℕ} [NeZero n] (t R : ℝ) (e : TorusBond n) :
    MeasurableSet {V : TorusConfig M n | printedBondMask M n t R V e = true} := by
  unfold printedBondMask
  simp only [decide_eq_true_eq, Set.ofPred_forall]
  exact MeasurableSet.iInter fun f => measurableSet_le (measurable_torusBondChord_bd f) measurable_const

lemma auxEnergy_measurable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (t : ℝ) : Measurable (auxEnergy (M := M) fam h n t) := by
  unfold auxEnergy
  refine measurable_const.mul (Finset.measurable_sum _ fun e _ => ?_)
  refine Measurable.ite (measurableSet_printedBondMask _ _ _) ?_ measurable_const
  let a : TorusSite n → ℝ := fun y => torusXAt fam h n (⟨e.1.1 + 2, by omega⟩, e.2) y
  -- a double sum of real inner products, each a continuous function of two spins
  have h3 : ∀ V : TorusConfig M n, frobNormSq (∑ y : TorusSite n, (a y : ℂ) • (M.ρ (V y) - 1)) =
      ∑ i, ∑ j, Complex.normSq (∑ y : TorusSite n, (a y : ℂ) * (M.ρ (V y) - 1) j i) := by
    intro V
    rw [frobNormSq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul]
  change Measurable fun V : TorusConfig M n => frobNormSq (∑ y : TorusSite n, (a y : ℂ) • (M.ρ (V y) - 1))
  simp only [h3]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  refine Complex.continuous_normSq.measurable.comp (Finset.measurable_sum _ fun y _ => ?_)
  refine measurable_const.mul ?_
  have h4 : Continuous fun g : M.G => (M.ρ g - 1) j i :=
    (continuous_apply i).comp ((continuous_apply j).comp (M.ρ_continuous.sub continuous_const))
  exact h4.measurable.comp (measurable_pi_apply y)

lemma printedDirectEnergy_measurable (c0 d0 : ℝ) (n : ℕ) [NeZero n] (t : ℝ) :
    Measurable (printedDirectEnergy M c0 d0 n t) := by
  have hS : Measurable fun r : ℝ => if r ≤ t then (c0 / 2) * r ^ 2 else d0 * t * r :=
    Measurable.ite measurableSet_Iic (by fun_prop) (by fun_prop)
  unfold printedDirectEnergy
  refine Finset.measurable_sum _ fun x _ => ?_
  have hc : ∀ s : TorusSite n, Measurable fun V : TorusConfig M n => torusEdgeChord M V x s := fun s =>
    measurable_chordDist_cov M (measurable_pi_apply x) (measurable_pi_apply (x + s))
  exact (hS.comp (hc (stepX n))).add (hS.comp (hc (stepY n)))

/-- The retained energy is measurable, for every cutoff. TeX: 875-882. -/
theorem kinEnergy_measurable_aux {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) (h n : ℕ)
    [NeZero n] (t : ℝ) : Measurable (kinEnergy (M := M) fam d0 h n t) := by
  unfold kinEnergy
  refine (printedDirectEnergy_measurable _ _ _ _).add (measurable_const.mul (Finset.measurable_sum _ fun g _ => ?_))
  exact (auxEnergy_measurable fam h n t).comp (measurable_pi_iff.mpr fun x => measurable_pi_apply _)

/-! ### 2. The small ball -/

/-- The rows of the folded edge operator have bounded `ℓ¹` norm, uniformly in the depth and the period. -/
lemma torusXAt_row_l1 {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    0 ≤ fam.C_M ∧ ∀ (h n : ℕ) [NeZero n] (j : Fin 2) (x : TorusSite n),
      ∑ y : TorusSite n, |torusXAt fam h n (⟨j.1 + 2, by omega⟩, x) y| ≤ fam.C_M + 2 := by
  have h0 : 0 ≤ fam.C_M :=
    (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (torusXKer_row_l1_bound fam 0 1 (0, 0))
  refine ⟨h0, fun h n _ j x => ?_⟩
  cases h with
  | succ h' =>
    have h1 : ∑ y : TorusSite n, |torusXAt fam (h' + 1) n (⟨j.1 + 2, by omega⟩, x) y| ≤ fam.C_M :=
      torusXKer_row_l1_bound fam h' n (⟨j.1 + 2, by omega⟩, x)
    linarith
  | zero =>
    have h1 : Real.sqrt (1 - fam.c0) ≤ 1 := Real.sqrt_le_one.mpr (by linarith [fam.hc0])
    have h2 : ∀ y : TorusSite n, |torusXAt fam 0 n (⟨j.1 + 2, by omega⟩, x) y| ≤
        (if y = x + (if j = 1 then stepY n else stepX n) then 1 else 0) + if y = x then 1 else 0 := by
      intro y
      rw [torusXAt_aux_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans ?_
      split_ifs <;> norm_num
    refine (Finset.sum_le_sum fun y _ => h2 y).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    linarith

/-- On the small ball the energy is at most `C_E n² / H`, uniformly in the depth. TeX: 1335-1338. -/
theorem kinEnergy_small_ball_aux {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (d0 : ℝ) :
    ∃ CE : ℝ, 4 ≤ CE ∧ ∀ (h n : ℕ) [NeZero n] (P H : ℝ) (V : TorusConfig M n), 2 ≤ P → 8 ≤ H →
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      kinEnergy fam d0 h n (terminalCutoff P H) V ≤ CE * (n : ℝ) ^ 2 / H := by
  obtain ⟨hCM, hrow⟩ := torusXAt_row_l1 fam
  refine ⟨4 + (fam.C_M + 2) ^ 2, by nlinarith [sq_nonneg (fam.C_M + 2)], fun h n _ P H V hP hH hV => ?_⟩
  have hH0 : 0 < H := by linarith
  set δ : ℝ := H ^ (-(1 / 2 : ℝ)) with hδ
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hH0 _
  have hδ2 : δ ^ 2 = H⁻¹ := by
    rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
    norm_num
    exact Real.rpow_neg_one H
  have hsite : ∀ x, M.chordDist (V x) 1 ≤ δ := fun x =>
    (Finset.le_sup' (fun x : TorusSite n => M.chordDist (V x) 1) (Finset.mem_univ x)).trans hV
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  -- the cutoff is larger than all chords
  have ht : 2 * δ ≤ terminalCutoff P H := by
    have hlog : 2 ≤ Real.log H := by
      have h1 : Real.exp 2 ≤ H := by
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 := Real.exp_one_lt_d9
        have h4 := Real.exp_pos 1
        rw [h2]; nlinarith
      have := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at this
    have h2 : 2 ≤ (Real.log H) ^ P := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ 2 ^ P := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ (Real.log H) ^ P := Real.rpow_le_rpow (by norm_num) hlog (by linarith)
    unfold terminalCutoff
    rw [← hδ]; nlinarith
  have hedge : ∀ x s : TorusSite n, 0 ≤ torusEdgeChord M V x s ∧ torusEdgeChord M V x s ≤ 2 * δ := by
    intro x s
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    have h1 := chordDist_triangle M (V x) 1 (V (x + s))
    rw [chordDist_symm_def M 1] at h1
    unfold torusEdgeChord
    linarith [hsite x, hsite (x + s)]
  have hdir : printedDirectEnergy M fam.c0 d0 n (terminalCutoff P H) V ≤ 4 * (n : ℝ) ^ 2 / H := by
    have h1 : ∀ r : ℝ, 0 ≤ r → r ≤ 2 * δ →
        (if r ≤ terminalCutoff P H then (fam.c0 / 2) * r ^ 2 else d0 * terminalCutoff P H * r) ≤ 2 * H⁻¹ := by
      intro r hr0 hr
      rw [ite_eq_left (hr.trans ht), ← hδ2]
      have h2 : r ^ 2 ≤ (2 * δ) ^ 2 := pow_le_pow_left₀ hr0 hr 2
      have h3 : fam.c0 / 2 * r ^ 2 ≤ 1 / 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith [fam.hc0_le_one]) (sq_nonneg r)
      nlinarith
    unfold printedDirectEnergy
    calc _ ≤ ∑ _x : TorusSite n, (2 * H⁻¹ + 2 * H⁻¹) := Finset.sum_le_sum fun x _ =>
          add_le_add (h1 _ (hedge x _).1 (hedge x _).2) (h1 _ (hedge x _).1 (hedge x _).2)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  have haux : ∀ W : TorusConfig M n, (∀ x, M.chordDist (W x) 1 ≤ δ) →
      auxEnergy fam h n (terminalCutoff P H) W ≤ (fam.C_M + 2) ^ 2 * (n : ℝ) ^ 2 / H := by
    intro W hW
    have h1 : ∀ e : Fin 2 × TorusSite n, frobNormSq (∑ y : TorusSite n,
        (torusXAt fam h n (⟨e.1.1 + 2, by omega⟩, e.2) y : ℂ) • (M.ρ (W y) - 1)) ≤ (fam.C_M + 2) ^ 2 * H⁻¹ := by
      intro e
      set a : TorusSite n → ℝ := fun y => torusXAt fam h n (⟨e.1.1 + 2, by omega⟩, e.2) y
      have h2 : Real.sqrt (frobNormSq (∑ y : TorusSite n, (a y : ℂ) • (M.ρ (W y) - 1))) ≤ (fam.C_M + 2) * δ := by
        refine (frobNorm_sum_le _ _).trans ?_
        calc ∑ y, Real.sqrt (frobNormSq ((a y : ℂ) • (M.ρ (W y) - 1)))
            = ∑ y, |a y| * M.chordDist (W y) 1 := Finset.sum_congr rfl fun y _ => by
              rw [frobNorm_real_smul]
              unfold PCMGroupRep.chordDist
              rw [map_one]
          _ ≤ ∑ y, |a y| * δ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hW y) (abs_nonneg _)
          _ ≤ (fam.C_M + 2) * δ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (hrow h n e.1 e.2) hδ0.le
      have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      rwa [Real.sq_sqrt (frobNormSq_nonneg_def _), mul_pow, hδ2] at h3
    unfold auxEnergy
    calc _ ≤ (1 / 2 : ℝ) * ∑ _e : Fin 2 × TorusSite n, (fam.C_M + 2) ^ 2 * H⁻¹ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => ?_) (by norm_num)
          split_ifs
          · exact h1 e
          · positivity
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [hcard]; ring
  unfold kinEnergy
  have h8 : (1 / 8 : ℝ) * ∑ g : Fin 8, auxEnergy fam h n (terminalCutoff P H) (fun x => V (squareAct 0 g x)) ≤
      (fam.C_M + 2) ^ 2 * (n : ℝ) ^ 2 / H := by
    calc _ ≤ (1 / 8 : ℝ) * ∑ _g : Fin 8, (fam.C_M + 2) ^ 2 * (n : ℝ) ^ 2 / H :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => haux _ fun x => hsite _) (by norm_num)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ 4 * (n : ℝ) ^ 2 / H + (fam.C_M + 2) ^ 2 * (n : ℝ) ^ 2 / H := add_le_add hdir h8
    _ = _ := by ring

end PCMMassGap
