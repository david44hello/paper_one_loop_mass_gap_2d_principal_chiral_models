-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactId30B
public import PCMMassGap.Proofs.SectionThreeGasExactMeasVal30B
public import PCMMassGap.Proofs.SectionThreeGasExactLaw30B
public import PCMMassGap.Proofs.SectionThreeGasNums30B
import Mathlib

/-!
# Section 3, the gas of one step: the regime of the exact statements

`exa_Reg` collects the facts on the data of one step that the exact statements use. They hold in the regime of the
gas statements (`exa_regime`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- Facts on the data of one step used by the exact statements. -/
structure exa_Reg {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) : Prop where
  sc : exa_Scales 𝒟
  inv : exa_Inv 𝒟
  wt : ∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p
  frame : IsLieFrame M 𝒟.T
  cls : InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S
  per : ∀ m, 𝒟.Period m → 64 * 𝒟.R ≤ m
  dyadic : ∀ m, 𝒟.Period m → ∃ p : ℕ, m = 2 ^ p
  period : ∀ m, 𝒟.Period m → LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L)
  psd : ∀ (m : ℕ) [NeZero m] (Pt : Finset (Seed m 𝒟.L)), (𝒟.winCov m Pt).PosSemidef
  proj : Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)
  chart : 4 * (𝒟.R * 𝒟.t) ^ 2 < 𝒟.chart.r₀ ^ 2
  R_le : 𝒟.R ≤ 2 * 𝒟.R'
  R'_le : 𝒟.R' ≤ 𝒟.R
  c0_pos : 0 < 𝒟.fam.c0

/-- A lower bound on `L` belongs to the regime. -/
lemma exa_regime_L (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) (N : ℕ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => N ≤ 𝒟.L :=
  ⟨1, 0, one_pos, fun _ _ _ _ _ _ _ => ⟨max 16 N, le_max_left _ _, fun _ _ _ hL _ _ _ _ _ =>
    ⟨0, 0, fun _ _ _ _ => ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => (le_max_right _ _).trans hL⟩⟩⟩⟩

/-- The parts of the regime that are read off from the class, the chart and the block spins. -/
lemma exa_regime_class (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => 𝒟.lists.IsInvariant 𝒟.T ∧
      (∀ (g : Fin 8) (p : Fin 𝒟.L × Fin 𝒟.L), 𝒟.spec.b_wt (vac_blk g p) = 𝒟.spec.b_wt p) ∧
      InClass 𝒟.T 𝒟.L 𝒟.Cadm 𝒟.P 𝒟.H 𝒟.S ∧ 64 ≤ 𝒟.Cadm ∧ (∃ k : ℕ, 𝒟.L = 2 ^ k) ∧
      (Measurable fun cfg : (Fin 𝒟.L × Fin 𝒟.L) → M.G => 𝒟.spec.proj (blockMatrixMean M 𝒟.spec cfg)) ∧
      𝒟.chart.r₀ = ch.r₀ ∧ 8 ≤ 𝒟.H' := by
  refine ⟨1, 0, one_pos, fun _ _ _ _ δ hδ hδ_le => ⟨16, le_rfl, fun L hL neL _ hdy _ _ _ _ =>
    ⟨64, 0, fun Cadm P hC _ => ⟨8, fun H' hH' h lists _ hinv b _ _ S hS N _ => ?_⟩⟩⟩⟩
  exact ⟨hinv, fun g p => vac_weight_blk L g p, hS, hC, hdy,
    smoothL5GroupObsSpec_proj_meas M hM L hL δ hδ
      (hδ_le.trans (by linarith [generalTubeMaxRadius_pos M hM])), rfl, hH'⟩

/-- Constants that depend on the group, the chart, `L` and the operators. -/
noncomputable def exa_A (M : PCMGroupRep) (r₀ : ℝ) (L : ℕ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  4000 * L + 1000 + 1000 * |if h : L = 0 then 0 else haveI : NeZero L := ⟨h⟩; exa_rangeMin fam| +
    4 * Real.sqrt M.repDim + 4 / r₀

/-- **The regime.** -/
theorem exa_regime (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) : GasRegime M hM T ch K d0 σ exa_Reg := by
  refine (((gas_nums M hM T ch K d0 σ 1 (exa_A M ch.r₀)).and (exa_regime_L M hM T ch K d0 σ 20000)).and
    (exa_regime_class M hM T ch K d0 σ)).mono ?_
  rintro 𝒟 ⟨⟨hN, hL⟩, hinv, hwt, hcls, hC, hdy, hproj, hr₀, hH'⟩
  have hrpos := ch.r₀_pos
  set A := max 1 (exa_A M ch.r₀ 𝒟.L 𝒟.fam) with hA
  have hAL : (exa_A M ch.r₀ 𝒟.L 𝒟.fam) ≤ A := le_max_right _ _
  have hL0 : 𝒟.L ≠ 0 := NeZero.ne _
  have hdef : exa_A M ch.r₀ 𝒟.L 𝒟.fam = 4000 * 𝒟.L + 1000 + 1000 * |exa_rangeMin 𝒟.fam| +
      4 * Real.sqrt M.repDim + 4 / ch.r₀ := by
    unfold exa_A; rw [dite_eq_right hL0]
  have h1 : (0 : ℝ) ≤ 1000 * |exa_rangeMin 𝒟.fam| := by positivity
  have h2 : (0 : ℝ) ≤ 4 * Real.sqrt M.repDim := by positivity
  have h3 : (0 : ℝ) ≤ 4 / ch.r₀ := by positivity
  have h4 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hAR := hN.A_le_R
  have hAR' := hN.A_le_R'
  have hRn : 4000 * 𝒟.L + 1000 ≤ 𝒟.R := by
    have : (4000 * 𝒟.L + 1000 : ℝ) ≤ 𝒟.R := by linarith
    exact_mod_cast this
  have hRn' : 4000 * 𝒟.L + 1000 ≤ 𝒟.R' := by
    have : (4000 * 𝒟.L + 1000 : ℝ) ≤ 𝒟.R' := by linarith
    exact_mod_cast this
  have hRR := hN.R_le
  have hkr : 1000 * kernelRange 𝒟.R ≤ 𝒟.R ∧ 𝒟.R < 1000 * (kernelRange 𝒟.R + 1) := by unfold kernelRange; omega
  have hmask : ∀ k : ℕ, 8 * kernelRange 𝒟.R ≤ 𝒟.L * k →
      4 * Real.sqrt (M.repDim : ℝ) ≤ 𝒟.t' * Real.exp ((k : ℝ) / maskLen 𝒟.fam) := by
    intro k hk
    have hm := 𝒟.fam.hm_op
    have hLpos : (0 : ℝ) < 𝒟.L := by exact_mod_cast Nat.pos_of_ne_zero hL0
    have h5 : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L = Real.exp (-(𝒟.fam.m_op * (kernelRange 𝒟.R / 𝒟.L))) := by
      unfold cutTail; congr 1; try ring
    have h6 := hN.tail
    rw [h5] at h6
    have h7 : (k : ℝ) / maskLen 𝒟.fam = 𝒟.fam.m_op * (k / 8) := by unfold maskLen; field_simp
    have h8 : (kernelRange 𝒟.R : ℝ) / 𝒟.L ≤ k / 8 := by
      rw [div_le_div_iff₀ hLpos (by norm_num)]
      have : (8 * kernelRange 𝒟.R : ℝ) ≤ 𝒟.L * k := by exact_mod_cast hk
      linarith
    rw [h7]
    calc 4 * Real.sqrt (M.repDim : ℝ) ≤ A := by linarith
      _ = A * Real.exp (-(𝒟.fam.m_op * (kernelRange 𝒟.R / 𝒟.L))) *
          Real.exp (𝒟.fam.m_op * (kernelRange 𝒟.R / 𝒟.L)) := by
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ 𝒟.t' * Real.exp (𝒟.fam.m_op * (k / 8)) := by
            refine mul_le_mul h6 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h8 hm.le)) (Real.exp_pos _).le hN.t'_pos.le
  have he : 60 * exa_e 𝒟 ≤ 𝒟.R' ∧ 𝒟.R' < 60 * (exa_e 𝒟 + 1) := by unfold exa_e; omega
  have hsc : exa_Scales 𝒟 :=
    { L_ge := hN.six_le
      range := by omega
      e_pos := by omega
      step := by
        have : 20000 * exa_e 𝒟 ≤ exa_e 𝒟 * 𝒟.L := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hL
        have h9 : 2 * 𝒟.L ≤ exa_e 𝒟 := by omega
        nlinarith
      maskC := fun k hk => by
        have h9 := hmask k (by
          have : 20000 * k ≤ 𝒟.L * k := Nat.mul_le_mul_right _ hL
          omega)
        have := Real.sqrt_nonneg (M.repDim : ℝ)
        linarith
      maskF := fun k hk => by
        have h9 := hmask k (by
          have : 20000 * k ≤ 𝒟.L * k := Nat.mul_le_mul_right _ hL
          omega)
        have h10 := mul_le_mul_of_nonneg_right hN.t'_le (Real.exp_pos ((k : ℝ) / maskLen 𝒟.fam)).le
        linarith
      t_pos := hN.t_pos
      t'_pos := hN.t'_pos }
  have hperiod : ∀ m, 𝒟.Period m → 64 * 𝒟.R ≤ m ∧ ∃ p : ℕ, m = 2 ^ p := by
    rintro m ⟨⟨p, -, hp⟩, hm⟩
    refine ⟨?_, p, hp⟩
    have h11 : (64 : ℝ) * 𝒟.R ≤ m := by
      refine le_trans ?_ hm
      exact mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)
    exact_mod_cast h11
  refine ⟨hsc, ⟨hinv, hcls.err_reg.bulk_local, hcls.err_reg.bulk_square, hcls.cov_reg.bulk_local,
    hcls.cov_reg.bulk_square⟩, hwt, by rw [hN.T_eq]; exact hT, hcls, fun m hm => (hperiod m hm).1,
    fun m hm => (hperiod m hm).2, fun m hm => ?_, fun m _ Pt => ?_, hproj, ?_, hRR, hN.R'_le, 𝒟.fam.hc0⟩
  · exact exa_level_step hm hdy hH' hN.six_le hC
  · refine 𝒟.exa_winCov_psd m hN.six_le hN.hist ?_ Pt
    have h12 : (𝒟.R : ℝ) < 1000 * ((kernelRange 𝒟.R : ℝ) + 1) := by exact_mod_cast hkr.2
    have := le_abs_self (exa_rangeMin 𝒟.fam)
    linarith
  · have h13 := hN.small
    rw [pow_one] at h13
    have h14 : 4 / ch.r₀ * (𝒟.R * 𝒟.t) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) hN.t_pos.le)) h13
      linarith
    rw [div_mul_eq_mul_div, div_le_one hrpos] at h14
    rw [hr₀]
    have h15 : 0 ≤ 𝒟.R * 𝒟.t := mul_nonneg (Nat.cast_nonneg _) hN.t_pos.le
    nlinarith
where
  /-- The fine period is admitted at the input level. -/
  exa_level_step {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ} {m : ℕ} (hm : 𝒟.Period m) (hdy : ∃ k : ℕ, 𝒟.L = 2 ^ k)
      (hH' : 8 ≤ 𝒟.H') (hL : 6 ≤ 𝒟.L) (hC : 64 ≤ 𝒟.Cadm) : LevelPeriod M 𝒟.L 𝒟.Cadm 𝒟.H (m * 𝒟.L) := by
    have hγ : 0 < blockGamma M 𝒟.L := by
      unfold blockGamma
      have h1 : 0 < Real.log 𝒟.L := Real.log_pos (by exact_mod_cast (by omega : 1 < 𝒟.L))
      have := M.cG_pos
      positivity
    obtain ⟨q, hq⟩ := hdy
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · rw [pow_zero] at hq; omega
      · exact h
    exact isAdmittedPeriodAt_step_transfer (C_adm := 𝒟.Cadm) (γ := blockGamma M 𝒟.L)
      (S := 𝒟.H' + blockGamma M 𝒟.L) (by linarith) hγ (by linarith) (by linarith) hL ⟨q, hq1, hq⟩ hm

end PCMMassGap
