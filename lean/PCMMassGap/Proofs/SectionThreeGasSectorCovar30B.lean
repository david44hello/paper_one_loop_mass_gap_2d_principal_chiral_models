-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCovarPrec30B
public import PCMMassGap.Proofs.SectionThreeGasSectorCovarWin30B
public import PCMMassGap.Proofs.SectionThreeGasNums30B
import Mathlib

/-!
# Sector identity: the window covariance

`v1.tex` lines 1017-1042, `[SharpO4, (5.18)-(5.21)]`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

/-- A number that depends only on `L` and the operators, above which all window facts hold. -/
noncomputable def secrBig {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (r₀ η : ℝ) : ℝ :=
  max (1000 * (r₀ + 10 * L + 1)) (2 * (2 * opC fam ^ 2 + famKExpConst fam) / η)

/-- The window facts from the relations between the scales. -/
theorem secr_win_of_nums {M : PCMGroupRep} {σ : ℝ} {𝒟 : GasData M σ}
    {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {r₀ η : ℝ}
    (hN : 𝒟.Nums T K (max 1 (secrBig 𝒟.fam r₀ η)) 0)
    (hthr : SecrThr (holePrecLowerConst 𝒟.L / 2) (famKExpConst 𝒟.fam + Real.exp 1) (holeCTRate 𝒟.fam) secrSum r₀ η)
    (m : ℕ) [NeZero m] : 𝒟.SecWin m := by
  set A := max 1 (secrBig 𝒟.fam r₀ η) with hA
  have hA1 : 1 ≤ A := hN.one_le_A
  have hA0 : 0 < A := by linarith
  have hr₀ := hthr.1
  have hη := hthr.2.1
  have hL0 : (0 : ℝ) ≤ 𝒟.L := Nat.cast_nonneg _
  have hrange : r₀ + 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ) := by
    have h1 : 1000 * (r₀ + 10 * (𝒟.L : ℝ) + 1) ≤ (𝒟.R : ℝ) :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN.A_le_R)
    have h2 : (𝒟.R : ℝ) < 1000 * ((kernelRange 𝒟.R : ℝ) + 1) := by
      have : 𝒟.R < 1000 * (𝒟.R / 1000 + 1) := by omega
      exact_mod_cast this
    linarith
  have hC : 0 ≤ 2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam := by
    have hK : 0 ≤ famKExpConst 𝒟.fam := le_trans (sq_nonneg 𝒟.fam.C_M) (le_max_right _ _)
    positivity
  have htail : (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ η := by
    have h1 : 𝒟.t ≤ 1 := by
      have h2 := hN.small
      rw [pow_zero, one_mul] at h2
      exact (le_mul_of_one_le_left hN.t_pos.le hA1).trans h2
    have h3 : A * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤ 2 := by
      linarith [hN.tail, hN.t'_le]
    have h4 : 2 * (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) ≤ A * η := by
      have h5 : 2 * (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) / η ≤ A := (le_max_right _ _).trans (le_max_right _ _)
      rwa [div_le_iff₀ hη] at h5
    have h6 := mul_le_mul_of_nonneg_left h3 hC
    have h7 : A * ((2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L) ≤ A * η := by
      linarith
    exact le_of_mul_le_mul_left h7 hA0
  have h := fun Pt => 𝒟.secr_pattern m Pt hN.six_le hN.hist hN.prec (by linarith) hthr htail (by linarith)
  exact 𝒟.secr_win m (fun Pt => (h Pt).1) fun Pt => (h Pt).2

/-- The window covariance of one step satisfies `SecWin` at every period. -/
theorem sec_regime_win (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T)
    (K : O4Consts) (d0 σ : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∀ (m : ℕ) [NeZero m], 𝒟.SecWin m := by
  have h1 : ∀ (L : ℕ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L), ∃ r₀ η : ℝ, 6 ≤ L →
      SecrThr (holePrecLowerConst L / 2) (famKExpConst fam + Real.exp 1) (holeCTRate fam) secrSum r₀ η := by
    intro L fam
    by_cases hL : 6 ≤ L
    · obtain ⟨r₀, η, h⟩ := secr_thr fam hL
      exact ⟨r₀, η, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hL⟩
  choose r₀ η hthr using h1
  refine (gas_nums M hM T ch K d0 σ 0 fun L fam => secrBig fam (r₀ L fam) (η L fam)).mono fun 𝒟 hN m _ => ?_
  exact secr_win_of_nums hN (hthr 𝒟.L 𝒟.fam hN.six_le) m

end PCMMassGap
