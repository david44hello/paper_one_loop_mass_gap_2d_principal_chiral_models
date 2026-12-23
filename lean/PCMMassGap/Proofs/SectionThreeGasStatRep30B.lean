-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasStatLin30B
public import PCMMassGap.Proofs.SectionThreeGasOldResp30B
import Mathlib

/-!
# Section 3, the gas of one step: the rows at the prediction as one sum over ratios of output spins

`v1.tex` lines 1023-1050. For the empty pattern the row `D μ + F` is `∑ c_κ ⟨T, V_{s_κ} V_{r_κ}*⟩`.

* `StatFacts`: the relations between the scales that are used here. They hold in the regime (`stat_facts`).
* `stat_row_eq`: the representation. `stat_coef_sum`: size of the coefficients. `stat_coef_supp`: range.
* `stat_lin`: on differences of a scalar field of size `B` the sum is at most `t' B`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-- Index of the terms of a row at the prediction: the affine row itself, and the affine rows in the prediction. -/
abbrev StatIdx (m L : ℕ) : Type :=
  OldIdx m L ⊕ TorusSite (m * L) × (TorusSite (m * L) × GasData.Row m L) × OldIdx m L

/-- Decay rate of the cut kernels, in units of `R`. -/
noncomputable def statRate {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  fam.m_op / L / 1000

/-- A number that depends on `L` and the operators only. -/
noncomputable def statA {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  4 * (opC fam + 1) + GasData.spinMeanC fam + 100 * L + 100 +
    2 * Real.exp (fam.m_op / L) * ((opC fam * fam.C0 + 2 * opC fam ^ 2) +
      (opC fam + opC fam * opC fam) * (1 + (opC fam + 1)))

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ)

/-- The relations between the scales that the rows at the prediction need. -/
structure StatFacts (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : O4Consts) (A : ℝ) : Prop where
  nums : 𝒟.Nums T K A 6
  one_le : statA 𝒟.fam ≤ A
  rate : A * (𝒟.R : ℝ) ^ 6 * Real.exp (-(statRate 𝒟.fam * 𝒟.R)) ≤ 𝒟.t'
  resp : ∀ (m : ℕ) [NeZero m], 𝒟.Period m → ∀ (w : TorusSite m → ℝ) (B : ℝ), (∀ Y, |w Y| ≤ B) →
    ∀ x : TorusSite (m * 𝒟.L), |w (blockOfFine m 𝒟.L x) + 𝒟.oldResp m w x -
      ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y| ≤ ((𝒟.R : ℝ) ^ 1)⁻¹ * 𝒟.t' * B

end GasData

/-- The relations hold in the regime. `N` is a number that depends on the group only. -/
theorem stat_facts (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ch : LieChart M T) (K : O4Consts) (d0 σ N : ℝ) :
    GasRegime M hM T ch K d0 σ fun 𝒟 => ∃ A : ℝ, N ≤ A ∧ 𝒟.StatFacts T K A := by
  refine ((old_facts M hM T ch K d0 σ 6 (fun _ fam => |statA fam| + |N|) (fun _ fam => statRate fam)
    (fun L fam hL => ?_) fun _ => 0).and (old_lin_resp M hM T ch K d0 σ 1)).mono ?_
  · have h1 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    exact div_pos (div_pos fam.hm_op h1) (by norm_num)
  · rintro 𝒟 ⟨h1, h2⟩
    have h3 := le_max_right 1 (|statA 𝒟.fam| + |N|)
    have h4 := abs_nonneg (statA 𝒟.fam)
    have h5 := abs_nonneg N
    exact ⟨_, by linarith [le_abs_self N],
      { nums := h1.nums, one_le := by linarith [le_abs_self (statA 𝒟.fam)], rate := h1.rate, resp := h2 }⟩

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-! ### 1. The representation -/

/-- Coefficients of a row at the prediction. -/
noncomputable def statCoef (i : Row m 𝒟.L) : StatIdx m 𝒟.L → ℝ
  | .inl k => 𝒟.oldCoef m i k
  | .inr (x, p, k) => 𝒟.rowMat m i x * (𝒟.meanCoef m ∅ x p * 𝒟.oldCoef m p.2 k)

/-- First output site of a term. -/
noncomputable def statSrc (i : Row m 𝒟.L) : StatIdx m 𝒟.L → TorusSite m
  | .inl k => 𝒟.oldSite m i k
  | .inr (_, p, k) => 𝒟.oldSite m p.2 k

/-- Second output site of a term. -/
def statRef (i : Row m 𝒟.L) : StatIdx m 𝒟.L → TorusSite m
  | .inl _ => refRow i
  | .inr (_, p, _) => refRow p.2

lemma stat_sum_split (i : Row m 𝒟.L) (φ : StatIdx m 𝒟.L → ℝ) : ∑ κ, 𝒟.statCoef m i κ * φ κ =
    (∑ k, 𝒟.oldCoef m i k * φ (.inl k)) +
      ∑ x, 𝒟.rowMat m i x * ∑ p, 𝒟.meanCoef m ∅ x p * ∑ k, 𝒟.oldCoef m p.2 k * φ (.inr (x, p, k)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => ?_)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [statCoef]; ring

/-- **The rows at the prediction of the empty pattern**, explicitly. -/
lemma stat_row_eq (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L)) (i : Row m 𝒟.L) (a : Fin M.dim) :
    𝒟.statRow m ∅ V u i a =
      ∑ κ, 𝒟.statCoef m i κ * ratioVec 𝒟.T (V (𝒟.statSrc m i κ)) (V (𝒟.statRef m i κ)) a := by
  have hsel : ∀ i : Row m 𝒟.L, 𝒟.selRow m ∅ i := fun i s hs => absurd hs (Finset.notMem_empty s)
  have hhole : ∀ i a, 𝒟.linRow m (𝒟.holeAngle m ∅ V u) i a = 0 := fun i a => by
    rw [spin_linRow_eq]
    refine Finset.sum_eq_zero fun x _ => ?_
    unfold holeAngle
    rw [hole_empty, ite_eq_right (Finset.notMem_empty x), mul_zero]
  unfold statRow
  rw [ite_eq_left (hsel i), hhole, add_zero, stat_sum_split, (𝒟.old_row_rep m i).1 V a, spin_linRow_eq]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => congrArg _ ?_)
  rw [mean_eq, Finset.sum_filter_of_ne (p := fun p => 𝒟.meanCoef m ∅ x p ≠ 0) fun p _ h h0 =>
    h (by rw [h0, zero_mul])]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ite_eq_left (hsel p.2), hhole, add_zero, (𝒟.old_row_rep m p.2).1 V a]
  rfl

/-! ### 2. Size and range of the coefficients -/

/-- Coarse range of a row at the prediction. -/
noncomputable def statRange (𝒟 : GasData M σ) : ℕ := 5 * (kernelRange 𝒟.R / 𝒟.L) + 9

variable {𝒟} {m} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {K : O4Consts} {A : ℝ}

lemma stat_rowMat_block (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {y : TorusSite (m * 𝒟.L)} (h2 : 𝒟.rowMat m i y ≠ 0) :
    torusSiteDist m (blockOfFine m 𝒟.L y) (refRow i) ≤ kernelRange 𝒟.R / 𝒟.L + 2 := by
  obtain f | o := i
  · have h6 := 𝒟.rowMat_fine m (f := f) (y := y)
    split_ifs at h6 with h7
    · have h8 := spin_block_dist_div (m := m) (L := 𝒟.L) y (fineTurn m 𝒟.L f.1 f.2.2)
      exact h8.trans (Nat.add_le_add_right (Nat.div_le_div_right h7) 2)
    · exact absurd (abs_nonpos_iff.mp h6) h2
  · have h6 : |torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y| ≠ 0 := fun h0 => h2 (by
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y) = 0
      rw [abs_eq_zero.mp h0]; ring)
    have h7 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) y
    split_ifs at h7 with h8
    · change torusSiteDist m (blockOfFine m 𝒟.L y) (coarseTurn m o.1 o.2) ≤ _
      rw [h8, torusSiteDist_self]; exact Nat.zero_le _
    · exact absurd (le_antisymm h7 (abs_nonneg _)) h6

/-- All output sites of a row at the prediction are close to its reference block. -/
lemma stat_coef_supp (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {κ : StatIdx m 𝒟.L} (h : 𝒟.statCoef m i κ ≠ 0) :
    torusSiteDist m (𝒟.statSrc m i κ) (refRow i) ≤ 𝒟.statRange ∧
      torusSiteDist m (𝒟.statRef m i κ) (refRow i) ≤ 𝒟.statRange := by
  unfold statRange
  rcases κ with k | ⟨x, p, k⟩
  · have h1 := (𝒟.old_row_rep m i).2.2.2 k h
    refine ⟨h1.trans (by omega), ?_⟩
    change torusSiteDist m (refRow i) (refRow i) ≤ _
    rw [torusSiteDist_self]; exact Nat.zero_le _
  · have h1 : 𝒟.rowMat m i x ≠ 0 := left_ne_zero_of_mul h
    have h2 : 𝒟.meanCoef m ∅ x p ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul h)
    have h3 : 𝒟.oldCoef m p.2 k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul h)
    have h4 : 𝒟.winCov m ∅ x p.1 ≠ 0 := fun h0 => h2 (by unfold meanCoef; rw [h0]; ring)
    have h5 : 𝒟.rowMat m p.2 p.1 ≠ 0 := fun h0 => h2 (by unfold meanCoef; rw [h0]; ring)
    have e1 := stat_rowMat_block hL h1
    have e2 : torusSiteDist m (blockOfFine m 𝒟.L x) (blockOfFine m 𝒟.L p.1) ≤ kernelRange 𝒟.R / 𝒟.L + 2 := by
      have h6 := 𝒟.winCov_supp m h4
      rw [torusL1Dist_eq_cast] at h6
      have h7 : torusSiteDist (m * 𝒟.L) x p.1 ≤ kernelRange 𝒟.R := by exact_mod_cast h6
      exact (spin_block_dist_div _ _).trans (Nat.add_le_add_right (Nat.div_le_div_right h7) 2)
    have e3 := stat_rowMat_block hL h5
    have e4 := (𝒟.old_row_rep m p.2).2.2.2 k h3
    have hsrc : 𝒟.statSrc m i (.inr (x, p, k)) = 𝒟.oldSite m p.2 k := rfl
    have href : 𝒟.statRef m i (.inr (x, p, k)) = refRow p.2 := rfl
    have t1 := torusSiteDist_triangle m (refRow p.2) (blockOfFine m 𝒟.L p.1) (refRow i)
    have t2 := torusSiteDist_triangle m (blockOfFine m 𝒟.L p.1) (blockOfFine m 𝒟.L x) (refRow i)
    have t3 := torusSiteDist_triangle m (𝒟.oldSite m p.2 k) (refRow p.2) (refRow i)
    rw [torusSiteDist_symm m (refRow p.2) (blockOfFine m 𝒟.L p.1)] at t1
    rw [torusSiteDist_symm m (blockOfFine m 𝒟.L p.1) (blockOfFine m 𝒟.L x)] at t2
    rw [hsrc, href]
    exact ⟨by omega, by omega⟩

/-! ### 3. The linear part -/

lemma StatFacts.R_one (hF : 𝒟.StatFacts T K A) : (1 : ℝ) ≤ 𝒟.R := hF.nums.one_le_A.trans hF.nums.A_le_R

lemma stat_A_parts {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (hL : 6 ≤ L) :
    4 * (opC fam + 1) ≤ statA fam ∧ spinMeanC fam ≤ statA fam ∧ 100 * (L : ℝ) + 100 ≤ statA fam ∧
    2 * Real.exp (fam.m_op / L) * ((opC fam * fam.C0 + 2 * opC fam ^ 2) +
      (opC fam + opC fam * opC fam) * (1 + (opC fam + 1))) ≤ statA fam := by
  have h1 := (opC_pos fam).le
  have h2 := fam.hC0
  have h3 : 0 ≤ spinMeanC fam := by
    have hc : 0 < (holePrecLowerConst L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hL))
    unfold spinMeanC; positivity
  have h4 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have h5 : 0 ≤ 2 * Real.exp (fam.m_op / L) * ((opC fam * fam.C0 + 2 * opC fam ^ 2) +
      (opC fam + opC fam * opC fam) * (1 + (opC fam + 1))) := by positivity
  unfold statA
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Total size of the coefficients. -/
lemma stat_coef_sum (hF : 𝒟.StatFacts T K A) (i : Row m 𝒟.L) : ∑ κ, |𝒟.statCoef m i κ| ≤ 𝒟.R ^ 8 := by
  have hL := hF.nums.six_le
  have hR := hF.R_one
  obtain ⟨p1, p2, -, -⟩ := stat_A_parts 𝒟.fam hL
  have hAR := hF.one_le.trans hF.nums.A_le_R
  have hC := (opC_pos 𝒟.fam).le
  have hop : opC 𝒟.fam + 1 ≤ 𝒟.R / 4 := by linarith
  have hCop0 : 0 ≤ 𝒟.Cop := zero_le_one.trans 𝒟.one_le_Cop
  have hCop : 𝒟.Cop ≤ 𝒟.R ^ 2 / 16 := by unfold Cop; nlinarith
  have h1 : ∀ x p k, |𝒟.statCoef m i (.inr (x, p, k))| =
      |𝒟.rowMat m i x| * (|𝒟.meanCoef m ∅ x p| * |𝒟.oldCoef m p.2 k|) := fun x p k => by
    simp only [statCoef, abs_mul]
  have h2 : ∀ x, ∑ p, |𝒟.meanCoef m ∅ x p| * ∑ k, |𝒟.oldCoef m p.2 k| ≤ 𝒟.R ^ 5 * 𝒟.Cop := fun x => by
    refine (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (𝒟.old_row_rep m p.2).2.1 (abs_nonneg _)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (spin_coef_total hF.nums (p2.trans hF.one_le) m ∅ x) hCop0
  have h3 : ∑ κ, |𝒟.statCoef m i κ| ≤ 𝒟.Cop + (opC 𝒟.fam + 1) * (𝒟.R ^ 5 * 𝒟.Cop) := by
    rw [Fintype.sum_sum_type]
    refine add_le_add (𝒟.old_row_rep m i).2.1 ?_
    rw [Fintype.sum_prod_type]
    calc _ = ∑ x, |𝒟.rowMat m i x| * ∑ p, |𝒟.meanCoef m ∅ x p| * ∑ k, |𝒟.oldCoef m p.2 k| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => h1 x p k
      _ ≤ ∑ x, |𝒟.rowMat m i x| * (𝒟.R ^ 5 * 𝒟.Cop) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h2 x) (abs_nonneg _)
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (𝒟.spin_rowMat_row m hL i) (by positivity)
  refine h3.trans ?_
  have h4 : (𝒟.R : ℝ) ^ 2 ≤ 𝒟.R ^ 8 := pow_le_pow_right₀ hR (by norm_num)
  calc 𝒟.Cop + (opC 𝒟.fam + 1) * ((𝒟.R : ℝ) ^ 5 * 𝒟.Cop)
      ≤ (𝒟.R : ℝ) ^ 2 / 16 + (𝒟.R : ℝ) / 4 * ((𝒟.R : ℝ) ^ 5 * ((𝒟.R : ℝ) ^ 2 / 16)) := by gcongr
    _ = (𝒟.R : ℝ) ^ 2 / 16 + (𝒟.R : ℝ) ^ 8 / 64 := by ring
    _ ≤ (𝒟.R : ℝ) ^ 8 := by linarith [pow_nonneg (zero_le_one.trans hR) 8]

lemma stat_tail_le (hF : 𝒟.StatFacts T K A) : cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤
    Real.exp (𝒟.fam.m_op / 𝒟.L) * Real.exp (-(statRate 𝒟.fam * 𝒟.R)) := by
  have hL : (0 : ℝ) < 𝒟.L := by exact_mod_cast (by have := hF.nums.six_le; omega : 0 < 𝒟.L)
  have hμ : 0 < 𝒟.fam.m_op / 𝒟.L := div_pos 𝒟.fam.hm_op hL
  have h1 : (𝒟.R : ℝ) ≤ 1000 * ((kernelRange 𝒟.R : ℝ) + 1) := by
    have h2 : 𝒟.R ≤ 1000 * (kernelRange 𝒟.R + 1) := by unfold kernelRange; omega
    exact_mod_cast h2
  unfold cutTail statRate
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h3 := mul_le_mul_of_nonneg_left h1 hμ.le
  have h4 : 𝒟.fam.m_op * ((kernelRange 𝒟.R : ℝ) / 𝒟.L) = 𝒟.fam.m_op / 𝒟.L * kernelRange 𝒟.R := by ring
  rw [h4]
  linarith

/-- **The linear part of a row at the prediction is of size `t' B`** for a field of size `B`. -/
lemma stat_lin (hF : 𝒟.StatFacts T K A) (hm : 𝒟.Period m) (i : Row m 𝒟.L) (w : TorusSite m → ℝ) (B : ℝ)
    (hw : ∀ Y, |w Y| ≤ B) :
    |∑ κ, 𝒟.statCoef m i κ * (w (𝒟.statSrc m i κ) - w (𝒟.statRef m i κ))| ≤ 𝒟.t' * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw 0)
  have hL := hF.nums.six_le
  have hR := hF.R_one
  have hR0 : (0 : ℝ) < 𝒟.R := by linarith
  obtain ⟨p1, p2, -, p4⟩ := stat_A_parts 𝒟.fam hL
  have hAR := hF.one_le.trans hF.nums.A_le_R
  have hC := (opC_pos 𝒟.fam).le
  have hC0 := 𝒟.fam.hC0
  have ht' := hF.nums.t'_pos
  have hCop0 : 0 ≤ 𝒟.Cop := zero_le_one.trans 𝒟.one_le_Cop
  set τ := cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L with hτ
  have hτ0 : 0 ≤ τ := (cutTail_pos _ _ _).le
  have hrow := 𝒟.spin_rowMat_row m hL i
  -- the first output sites
  have e1 : ∑ κ, 𝒟.statCoef m i κ * w (𝒟.statSrc m i κ) =
      ((∑ k, 𝒟.oldCoef m i k * w (𝒟.oldSite m i k)) - (∑ x, 𝒟.rowMat m i x * w (blockOfFine m 𝒟.L x)) +
        ∑ x, 𝒟.rowMat m i x * ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y) +
      ∑ x, 𝒟.rowMat m i x * (w (blockOfFine m 𝒟.L x) + 𝒟.oldResp m w x -
        ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y) := by
    rw [𝒟.stat_sum_split m i fun κ => w (𝒟.statSrc m i κ)]
    have h1 : ∀ x, ∑ p, 𝒟.meanCoef m ∅ x p * ∑ k, 𝒟.oldCoef m p.2 k * w (𝒟.statSrc m i (.inr (x, p, k))) =
        𝒟.oldResp m w x := fun x => rfl
    simp only [h1, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (∑ k, 𝒟.oldCoef m i k * w (𝒟.oldSite m i k)) + _ = _
    ring
  have b1 := 𝒟.stat_row_P m hL hF.nums.hist hw i
  have b2 := stat_abs_sum (a := fun x => 𝒟.rowMat m i x) (f := fun x => w (blockOfFine m 𝒟.L x) + 𝒟.oldResp m w x -
    ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y) hrow (by positivity : 0 ≤ ((𝒟.R : ℝ) ^ 1)⁻¹ * 𝒟.t' * B)
    fun x _ => hF.resp m hm w B hw x
  -- the second output sites
  have hold : ∀ (i : Row m 𝒟.L) (Y : TorusSite m), |∑ k, 𝒟.oldCoef m i k * w Y| ≤ 𝒟.Cop * τ * B := fun i Y => by
    rw [← Finset.sum_mul, abs_mul]
    exact mul_le_mul (𝒟.old_row_rep m i).2.2.1 (hw Y) (abs_nonneg _) (mul_nonneg hCop0 hτ0)
  have b3 : |∑ κ, 𝒟.statCoef m i κ * w (𝒟.statRef m i κ)| ≤
      𝒟.Cop * τ * B + (opC 𝒟.fam + 1) * (𝒟.R ^ 5 * (𝒟.Cop * τ * B)) := by
    rw [𝒟.stat_sum_split m i fun κ => w (𝒟.statRef m i κ)]
    refine (abs_add_le _ _).trans (add_le_add (hold i (refRow i)) ?_)
    refine stat_abs_sum hrow (by positivity) fun x _ => ?_
    exact stat_abs_sum (spin_coef_total hF.nums (p2.trans hF.one_le) m ∅ x) (by positivity)
      fun p _ => hold p.2 (refRow p.2)
  have hsplit : ∑ κ, 𝒟.statCoef m i κ * (w (𝒟.statSrc m i κ) - w (𝒟.statRef m i κ)) =
      ∑ κ, 𝒟.statCoef m i κ * w (𝒟.statSrc m i κ) - ∑ κ, 𝒟.statCoef m i κ * w (𝒟.statRef m i κ) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, e1]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  -- the numbers
  have n1 : (opC 𝒟.fam + 1) * (((𝒟.R : ℝ) ^ 1)⁻¹ * 𝒟.t' * B) ≤ 𝒟.t' * B / 4 := by
    have h1 : (opC 𝒟.fam + 1) * ((𝒟.R : ℝ) ^ 1)⁻¹ ≤ 1 / 4 := by
      rw [pow_one, ← div_eq_mul_inv, div_le_iff₀ hR0]; linarith
    calc _ = (opC 𝒟.fam + 1) * ((𝒟.R : ℝ) ^ 1)⁻¹ * (𝒟.t' * B) := by ring
      _ ≤ 1 / 4 * (𝒟.t' * B) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have n2 : (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1) * 𝒟.R ^ 5)) * τ ≤ 𝒟.t' / 2 := by
    have hE := 𝒟.stat_err_nonneg
    have hR5 : (1 : ℝ) ≤ 𝒟.R ^ 5 := one_le_pow₀ hR
    have h1 : 𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1) * 𝒟.R ^ 5) ≤
        (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1))) * 𝒟.R ^ 6 := by
      have h2 : (𝒟.R : ℝ) ^ 5 ≤ 𝒟.R ^ 6 := pow_le_pow_right₀ hR (by norm_num)
      have h3 : (1 : ℝ) ≤ 𝒟.R ^ 6 := one_le_pow₀ hR
      calc 𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1) * 𝒟.R ^ 5)
          ≤ 𝒟.statErr * 𝒟.R ^ 6 + 𝒟.Cop * (1 * 𝒟.R ^ 6 + (opC 𝒟.fam + 1) * 𝒟.R ^ 6) := by
            gcongr
            · exact le_mul_of_one_le_right hE h3
            · rwa [one_mul]
        _ = _ := by ring
    calc _ ≤ (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1))) * 𝒟.R ^ 6 *
          (Real.exp (𝒟.fam.m_op / 𝒟.L) * Real.exp (-(statRate 𝒟.fam * 𝒟.R))) :=
          mul_le_mul h1 (stat_tail_le hF) hτ0 (by positivity)
      _ = (2 * Real.exp (𝒟.fam.m_op / 𝒟.L) * (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1)))) * 𝒟.R ^ 6 *
          Real.exp (-(statRate 𝒟.fam * 𝒟.R)) / 2 := by ring
      _ ≤ A * 𝒟.R ^ 6 * Real.exp (-(statRate 𝒟.fam * 𝒟.R)) / 2 := by
          have h4 : 2 * Real.exp (𝒟.fam.m_op / 𝒟.L) * (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1))) ≤ A :=
            p4.trans hF.one_le
          gcongr
      _ ≤ _ := by linarith [hF.rate]
  have n3 := mul_le_mul_of_nonneg_right n2 hB
  have h5 : 0 ≤ 𝒟.t' * B := by positivity
  calc _ = (𝒟.statErr + 𝒟.Cop * (1 + (opC 𝒟.fam + 1) * 𝒟.R ^ 5)) * τ * B +
        (opC 𝒟.fam + 1) * (((𝒟.R : ℝ) ^ 1)⁻¹ * 𝒟.t' * B) := by ring
    _ ≤ 𝒟.t' / 2 * B + 𝒟.t' * B / 4 := add_le_add n3 n1
    _ ≤ _ := by linarith

end GasData

end PCMMassGap
