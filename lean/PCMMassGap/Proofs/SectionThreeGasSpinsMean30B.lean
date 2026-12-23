-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasNums30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAff30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAlong30B
import Mathlib

/-!
# Section 3, the gas of one step: the predicted angles as short range sums of rows

The prediction at a site is a finite combination of rows. The coefficients are entries of the window covariance
times entries of the row matrix: they have finite range, and their absolute sum is at most a power of `R`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

/-- Norm of the rows as combinations of spins. -/
noncomputable def Cop : ℝ := opC 𝒟.fam + opC 𝒟.fam * opC 𝒟.fam

lemma one_le_Cop : 1 ≤ 𝒟.Cop := by
  have h := one_le_opC 𝒟.fam
  unfold Cop; nlinarith

/-- Block to which a row is referred. -/
def refRow {m L : ℕ} : Row m L → TorusSite m
  | .inl f => blockOfFine m L (fineTurn m L f.1 f.2.2)
  | .inr o => coarseTurn m o.1 o.2

lemma block_rowCell {i : Row m 𝒟.L} {x : TorusSite (m * 𝒟.L)} (hx : x ∈ rowCell i) :
    blockOfFine m 𝒟.L x = refRow i := by
  rcases i with f | o
  · rw [rowCell, Finset.mem_singleton] at hx; rw [hx]; rfl
  · rw [rowCell, blockSites, Finset.mem_filter] at hx; exact hx.2

lemma exists_rowCell (i : Row m 𝒟.L) : ∃ x, x ∈ rowCell i := by
  rcases i with f | o
  · exact ⟨_, Finset.mem_singleton_self _⟩
  · exact ⟨blockCorner m 𝒟.L (coarseTurn m o.1 o.2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, PCMMassGap.blockOf_corner (m := m) (L := 𝒟.L) _⟩⟩

lemma _root_.PCMMassGap.ShortRow.mono {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {m : ℕ}
    {w : TorusConfig M m → Fin M.dim → ℝ} {C ε C' ε' : ℝ} {k₀ : ℕ} {Y₀ : TorusSite m}
    (h : ShortRow T m w C ε k₀ Y₀) (hC : C ≤ C') (hε : ε ≤ ε') : ShortRow T m w C' ε' k₀ Y₀ := by
  obtain ⟨ι, i, c, s, h1, h2, h3, h4⟩ := h
  exact ⟨ι, i, c, s, h1, h2.trans hC, h3.trans hε, h4⟩

lemma affRow_short (i : Row m 𝒟.L) :
    ShortRow 𝒟.T m (fun V => 𝒟.affRow m V i) 𝒟.Cop (𝒟.Cop * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R) 𝒟.L)
      (2 * (kernelRange 𝒟.R / 𝒟.L) + 3) (refRow i) := by
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := fun d => Iff.rfl
  rcases i with f | o
  · exact 𝒟.model.affF_short m hcut f
  · have h1 : opC 𝒟.fam * opC 𝒟.fam ≤ 𝒟.Cop := le_add_of_nonneg_left (opC_pos _).le
    exact (𝒟.model.affO_short m hcut o).mono h1 (mul_le_mul_of_nonneg_right h1 (cutTail_pos _ _ _).le)

/-! ### Entries of the row matrix -/

lemma turn_inj (n : ℕ) [NeZero n] (κ : ZMod n) (g : Fin 8) : Function.Injective (squareAct κ g) := fun x y h => by
  have h1 := torusSiteDist_squareAct κ g x y
  rw [h, torusSiteDist_self] at h1
  have h2 := h1.symm
  unfold torusSiteDist at h2
  exact Prod.ext (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_right h2))
    (zmodDist_eq_zero (Nat.eq_zero_of_add_eq_zero_left h2))

lemma rowMat_fine {f : FineRow m 𝒟.L} {y : TorusSite (m * 𝒟.L)} :
    |𝒟.rowMat m (.inl f) y| ≤ if torusSiteDist (m * 𝒟.L) y (fineTurn m 𝒟.L f.1 f.2.2) ≤ kernelRange 𝒟.R then
      opC 𝒟.fam else 0 := by
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := fun d => Iff.rfl
  have hdef : 𝒟.rowMat m (.inl f) y = StepModel.rowWeight *
      ∑ y' : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y' = y then 𝒟.model.kerX m f.2 y' else 0 := rfl
  rw [hdef]
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg StepModel.rowWeight_pos.le]
    refine (mul_le_of_le_one_left (abs_nonneg _) StepModel.rowWeight_le_one).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y' _ => ?_).trans (𝒟.model.kerX_row m f.2))
    split_ifs
    · exact le_rfl
    · rw [abs_zero]; exact abs_nonneg _
  · rw [Finset.sum_eq_zero fun y' _ => ?_, mul_zero, abs_zero]
    split_ifs with h1
    · by_contra h2
      have h3 := 𝒟.model.kerX_supp m hcut h2
      rw [torusL1Dist_eq_cast] at h3
      refine h ?_
      rw [← h1, torusSiteDist_symm]
      unfold fineTurn
      rw [torusSiteDist_squareAct]
      exact_mod_cast h3
    · rfl

lemma torusQ_le_one (hL : 6 ≤ 𝒟.L) (Y : TorusSite m) (x : TorusSite (m * 𝒟.L)) :
    |torusQ smoothL5Profile1D 𝒟.L m Y x| ≤ if Y = blockOfFine m 𝒟.L x then 1 else 0 := by
  rw [torusQ_eq_sum hL]
  split_ifs with h
  · refine le_trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      (smoothL5BumpWeight_sum 𝒟.L hL).le
    have h1 := smoothL5BumpWeight_nonneg 𝒟.L hL p
    split_ifs
    · rw [mul_one, abs_of_nonneg h1]
    · rw [mul_zero, abs_zero]; exact h1
  · rw [Finset.sum_eq_zero fun p _ => ?_, abs_zero]
    split_ifs with h1
    · exact absurd (by rw [← h1, PCMMassGap.blockOf_blockPt]) h
    · rw [mul_zero]

lemma rowMat_sum (hL : 6 ≤ 𝒟.L) (y : TorusSite (m * 𝒟.L)) :
    ∑ i, |𝒟.rowMat m i y| ≤ 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8 := by
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ g : Fin 8, ∑ e : Fin 4 × TorusSite (m * 𝒟.L), |𝒟.rowMat m (.inl (g, e)) y| ≤
        4 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam := fun g => by
      rw [Fintype.sum_prod_type]
      have h2 : ∀ j : Fin 4, ∑ z : TorusSite (m * 𝒟.L), |𝒟.rowMat m (.inl (g, (j, z))) y| ≤
          (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam := fun j => by
        refine (Finset.sum_le_sum fun z _ => 𝒟.rowMat_fine m).trans ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (opC_pos _).le
        have h3 := (Finset.card_le_card_of_injOn (fineTurn m 𝒟.L g)
          (s := Finset.univ.filter fun z => torusSiteDist (m * 𝒟.L) y (fineTurn m 𝒟.L g z) ≤ kernelRange 𝒟.R)
          (t := Finset.univ.filter fun z => torusSiteDist (m * 𝒟.L) y z ≤ kernelRange 𝒟.R)
          (fun z hz => by simpa using hz) ((turn_inj _ _ g).injOn)).trans
          (torusSiteDist_ball_card_le (m * 𝒟.L) y (kernelRange 𝒟.R))
        exact_mod_cast h3
      refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    refine (Finset.sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  · rw [Fintype.sum_prod_type]
    have h1 : ∀ g : Fin 8, ∑ Y : TorusSite m, |𝒟.rowMat m (.inr (g, Y)) y| ≤ 1 := fun g => by
      have h2 : ∀ Y : TorusSite m, |𝒟.rowMat m (.inr (g, Y)) y| ≤
          if coarseTurn m g Y = blockOfFine m 𝒟.L y then 1 else 0 := fun Y => by
        unfold rowMat
        rw [abs_neg, abs_mul, abs_of_nonneg StepModel.rowWeight_pos.le]
        exact (mul_le_of_le_one_left (abs_nonneg _) StepModel.rowWeight_le_one).trans (𝒟.torusQ_le_one m hL _ y)
      refine (Finset.sum_le_sum fun Y _ => h2 Y).trans ?_
      rw [Finset.sum_boole]
      have h3 : (Finset.univ.filter fun Y => coarseTurn m g Y = blockOfFine m 𝒟.L y).card ≤ 1 :=
        Finset.card_le_one.mpr fun a ha b hb => turn_inj m 0 g
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      exact_mod_cast h3
    refine (Finset.sum_le_sum fun g _ => h1 g).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-! ### The prediction as a sum over rows -/

/-- Coefficient of a row in the prediction at `x`. -/
noncomputable def meanCoef (Pt : Finset (Seed m 𝒟.L)) (x : TorusSite (m * 𝒟.L))
    (p : TorusSite (m * 𝒟.L) × Row m 𝒟.L) : ℝ := -(𝒟.winCov m Pt x p.1 * 𝒟.rowMat m p.2 p.1)

lemma mean_eq (Pt : Finset (Seed m 𝒟.L)) (V : TorusConfig M m) (u : TorusConfig M (m * 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) (a : Fin M.dim) :
    𝒟.mean m Pt V u x a = ∑ p ∈ Finset.univ.filter (fun p => 𝒟.meanCoef m Pt x p ≠ 0), 𝒟.meanCoef m Pt x p *
      if 𝒟.selRow m Pt p.2 then 𝒟.affRow m V p.2 a + 𝒟.linRow m (𝒟.holeAngle m Pt V u) p.2 a else 0 := by
  rw [Finset.sum_filter_of_ne (p := fun p => 𝒟.meanCoef m Pt x p ≠ 0) fun p _ h h0 => h (by rw [h0, zero_mul]),
    Fintype.sum_prod_type]
  unfold mean gradRow meanCoef
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma spin_rowMat_supp (hL : 6 ≤ 𝒟.L) {i : Row m 𝒟.L} {y : TorusSite (m * 𝒟.L)} (h2 : 𝒟.rowMat m i y ≠ 0) :
    torusSiteDist m (blockOfFine m 𝒟.L y) (refRow i) ≤ kernelRange 𝒟.R := by
  obtain f | o := i
  · have h6 := 𝒟.rowMat_fine m (f := f) (y := y)
    split_ifs at h6 with h7
    · exact spin_block_dist _ _ _ h7
    · exact absurd (abs_nonpos_iff.mp h6) h2
  · have h6 : |torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y| ≠ 0 := fun h0 => h2 (by
      change -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) y) = 0
      rw [abs_eq_zero.mp h0]; ring)
    have h7 := 𝒟.torusQ_le_one m hL (coarseTurn m o.1 o.2) y
    split_ifs at h7 with h8
    · change torusSiteDist m (blockOfFine m 𝒟.L y) (coarseTurn m o.1 o.2) ≤ _
      rw [h8, torusSiteDist_self]; exact Nat.zero_le _
    · exact absurd (le_antisymm h7 (abs_nonneg _)) h6

lemma meanCoef_supp {Pt : Finset (Seed m 𝒟.L)} {x : TorusSite (m * 𝒟.L)} {p : TorusSite (m * 𝒟.L) × Row m 𝒟.L}
    (hL : 6 ≤ 𝒟.L) (h : 𝒟.meanCoef m Pt x p ≠ 0) :
    torusSiteDist m (blockOfFine m 𝒟.L x) (refRow p.2) ≤ 2 * kernelRange 𝒟.R := by
  have h1 : 𝒟.winCov m Pt x p.1 ≠ 0 := fun h0 => h (by unfold meanCoef; rw [h0]; ring)
  have h2 : 𝒟.rowMat m p.2 p.1 ≠ 0 := fun h0 => h (by unfold meanCoef; rw [h0]; ring)
  have h3 := 𝒟.winCov_supp m h1
  rw [torusL1Dist_eq_cast] at h3
  have h4 := spin_block_dist (m := m) (L := 𝒟.L) (kernelRange 𝒟.R) x p.1 (by exact_mod_cast h3)
  have h5 := 𝒟.spin_rowMat_supp m hL h2
  exact (torusSiteDist_triangle m _ (blockOfFine m 𝒟.L p.1) _).trans (by omega)

/-- Total size of the coefficients of a prediction. -/
lemma spin_meanCoef_sum (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    (hR : cutPrecErr 𝒟.fam 𝒟.R ≤ holePrecLowerConst 𝒟.L / 2) (Pt : Finset (Seed m 𝒟.L))
    (x : TorusSite (m * 𝒟.L)) : ∑ p, |𝒟.meanCoef m Pt x p| ≤ (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 *
      ((holePrecLowerConst 𝒟.L / 2)⁻¹ * (32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8)) := by
  have hc : 0 < (holePrecLowerConst 𝒟.L / 2)⁻¹ := inv_pos.mpr (half_pos (holePrecLowerConst_pos hL))
  set Q := 32 * (2 * (kernelRange 𝒟.R : ℝ) + 1) ^ 2 * opC 𝒟.fam + 8 with hQ
  have hQ0 : 0 ≤ Q := by have := (opC_pos 𝒟.fam).le; positivity
  rw [Fintype.sum_prod_type]
  have h1 : ∀ y, ∑ i, |𝒟.meanCoef m Pt x (y, i)| ≤
      if torusSiteDist (m * 𝒟.L) x y ≤ kernelRange 𝒟.R then (holePrecLowerConst 𝒟.L / 2)⁻¹ * Q else 0 := fun y => by
    have h2 : ∑ i, |𝒟.meanCoef m Pt x (y, i)| = |𝒟.winCov m Pt x y| * ∑ i, |𝒟.rowMat m i y| := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by unfold meanCoef; rw [abs_neg, abs_mul]
    rw [h2]
    split_ifs with h3
    · exact mul_le_mul (𝒟.abs_winCov_le m hL hhist hR Pt x y) (𝒟.rowMat_sum m hL y)
        (Finset.sum_nonneg fun i _ => abs_nonneg _) hc.le
    · have h4 : 𝒟.winCov m Pt x y = 0 := by
        by_contra h5
        have h6 := 𝒟.winCov_supp m h5
        rw [torusL1Dist_eq_cast] at h6
        exact h3 (by exact_mod_cast h6)
      rw [h4, abs_zero, zero_mul]
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hc.le hQ0)
  exact_mod_cast torusSiteDist_ball_card_le (m * 𝒟.L) x (kernelRange 𝒟.R)

/-! ### The linear parts of the rows -/

lemma spin_linRow_eq (ξ : TorusSite (m * 𝒟.L) → Fin M.dim → ℝ) (i : Row m 𝒟.L) (a : Fin M.dim) :
    𝒟.linRow m ξ i a = ∑ x, 𝒟.rowMat m i x * ξ x a := by
  obtain f | o := i
  · change StepModel.rowWeight * ∑ y : TorusSite (m * 𝒟.L), 𝒟.model.kerX m f.2 y * ξ (fineTurn m 𝒟.L f.1 y) a =
      ∑ x, (StepModel.rowWeight *
        ∑ y : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y = x then 𝒟.model.kerX m f.2 y else 0) * ξ x a
    simp_rw [mul_assoc, Finset.sum_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · change -(StepModel.rowWeight * ∑ x : TorusSite (m * 𝒟.L),
      torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x * ξ x a) =
        ∑ x, -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) * ξ x a
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring

lemma spin_rowMat_row (hL : 6 ≤ 𝒟.L) (i : Row m 𝒟.L) : ∑ x, |𝒟.rowMat m i x| ≤ opC 𝒟.fam + 1 := by
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hC := (opC_pos 𝒟.fam).le
  obtain f | o := i
  · have h1 : ∀ x, |𝒟.rowMat m (.inl f) x| ≤
        ∑ y : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y = x then |𝒟.model.kerX m f.2 y| else 0 := fun x => by
      change |StepModel.rowWeight *
        ∑ y : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y = x then 𝒟.model.kerX m f.2 y else 0| ≤ _
      rw [abs_mul, abs_of_nonneg hw0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
      exact Finset.sum_congr rfl fun y _ => by rw [apply_ite abs, abs_zero]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (𝒟.model.kerX_row m f.2).trans (le_add_of_nonneg_right zero_le_one)
  · have h1 : ∀ x, |𝒟.rowMat m (.inr o) x| ≤ ∑ p : Fin 𝒟.L × Fin 𝒟.L,
        if blockPt m 𝒟.L (coarseTurn m o.1 o.2) p = x then smoothL5BumpWeight 𝒟.L p else 0 := fun x => by
      change |-(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x)| ≤ _
      rw [abs_neg, abs_mul, abs_of_nonneg hw0, torusQ_eq_sum hL]
      refine (mul_le_of_le_one_left (abs_nonneg _) hw1).trans ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_))
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs
      · rw [mul_one, abs_of_nonneg (smoothL5BumpWeight_nonneg 𝒟.L hL p)]
      · rw [mul_zero, abs_zero]
    refine (Finset.sum_le_sum fun x _ => h1 x).trans ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [smoothL5BumpWeight_sum 𝒟.L hL]
    exact le_add_of_nonneg_left hC

end GasData

end PCMMassGap
