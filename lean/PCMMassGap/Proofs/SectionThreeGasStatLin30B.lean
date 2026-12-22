-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasStatPoisson30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsAng30B
public import PCMMassGap.Proofs.SectionThreeGasOldLin30B
import Mathlib

/-!
# Section 3, the gas of one step: the rows at the prediction vanish to first order

`[SharpO4, (4.9), (5.18)]`. For a scalar field `w` on the output torus let `β = w ∘ block`. The prediction is
`P_h w - β` up to an exponentially small error (`old_lin_resp`), and `P_h w` solves all rows (`stat_XP`, `stat_QP`).

* `stat_row_P`: the affine rows of `w` plus `D (P_h w - β)` are exponentially small.
* `statCoef`, `statSrc`, `statRef`: the rows at the prediction as one explicit sum over ratios of output spins.
* `stat_lin`: this sum is of size `t' B` on differences of a scalar field of size `B`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. Sums of products -/

lemma stat_abs_sum {ι : Type*} [Fintype ι] {a f : ι → ℝ} {A B : ℝ} (ha : ∑ i, |a i| ≤ A) (hB : 0 ≤ B)
    (hf : ∀ i, a i ≠ 0 → |f i| ≤ B) : |∑ i, a i * f i| ≤ A * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |a i * f i| ≤ ∑ i, |a i| * B := Finset.sum_le_sum fun i _ => by
        by_cases h : a i = 0
        · rw [h]; simp
        · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf i h) (abs_nonneg _)
    _ = (∑ i, |a i|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ A * B := mul_le_mul_of_nonneg_right ha hB

lemma stat_sum_abs {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → ℝ) (b : ι → κ → ℝ) {A B : ℝ} (hB : 0 ≤ B)
    (ha : ∑ i, |a i| ≤ A) (hb : ∀ i, ∑ j, |b i j| ≤ B) : ∑ j, |∑ i, a i * b i j| ≤ A * B := by
  calc ∑ j, |∑ i, a i * b i j| ≤ ∑ j, ∑ i, |a i| * |b i j| := Finset.sum_le_sum fun j _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => abs_mul _ _))
    _ = ∑ i, |a i| * ∑ j, |b i j| := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, |a i| * B := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
    _ = (∑ i, |a i|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ A * B := mul_le_mul_of_nonneg_right ha hB

/-! ### 2. The cut kernels -/

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]
  {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r) (hr : 0 ≤ r)

include hcut hr in
/-- The fine part of `(4.9)` for the cut kernels. -/
lemma stat_XP_cut (hL : 6 ≤ L) (f : Fin 4 × TorusSite (m * L)) :
    ∑ Y, |(∑ y, 𝒮.kerX m f y * torusP 𝒮.fam 𝒮.h m y Y) - ∑ E, 𝒮.kerMf m f E * 𝒮.kerX' m E Y| ≤
      (opC 𝒮.fam * 𝒮.fam.C0 + 2 * opC 𝒮.fam ^ 2) * cutTail 𝒮.fam.m_op r L := by
  set C := opC 𝒮.fam with hC
  set τ := cutTail 𝒮.fam.m_op r L with hτ
  have hC0 : 0 < C := opC_pos 𝒮.fam
  have hτ0 : 0 < τ := cutTail_pos _ _ _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hCL : C / L ≤ C := div_le_self hC0.le hL1
  have h1 : ∀ Y, (∑ y, 𝒮.kerX m f y * torusP 𝒮.fam 𝒮.h m y Y) - ∑ E, 𝒮.kerMf m f E * 𝒮.kerX' m E Y =
      (∑ y, (𝒮.kerX m f y - 𝒮.full.kerX m f y) * torusP 𝒮.fam 𝒮.h m y Y) -
        ((∑ E, (𝒮.kerMf m f E - 𝒮.full.kerMf m f E) * 𝒮.kerX' m E Y) +
          ∑ E, 𝒮.full.kerMf m f E * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)) := fun Y => by
    have h2 := 𝒮.stat_XP m hL f Y
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [h2]; ring
  have b1 := stat_sum_abs (fun y => 𝒮.kerX m f y - 𝒮.full.kerX m f y) (fun y Y => torusP 𝒮.fam 𝒮.h m y Y)
    𝒮.fam.hC0 (𝒮.kerX_tail m hcut hr f) fun y => torusP_row_abs_sum_le 𝒮.fam 𝒮.h m y
  have b2 := stat_sum_abs (fun E => 𝒮.kerMf m f E - 𝒮.full.kerMf m f E) (fun E Y => 𝒮.kerX' m E Y) hC0.le
    ((𝒮.kerMf_row_tail m hcut f).trans (mul_le_mul_of_nonneg_right hCL hτ0.le)) fun E => 𝒮.kerX'_row m E
  have b3 := stat_sum_abs (fun E => 𝒮.full.kerMf m f E) (fun E Y => 𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)
    (mul_pos hC0 hτ0).le ((𝒮.full.kerMf_row m f).trans hCL) fun E => 𝒮.kerX'_tail m hcut E
  calc _ ≤ ∑ Y, (|∑ y, (𝒮.kerX m f y - 𝒮.full.kerX m f y) * torusP 𝒮.fam 𝒮.h m y Y| +
          (|∑ E, (𝒮.kerMf m f E - 𝒮.full.kerMf m f E) * 𝒮.kerX' m E Y| +
            |∑ E, 𝒮.full.kerMf m f E * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)|)) := Finset.sum_le_sum fun Y _ => by
        rw [h1 Y]
        exact (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
    _ ≤ C * τ * 𝒮.fam.C0 + (C * τ * C + C * (C * τ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add b1 (add_le_add b2 b3)
    _ = _ := by ring

include hcut in
/-- The coarse part of `(4.9)` for the cut kernels. -/
lemma stat_QP_cut (hL : 6 ≤ L) (w : TorusSite m) :
    ∑ Y, |(∑ E, 𝒮.kerMc m w E * 𝒮.kerX' m E Y) - ((if w = Y then (1 : ℝ) else 0) -
        ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP 𝒮.fam 𝒮.h m x Y)| ≤
      2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L := by
  set C := opC 𝒮.fam with hC
  set τ := cutTail 𝒮.fam.m_op r L with hτ
  have hC0 : 0 < C := opC_pos 𝒮.fam
  have hτ0 : 0 < τ := cutTail_pos _ _ _
  have h1 : ∀ Y, (∑ E, 𝒮.kerMc m w E * 𝒮.kerX' m E Y) - ((if w = Y then (1 : ℝ) else 0) -
        ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP 𝒮.fam 𝒮.h m x Y) =
      (∑ E, (𝒮.kerX' m E w - 𝒮.full.kerX' m E w) * 𝒮.kerX' m E Y) +
        ∑ E, 𝒮.full.kerX' m E w * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y) := fun Y => by
    rw [← 𝒮.stat_QP m hL w Y]
    simp only [kerMc_eq, mul_sub, sub_mul, Finset.sum_sub_distrib]
    ring
  have b2 := stat_sum_abs (fun E => 𝒮.kerX' m E w - 𝒮.full.kerX' m E w) (fun E Y => 𝒮.kerX' m E Y) hC0.le
    (𝒮.kerX'_col_tail m hcut w) fun E => 𝒮.kerX'_row m E
  have b3 := stat_sum_abs (fun E => 𝒮.full.kerX' m E w) (fun E Y => 𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)
    (mul_pos hC0 hτ0).le (𝒮.full.kerX'_col m w) fun E => 𝒮.kerX'_tail m hcut E
  calc _ ≤ ∑ Y, (|∑ E, (𝒮.kerX' m E w - 𝒮.full.kerX' m E w) * 𝒮.kerX' m E Y| +
            |∑ E, 𝒮.full.kerX' m E w * (𝒮.kerX' m E Y - 𝒮.full.kerX' m E Y)|) := Finset.sum_le_sum fun Y _ => by
        rw [h1 Y]; exact abs_add_le _ _
    _ ≤ C * τ * C + C * (C * τ) := by
        rw [Finset.sum_add_distrib]; exact add_le_add b2 b3
    _ = _ := by ring

end StepModel

/-! ### 3. The interpolated field solves the affine rows -/

/-- The block average of a field that is constant on blocks. -/
lemma stat_torusQ_block {L m : ℕ} [NeZero L] [NeZero m] (hL : 6 ≤ L) (w : TorusSite m → ℝ) (Y : TorusSite m) :
    ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * w (blockOfFine m L x) = w Y := by
  simp only [torusQ_eq_sum hL, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc _ = ∑ p, smoothL5BumpWeight L p * w Y := Finset.sum_congr rfl fun p _ => by
        rw [Finset.sum_eq_single (blockPt m L Y p)]
        · rw [ite_eq_left rfl, mul_one, blockOf_blockPt]
        · intro x _ hx; rw [ite_eq_right (Ne.symm hx), mul_zero, zero_mul]
        · exact fun h => absurd (Finset.mem_univ _) h
    _ = w Y := by rw [← Finset.sum_mul, smoothL5BumpWeight_sum L hL, one_mul]

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma stat_rowMat_inl (f : FineRow m 𝒟.L) (φ : TorusSite (m * 𝒟.L) → ℝ) :
    ∑ x, 𝒟.rowMat m (.inl f) x * φ x =
      StepModel.rowWeight * ∑ y, 𝒟.model.kerX m f.2 y * φ (fineTurn m 𝒟.L f.1 y) := by
  change ∑ x, (StepModel.rowWeight *
    ∑ y : TorusSite (m * 𝒟.L), if fineTurn m 𝒟.L f.1 y = x then 𝒟.model.kerX m f.2 y else 0) * φ x = _
  simp_rw [mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma stat_rowMat_inr (hL : 6 ≤ 𝒟.L) (o : ObsRow m) (φ : TorusSite (m * 𝒟.L) → ℝ) :
    ∑ x, 𝒟.rowMat m (.inr o) x * φ x =
      -(StepModel.rowWeight * ∑ x, torusQ smoothL5Profile1D 𝒟.L m o.2 x * φ (fineTurn m 𝒟.L o.1 x)) := by
  change ∑ x, -(StepModel.rowWeight * torusQ smoothL5Profile1D 𝒟.L m (coarseTurn m o.1 o.2) x) * φ x = _
  rw [← (fineTurn_bijective m 𝒟.L o.1).sum_comp, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by rw [vac_torusQ_turn hL]; ring

/-- `P_h w` read on a turned site. -/
lemma stat_P_turn (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350) (g : Fin 8)
    (w : TorusSite m → ℝ) (y : TorusSite (m * 𝒟.L)) :
    ∑ Y, torusP 𝒟.fam 𝒟.h m (fineTurn m 𝒟.L g y) Y * w Y = ∑ Y, torusP 𝒟.fam 𝒟.h m y Y * w (coarseTurn m g Y) := by
  rw [← (coarseTurn_bijective m g).sum_comp]
  exact Finset.sum_congr rfl fun Y _ => by rw [stat_torusP_turn hL 𝒟.fam hhist]

/-- Error of the rows of `P_h w`. -/
noncomputable def statErr : ℝ := opC 𝒟.fam * 𝒟.fam.C0 + 2 * opC 𝒟.fam ^ 2

lemma stat_err_nonneg : 0 ≤ 𝒟.statErr :=
  add_nonneg (mul_nonneg (opC_pos _).le 𝒟.fam.hC0) (by positivity)

/-- **The field `P_h w` solves all rows**, up to the tails of the cut kernels. -/
lemma stat_row_P (hL : 6 ≤ 𝒟.L) (hhist : 𝒟.fam.C_hist / (𝒟.fam.m_op ^ 2 * (𝒟.L : ℝ)) ≤ 1 / 1350)
    {w : TorusSite m → ℝ} {B : ℝ} (hw : ∀ Y, |w Y| ≤ B) (i : Row m 𝒟.L) :
    |(∑ k, 𝒟.oldCoef m i k * w (𝒟.oldSite m i k)) - (∑ x, 𝒟.rowMat m i x * w (blockOfFine m 𝒟.L x)) +
        ∑ x, 𝒟.rowMat m i x * ∑ Y, torusP 𝒟.fam 𝒟.h m x Y * w Y| ≤
      𝒟.statErr * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hw 0)
  have hw0 := StepModel.rowWeight_pos.le
  have hw1 := StepModel.rowWeight_le_one
  have hcut : ∀ d : ℝ, 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := fun d => Iff.rfl
  have hτ := (cutTail_pos 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L).le
  have hfin : ∀ (c : TorusSite m → ℝ) (g : Fin 8) (e : ℝ), ∑ Y, |c Y| ≤ e →
      |StepModel.rowWeight * ∑ Y, c Y * w (coarseTurn m g Y)| ≤ e * B := fun c g e hc => by
    rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw1).trans (stat_abs_sum hc hB fun Y _ => hw _)
  rcases i with ⟨g, f⟩ | ⟨g, Y₀⟩
  · have h1 := 𝒟.model.stat_XP_cut m hcut (Nat.cast_nonneg _) hL f
    refine le_trans (le_of_eq ?_) (hfin _ g _ h1)
    congr 1
    rw [stat_rowMat_inl, stat_rowMat_inl, Fintype.sum_sum_type,
      Fintype.sum_prod_type (fun p : (Fin 4 × TorusSite m) × TorusSite m => 𝒟.oldCoef m (.inl (g, f)) (.inr p) *
        w (𝒟.oldSite m (.inl (g, f)) (.inr p)))]
    simp only [oldCoef, oldSite, 𝒟.stat_P_turn m hL hhist]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_sub, neg_mul,
      Finset.sum_neg_distrib]
    rw [Finset.sum_comm (f := fun Y y => StepModel.rowWeight * (𝒟.model.kerX m f y *
        torusP 𝒟.model.fam 𝒟.model.h m y Y * w (coarseTurn m g Y))),
      Finset.sum_comm (f := fun Y E => StepModel.rowWeight * (𝒟.model.kerMf m f E * 𝒟.model.kerX' m E Y *
        w (coarseTurn m g Y)))]
    simp only [mul_assoc]
    have e1 : 𝒟.model.fam = 𝒟.fam := rfl
    have e2 : 𝒟.model.h = 𝒟.h := rfl
    rw [e1, e2]
    ring
  · have h1 := 𝒟.model.stat_QP_cut m hcut hL Y₀
    have h2 : 2 * opC 𝒟.model.fam ^ 2 * cutTail 𝒟.model.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L ≤
        𝒟.statErr * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg (opC_pos _).le 𝒟.fam.hC0)) hτ
    refine le_trans (le_of_eq ?_) (hfin _ g _ (h1.trans h2))
    rw [← abs_neg]
    congr 1
    rw [𝒟.stat_rowMat_inr m hL, 𝒟.stat_rowMat_inr m hL, Fintype.sum_sum_type,
      Fintype.sum_prod_type (fun p : (Fin 4 × TorusSite m) × TorusSite m => 𝒟.oldCoef m (.inr (g, Y₀)) (.inr p) *
        w (𝒟.oldSite m (.inr (g, Y₀)) (.inr p)))]
    have h3 : ∑ x, torusQ smoothL5Profile1D 𝒟.L m Y₀ x * w (blockOfFine m 𝒟.L (fineTurn m 𝒟.L g x)) =
        w (coarseTurn m g Y₀) := by
      rw [← stat_torusQ_block (L := 𝒟.L) hL (fun Y => w (coarseTurn m g Y)) Y₀]
      exact Finset.sum_congr rfl fun x _ => by rw [vac_blockOf_turn]
    simp only [oldCoef, oldSite, 𝒟.stat_P_turn m hL hhist, h3]
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_sub, neg_mul, zero_mul,
      Finset.sum_const_zero, Finset.sum_neg_distrib, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (f := fun Y E => StepModel.rowWeight * (𝒟.model.kerMc m Y₀ E * 𝒟.model.kerX' m E Y *
        w (coarseTurn m g Y))),
      Finset.sum_comm (f := fun Y x => StepModel.rowWeight * (torusQ smoothL5Profile1D 𝒟.L m Y₀ x *
        torusP 𝒟.model.fam 𝒟.model.h m x Y * w (coarseTurn m g Y)))]
    simp only [mul_assoc]
    have e1 : 𝒟.model.fam = 𝒟.fam := rfl
    have e2 : 𝒟.model.h = 𝒟.h := rfl
    rw [e1, e2]
    ring

end GasData

end PCMMassGap
