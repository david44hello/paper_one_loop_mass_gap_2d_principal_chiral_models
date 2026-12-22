-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorBase30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
import Mathlib

/-!
# Sector identity: columns of `X_h` and the Gram matrix of the cut rows

`v1.tex` lines 941-957, 1017-1035.

* `secg_kerX_col`, `secg_kerX_col_tail`: column bounds of the folded edge operator and of its tail.
* `secg_full_gram`: the complete folded rows satisfy `X_h* X_h = K_h`.
* `secg_gram_row`: the rows cut at the range `r` satisfy this up to `2 C² exp(-m_op r / L)`.
* `secg_sel_of_ne`: a row that reads an exterior site is selected.
* `secg_quadMat_eq`: on the exterior `D* D` is the average over the eight turns of `X* X + Q* Q`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

set_option linter.unusedSectionVars false

/-! ### 1. Columns of the folded edge operator -/

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

lemma secg_kerX_shift (i : Fin 4) : ShiftInv (m * L) (m * L) fun z y =>
    if 𝒮.cut (latDist z y) then 𝒮.fam.X_ker 𝒮.h (i, z) y else 0 := by
  intro k z y
  simp only [latDist_shift, X_ker_shift]

/-- `X_h` folded in its row variable. -/
lemma secg_kerX_transpose (i : Fin 4) (z y : TorusSite (m * L)) : 𝒮.kerX m (i, z) y =
    foldT (m * L) (fun u => if 𝒮.cut (latDist u (liftSite y)) then
      𝒮.fam.X_ker 𝒮.h (i, u) (liftSite y) else 0) z :=
  foldT_transpose (𝒮.secg_kerX_shift m i) z y

lemma secg_kerX_full_transpose (i : Fin 4) (z y : TorusSite (m * L)) : 𝒮.full.kerX m (i, z) y =
    foldT (m * L) (fun u => 𝒮.fam.X_ker 𝒮.h (i, u) (liftSite y)) z := by
  rw [secg_kerX_transpose]; simp [full, foldT]

/-- Columns of `X_h`. -/
lemma secg_kerX_col (y : TorusSite (m * L)) : ∑ e, |𝒮.kerX m e y| ≤ opC 𝒮.fam := by
  rw [Fintype.sum_prod_type]
  simp_rw [secg_kerX_transpose]
  calc ∑ i : Fin 4, ∑ z : TorusSite (m * L), |foldT (m * L) (fun u =>
        if 𝒮.cut (latDist u (liftSite y)) then 𝒮.fam.X_ker 𝒮.h (i, u) (liftSite y) else 0) z|
      ≤ ∑ _i : Fin 4, 2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1) :=
        Finset.sum_le_sum fun i _ => 𝒮.cut_row (cut := fun p => 𝒮.cut (latDist p (liftSite y)))
          (fun z => latDist_nonneg' (liftSite y) z) 𝒮.fam.hm_op.le (X_ker_col 𝒮.fam 𝒮.h i (liftSite y))
    _ = opC 𝒮.fam := by unfold opC; simp; ring

/-- Columns of the part of `X_h` beyond the range `r`. -/
lemma secg_kerX_col_tail {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r) (hr : 0 ≤ r) (y : TorusSite (m * L)) :
    ∑ e, |𝒮.kerX m e y - 𝒮.full.kerX m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  rw [Fintype.sum_prod_type]
  simp_rw [secg_kerX_full_transpose, secg_kerX_transpose]
  calc _ ≤ ∑ _i : Fin 4, 2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1) * cutTail 𝒮.fam.m_op r L :=
        Finset.sum_le_sum fun i _ => 𝒮.cut_tail
          (cut := fun p => 𝒮.cut (latDist p (liftSite y))) (ρ := r / L)
          (fun z => latDist_nonneg' (liftSite y) z) 𝒮.fam.hm_op.le
          (X_ker_col 𝒮.fam 𝒮.h i (liftSite y)) fun z hz => by
            rw [hcut] at hz
            rw [latDist_comm']; exact (div_le_self hr hL).trans (not_le.mp hz).le
    _ = opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by unfold opC; simp; ring

/-- The complete folded rows satisfy `X_h* X_h = K_h`. -/
lemma secg_full_gram (x y : TorusSite (m * L)) :
    ∑ e, 𝒮.full.kerX m e x * 𝒮.full.kerX m e y = torusK 𝒮.fam 𝒮.h (m * L) x y := by
  have h1 := foldT_comp_fin (n₁ := m * L) (n₂ := m * L)
    (A := fun (i : Fin 4) u => 𝒮.fam.X_ker 𝒮.h (i, u) (liftSite x))
    (B := fun i z y => 𝒮.fam.X_ker 𝒮.h (i, z) y)
    (fun i => 𝒮.X_col_absLe 𝒮.h i (liftSite x)) (fun i z => 𝒮.X_absLe 𝒮.h i z)
    (fun i => 𝒮.X_shiftInv 𝒮.h (m * L) i) y
  have h2 : ∀ e : Fin 4 × TorusSite (m * L), 𝒮.full.kerX m e x * 𝒮.full.kerX m e y =
      foldT (m * L) (fun u => 𝒮.fam.X_ker 𝒮.h (e.1, u) (liftSite x)) e.2 *
        foldT (m * L) (𝒮.fam.X_ker 𝒮.h (e.1, liftSite e.2)) y := fun e => by
    rw [← 𝒮.secg_kerX_full_transpose m e.1 e.2 x, ← 𝒮.kerX_full_eq m e y]
  rw [Finset.sum_congr rfl fun e _ => h2 e]
  refine h1.trans ?_
  exact foldT_congr (fun z => 𝒮.fam.XstarX_eq_K 𝒮.h (liftSite x) z) y

/-- The cut rows satisfy `X_h* X_h = K_h` up to the size of the tail. -/
lemma secg_gram_row {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r) (hr : 0 ≤ r) (x : TorusSite (m * L)) :
    ∑ y, |(∑ e, 𝒮.kerX m e x * 𝒮.kerX m e y) - torusK 𝒮.fam 𝒮.h (m * L) x y| ≤
      2 * opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op r L := by
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op r L).le
  calc ∑ y, |(∑ e, 𝒮.kerX m e x * 𝒮.kerX m e y) - torusK 𝒮.fam 𝒮.h (m * L) x y|
      ≤ ∑ y, ∑ e, (|𝒮.kerX m e x| * |𝒮.kerX m e y - 𝒮.full.kerX m e y| +
          |𝒮.kerX m e x - 𝒮.full.kerX m e x| * |𝒮.full.kerX m e y|) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← 𝒮.secg_full_gram m x y, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
        rw [← abs_mul, ← abs_mul]
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        congr 1; ring
    _ = ∑ e, (|𝒮.kerX m e x| * ∑ y, |𝒮.kerX m e y - 𝒮.full.kerX m e y| +
          |𝒮.kerX m e x - 𝒮.full.kerX m e x| * ∑ y, |𝒮.full.kerX m e y|) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ e, (|𝒮.kerX m e x| * (opC 𝒮.fam * cutTail 𝒮.fam.m_op r L) +
          |𝒮.kerX m e x - 𝒮.full.kerX m e x| * opC 𝒮.fam) :=
        Finset.sum_le_sum fun e _ => add_le_add
          (mul_le_mul_of_nonneg_left (𝒮.kerX_tail m hcut hr e) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (𝒮.full.kerX_row m e) (abs_nonneg _))
    _ ≤ opC 𝒮.fam * (opC 𝒮.fam * cutTail 𝒮.fam.m_op r L) +
          (opC 𝒮.fam * cutTail 𝒮.fam.m_op r L) * opC 𝒮.fam := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (𝒮.secg_kerX_col m x) (mul_nonneg hC hτ))
          (mul_le_mul_of_nonneg_right (𝒮.secg_kerX_col_tail m hcut hr x) hC)
    _ = _ := by ring

end StepModel

/-! ### 2. The rows of a pattern -/

/-- Inverse of a turn of the fine torus. -/
noncomputable def secg_back (m L : ℕ) [NeZero m] [NeZero L] (g : Fin 8) :
    TorusSite (m * L) ≃ TorusSite (m * L) := (Equiv.ofBijective _ (fineTurn_bijective m L g)).symm

lemma secg_turn_back (m L : ℕ) [NeZero m] [NeZero L] (g : Fin 8) (x : TorusSite (m * L)) :
    fineTurn m L g (secg_back m L g x) = x :=
  (Equiv.ofBijective _ (fineTurn_bijective m L g)).apply_symm_apply x

lemma secg_turn_eq_iff (m L : ℕ) [NeZero m] [NeZero L] (g : Fin 8) (x y : TorusSite (m * L)) :
    fineTurn m L g y = x ↔ y = secg_back m L g x :=
  ((Equiv.ofBijective _ (fineTurn_bijective m L g)).eq_symm_apply).symm

lemma secg_rowWeight_sq : StepModel.rowWeight * StepModel.rowWeight = 1 / 8 := by
  unfold StepModel.rowWeight; exact Real.mul_self_sqrt (by norm_num)

lemma secg_torusQ_support {m L : ℕ} [NeZero m] [NeZero L] (hL : 6 ≤ L) {Y : TorusSite m}
    {x : TorusSite (m * L)} (h : torusQ smoothL5Profile1D L m Y x ≠ 0) : blockOfFine m L x = Y := by
  rw [torusQ_eq_sum hL] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hx : blockPt m L Y p = x
  · rw [← hx, blockOf_blockPt]
  · simp [hx] at hp

namespace GasData

variable {M : PCMGroupRep} {σ : ℝ} (𝒟 : GasData M σ) (m : ℕ) [NeZero m]

lemma secg_model_cut (d : ℝ) : 𝒟.model.cut d ↔ d ≤ (kernelRange 𝒟.R : ℝ) := Iff.rfl

lemma secg_range_le : 1000 * (kernelRange 𝒟.R : ℝ) ≤ 𝒟.R := by
  have : 1000 * kernelRange 𝒟.R ≤ 𝒟.R := Nat.mul_div_le _ _
  exact_mod_cast this

lemma secg_rowMat_fine (g : Fin 8) (e : Fin 4 × TorusSite (m * 𝒟.L)) (x : TorusSite (m * 𝒟.L)) :
    𝒟.rowMat m (.inl (g, e)) x = StepModel.rowWeight * 𝒟.model.kerX m e (secg_back m 𝒟.L g x) := by
  simp only [rowMat, secg_turn_eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A row that reads an exterior site is farther than `5 R / 2` from every seed. -/
lemma secg_sel_of_ne (hL : 6 ≤ 𝒟.L) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)) {Pt : Finset (Seed m 𝒟.L)}
    {x : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) {i : Row m 𝒟.L} (hi : 𝒟.rowMat m i x ≠ 0) :
    𝒟.selRow m Pt i := by
  have hR := 𝒟.secg_range_le
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have key : ∀ z ∈ rowCell i, torusL1Dist (m * 𝒟.L) x z ≤ kernelRange 𝒟.R := by
    intro z hz
    rcases i with ⟨g, e⟩ | ⟨g, Y⟩
    · rw [secg_rowMat_fine] at hi
      have h1 := 𝒟.model.kerX_supp m 𝒟.secg_model_cut (right_ne_zero_of_mul hi)
      simp only [rowCell, Finset.mem_singleton] at hz
      rw [hz, torusL1Dist_symm]
      rw [← torusL1Dist_fineTurn g, secg_turn_back] at h1
      exact h1
    · simp only [rowMat, neg_ne_zero] at hi
      have h1 := secg_torusQ_support hL (right_ne_zero_of_mul hi)
      simp only [rowCell, blockSites, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨p, hp⟩ := exists_blockPt x
      obtain ⟨p', hp'⟩ := exists_blockPt z
      rw [hp, hp', h1, hz]
      refine (torusL1Dist_blockPt _ p p').trans ?_
      linarith [(Nat.cast_nonneg 𝒟.L : (0 : ℝ) ≤ 𝒟.L)]
  rintro s hs ⟨z, hz, w, hw, hd⟩
  refine hx ?_
  simp only [hole, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨s, hs, x, Finset.mem_singleton_self x, w, hw, ?_⟩
  have h1 := torusL1Dist_tri (m * 𝒟.L) x z w
  have h2 := key z hz
  linarith

/-- On the exterior every row that matters is selected. -/
lemma secg_quadMat_all (hL : 6 ≤ 𝒟.L) (hr : 10 * (𝒟.L : ℝ) ≤ (kernelRange 𝒟.R : ℝ)) {Pt : Finset (Seed m 𝒟.L)}
    {x y : TorusSite (m * 𝒟.L)} (hx : x ∉ 𝒟.hole m Pt) (hy : y ∉ 𝒟.hole m Pt) :
    𝒟.quadMat m Pt x y = ∑ i, 𝒟.rowMat m i x * 𝒟.rowMat m i y := by
  simp only [quadMat, Matrix.of_apply, hx, hy, or_self, ite_false]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : 𝒟.rowMat m i x = 0
  · simp [hi]
  · rw [ite_eq_left (𝒟.secg_sel_of_ne m hL hr hx hi)]

/-- `D* D` of all rows is the average over the eight turns of `X* X + Q* Q`. -/
lemma secg_quadMat_eq (hL : 6 ≤ 𝒟.L) (x y : TorusSite (m * 𝒟.L)) :
    ∑ i, 𝒟.rowMat m i x * 𝒟.rowMat m i y = 1 / 8 * ∑ g : Fin 8,
      ((∑ e, 𝒟.model.kerX m e (secg_back m 𝒟.L g x) * 𝒟.model.kerX m e (secg_back m 𝒟.L g y)) +
        torusQstarQ 𝒟.L m (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y)) := by
  have hF : ∑ f : FineRow m 𝒟.L, 𝒟.rowMat m (.inl f) x * 𝒟.rowMat m (.inl f) y = 1 / 8 * ∑ g : Fin 8,
      ∑ e, 𝒟.model.kerX m e (secg_back m 𝒟.L g x) * 𝒟.model.kerX m e (secg_back m 𝒟.L g y) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [secg_rowMat_fine, secg_rowMat_fine, ← secg_rowWeight_sq]; ring
  have hO : ∑ o : ObsRow m, 𝒟.rowMat m (.inr o) x * 𝒟.rowMat m (.inr o) y = 1 / 8 * ∑ g : Fin 8,
      torusQstarQ 𝒟.L m (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h1 := vac_torusQstarQ_turn hL g (secg_back m 𝒟.L g x) (secg_back m 𝒟.L g y)
    rw [secg_turn_back, secg_turn_back] at h1
    rw [← h1, torusQstarQ, Finset.mul_sum]
    refine Eq.trans ?_ ((Equiv.ofBijective _ (coarseTurn_bijective m g)).sum_comp fun Y =>
      1 / 8 * (torusQ smoothL5Profile1D 𝒟.L m Y x * torusQ smoothL5Profile1D 𝒟.L m Y y))
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [rowMat, Equiv.ofBijective_apply]
    rw [← secg_rowWeight_sq]; ring
  rw [Fintype.sum_sum_type, hF, hO, ← mul_add, ← Finset.sum_add_distrib]

/-- One turn: `X* X + Q* Q` against the cut precision. -/
lemma secg_turn_row (hL : 6 ≤ 𝒟.L) (x : TorusSite (m * 𝒟.L)) :
    ∑ y, |((∑ e, 𝒟.model.kerX m e x * 𝒟.model.kerX m e y) + torusQstarQ 𝒟.L m x y) - 𝒟.prec m x y| ≤
      (2 * opC 𝒟.fam ^ 2 + famKExpConst 𝒟.fam) * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := by
  have hr0 : (0 : ℝ) ≤ kernelRange 𝒟.R := Nat.cast_nonneg _
  have hK : 0 ≤ famKExpConst 𝒟.fam := le_trans (sq_nonneg 𝒟.fam.C_M) (le_max_right _ _)
  have hL1 : (1 : ℝ) ≤ 𝒟.L := by exact_mod_cast (by omega : 1 ≤ 𝒟.L)
  have h1 := 𝒟.model.secg_gram_row m 𝒟.secg_model_cut hr0 x
  have h2 := cutPrec_sub_row 𝒟.fam 𝒟.h m 𝒟.R x
  have h3 : cutPrecErr 𝒟.fam 𝒟.R ≤ famKExpConst 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := by
    unfold cutPrecErr cutTail
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hK
    refine mul_le_mul_of_nonneg_left ?_ 𝒟.fam.hm_op.le
    exact (div_le_self hr0 hL1).trans (by linarith)
  calc _ ≤ ∑ y, (|(∑ e, 𝒟.model.kerX m e x * 𝒟.model.kerX m e y) - torusK 𝒟.fam 𝒟.h (m * 𝒟.L) x y| +
        |cutPrec 𝒟.fam 𝒟.h m 𝒟.R x y - torusCondPrec 𝒟.fam 𝒟.h m x y|) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [← abs_neg (cutPrec 𝒟.fam 𝒟.h m 𝒟.R x y - torusCondPrec 𝒟.fam 𝒟.h m x y)]
        refine le_trans (le_of_eq ?_) (abs_add_le _ _)
        unfold prec torusCondPrec
        congr 1; ring
    _ ≤ 2 * opC 𝒟.fam ^ 2 * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L +
        famKExpConst 𝒟.fam * cutTail 𝒟.fam.m_op (kernelRange 𝒟.R : ℝ) 𝒟.L := by
        rw [Finset.sum_add_distrib]; exact add_le_add h1 (h2.trans h3)
    _ = _ := by ring

end GasData

end PCMMassGap
