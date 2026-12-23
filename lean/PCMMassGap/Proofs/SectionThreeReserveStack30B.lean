-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
import Mathlib

/-!
# Section 3, the core reserve: bounds of the clipped stack

`[SharpO4, (5.14)]`: the clipped and masked coarse stack `ζ` and the observation row `w` are at most `C t'`,
the fine row `ν` is at most `(C / L) t'`, with a constant that does not depend on `L`.

* `ellT`: the kernel of `ℓ_h` on the torus, `auxRow_eq`: the second part of `X_h` as a sum over bonds.
* `auxRow_masked_le`: a row with an enabled mask is at most `C t`.
* `fnorm_zeta_le`, `fnorm_nuOf_le`, `fnorm_wOf_le`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

lemma torusL1Dist_sub {n : ℕ} (x y : TorusSite n) : torusL1Dist n 0 (y - x) = torusL1Dist n x y := by
  unfold torusL1Dist zmodDist
  simp

lemma axisStep_eq (n : ℕ) (k : Fin 2) : axisStep n k = bondStep n (decide (k = 1)) := by
  unfold axisStep bondStep; simp

/-- The distance of two bonds in the mask is at most the distance of their first ends plus one. -/
lemma symmBondDist_le_site (n : ℕ) (e f : TorusBond n) :
    (symmBondDist n e f : ℝ) ≤ torusL1Dist n e.1 f.1 + 1 := by
  rw [torusL1Dist_eq_cast]
  have h : symmBondDist n e f ≤ torusSiteDist n e.1 f.1 + 1 := by
    unfold symmBondDist
    split_ifs
    · exact Nat.zero_le _
    · refine Nat.add_le_add_right ?_ 1
      exact (min_le_left _ _).trans (min_le_left _ _)
  exact_mod_cast h

section Ell

variable {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (n h : ℕ) [NeZero n]

/-- The kernel of `ℓ_h` on the torus of side `n`. -/
noncomputable def ellT (j k : Fin 2) (w : TorusSite n) : ℝ := foldT n (fam.ell h j k) w

lemma ellT_weight (j k : Fin 2) :
    ∑ w, |ellT fam n h j k w| * Real.exp (fam.m_op * torusL1Dist n 0 w) ≤ fam.C_M := by
  refine foldT_weighted (w := fun w => Real.exp (fam.m_op * torusL1Dist n 0 w))
    (fun w => (Real.exp_pos _).le) fun S => ?_
  refine (Finset.sum_le_sum fun z _ => ?_).trans (fam.ell_moment h j k S)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ fam.hm_op.le
  have h1 := torusL1Dist_projTorus_le (n := n) (0, 0) z
  have h2 : projTorus n (0, 0) = 0 := by simp [projTorus]
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  unfold latDist; simp

lemma ellT_row_weight (j k : Fin 2) (x : TorusSite n) :
    ∑ y, |ellT fam n h j k (y - x)| * Real.exp (fam.m_op * torusL1Dist n x y) ≤ fam.C_M := by
  refine (le_of_eq ?_).trans (ellT_weight fam n h j k)
  rw [← (Equiv.subRight x).sum_comp fun w =>
    |ellT fam n h j k w| * Real.exp (fam.m_op * torusL1Dist n 0 w)]
  exact Finset.sum_congr rfl fun y _ => by rw [Equiv.subRight_apply, torusL1Dist_sub]

lemma ellT_col_weight (j k : Fin 2) (y : TorusSite n) :
    ∑ x, |ellT fam n h j k (y - x)| * Real.exp (fam.m_op * torusL1Dist n x y) ≤ fam.C_M := by
  refine (le_of_eq ?_).trans (ellT_weight fam n h j k)
  rw [← (Equiv.subLeft y).sum_comp fun w =>
    |ellT fam n h j k w| * Real.exp (fam.m_op * torusL1Dist n 0 w)]
  exact Finset.sum_congr rfl fun x _ => by rw [Equiv.subLeft_apply, torusL1Dist_sub]

lemma ellT_row_sum (j k : Fin 2) (x : TorusSite n) : ∑ y, |ellT fam n h j k (y - x)| ≤ fam.C_M :=
  (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (torusL1Dist_nonneg n x y)))).trans
    (ellT_row_weight fam n h j k x)

lemma ellT_col_sum (j k : Fin 2) (y : TorusSite n) : ∑ x, |ellT fam n h j k (y - x)| ≤ fam.C_M :=
  (Finset.sum_le_sum fun x _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (torusL1Dist_nonneg n x y)))).trans
    (ellT_col_weight fam n h j k y)

/-- The second part of `X_h` on the torus is `ℓ_h d`. -/
lemma foldX_aux (j : Fin 2) (x y : TorusSite n) :
    foldT n (fam.X_ker h (⟨j.1 + 2, by omega⟩, liftSite x)) y =
      ∑ k : Fin 2, (ellT fam n h j k (y - x - axisStep n k) - ellT fam n h j k (y - x)) := by
  have hs : ∀ (k : Fin 2) (z : LatticeSite),
      Summable fun l : LatticeSite => fam.ell h j k (latAdd z (latScale (n : ℤ) l)) := by
    intro k z
    have h1 : AbsLe (fam.ell h j k) fam.C_M := AbsLe.of_exp (d := fun a => ((|a.1| + |a.2| : ℤ) : ℝ))
      fam.hm_op.le (fun a => by positivity) (fam.ell_moment h j k)
    refine (h1.comp_inj (f := fun l : LatticeSite => latAdd z (latScale (n : ℤ) l)) ?_).summable
    intro l l' hl
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have h2 := congrArg Prod.fst hl
    have h3 := congrArg Prod.snd hl
    simp only [latAdd, latScale, add_right_inj] at h2 h3
    exact Prod.ext (mul_left_cancel₀ hn h2) (mul_left_cancel₀ hn h3)
  have e1 : ∀ (k : Fin 2) (l : LatticeSite),
      ((latAdd (liftSite y) (latScale (n : ℤ) l)).1 - (liftSite x).1 - (unitAxisStep k).1,
        (latAdd (liftSite y) (latScale (n : ℤ) l)).2 - (liftSite x).2 - (unitAxisStep k).2) =
      latAdd ((liftSite y).1 - (liftSite x).1 - (unitAxisStep k).1,
        (liftSite y).2 - (liftSite x).2 - (unitAxisStep k).2) (latScale (n : ℤ) l) := by
    intro k l; unfold latAdd; ext <;> simp only <;> ring
  have e2 : ∀ l : LatticeSite,
      ((latAdd (liftSite y) (latScale (n : ℤ) l)).1 - (liftSite x).1,
        (latAdd (liftSite y) (latScale (n : ℤ) l)).2 - (liftSite x).2) =
      latAdd ((liftSite y).1 - (liftSite x).1, (liftSite y).2 - (liftSite x).2) (latScale (n : ℤ) l) := by
    intro l; unfold latAdd; ext <;> simp only <;> ring
  have p1 : ∀ k : Fin 2, projTorus n ((liftSite y).1 - (liftSite x).1 - (unitAxisStep k).1,
      (liftSite y).2 - (liftSite x).2 - (unitAxisStep k).2) = y - x - axisStep n k := by
    intro k
    fin_cases k <;> ext <;> simp [projTorus, liftSite, unitAxisStep, axisStep, stepX, stepY]
  have p2 : projTorus n ((liftSite y).1 - (liftSite x).1, (liftSite y).2 - (liftSite x).2) = y - x := by
    ext <;> simp [projTorus, liftSite]
  unfold foldT ellT
  simp_rw [fam.X_aux h j, e1, e2]
  rw [Summable.tsum_finsetSum fun k _ => (hs k _).sub (hs k _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Summable.tsum_sub (hs k _) (hs k _), foldT_proj, foldT_proj, p1, p2]

/-- A row of `ℓ_h d` applied to a matrix field. -/
lemma auxRow_eq {N : ℕ} (j : Fin 2) (x : TorusSite n) (A : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ y, (foldT n (fam.X_ker h (⟨j.1 + 2, by omega⟩, liftSite x)) y : ℂ) • A y =
      ∑ k : Fin 2, ∑ y, (ellT fam n h j k (y - x) : ℂ) • (A (y + axisStep n k) - A y) := by
  simp_rw [foldX_aux, Complex.ofReal_sum, Finset.sum_smul, Complex.ofReal_sub, sub_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp_rw [smul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (axisStep n k)) fun y =>
    (ellT fam n h j k (y - x - axisStep n k) : ℂ) • A y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.coe_addRight, show y + axisStep n k - x - axisStep n k = y - x by abel]

/-- Norm of a row of `ℓ_h d` in terms of the chords. -/
lemma fnorm_auxRow_le {M : PCMGroupRep} (j : Fin 2) (x : TorusSite n) (q : TorusConfig M n) :
    fnorm (∑ y, (foldT n (fam.X_ker h (⟨j.1 + 2, by omega⟩, liftSite x)) y : ℂ) • M.ρ (q y)) ≤
      ∑ k : Fin 2, ∑ y, |ellT fam n h j k (y - x)| * torusBondChord M n q (y, decide (k = 1)) := by
  rw [auxRow_eq]
  refine (fnorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (fnorm_sum_smul_le _ _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
  rw [fnorm_rho_sub, chordDist_symm_def, torusBondChord_eq, axisStep_eq]

/-- A row of `ℓ_h d` with an enabled mask is at most `C t`. -/
lemma auxRow_masked_le {M : PCMGroupRep} (j : Fin 2) (x : TorusSite n) (q : TorusConfig M n) {t : ℝ}
    (ht : 0 ≤ t) (hmask : printedBondMask M n t (maskLen fam) q (x, decide (j = 1)) = true) :
    fnorm (∑ y, (foldT n (fam.X_ker h (⟨j.1 + 2, by omega⟩, liftSite x)) y : ℂ) • M.ρ (q y)) ≤
      2 * Real.exp fam.m_op * fam.C_M * t := by
  have hmask' : ∀ f, torusBondChord M n q f ≤
      t * Real.exp ((symmBondDist n (x, decide (j = 1)) f : ℝ) / maskLen fam) := by
    unfold printedBondMask at hmask; exact of_decide_eq_true hmask
  have hμ := fam.hm_op
  refine (fnorm_auxRow_le fam n h j x q).trans ?_
  have hk : ∀ k : Fin 2, ∑ y, |ellT fam n h j k (y - x)| * torusBondChord M n q (y, decide (k = 1)) ≤
      Real.exp fam.m_op * fam.C_M * t := by
    intro k
    calc _ ≤ ∑ y, (|ellT fam n h j k (y - x)| * Real.exp (fam.m_op * torusL1Dist n x y)) *
          (Real.exp fam.m_op * t) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ((hmask' _).trans ?_) (abs_nonneg _)
          rw [← mul_assoc, ← Real.exp_add, mul_comm t]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ht
          have h1 := symmBondDist_le_site n (x, decide (j = 1)) (y, decide (k = 1))
          have h2 := torusL1Dist_nonneg n x y
          unfold maskLen
          rw [div_div_eq_mul_div]
          simp only at h1
          nlinarith
      _ ≤ fam.C_M * (Real.exp fam.m_op * t) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (ellT_row_weight fam n h j k x) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ _k : Fin 2, Real.exp fam.m_op * fam.C_M * t := Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp; ring

end Ell

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

lemma rowWeight_pos : 0 < rowWeight := Real.sqrt_pos.mpr (by norm_num)

lemma rowWeight_le_one : rowWeight ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)

lemma rowWeight_sq : rowWeight ^ 2 = 1 / 8 := Real.sq_sqrt (by norm_num)

lemma fnorm_rowWeight_smul_le {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    fnorm (((rowWeight : ℝ) : ℂ) • A) ≤ fnorm A := by
  rw [fnorm_smul, abs_of_pos rowWeight_pos]
  exact mul_le_of_le_one_left (fnorm_nonneg _) rowWeight_le_one

/-- Size of the numerical truncation errors on group fields. -/
noncomputable def tailB (r : ℝ) : ℝ := cutTail 𝒮.fam.m_op r L * Real.sqrt M.repDim

lemma tailB_nonneg (r : ℝ) : 0 ≤ 𝒮.tailB r := mul_nonneg (cutTail_pos _ _ _).le (Real.sqrt_nonneg _)

variable {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r)

include hcut in
lemma fineStack_tail (hr : 0 ≤ r) (q : TorusConfig M (m * L)) (f : FineRow m L) :
    fnorm (𝒮.fineStack m q f - 𝒮.full.fineStack m q f) ≤ opC 𝒮.fam * 𝒮.tailB r := by
  unfold fineStack
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (fnorm_rowWeight_smul_le _).trans ?_
  simp_rw [← sub_smul, ← Complex.ofReal_sub]
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  simp_rw [fnorm_rho]
  rw [← Finset.sum_mul]
  unfold tailB
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (𝒮.kerX_tail m hcut hr f.2) (Real.sqrt_nonneg _)

include hcut in
lemma coarseStack_tail (V : TorusConfig M m) (E : CoarseRow m) :
    fnorm (𝒮.coarseStack m V E - 𝒮.full.coarseStack m V E) ≤ opC 𝒮.fam * 𝒮.tailB r := by
  unfold coarseStack
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine (fnorm_rowWeight_smul_le _).trans ?_
  simp_rw [← sub_smul, ← Complex.ofReal_sub]
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  simp_rw [fnorm_rho]
  rw [← Finset.sum_mul]
  unfold tailB
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (𝒮.kerX'_tail m hcut E.2) (Real.sqrt_nonneg _)

/-- A crude bound of a fine row. -/
lemma fnorm_fineStack_le (q : TorusConfig M (m * L)) (f : FineRow m L) :
    fnorm (𝒮.fineStack m q f) ≤ opC 𝒮.fam * Real.sqrt M.repDim := by
  unfold fineStack
  refine (fnorm_rowWeight_smul_le _).trans ((fnorm_sum_smul_le _ _ _).trans ?_)
  simp_rw [fnorm_rho]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (𝒮.kerX_row m f.2) (Real.sqrt_nonneg _)

lemma fnorm_coarseStack_le (V : TorusConfig M m) (E : CoarseRow m) :
    fnorm (𝒮.coarseStack m V E) ≤ opC 𝒮.fam * Real.sqrt M.repDim := by
  unfold coarseStack
  refine (fnorm_rowWeight_smul_le _).trans ((fnorm_sum_smul_le _ _ _).trans ?_)
  simp_rw [fnorm_rho]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (𝒮.kerX'_row m E.2) (Real.sqrt_nonneg _)

lemma fnorm_eq_rowChord (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    fnorm X = Real.sqrt (𝒮.fam.c0 / 8) * 𝒮.rowChord X := by
  have hc := 𝒮.fam.hc0
  unfold rowChord
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity), show 𝒮.fam.c0 / 8 * (8 / 𝒮.fam.c0) = 1 by field_simp,
    Real.sqrt_one, one_mul]
  rfl

lemma rowChord_nonneg (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : 0 ≤ 𝒮.rowChord X :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma sqrt_c0_le_one : Real.sqrt (𝒮.fam.c0 / 8) ≤ 1 :=
  Real.sqrt_le_one.mpr (by have := 𝒮.fam.hc0_le_one; linarith)

/-- A component index at least two is an index of the second part. -/
lemma exists_aux {i : Fin 4} (hi : ¬(i : ℕ) < 2) :
    ∃ j : Fin 2, i = ⟨j.1 + 2, Nat.add_lt_add_right j.2 2⟩ :=
  ⟨⟨i.1 - 2, by omega⟩, Fin.ext (by simp only; omega)⟩

lemma exists_direct {i : Fin 4} (hi : (i : ℕ) < 2) :
    ∃ j : Fin 2, i = ⟨j.1, Nat.lt_add_right 2 j.2⟩ :=
  ⟨⟨i.1, hi⟩, Fin.ext rfl⟩

lemma aux_index_decide (j : Fin 2) : decide ((⟨j.1 + 2, by omega⟩ : Fin 4) = 3) = decide (j = 1) := by
  fin_cases j <;> decide

include hcut in
/-- `|X'| ≤ C t'` on a row of the second part with an enabled mask. -/
lemma fnorm_coarseStack_masked {τ : ℝ} (hτ : 0 ≤ τ) (V : TorusConfig M m) (E : CoarseRow m)
    (hE : ¬(E.2.1 : ℕ) < 2) (hmask : 𝒮.coarseMask m τ V E) :
    fnorm (𝒮.coarseStack m V E) ≤ opC 𝒮.fam * (τ + 𝒮.tailB r) := by
  obtain ⟨g, i, Z⟩ := E
  obtain ⟨j, rfl⟩ := exists_aux hE
  have h1 := 𝒮.coarseStack_tail m hcut V (g, ⟨j.1 + 2, by omega⟩, Z)
  have h2 : fnorm (𝒮.full.coarseStack m V (g, ⟨j.1 + 2, by omega⟩, Z)) ≤
      2 * Real.exp 𝒮.fam.m_op * 𝒮.fam.C_M * τ := by
    unfold coarseStack
    refine (fnorm_rowWeight_smul_le _).trans ?_
    simp_rw [kerX'_full_eq]
    refine auxRow_masked_le 𝒮.fam m (𝒮.h + 1) j Z (fun y => V (coarseTurn m g y)) hτ ?_
    unfold coarseMask at hmask
    rwa [aux_index_decide] at hmask
  have h3 : 2 * Real.exp 𝒮.fam.m_op * 𝒮.fam.C_M ≤ opC 𝒮.fam := by
    unfold opC
    have h1 := Real.exp_pos 𝒮.fam.m_op
    have h2 := 𝒮.fam.hC_M
    nlinarith [mul_nonneg h1.le h2]
  have h4 := mul_le_mul_of_nonneg_right h3 hτ
  have h5 := fnorm_add_le (𝒮.coarseStack m V (g, ⟨j.1 + 2, by omega⟩, Z) -
    𝒮.full.coarseStack m V (g, ⟨j.1 + 2, by omega⟩, Z)) (𝒮.full.coarseStack m V (g, ⟨j.1 + 2, by omega⟩, Z))
  rw [sub_add_cancel] at h5
  linarith

include hcut in
/-- `|ζ| ≤ C t'`, `[SharpO4, (5.14)]`. -/
lemma fnorm_zeta_le {τ : ℝ} (hτ : 0 ≤ τ) (V : TorusConfig M m) (E : CoarseRow m) :
    fnorm (𝒮.zeta m τ V E) ≤ opC 𝒮.fam * (τ + 𝒮.tailB r) := by
  have hC := one_le_opC 𝒮.fam
  have hT := 𝒮.tailB_nonneg r
  have h0 : τ ≤ opC 𝒮.fam * (τ + 𝒮.tailB r) := by nlinarith
  unfold zeta
  simp only
  split_ifs with h1 h2 h2
  · rw [𝒮.fnorm_eq_rowChord]
    refine le_trans ?_ h0
    exact (mul_le_of_le_one_left (𝒮.rowChord_nonneg _) 𝒮.sqrt_c0_le_one).trans h2
  · rw [fnorm_smul, 𝒮.fnorm_eq_rowChord]
    have h3 : 0 < 𝒮.rowChord (𝒮.coarseStack m V E) := hτ.trans_lt (not_le.mp h2)
    rw [abs_of_nonneg (div_nonneg hτ h3.le)]
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left hτ 𝒮.sqrt_c0_le_one).trans h0)
    field_simp
  · exact 𝒮.fnorm_coarseStack_masked m hcut hτ V E h1 h2
  · rw [fnorm_zero]; exact mul_nonneg (by linarith) (by linarith)

/-- `|ν| ≤ (C / L) sup |ζ|`. -/
lemma fnorm_nuOf_le (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {B : ℝ}
    (hB : ∀ E, fnorm (ζ E) ≤ B) (hB0 : 0 ≤ B) (f : FineRow m L) :
    fnorm (𝒮.nuOf m ζ f) ≤ opC 𝒮.fam / L * B := by
  unfold nuOf
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (hB (f.1, E)) (abs_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (𝒮.kerMf_row m f.2) hB0

/-- `|w| ≤ C sup |ζ|`. -/
lemma fnorm_wOf_le (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {B : ℝ}
    (hB : ∀ E, fnorm (ζ E) ≤ B) (hB0 : 0 ≤ B) (o : ObsRow m) :
    fnorm (𝒮.wOf m ζ o) ≤ opC 𝒮.fam * B := by
  unfold wOf
  refine (fnorm_sum_smul_le _ _ _).trans ?_
  refine (Finset.sum_le_sum fun E _ => mul_le_mul_of_nonneg_left (hB (o.1, E)) (abs_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  simp_rw [kerMc_eq]
  exact mul_le_mul_of_nonneg_right (𝒮.kerX'_col m o.2) hB0

include hcut in
/-- Norm of a fine row of the second part in terms of the chords of the turned field. -/
lemma fnorm_fineStack_aux (hr : 0 ≤ r) (q : TorusConfig M (m * L)) (g : Fin 8) (j : Fin 2)
    (x : TorusSite (m * L)) :
    fnorm (𝒮.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x)) ≤
      (∑ k : Fin 2, ∑ y, |ellT 𝒮.fam (m * L) 𝒮.h j k (y - x)| *
        torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) (y, decide (k = 1))) +
        opC 𝒮.fam * 𝒮.tailB r := by
  have h1 := 𝒮.fineStack_tail m hcut hr q (g, ⟨j.1 + 2, by omega⟩, x)
  have h2 : fnorm (𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x)) ≤
      ∑ k : Fin 2, ∑ y, |ellT 𝒮.fam (m * L) 𝒮.h j k (y - x)| *
        torusBondChord M (m * L) (fun y => q (fineTurn m L g y)) (y, decide (k = 1)) := by
    unfold fineStack
    refine (fnorm_rowWeight_smul_le _).trans ?_
    simp_rw [kerX_full_eq]
    exact fnorm_auxRow_le 𝒮.fam (m * L) 𝒮.h j x (fun y => q (fineTurn m L g y))
  have h5 := fnorm_add_le (𝒮.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x) -
    𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x)) (𝒮.full.fineStack m q (g, ⟨j.1 + 2, by omega⟩, x))
  rw [sub_add_cancel] at h5
  linarith

end StepModel

end PCMMassGap
