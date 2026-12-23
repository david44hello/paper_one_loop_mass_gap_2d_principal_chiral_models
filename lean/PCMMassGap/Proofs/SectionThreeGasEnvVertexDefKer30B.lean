-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasEnvVertexObs30B
public import PCMMassGap.Proofs.SectionThreeReserveGram30B
import Mathlib

/-!
# Section 3, the gas of one step: the kernels of the numerical defect

For complete kernels `M_f* X = X'* Q` and `(1 - M* M) X' = 0`. The cut kernels satisfy both up to `C exp(-c R)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology
open MeasureTheory Classical Filter

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `M_f* X - X'* Q`. -/
noncomputable def defFine (e : Fin 4 × TorusSite m) (x : TorusSite (m * L)) : ℝ :=
  ∑ f, 𝒮.kerMf m f e * 𝒮.kerX m f x - ∑ w, 𝒮.kerX' m e w * torusQ smoothL5Profile1D L m w x

/-- `M* M`. -/
noncomputable def defGram (e E : Fin 4 × TorusSite m) : ℝ :=
  ∑ f, 𝒮.kerMf m f e * 𝒮.kerMf m f E + ∑ w, 𝒮.kerX' m e w * 𝒮.kerX' m E w

/-- `(1 - M* M) X'`. -/
noncomputable def defOut (e : Fin 4 × TorusSite m) (Z : TorusSite m) : ℝ :=
  𝒮.kerX' m e Z - ∑ E, 𝒮.defGram m e E * 𝒮.kerX' m E Z

lemma envv_torusQ_row (hL : 6 ≤ L) (w : TorusSite m) : ∑ x, |torusQ smoothL5Profile1D L m w x| ≤ 1 := by
  have h1 : ∀ x, |torusQ smoothL5Profile1D L m w x| = torusQ smoothL5Profile1D L m w x := fun x => by
    refine abs_of_nonneg ?_
    rw [torusQ_eq_sum hL]
    exact Finset.sum_nonneg fun p _ => mul_nonneg (smoothL5BumpWeight_nonneg L hL p) (by split_ifs <;> norm_num)
  simp_rw [h1]
  have h2 := torusQ_apply_eq hL m w fun _ => 1
  simp only [mul_one] at h2
  rw [h2, smoothL5BumpWeight_sum L hL]

lemma envv_defGram_full (e : Fin 4 × TorusSite m) (Z : TorusSite m) :
    ∑ E, 𝒮.full.defGram m e E * 𝒮.full.kerX' m E Z = 𝒮.full.kerX' m e Z := by
  have h1 : ∀ E, 𝒮.full.defGram m e E = (if e = E then 1 else 0) - ∑ s, 𝒮.kerN m s e * 𝒮.kerN m s E := fun E => by
    have := 𝒮.torus_completion m e E
    unfold defGram; linarith
  simp_rw [h1, sub_mul, Finset.sum_sub_distrib]
  have h2 : ∑ E, (∑ s, 𝒮.kerN m s e * 𝒮.kerN m s E) * 𝒮.full.kerX' m E Z = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, 𝒮.torus_NX m, mul_zero]
  rw [h2]; simp

variable {rn : ℕ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ (rn : ℝ))

include hcut in
lemma envv_defFine_le (hL : 6 ≤ L) (e : Fin 4 × TorusSite m) :
    ∑ x, |𝒮.defFine m e x| ≤ 3 * opC 𝒮.fam ^ 2 * L * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hC1 := one_le_opC 𝒮.fam
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h1 := envv_two_diff (𝒮.full.kerMf_col m e) (𝒮.kerMf_col_tail m hcut e) (𝒮.kerX_row m)
    (𝒮.kerX_tail m hcut (Nat.cast_nonneg rn)) hC (mul_nonneg hC hτ)
  have h2 := envv_two_diff (𝒮.full.kerX'_row m e) (𝒮.kerX'_tail m hcut e) (envv_torusQ_row m hL)
    (fun w => by simp : ∀ w, ∑ x, |torusQ smoothL5Profile1D L m w x - torusQ smoothL5Profile1D L m w x| ≤ 0)
    zero_le_one le_rfl
  have h3 : ∀ x, 𝒮.defFine m e x =
      (∑ f, 𝒮.kerMf m f e * 𝒮.kerX m f x - ∑ f, 𝒮.full.kerMf m f e * 𝒮.full.kerX m f x) -
      (∑ w, 𝒮.kerX' m e w * torusQ smoothL5Profile1D L m w x -
        ∑ w, 𝒮.full.kerX' m e w * torusQ smoothL5Profile1D L m w x) := fun x => by
    unfold defFine; rw [𝒮.torus_MX m hL]; ring
  simp_rw [h3]
  refine (Finset.sum_le_sum fun x _ => abs_sub _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  rw [show opC 𝒮.full.fam = opC 𝒮.fam from rfl]
  have h4 : opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 * L := by
    calc opC 𝒮.fam = opC 𝒮.fam * 1 * 1 := by ring
      _ ≤ opC 𝒮.fam * opC 𝒮.fam * L := by gcongr
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_right h4 hτ
  calc _ = 2 * (opC 𝒮.fam ^ 2 * L * cutTail 𝒮.fam.m_op rn L) + opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L := by ring
    _ ≤ _ := by linarith

lemma envv_defGram_row (e : Fin 4 × TorusSite m) (hL : 6 ≤ L) :
    ∑ E, |𝒮.defGram m e E| ≤ 2 * opC 𝒮.fam ^ 2 * L := by
  have hC := (opC_pos 𝒮.fam).le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have key : ∀ {ι : Type} [Fintype ι] {A : ι → ℝ} {B : ι → Fin 4 × TorusSite m → ℝ} {a : ℝ}, ∑ i, |A i| ≤ a →
      (∀ i, ∑ E, |B i E| ≤ opC 𝒮.fam) → ∑ E, |∑ i, A i * B i E| ≤ a * opC 𝒮.fam := by
    intro ι _ A B a hA hB
    calc _ ≤ ∑ E, ∑ i, |A i| * |B i E| := Finset.sum_le_sum fun E _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (abs_mul _ _).le)
      _ = ∑ i, |A i| * ∑ E, |B i E| := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i, |A i| * opC 𝒮.fam := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hB i) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hA hC
  have h1 := key (𝒮.kerMf_col m e) fun f => 𝒮.kerMf_row_one m f
  have h2 := key (B := fun w E => 𝒮.kerX' m E w) (𝒮.kerX'_row m e) fun w => 𝒮.kerX'_col m w
  unfold defGram
  refine (Finset.sum_le_sum fun E _ => abs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  have h3 : opC 𝒮.fam * opC 𝒮.fam ≤ opC 𝒮.fam ^ 2 * L := by
    rw [← sq]; exact le_mul_of_one_le_right (by positivity) hL1
  calc _ = opC 𝒮.fam ^ 2 * L + opC 𝒮.fam * opC 𝒮.fam := by ring
    _ ≤ _ := by linarith

include hcut in
lemma envv_defGram_tail (e : Fin 4 × TorusSite m) (hL : 6 ≤ L) :
    ∑ E, |𝒮.defGram m e E - 𝒮.full.defGram m e E| ≤ 4 * opC 𝒮.fam ^ 2 * L * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h1 := envv_two_diff (𝒮.full.kerMf_col m e) (𝒮.kerMf_col_tail m hcut e) (fun f => 𝒮.kerMf_row_one m f)
    (fun f => (𝒮.kerMf_row_tail m hcut f).trans (mul_le_mul_of_nonneg_right (div_le_self hC hL1) hτ))
    hC (mul_nonneg hC hτ)
  have h2 := envv_two_diff (B := fun w E => 𝒮.kerX' m E w) (B' := fun w E => 𝒮.full.kerX' m E w)
    (𝒮.full.kerX'_row m e) (𝒮.kerX'_tail m hcut e) (fun w => 𝒮.kerX'_col m w) (fun w => 𝒮.kerX'_col_tail m hcut w)
    hC (mul_nonneg hC hτ)
  have h3 : ∀ E, 𝒮.defGram m e E - 𝒮.full.defGram m e E =
      (∑ f, 𝒮.kerMf m f e * 𝒮.kerMf m f E - ∑ f, 𝒮.full.kerMf m f e * 𝒮.full.kerMf m f E) +
      (∑ w, 𝒮.kerX' m e w * 𝒮.kerX' m E w - ∑ w, 𝒮.full.kerX' m e w * 𝒮.full.kerX' m E w) := fun E => by
    unfold defGram; ring
  simp_rw [h3]
  refine (Finset.sum_le_sum fun E _ => abs_add_le _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add h1 h2).trans ?_
  rw [show opC 𝒮.full.fam = opC 𝒮.fam from rfl]
  have h4 : opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L ≤ opC 𝒮.fam ^ 2 * L * cutTail 𝒮.fam.m_op rn L :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hL1) hτ
  calc _ = 2 * (opC 𝒮.fam ^ 2 * L * cutTail 𝒮.fam.m_op rn L) + 2 * (opC 𝒮.fam ^ 2 * cutTail 𝒮.fam.m_op rn L) := by ring
    _ ≤ _ := by linarith

include hcut in
lemma envv_defOut_le (e : Fin 4 × TorusSite m) (hL : 6 ≤ L) :
    ∑ Z, |𝒮.defOut m e Z| ≤ 7 * opC 𝒮.fam ^ 3 * L * cutTail 𝒮.fam.m_op rn L := by
  have hC := (opC_pos 𝒮.fam).le
  have hC1 := one_le_opC 𝒮.fam
  have hτ := (cutTail_pos 𝒮.fam.m_op rn L).le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have h1 := envv_two_diff (𝒮.full.envv_defGram_row m e hL) (𝒮.envv_defGram_tail m hcut e hL) (𝒮.kerX'_row m)
    (𝒮.kerX'_tail m hcut) hC (mul_nonneg hC hτ)
  have h3 : ∀ Z, 𝒮.defOut m e Z = (𝒮.kerX' m e Z - 𝒮.full.kerX' m e Z) -
      (∑ E, 𝒮.defGram m e E * 𝒮.kerX' m E Z - ∑ E, 𝒮.full.defGram m e E * 𝒮.full.kerX' m E Z) := fun Z => by
    unfold defOut; rw [𝒮.envv_defGram_full m]; ring
  simp_rw [h3]
  refine (Finset.sum_le_sum fun Z _ => abs_sub _ _).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add (𝒮.kerX'_tail m hcut e) h1).trans ?_
  rw [show opC 𝒮.full.fam = opC 𝒮.fam from rfl]
  have h4 : opC 𝒮.fam ≤ opC 𝒮.fam ^ 3 * L := by
    calc opC 𝒮.fam = opC 𝒮.fam * 1 * 1 := by ring
      _ ≤ opC 𝒮.fam * opC 𝒮.fam ^ 2 * L := by gcongr; exact one_le_pow₀ hC1
      _ = _ := by ring
  have h5 := mul_le_mul_of_nonneg_right h4 hτ
  calc _ = opC 𝒮.fam * cutTail 𝒮.fam.m_op rn L + 6 * (opC 𝒮.fam ^ 3 * L * cutTail 𝒮.fam.m_op rn L) := by ring
    _ ≤ _ := by linarith

/-! ### Ranges -/

include hcut in
lemma envv_near_X' {e : Fin 4 × TorusSite m} {Z : TorusSite m} (h : 𝒮.kerX' m e Z ≠ 0) :
    L * torusSiteDist m e.2 Z ≤ rn := by
  have h1 := 𝒮.kerX'_supp m hcut h
  rw [torusL1Dist_eq_cast] at h1
  exact_mod_cast h1

include hcut in
lemma envv_near_Mf {f : Fin 4 × TorusSite (m * L)} {e : Fin 4 × TorusSite m} (h : 𝒮.kerMf m f e ≠ 0) :
    torusSiteDist (m * L) f.2 (blockCorner m L e.2) ≤ rn + L := by
  have h1 := 𝒮.kerMf_supp m hcut h
  rw [torusL1Dist_eq_cast] at h1
  exact_mod_cast h1

include hcut in
lemma envv_near_defFine (hL : 6 ≤ L) {e : Fin 4 × TorusSite m} {x : TorusSite (m * L)} (h : 𝒮.defFine m e x ≠ 0) :
    torusSiteDist (m * L) (blockCorner m L e.2) x ≤ 2 * rn + 2 * L := by
  by_contra hcon
  refine h ?_
  have h1 : ∀ f, 𝒮.kerMf m f e * 𝒮.kerX m f x = 0 := fun f => by
    by_contra h0
    have h2 := 𝒮.envv_near_Mf m hcut (left_ne_zero_of_mul h0)
    have h3 := 𝒮.kerX_supp m hcut (right_ne_zero_of_mul h0)
    rw [torusL1Dist_eq_cast] at h3
    have h3' : torusSiteDist (m * L) f.2 x ≤ rn := by exact_mod_cast h3
    have h4 := torusSiteDist_triangle (m * L) (blockCorner m L e.2) f.2 x
    rw [torusSiteDist_symm (m * L) (blockCorner m L e.2) f.2] at h4
    omega
  have h2 : ∀ w, 𝒮.kerX' m e w * torusQ smoothL5Profile1D L m w x = 0 := fun w => by
    by_contra h0
    have h3 := 𝒮.envv_near_X' m hcut (left_ne_zero_of_mul h0)
    have h4 := secg_torusQ_support hL (right_ne_zero_of_mul h0)
    have h5 := envv_corner_dist (L := L) e.2 w
    have h6 : torusSiteDist (m * L) (blockCorner m L w) x ≤ 2 * L := envv_same_block ((blockOf_corner w).trans h4.symm)
    have h7 := torusSiteDist_triangle (m * L) (blockCorner m L e.2) (blockCorner m L w) x
    omega
  unfold defFine
  simp only [h1, h2, Finset.sum_const_zero, sub_zero]

include hcut in
lemma envv_near_defGram {e E : Fin 4 × TorusSite m} (h : 𝒮.defGram m e E ≠ 0) :
    L * torusSiteDist m e.2 E.2 ≤ 2 * rn + 4 * L := by
  by_contra hcon
  refine h ?_
  have h1 : ∀ f, 𝒮.kerMf m f e * 𝒮.kerMf m f E = 0 := fun f => by
    by_contra h0
    have h2 := 𝒮.envv_near_Mf m hcut (left_ne_zero_of_mul h0)
    have h3 := 𝒮.envv_near_Mf m hcut (right_ne_zero_of_mul h0)
    have h4 := torusSiteDist_triangle (m * L) (blockCorner m L e.2) f.2 (blockCorner m L E.2)
    rw [torusSiteDist_symm (m * L) (blockCorner m L e.2) f.2] at h4
    have h5 := envv_block_dist (blockCorner m L e.2) (blockCorner m L E.2)
    rw [blockOf_corner, blockOf_corner] at h5
    omega
  have h2 : ∀ w, 𝒮.kerX' m e w * 𝒮.kerX' m E w = 0 := fun w => by
    by_contra h0
    have h3 := 𝒮.envv_near_X' m hcut (left_ne_zero_of_mul h0)
    have h4 := 𝒮.envv_near_X' m hcut (right_ne_zero_of_mul h0)
    have h5 := torusSiteDist_triangle m e.2 w E.2
    rw [torusSiteDist_symm m w E.2] at h5
    have h6 := Nat.mul_le_mul_left L h5
    rw [Nat.mul_add] at h6
    omega
  unfold defGram
  simp only [h1, h2, Finset.sum_const_zero, add_zero]

include hcut in
lemma envv_near_defOut {e : Fin 4 × TorusSite m} {Z : TorusSite m} (h : 𝒮.defOut m e Z ≠ 0) :
    L * torusSiteDist m e.2 Z ≤ 3 * rn + 4 * L := by
  by_contra hcon
  refine h ?_
  have h1 : 𝒮.kerX' m e Z = 0 := by
    by_contra h0
    have := 𝒮.envv_near_X' m hcut h0
    omega
  have h2 : ∀ E, 𝒮.defGram m e E * 𝒮.kerX' m E Z = 0 := fun E => by
    by_contra h0
    have h3 := 𝒮.envv_near_defGram m hcut (left_ne_zero_of_mul h0)
    have h4 := 𝒮.envv_near_X' m hcut (right_ne_zero_of_mul h0)
    have h5 := Nat.mul_le_mul_left L (torusSiteDist_triangle m e.2 E.2 Z)
    rw [Nat.mul_add] at h5
    omega
  unfold defOut
  simp only [h1, h2, Finset.sum_const_zero, sub_zero]

/-! ### The matrices -/

/-- `M_f* X q + X'* √(1/8) (V - Q q) - X' V` in terms of the fine spins. -/
lemma envv_defFine_mat (hL : 6 ≤ L) (hw : ∀ p, 𝒮.spec.b_wt p = smoothL5BumpWeight L p) (q : TorusConfig M (m * L))
    (F : CoarseRow m) : (∑ f, 𝒮.kerMf m f F.2 • 𝒮.fineStack m q (F.1, f)) -
      ∑ w, 𝒮.kerX' m F.2 w • (rowWeight • 𝒮.blockMean m q (coarseTurn m F.1 w)) =
      ∑ x, (rowWeight * 𝒮.defFine m F.2 x) • M.ρ (q (fineTurn m L F.1 x)) := by
  simp_rw [𝒮.blockMean_turn m hL hw]
  unfold fineStack defFine
  simp only [real_smul_mat, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w x => (𝒮.kerX' m F.2 w * (rowWeight *
    torusQ smoothL5Profile1D L m w x)) • M.ρ (q (fineTurn m L F.1 x))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun f _ => by ring
  · exact Finset.sum_congr rfl fun f _ => by ring

/-- `M* M` on a coarse stack. -/
lemma envv_defGram_mat (ζ : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (F : CoarseRow m) :
    𝒮.adjOf m (𝒮.nuOf m ζ) (𝒮.wOf m ζ) F = ∑ E, 𝒮.defGram m F.2 E • ζ (F.1, E) := by
  unfold adjOf nuOf wOf defGram
  simp only [real_smul_mat, Finset.smul_sum, smul_smul, 𝒮.kerMc_eq]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun w E => (𝒮.kerX' m F.2 w * 𝒮.kerX' m E w) • ζ (F.1, E)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← add_smul]

/-- `(1 - M* M) X' V` in terms of the output spins. -/
lemma envv_defOut_mat (V : TorusConfig M m) (F : CoarseRow m) :
    𝒮.coarseStack m V F - ∑ E, 𝒮.defGram m F.2 E • 𝒮.coarseStack m V (F.1, E) =
      ∑ Z, (rowWeight * 𝒮.defOut m F.2 Z) • M.ρ (V (coarseTurn m F.1 Z)) := by
  unfold coarseStack defOut
  simp only [real_smul_mat, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [← Finset.sum_smul, ← sub_smul]
  congr 1
  rw [mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun f _ => by ring

end StepModel

end PCMMassGap
