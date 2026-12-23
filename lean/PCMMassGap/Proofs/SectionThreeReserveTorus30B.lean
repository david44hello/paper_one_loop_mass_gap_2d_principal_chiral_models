-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveKernel30B
import Mathlib

/-!
# Section 3, the core reserve: the kernels of a step on the torus

Row bounds, column bounds, ranges and truncation errors of the kernels `kerX`, `kerX'`, `kerMf`, `kerMc` of a
`StepModel` (`v1.tex` lines 941-957). `StepModel.full` is the same model with complete kernels.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical

set_option linter.unusedSectionVars false

/-- Size of the part of a kernel that is cut off at the distance `r`, in fine units. -/
noncomputable def cutTail (μ r : ℝ) (L : ℕ) : ℝ := Real.exp (-(μ * (r / L)))

lemma cutTail_pos (μ r : ℝ) (L : ℕ) : 0 < cutTail μ r L := Real.exp_pos _

lemma latScale_periodMul (m L : ℕ) (k : LatticeSite) :
    latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
  unfold latScale; ext <;> push_cast <;> ring

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- The same step with complete kernels. -/
def full : StepModel M L σ := { 𝒮 with cut := fun _ => True }

/-! ### 1. Bounds of cut kernels -/

/-- `ℓ¹` data of one row: the cut kernel and the tail. -/
lemma cut_row {n : ℕ} [NeZero n] {A d : LatticeSite → ℝ} {C : ℝ} {cut : LatticeSite → Prop}
    (hd : ∀ z, 0 ≤ d z) (hμ : 0 ≤ 𝒮.fam.m_op)
    (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (𝒮.fam.m_op * d z) ≤ C) :
    ∑ y : TorusSite n, |foldT n (fun p => if cut p then A p else 0) y| ≤ C :=
  foldT_abs_sum_le (AbsLe.of_cut (AbsLe.of_exp hμ hd h))

lemma cut_tail {n : ℕ} [NeZero n] {A d : LatticeSite → ℝ} {C ρ : ℝ} {cut : LatticeSite → Prop}
    (hd : ∀ z, 0 ≤ d z) (hμ : 0 ≤ 𝒮.fam.m_op)
    (h : ∀ S : Finset LatticeSite, ∑ z ∈ S, |A z| * Real.exp (𝒮.fam.m_op * d z) ≤ C)
    (hcut : ∀ z, ¬cut z → ρ ≤ d z) :
    ∑ y : TorusSite n, |foldT n (fun p => if cut p then A p else 0) y - foldT n A y| ≤
      C * Real.exp (-(𝒮.fam.m_op * ρ)) := by
  have hA := AbsLe.of_exp hμ hd h
  simp_rw [foldT_sub (AbsLe.of_cut (cut := cut) hA) hA]
  exact foldT_abs_sum_le (AbsLe.tail hμ h hcut)

lemma opC_half : 2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1) ≤ opC 𝒮.fam := by
  unfold opC
  have h1 := Real.exp_pos 𝒮.fam.m_op
  have h2 := 𝒮.fam.hC_M
  nlinarith [mul_nonneg h1.le h2]

lemma kerX_fold (e : Fin 4 × TorusSite (m * L)) (y : TorusSite (m * L)) : 𝒮.kerX m e y =
    foldT (m * L) (fun p => if 𝒮.cut (latDist (liftSite e.2) p) then
      𝒮.fam.X_ker 𝒮.h (e.1, liftSite e.2) p else 0) y := rfl

lemma kerX'_fold (e : Fin 4 × TorusSite m) (y : TorusSite m) : 𝒮.kerX' m e y =
    foldT m (fun p => if 𝒮.cut (L * latDist (liftSite e.2) p) then
      𝒮.fam.X_ker (𝒮.h + 1) (e.1, liftSite e.2) p else 0) y := rfl

lemma kerMf_fold (f : Fin 4 × TorusSite (m * L)) (E : Fin 4 × TorusSite m) : 𝒮.kerMf m f E =
    foldT m (fun p => if 𝒮.cut (L * siteDistToCoarse L (liftSite f.2) p) then
      𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (E.1, p) else 0) E.2 := rfl

/-! ### 2. The kernel `X_h` -/

lemma kerX_row (e : Fin 4 × TorusSite (m * L)) : ∑ y, |𝒮.kerX m e y| ≤ opC 𝒮.fam :=
  (𝒮.cut_row (cut := fun p => 𝒮.cut (latDist (liftSite e.2) p)) (fun z => latDist_nonneg' _ z)
    𝒮.fam.hm_op.le (X_ker_row 𝒮.fam 𝒮.h e.1 (liftSite e.2))).trans 𝒮.opC_half

variable {r : ℝ} (hcut : ∀ d : ℝ, 𝒮.cut d ↔ d ≤ r)

include hcut in
lemma kerX_tail (hr : 0 ≤ r) (e : Fin 4 × TorusSite (m * L)) :
    ∑ y, |𝒮.kerX m e y - 𝒮.full.kerX m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  have hf : ∀ y, 𝒮.full.kerX m e y = foldT (m * L) (𝒮.fam.X_ker 𝒮.h (e.1, liftSite e.2)) y := by
    intro y; simp [kerX, full, foldT]
  simp_rw [hf]
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  refine (𝒮.cut_tail (cut := fun p => 𝒮.cut (latDist (liftSite e.2) p)) (ρ := r / L)
    (fun z => latDist_nonneg' _ z) 𝒮.fam.hm_op.le
    (X_ker_row 𝒮.fam 𝒮.h e.1 (liftSite e.2)) fun z hz => ?_).trans ?_
  · rw [hcut] at hz
    exact (div_le_self hr hL).trans (not_le.mp hz).le
  · exact mul_le_mul_of_nonneg_right 𝒮.opC_half (cutTail_pos _ _ _).le

include hcut in
lemma kerX_supp {e : Fin 4 × TorusSite (m * L)} {y : TorusSite (m * L)} (h : 𝒮.kerX m e y ≠ 0) :
    torusL1Dist (m * L) e.2 y ≤ r := by
  rw [kerX_fold] at h
  obtain ⟨z, hz, h1⟩ := exists_of_foldT_ne_zero h
  have h2 : 𝒮.cut (latDist (liftSite e.2) z) := by
    by_contra hc; simp [hc] at h1
  have h3 := torusL1Dist_projTorus_le (n := m * L) (liftSite e.2) z
  rw [projTorus_lift, hz] at h3
  exact h3.trans ((hcut _).mp h2)

/-! ### 3. The kernels `X_{h+1}` and the coarse part of `M_h` -/

lemma kerX'_shift (i : Fin 4) : ShiftInv m m fun z y =>
    if 𝒮.cut (L * latDist z y) then 𝒮.fam.X_ker (𝒮.h + 1) (i, z) y else 0 := by
  intro k z y
  simp only [latDist_shift, X_ker_shift]

/-- `X_{h+1}` folded in its row variable. -/
lemma kerX'_transpose (i : Fin 4) (z y : TorusSite m) : 𝒮.kerX' m (i, z) y =
    foldT m (fun u => if 𝒮.cut (L * latDist u (liftSite y)) then
      𝒮.fam.X_ker (𝒮.h + 1) (i, u) (liftSite y) else 0) z :=
  foldT_transpose (𝒮.kerX'_shift m i) z y

/-- The coarse part of `M_h` is `X_{h+1}` (`[SharpO4, (4.8)]`). -/
lemma kerMc_eq (w : TorusSite m) (e : Fin 4 × TorusSite m) : 𝒮.kerMc m w e = 𝒮.kerX' m e w := by
  rw [show e = (e.1, e.2) from rfl, kerX'_transpose]
  refine tsum_congr fun k => ?_
  simp only [𝒮.fam.completion_4_8_V]
  rw [latDist_comm']

lemma kerX'_row (e : Fin 4 × TorusSite m) : ∑ y, |𝒮.kerX' m e y| ≤ opC 𝒮.fam :=
  (𝒮.cut_row (cut := fun p => 𝒮.cut (L * latDist (liftSite e.2) p)) (fun z => latDist_nonneg' _ z)
    𝒮.fam.hm_op.le (X_ker_row 𝒮.fam (𝒮.h + 1) e.1 (liftSite e.2))).trans 𝒮.opC_half

lemma kerX'_col (y : TorusSite m) : ∑ e, |𝒮.kerX' m e y| ≤ opC 𝒮.fam := by
  rw [Fintype.sum_prod_type]
  simp_rw [kerX'_transpose]
  calc ∑ i : Fin 4, ∑ z : TorusSite m, |foldT m (fun u => if 𝒮.cut (L * latDist u (liftSite y)) then
        𝒮.fam.X_ker (𝒮.h + 1) (i, u) (liftSite y) else 0) z|
      ≤ ∑ _i : Fin 4, 2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1) :=
        Finset.sum_le_sum fun i _ => 𝒮.cut_row (cut := fun p => 𝒮.cut (L * latDist p (liftSite y)))
          (fun z => latDist_nonneg' (liftSite y) z) 𝒮.fam.hm_op.le
          (X_ker_col 𝒮.fam (𝒮.h + 1) i (liftSite y))
    _ = opC 𝒮.fam := by unfold opC; simp; ring

include hcut in
lemma not_cut_coarse {d : ℝ} (hd : ¬𝒮.cut (L * d)) : r / L ≤ d := by
  rw [hcut] at hd
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  rw [div_le_iff₀ hL, mul_comm]; exact (not_le.mp hd).le

include hcut in
lemma kerX'_tail (e : Fin 4 × TorusSite m) :
    ∑ y, |𝒮.kerX' m e y - 𝒮.full.kerX' m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  have hf : ∀ y, 𝒮.full.kerX' m e y = foldT m (𝒮.fam.X_ker (𝒮.h + 1) (e.1, liftSite e.2)) y := by
    intro y; simp [kerX', full, foldT]
  simp_rw [hf]
  refine (𝒮.cut_tail (cut := fun p => 𝒮.cut (L * latDist (liftSite e.2) p)) (ρ := r / L)
    (fun z => latDist_nonneg' _ z) 𝒮.fam.hm_op.le
    (X_ker_row 𝒮.fam (𝒮.h + 1) e.1 (liftSite e.2)) fun z hz => 𝒮.not_cut_coarse hcut hz).trans ?_
  exact mul_le_mul_of_nonneg_right 𝒮.opC_half (cutTail_pos _ _ _).le

lemma kerX'_full_transpose (i : Fin 4) (z y : TorusSite m) : 𝒮.full.kerX' m (i, z) y =
    foldT m (fun u => 𝒮.fam.X_ker (𝒮.h + 1) (i, u) (liftSite y)) z := by
  rw [kerX'_transpose]; simp [full, foldT]

include hcut in
lemma kerX'_col_tail (y : TorusSite m) :
    ∑ e, |𝒮.kerX' m e y - 𝒮.full.kerX' m e y| ≤ opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by
  rw [Fintype.sum_prod_type]
  simp_rw [kerX'_full_transpose, kerX'_transpose]
  calc _ ≤ ∑ _i : Fin 4, 2 * (Real.exp 𝒮.fam.m_op + 1) * (𝒮.fam.C_M + 1) * cutTail 𝒮.fam.m_op r L :=
        Finset.sum_le_sum fun i _ => 𝒮.cut_tail
          (cut := fun p => 𝒮.cut (L * latDist p (liftSite y))) (ρ := r / L)
          (fun z => latDist_nonneg' (liftSite y) z) 𝒮.fam.hm_op.le
          (X_ker_col 𝒮.fam (𝒮.h + 1) i (liftSite y)) fun z hz => by
            rw [latDist_comm']; exact 𝒮.not_cut_coarse hcut hz
    _ = opC 𝒮.fam * cutTail 𝒮.fam.m_op r L := by unfold opC; simp; ring

include hcut in
lemma kerX'_supp {e : Fin 4 × TorusSite m} {y : TorusSite m} (h : 𝒮.kerX' m e y ≠ 0) :
    L * torusL1Dist m e.2 y ≤ r := by
  rw [kerX'_fold] at h
  obtain ⟨z, hz, h1⟩ := exists_of_foldT_ne_zero h
  have h2 : 𝒮.cut (L * latDist (liftSite e.2) z) := by
    by_contra hc; simp [hc] at h1
  have h3 := torusL1Dist_projTorus_le (n := m) (liftSite e.2) z
  rw [projTorus_lift, hz] at h3
  exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg L)).trans ((hcut _).mp h2)

/-! ### 4. The fine part of `M_h` -/

lemma kerMf_shift (i j : Fin 4) : ShiftInv (m * L) m fun x z =>
    if 𝒮.cut (L * siteDistToCoarse L x z) then 𝒮.fam.M_fine 𝒮.h (i, x) (j, z) else 0 := by
  intro k x z
  have h := 𝒮.fam.M_translation 𝒮.h i j x z (latScale (m : ℤ) k)
  simp only [latScale_periodMul, siteDistToCoarse_shift]
  congr 1

lemma kerMf_transpose (i j : Fin 4) (x : TorusSite (m * L)) (z : TorusSite m) :
    𝒮.kerMf m (i, x) (j, z) = foldT (m * L) (fun u => if 𝒮.cut (L * siteDistToCoarse L u (liftSite z)) then
      𝒮.fam.M_fine 𝒮.h (i, u) (j, liftSite z) else 0) x :=
  foldT_transpose (𝒮.kerMf_shift m i j) x z

lemma kerMf_full_eq (f : Fin 4 × TorusSite (m * L)) (E : Fin 4 × TorusSite m) :
    𝒮.full.kerMf m f E = foldT m (fun p => 𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (E.1, p)) E.2 := by
  simp [kerMf, full, foldT]

lemma kerMf_full_transpose (i j : Fin 4) (x : TorusSite (m * L)) (z : TorusSite m) :
    𝒮.full.kerMf m (i, x) (j, z) =
      foldT (m * L) (fun u => 𝒮.fam.M_fine 𝒮.h (i, u) (j, liftSite z)) x := by
  rw [kerMf_transpose]; simp [full, foldT]

lemma four_C_M : 4 * 𝒮.fam.C_M ≤ opC 𝒮.fam := by
  have := four_C_M_le_opC 𝒮.fam
  have := 𝒮.fam.hC_M
  linarith

lemma L_pos : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L

lemma kerMf_row (f : Fin 4 × TorusSite (m * L)) : ∑ E, |𝒮.kerMf m f E| ≤ opC 𝒮.fam / L := by
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _j : Fin 4, 𝒮.fam.C_M / L := Finset.sum_le_sum fun j _ =>
        𝒮.cut_row (cut := fun p => 𝒮.cut (L * siteDistToCoarse L (liftSite f.2) p))
          (fun z => siteDistToCoarse_nonneg _ z) 𝒮.fam.hm_op.le (M_fine_row 𝒮.fam 𝒮.h f.1 j (liftSite f.2))
    _ = 4 * 𝒮.fam.C_M / L := by simp; ring
    _ ≤ opC 𝒮.fam / L := div_le_div_of_nonneg_right 𝒮.four_C_M L_pos.le

lemma kerMf_col (E : Fin 4 × TorusSite m) : ∑ f, |𝒮.kerMf m f E| ≤ opC 𝒮.fam * L := by
  obtain ⟨j, Z⟩ := E
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _i : Fin 4, 𝒮.fam.C_M * L := Finset.sum_le_sum fun i _ => by
        simp_rw [kerMf_transpose]
        exact 𝒮.cut_row (cut := fun p => 𝒮.cut (L * siteDistToCoarse L p (liftSite Z)))
          (fun z => siteDistToCoarse_nonneg z _) 𝒮.fam.hm_op.le (M_fine_col 𝒮.fam 𝒮.h i j (liftSite Z))
    _ = 4 * 𝒮.fam.C_M * L := by simp; ring
    _ ≤ opC 𝒮.fam * L := mul_le_mul_of_nonneg_right 𝒮.four_C_M L_pos.le

include hcut in
lemma kerMf_row_tail (f : Fin 4 × TorusSite (m * L)) :
    ∑ E, |𝒮.kerMf m f E - 𝒮.full.kerMf m f E| ≤ opC 𝒮.fam / L * cutTail 𝒮.fam.m_op r L := by
  rw [Fintype.sum_prod_type]
  simp_rw [kerMf_full_eq]
  calc _ ≤ ∑ _j : Fin 4, 𝒮.fam.C_M / L * cutTail 𝒮.fam.m_op r L := Finset.sum_le_sum fun j _ =>
        𝒮.cut_tail (cut := fun p => 𝒮.cut (L * siteDistToCoarse L (liftSite f.2) p)) (ρ := r / L)
          (fun z => siteDistToCoarse_nonneg _ z) 𝒮.fam.hm_op.le (M_fine_row 𝒮.fam 𝒮.h f.1 j (liftSite f.2))
          fun z hz => 𝒮.not_cut_coarse hcut hz
    _ = 4 * 𝒮.fam.C_M / L * cutTail 𝒮.fam.m_op r L := by simp; ring
    _ ≤ opC 𝒮.fam / L * cutTail 𝒮.fam.m_op r L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right 𝒮.four_C_M L_pos.le) (cutTail_pos _ _ _).le

include hcut in
lemma kerMf_col_tail (E : Fin 4 × TorusSite m) :
    ∑ f, |𝒮.kerMf m f E - 𝒮.full.kerMf m f E| ≤ opC 𝒮.fam * L * cutTail 𝒮.fam.m_op r L := by
  obtain ⟨j, Z⟩ := E
  rw [Fintype.sum_prod_type]
  calc _ ≤ ∑ _i : Fin 4, 𝒮.fam.C_M * L * cutTail 𝒮.fam.m_op r L := Finset.sum_le_sum fun i _ => by
        simp_rw [kerMf_full_transpose, kerMf_transpose]
        exact 𝒮.cut_tail (cut := fun p => 𝒮.cut (L * siteDistToCoarse L p (liftSite Z))) (ρ := r / L)
          (fun z => siteDistToCoarse_nonneg z _) 𝒮.fam.hm_op.le (M_fine_col 𝒮.fam 𝒮.h i j (liftSite Z))
          fun z hz => 𝒮.not_cut_coarse hcut hz
    _ = 4 * 𝒮.fam.C_M * L * cutTail 𝒮.fam.m_op r L := by simp; ring
    _ ≤ opC 𝒮.fam * L * cutTail 𝒮.fam.m_op r L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right 𝒮.four_C_M L_pos.le) (cutTail_pos _ _ _).le

lemma latDist_scale_le (x p : LatticeSite) :
    latDist x (latScale (L : ℤ) p) ≤ L * siteDistToCoarse L x p + L := by
  have hL : (0 : ℝ) < L := L_pos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have key : ∀ a b : ℤ, |(a : ℝ) - L * b| ≤
      L * |((a : ℝ) - blockCenterOffset L) / L - b| + blockCenterOffset L := by
    intro a b
    have h1 : L * |((a : ℝ) - blockCenterOffset L) / L - b| = |(a : ℝ) - blockCenterOffset L - L * b| := by
      rw [← abs_of_pos hL, ← abs_mul, abs_of_pos hL]
      congr 1; field_simp
    have h2 : 0 ≤ blockCenterOffset L := by unfold blockCenterOffset; linarith
    rw [h1]
    calc |(a : ℝ) - L * b| = |((a : ℝ) - blockCenterOffset L - L * b) + blockCenterOffset L| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_of_nonneg h2])
  have h1 := key x.1 p.1
  have h2 := key x.2 p.2
  unfold latDist latScale siteDistToCoarse
  push_cast
  have h3 : blockCenterOffset L + blockCenterOffset L = L - 1 := by unfold blockCenterOffset; ring
  linarith

include hcut in
lemma kerMf_supp {f : Fin 4 × TorusSite (m * L)} {E : Fin 4 × TorusSite m} (h : 𝒮.kerMf m f E ≠ 0) :
    torusL1Dist (m * L) f.2 (blockCorner m L E.2) ≤ r + L := by
  rw [kerMf_fold] at h
  obtain ⟨z, hz, h1⟩ := exists_of_foldT_ne_zero h
  have h2 : 𝒮.cut (L * siteDistToCoarse L (liftSite f.2) z) := by
    by_contra hc; simp [hc] at h1
  have h3 := torusL1Dist_projTorus_le (n := m * L) (liftSite f.2) (latScale (L : ℤ) z)
  have h4 : projTorus (m * L) (latScale (L : ℤ) z) = blockCorner m L E.2 := by
    rw [← hz]
    have key : ∀ a : ℤ, (((L : ℤ) * a : ℤ) : ZMod (m * L)) = (((a : ZMod m).val * L : ℕ) : ZMod (m * L)) := by
      intro a
      have e1 : (((a : ZMod m).val * L : ℕ) : ZMod (m * L)) = ((((a : ZMod m).val : ℤ) * L : ℤ) : ZMod (m * L)) := by
        push_cast; ring
      rw [e1, ZMod.intCast_eq_intCast_iff, ZMod.val_intCast]
      have e2 : (a % (m : ℤ)) * L = (L : ℤ) * a - (m * L : ℕ) * (a / m) := by
        have := Int.emod_add_mul_ediv a m
        push_cast
        linear_combination (L : ℤ) * this
      rw [e2]
      exact Int.modEq_sub_modulus_mul_iff.mpr rfl
    exact Prod.ext (key z.1) (key z.2)
  rw [projTorus_lift, h4] at h3
  refine h3.trans ((latDist_scale_le _ _).trans ?_)
  have := (hcut _).mp h2
  linarith

end StepModel

end PCMMassGap
