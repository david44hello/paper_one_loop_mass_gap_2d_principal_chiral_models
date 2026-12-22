-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitSquare30B
import Mathlib

/-!
# Section 3, the canonical orbit: the stationary point of the linear rows

For one color the affine rows are linear in a coarse field `u`. Their stationary point is `P_h u - û`, where `û` is
constant on blocks, and at this point all rows vanish (`[SharpO4, (4.9)]`, `v1.tex` lines 1167-1185).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

section Linear

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
  (u : LatticeSite → ℝ)

/-- Linear part of `X' = X_{h+1} V` for one color. -/
noncomputable def lCoarse (g : Fin 8) (e : Fin 4) (Y : LatticeSite) : ℝ :=
  ∑' Z, fam.X_ker (h + 1) (e, Y) Z * u (tC g Z)

/-- Linear part of the affine fine rows, without the weight of the turn. -/
noncomputable def lAffF (g : Fin 8) (e : Fin 4) (x : LatticeSite) : ℝ :=
  (∑' y, fam.X_ker h (e, x) y * u (blk L (tF L g y))) -
    ∑ e' : Fin 4, ∑' Z, fam.M_fine h (e, x) (e', Z) * lCoarse fam h u g e' Z

/-- Linear part of the affine observation rows, without the weight of the turn. -/
noncomputable def lAffO (g : Fin 8) (Y : LatticeSite) : ℝ :=
  -∑ e' : Fin 4, ∑' Z, fam.X_ker (h + 1) (e', Z) Y * lCoarse fam h u g e' Z

/-- The displacement `P_h u - û`. -/
noncomputable def lPhi (x : LatticeSite) : ℝ := (∑' Y, fam.P h x Y * u Y) - u (blk L x)

/-- Linear part of the gradient. -/
noncomputable def lGrad (x : LatticeSite) : ℝ :=
  1 / 8 * (∑ g : Fin 8, ∑ e : Fin 4, ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * lAffF fam h u g e y) -
    1 / 8 * ∑ g : Fin 8, blockAvgKernel smoothL5Profile1D L (blk L x) x *
      lAffO fam h u g (tC (gInv g) (blk L x))

lemma X_rowB (h : ℕ) (e : Fin 4) : RowB (fun x y => fam.X_ker h (e, x) y) (rowConst fam.m_op fam.C_M) :=
  fun x S => le_trans (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_oc _ _)))) (X_row_le fam h e x S)

lemma M_rowB (h : ℕ) (e e' : Fin 4) :
    RowB (fun x Z => fam.M_fine h (e, x) (e', Z)) (rowConst fam.m_op fam.C_M) :=
  fun x S => le_trans (Finset.sum_le_sum fun y _ => le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (div_nonneg (latDist_nonneg_oc _ _) (Nat.cast_nonneg _)))))
    (M_row_le fam h e e' x S)

lemma X_colB (h : ℕ) (e : Fin 4) : RowB (fun x y => fam.X_ker h (e, y) x) (rowConst fam.m_op fam.C_M) :=
  fun x S => by
    classical
    have h1 := X_rowB fam h e x (S.image (reflE x))
    rw [Finset.sum_image fun a _ b _ hab => (reflE x).injective hab] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h1
    exact congrArg abs (X_col_eq_row fam h e x y)

lemma tsum_fin4 {f : Fin 4 × LatticeSite → ℝ} (hf : ∀ e, Summable fun Z => f (e, Z)) :
    ∑' p, f p = ∑ e : Fin 4, ∑' Z, f (e, Z) := by
  have hs : Summable f := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr
      ⟨fun e => (hf e).norm, Summable.of_finite⟩)
  rw [hs.tsum_prod, tsum_fintype]

variable {u} {F : ℝ}

lemma lCoarse_bd (hu : ∀ Y, |u Y| ≤ F) (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    |lCoarse fam h u g e Y| ≤ rowConst fam.m_op fam.C_M * F :=
  (X_rowB fam (h + 1) e).abs_tsum_le Y ((abs_nonneg _).trans (hu 0)) fun Z => hu _

lemma lPhi_bd (hu : ∀ Y, |u Y| ≤ F) (x : LatticeSite) : |lPhi fam h u x| ≤ fam.C0 * F + F :=
  (abs_sub _ _).trans (add_le_add ((P_rowB fam h).abs_tsum_le x ((abs_nonneg _).trans (hu 0)) hu) (hu _))

/-- The mean of a turned field. -/
lemma P_turn (hL : 6 ≤ L) (g : Fin 8) (x : LatticeSite) :
    ∑' Y, fam.P h x Y * u (tC g Y) = ∑' Y, fam.P h (tF L g x) Y * u Y := by
  rw [← (tCE g).tsum_eq fun Y => fam.P h (tF L g x) Y * u Y]
  refine tsum_congr fun Y => ?_
  change _ = fam.P h (tF L g x) (tC g Y) * u (tC g Y)
  rw [(fam_square_inv fam hL g h).2.2]

/-- The affine fine rows are `-X_h` applied to the displacement. -/
lemma lAffF_eq (hL : 6 ≤ L) (hu : ∀ Y, |u Y| ≤ F) (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    lAffF fam h u g e x = -∑' y, fam.X_ker h (e, x) y * lPhi fam h u (tF L g y) := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hu 0)
  have hv : ∀ Y, |u (tC g Y)| ≤ F := fun Y => hu _
  -- `M_h X_{h+1} = X_h P_h` on the turned field
  have h1 : ∑ e' : Fin 4, ∑' Z, fam.M_fine h (e, x) (e', Z) * lCoarse fam h u g e' Z =
      ∑' y, fam.X_ker h (e, x) y * ∑' Y, fam.P h (tF L g y) Y * u Y := by
    have h2 : ∀ e' : Fin 4, ∑' Z, fam.M_fine h (e, x) (e', Z) * lCoarse fam h u g e' Z =
        ∑' Y, (∑' Z, fam.M_fine h (e, x) (e', Z) * fam.X_ker (h + 1) (e', Z) Y) * u (tC g Y) := fun e' =>
      tsum_assoc ((M_rowB fam h e e').summable x) (X_rowB fam (h + 1) e') hv
    simp only [h2]
    have hs : ∀ e' : Fin 4, Summable fun Y =>
        (∑' Z, fam.M_fine h (e, x) (e', Z) * fam.X_ker (h + 1) (e', Z) Y) * u (tC g Y) := fun e' => by
      -- the product kernel has a summable row
      have h3 : Summable fun p : LatticeSite × LatticeSite =>
          fam.M_fine h (e, x) (e', p.1) * fam.X_ker (h + 1) (e', p.1) p.2 := by
        refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun Z => ?_, ?_⟩)
        · simp only [norm_mul, Real.norm_eq_abs]
          exact ((X_rowB fam (h + 1) e').summable Z).mul_left _
        · refine Summable.of_nonneg_of_le (fun Z => tsum_nonneg fun Y => norm_nonneg _) (fun Z => ?_)
            (((M_rowB fam h e e').summable x).mul_right (rowConst fam.m_op fam.C_M))
          simp only [norm_mul, Real.norm_eq_abs]
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
            ((X_rowB fam (h + 1) e') Z)) (abs_nonneg _)
      have h4 : Summable fun Y => |∑' Z, fam.M_fine h (e, x) (e', Z) * fam.X_ker (h + 1) (e', Z) Y| :=
        (h3.prod_symm.prod).abs
      refine Summable.of_norm_bounded (h4.mul_right F) fun Y => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hv Y) (abs_nonneg _)
    rw [← Summable.tsum_finsetSum fun e' _ => hs e']
    have h5 : ∀ Y, ∑ e' : Fin 4, (∑' Z, fam.M_fine h (e, x) (e', Z) * fam.X_ker (h + 1) (e', Z) Y) *
        u (tC g Y) = (∑' y, fam.X_ker h (e, x) y * fam.P h y Y) * u (tC g Y) := fun Y => by
      rw [← Finset.sum_mul]
      congr 1
      rw [← fam.completion_4_9_fine h (e, x) Y, tsum_fin4 fun e' => ?_]
      have hb : ∀ Z, |fam.X_ker (h + 1) (e', Z) Y| ≤ rowConst fam.m_op fam.C_M := fun Z => by
        simpa using X_rowB fam (h + 1) e' Z {Y}
      exact (M_rowB fam h e e').summable_mul x hb
    simp only [h5]
    rw [← tsum_assoc ((X_rowB fam h e).summable x) (P_rowB fam h) hv]
    exact tsum_congr fun y => by rw [P_turn fam h hL]
  unfold lAffF
  have hs1 : Summable fun y => fam.X_ker h (e, x) y * u (blk L (tF L g y)) :=
    (X_rowB fam h e).summable_mul x fun y => hu _
  have hs2 : Summable fun y => fam.X_ker h (e, x) y * ∑' Y, fam.P h (tF L g y) Y * u Y :=
    (X_rowB fam h e).summable_mul x fun y => (P_rowB fam h).abs_tsum_le _ hF hu
  rw [h1, ← hs1.tsum_sub hs2, ← tsum_neg]
  exact tsum_congr fun y => by unfold lPhi; ring

/-- The affine observation rows are the block average of the displacement. -/
lemma lAffO_eq (hL : 6 ≤ L) (hu : ∀ Y, |u Y| ≤ F) (g : Fin 8) (Y : LatticeSite) :
    lAffO fam h u g Y = ∑' x, blockAvgKernel smoothL5Profile1D L (tC g Y) x * lPhi fam h u x := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (hu 0)
  have hv : ∀ Y, |u (tC g Y)| ≤ F := fun Y => hu _
  have h2 : ∀ e' : Fin 4, ∑' Z, fam.X_ker (h + 1) (e', Z) Y * lCoarse fam h u g e' Z =
      ∑' W, (∑' Z, fam.X_ker (h + 1) (e', Z) Y * fam.X_ker (h + 1) (e', Z) W) * u (tC g W) := fun e' =>
    tsum_assoc ((X_colB fam (h + 1) e').summable Y) (X_rowB fam (h + 1) e') hv
  have hs : ∀ e' : Fin 4, Summable fun W =>
      (∑' Z, fam.X_ker (h + 1) (e', Z) Y * fam.X_ker (h + 1) (e', Z) W) * u (tC g W) := fun e' => by
    have h3 : Summable fun p : LatticeSite × LatticeSite =>
        fam.X_ker (h + 1) (e', p.1) Y * fam.X_ker (h + 1) (e', p.1) p.2 := by
      refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun Z => ?_, ?_⟩)
      · simp only [norm_mul, Real.norm_eq_abs]
        exact ((X_rowB fam (h + 1) e').summable Z).mul_left _
      · refine Summable.of_nonneg_of_le (fun Z => tsum_nonneg fun Y => norm_nonneg _) (fun Z => ?_)
          (((X_colB fam (h + 1) e').summable Y).mul_right (rowConst fam.m_op fam.C_M))
        simp only [norm_mul, Real.norm_eq_abs]
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
          ((X_rowB fam (h + 1) e') Z)) (abs_nonneg _)
    refine Summable.of_norm_bounded ((h3.prod_symm.prod).abs.mul_right F) fun W => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hv W) (abs_nonneg _)
  -- `X* X = K_{h+1} = I - Q P_h`
  have h5 : ∀ W, ∑ e' : Fin 4, (∑' Z, fam.X_ker (h + 1) (e', Z) Y * fam.X_ker (h + 1) (e', Z) W) *
      u (tC g W) = ((if Y = W then 1 else 0) -
        ∑' x, blockAvgKernel smoothL5Profile1D L Y x * fam.P h x W) * u (tC g W) := fun W => by
    rw [← Finset.sum_mul, fam.I_sub_QP_eq_Knext h, ← fam.XstarX_eq_K (h + 1) Y W, tsum_fin4 fun e' => ?_]
    have hb : ∀ Z, |fam.X_ker (h + 1) (e', Z) W| ≤ rowConst fam.m_op fam.C_M := fun Z => by
      simpa using X_rowB fam (h + 1) e' Z {W}
    exact (X_colB fam (h + 1) e').summable_mul Y hb
  have hQs : Summable fun x => |blockAvgKernel smoothL5Profile1D L Y x| := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image (bSite L Y)) fun y hy => ?_
    rw [abs_eq_zero]
    have h3 := Q_sum_eq hL Y fun y' => if y' = y then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h3
    rw [tsum_ite_eq, Finset.sum_eq_zero fun p _ => ite_eq_right fun he =>
      hy (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, he⟩)] at h3
    exact h3
  have hQP : ∑' W, (∑' x, blockAvgKernel smoothL5Profile1D L Y x * fam.P h x W) * u (tC g W) =
      ∑' x, blockAvgKernel smoothL5Profile1D L Y x * ∑' W, fam.P h (tF L g x) W * u W := by
    rw [← tsum_assoc hQs (P_rowB fam h) hv]
    exact tsum_congr fun x => by rw [P_turn fam h hL]
  have hsQP : Summable fun W => (∑' x, blockAvgKernel smoothL5Profile1D L Y x * fam.P h x W) * u (tC g W) := by
    have h3 : Summable fun p : LatticeSite × LatticeSite =>
        blockAvgKernel smoothL5Profile1D L Y p.1 * fam.P h p.1 p.2 := by
      refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun Z => ?_, ?_⟩)
      · simp only [norm_mul, Real.norm_eq_abs]
        exact ((P_rowB fam h).summable Z).mul_left _
      · refine Summable.of_nonneg_of_le (fun Z => tsum_nonneg fun Y => norm_nonneg _) (fun Z => ?_)
          (hQs.mul_right fam.C0)
        simp only [norm_mul, Real.norm_eq_abs]
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
          ((P_rowB fam h) Z)) (abs_nonneg _)
    refine Summable.of_norm_bounded ((h3.prod_symm.prod).abs.mul_right F) fun W => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hv W) (abs_nonneg _)
  have hsδ : Summable fun W => (if Y = W then (1 : ℝ) else 0) * u (tC g W) := by
    refine summable_of_ne_finset_zero (s := {Y}) fun W hW => ?_
    rw [ite_eq_right fun he => hW (by rw [he]; exact Finset.mem_singleton_self _), zero_mul]
  -- the block average of a block constant
  have hblock : ∑' x, blockAvgKernel smoothL5Profile1D L (tC g Y) x * u (blk L x) = u (tC g Y) := by
    rw [Q_sum_eq hL]
    simp only [blk_bSite]
    rw [← Finset.sum_mul, smoothL5BumpWeight_sum L hL, one_mul]
  have hturn : ∑' x, blockAvgKernel smoothL5Profile1D L Y x * ∑' W, fam.P h (tF L g x) W * u W =
      ∑' x, blockAvgKernel smoothL5Profile1D L (tC g Y) x * ∑' W, fam.P h x W * u W := by
    rw [← (tFE L g).tsum_eq fun x => blockAvgKernel smoothL5Profile1D L (tC g Y) x *
      ∑' W, fam.P h x W * u W]
    refine tsum_congr fun x => ?_
    change _ = blockAvgKernel smoothL5Profile1D L (tC g Y) (tF L g x) * ∑' W, fam.P h (tF L g x) W * u W
    rw [blockAvgKernel_turn]
  unfold lAffO
  simp only [h2]
  rw [← Summable.tsum_finsetSum fun e' _ => hs e']
  simp only [h5, sub_mul]
  rw [hsδ.tsum_sub hsQP, hQP, hturn]
  have hδ : ∑' W, (if Y = W then (1 : ℝ) else 0) * u (tC g W) = u (tC g Y) := by
    rw [tsum_eq_single Y fun W hW => by rw [ite_eq_right (Ne.symm hW), zero_mul]]; simp
  rw [hδ, ← hblock]
  have hQs' : Summable fun x => |blockAvgKernel smoothL5Profile1D L (tC g Y) x| := by
    refine (tFE L g).summable_iff.mp (hQs.congr fun x => ?_)
    change _ = |blockAvgKernel smoothL5Profile1D L (tC g Y) (tF L g x)|
    rw [blockAvgKernel_turn]
  have t1 : Summable fun x => blockAvgKernel smoothL5Profile1D L (tC g Y) x * ∑' W, fam.P h x W * u W :=
    Summable.of_norm_bounded (hQs'.mul_right (fam.C0 * F)) fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left ((P_rowB fam h).abs_tsum_le x hF hu) (abs_nonneg _)
  have t2 : Summable fun x => blockAvgKernel smoothL5Profile1D L (tC g Y) x * u (blk L x) :=
    Summable.of_norm_bounded (hQs'.mul_right F) fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hu _) (abs_nonneg _)
  rw [neg_sub, ← t1.tsum_sub t2]
  exact tsum_congr fun x => by unfold lPhi; ring

/-- The gradient is `-(K_h + Q* Q)` applied to the displacement. -/
lemma lGrad_eq (hL : 6 ≤ L) (hu : ∀ Y, |u Y| ≤ F) (x : LatticeSite) :
    lGrad fam h u x = -((∑' z, fam.K h x z * lPhi fam h u z) + ∑' z, QQ L x z * lPhi fam h u z) := by
  have hφ := lPhi_bd fam h hu
  have h1 : ∀ g : Fin 8, ∑ e : Fin 4, ∑' y, fam.X_ker h (e, y) (tF L (gInv g) x) * lAffF fam h u g e y =
      -∑' z, fam.K h x z * lPhi fam h u z := fun g => by
    set x' := tF L (gInv g) x with hx'
    have hφ' : ∀ z, |lPhi fam h u (tF L g z)| ≤ fam.C0 * F + F := fun z => hφ _
    have h2 : ∀ e : Fin 4, ∑' y, fam.X_ker h (e, y) x' * lAffF fam h u g e y =
        -∑' z, (∑' y, fam.X_ker h (e, y) x' * fam.X_ker h (e, y) z) * lPhi fam h u (tF L g z) := fun e => by
      rw [← tsum_assoc ((X_colB fam h e).summable x') (X_rowB fam h e) hφ', ← tsum_neg]
      exact tsum_congr fun y => by rw [lAffF_eq fam h hL hu]; ring
    simp only [h2]
    rw [Finset.sum_neg_distrib]
    congr 1
    have hs : ∀ e : Fin 4, Summable fun z =>
        (∑' y, fam.X_ker h (e, y) x' * fam.X_ker h (e, y) z) * lPhi fam h u (tF L g z) := fun e => by
      have h3 : Summable fun p : LatticeSite × LatticeSite =>
          fam.X_ker h (e, p.1) x' * fam.X_ker h (e, p.1) p.2 := by
        refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun Z => ?_, ?_⟩)
        · simp only [norm_mul, Real.norm_eq_abs]
          exact ((X_rowB fam h e).summable Z).mul_left _
        · refine Summable.of_nonneg_of_le (fun Z => tsum_nonneg fun Y => norm_nonneg _) (fun Z => ?_)
            (((X_colB fam h e).summable x').mul_right (rowConst fam.m_op fam.C_M))
          simp only [norm_mul, Real.norm_eq_abs]
          rw [tsum_mul_left]
          exact mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _)
            ((X_rowB fam h e) Z)) (abs_nonneg _)
      refine Summable.of_norm_bounded ((h3.prod_symm.prod).abs.mul_right (fam.C0 * F + F)) fun W => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hφ' W) (abs_nonneg _)
    rw [← Summable.tsum_finsetSum fun e _ => hs e]
    have h4 : ∀ z, ∑ e : Fin 4, (∑' y, fam.X_ker h (e, y) x' * fam.X_ker h (e, y) z) *
        lPhi fam h u (tF L g z) = fam.K h x' z * lPhi fam h u (tF L g z) := fun z => by
      rw [← Finset.sum_mul, ← fam.XstarX_eq_K h x' z, tsum_fin4 fun e => ?_]
      have hb : ∀ y, |fam.X_ker h (e, y) z| ≤ rowConst fam.m_op fam.C_M := fun y => by
        simpa using X_rowB fam h e y {z}
      exact (X_colB fam h e).summable_mul x' hb
    simp only [h4]
    rw [← (tFE L g).tsum_eq fun z => fam.K h x z * lPhi fam h u z]
    refine tsum_congr fun z => ?_
    change _ = fam.K h x (tF L g z) * lPhi fam h u (tF L g z)
    congr 1
    have h5 : x = tF L g x' := (tF_inv' L g x).symm
    conv_rhs => rw [h5]
    rw [tF_eq_tC g x', tF_eq_tC g z, (fam_trans_inv hL fam h).1, (fam_square_inv fam hL g h).1]
  have h6 : ∀ g : Fin 8, lAffO fam h u g (tC (gInv g) (blk L x)) =
      ∑' z, blockAvgKernel smoothL5Profile1D L (blk L x) z * lPhi fam h u z := fun g => by
    rw [lAffO_eq fam h hL hu, tC_inv']
  have h7 : blockAvgKernel smoothL5Profile1D L (blk L x) x *
      ∑' z, blockAvgKernel smoothL5Profile1D L (blk L x) z * lPhi fam h u z =
      ∑' z, QQ L x z * lPhi fam h u z := by
    rw [← tsum_mul_left]
    refine tsum_congr fun z => ?_
    unfold QQ
    by_cases hz : blk L z = blk L x
    · rw [ite_eq_left hz]; ring
    · rw [ite_eq_right hz, blockAvgKernel_eq_zero_oc (Ne.symm hz)]; ring
  unfold lGrad
  simp only [h1, h6, h7, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- **The linear part of the predicted angles** is the displacement `P_h u - û`. -/
theorem lMu_eq (hL : 6 ≤ L) (hu : ∀ Y, |u Y| ≤ F) (x : LatticeSite) :
    -∑' y, fam.C_ker h x y * lGrad fam h u y = lPhi fam h u x := by
  rw [← C_cancel fam hL h (lPhi_bd fam h hu) x, ← tsum_neg]
  exact tsum_congr fun y => by rw [lGrad_eq fam h hL hu]; ring

end Linear

end PCMMassGap
