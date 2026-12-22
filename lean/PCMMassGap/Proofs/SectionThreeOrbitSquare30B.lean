-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAnchor30B
import Mathlib

/-!
# Section 3, the canonical orbit: invariance of the kernels under the square group

`K_h`, `C_h` and `P_h` are determined by the Laplacian and the block average. Both are invariant under the
symmetries of the square, fine sites being turned about a block center. Hence so are the kernels
(`fam_square_inv`). `stationary_linear`: the linear part of the prediction is `P_h Y - Ŷ`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators

/-! ### 1. Kernels acting on bounded functions -/

/-- The rows of the kernel have absolute sums at most `K`. -/
def RowB {α β : Type} (A : α → β → ℝ) (K : ℝ) : Prop := ∀ x (S : Finset β), ∑ y ∈ S, |A x y| ≤ K

lemma RowB.summable {α β : Type} {A : α → β → ℝ} {K : ℝ} (h : RowB A K) (x : α) :
    Summable fun y => |A x y| := summable_of_sum_le (fun _ => abs_nonneg _) (h x)

lemma RowB.summable_mul {α β : Type} {A : α → β → ℝ} {K F : ℝ} (h : RowB A K) (x : α) {f : β → ℝ}
    (hf : ∀ y, |f y| ≤ F) : Summable fun y => A x y * f y :=
  Summable.of_norm_bounded ((h.summable x).mul_right F) fun y => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)

lemma RowB.nonneg {α β : Type} {A : α → β → ℝ} {K : ℝ} (h : RowB A K) (x : α) : 0 ≤ K := by
  simpa using h x ∅

lemma RowB.abs_tsum_le {α β : Type} {A : α → β → ℝ} {K F : ℝ} (h : RowB A K) (x : α) {f : β → ℝ}
    (hF : 0 ≤ F) (hf : ∀ y, |f y| ≤ F) : |∑' y, A x y * f y| ≤ K * F := by
  refine (tsum_of_norm_bounded (f := fun y => A x y * f y)
    ((h.summable x).mul_right F).hasSum fun y => ?_).trans ?_
  · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (h x)) hF

/-- Associativity of kernels acting on a bounded function. -/
lemma tsum_assoc {β γ : Type} {a : β → ℝ} (ha : Summable fun u => |a u|) {B : β → γ → ℝ} {K F : ℝ}
    (hB : RowB B K) {f : γ → ℝ} (hf : ∀ z, |f z| ≤ F) :
    ∑' u, a u * ∑' z, B u z * f z = ∑' z, (∑' u, a u * B u z) * f z := by
  have hs : Summable fun p : β × γ => a p.1 * (B p.1 p.2 * f p.2) := by
    refine Summable.of_norm ?_
    refine (summable_prod_of_nonneg fun p => norm_nonneg _).mpr ⟨fun u => ?_, ?_⟩
    · simp only [norm_mul]
      exact ((hB.summable_mul u hf).norm.congr fun z => by simp).mul_left _
    · refine Summable.of_nonneg_of_le (fun u => tsum_nonneg fun z => norm_nonneg _) (fun u => ?_)
        (ha.mul_right (K * |F|))
      have h1 : ∀ z, ‖a u * (B u z * f z)‖ ≤ |a u| * (|B u z| * |F|) := fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hf z).trans (le_abs_self F))
          (abs_nonneg _)) (abs_nonneg _)
      have h2 : Summable fun z => |a u| * (|B u z| * |F|) := ((hB.summable u).mul_right _).mul_left _
      refine ((h2.of_nonneg_of_le (fun z => norm_nonneg _) h1).tsum_le_tsum h1 h2).trans ?_
      rw [tsum_mul_left, tsum_mul_right]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.tsum_le_of_sum_le (fun _ => abs_nonneg _) (hB u)) (abs_nonneg _)) (abs_nonneg _)
  have h3 : ∀ u, a u * ∑' z, B u z * f z = ∑' z, a u * (B u z * f z) := fun u => tsum_mul_left.symm
  simp only [h3]
  have h4 := Summable.tsum_comm' (f := fun u z => a u * (B u z * f z)) hs
    (fun u => hs.prod_factor u) fun z => hs.prod_symm.prod_factor z
  rw [← h4]
  refine tsum_congr fun z => ?_
  rw [← tsum_mul_right]
  exact tsum_congr fun u => by ring

section Kernels

variable {L : ℕ} [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)

lemma K_rowB (h : ℕ) : RowB (fam.K h) (famKExpConst fam) := fun x S => by
  have h1 := fam_K_exp_tsum fam h x
  refine le_trans (Finset.sum_le_sum fun y _ => ?_)
    ((h1.1.sum_le_tsum S fun y _ => by positivity).trans h1.2)
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg fam.hm_op.le (latDist_nonneg_oc _ _)))

lemma P_rowB (h : ℕ) : RowB (fam.P h) fam.C0 := fun x S => by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((fam.P_row_bounds h).1 x S)
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg fam.hm_op.le
    (by unfold siteDistToCoarse; positivity)))

/-- The kernel `Q* Q`. -/
noncomputable def QQ (L : ℕ) (x y : LatticeSite) : ℝ :=
  if blk L y = blk L x then blockAvgKernel smoothL5Profile1D L (blk L x) x *
    blockAvgKernel smoothL5Profile1D L (blk L x) y else 0

lemma tsum_Q_col (x : LatticeSite) (f : LatticeSite → ℝ) :
    ∑' w, blockAvgKernel smoothL5Profile1D L w x * f w =
      blockAvgKernel smoothL5Profile1D L (blk L x) x * f (blk L x) :=
  tsum_eq_single (blk L x) fun w hw => by rw [blockAvgKernel_eq_zero_oc hw, zero_mul]

lemma QQ_eq (x y : LatticeSite) : ∑' w, blockAvgKernel smoothL5Profile1D L w x *
    blockAvgKernel smoothL5Profile1D L w y = QQ L x y := by
  rw [tsum_Q_col]
  unfold QQ
  by_cases h : blk L y = blk L x
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, blockAvgKernel_eq_zero_oc (Ne.symm h), mul_zero]

lemma Q_sum_eq (hL : 6 ≤ L) (Y : LatticeSite) (f : LatticeSite → ℝ) :
    ∑' x, blockAvgKernel smoothL5Profile1D L Y x * f x =
      ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * f (bSite L Y p) := by
  classical
  have hinj : Function.Injective (bSite L Y) := fun p q hpq => by
    have h1 := congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [bSite, latAdd, latScale] at h1 h2
    exact Prod.ext (Fin.ext (by exact_mod_cast add_left_cancel h1))
      (Fin.ext (by exact_mod_cast add_left_cancel h2))
  rw [tsum_eq_sum (s := Finset.univ.image (bSite L Y)) fun x hx => ?_]
  · rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    have h1 := blockAvgKernel_shift_oc (L := L) (0, 0) ((p.1.val : ℤ), (p.2.val : ℤ)) Y
    rw [blockAvgKernel_bump_sff hL] at h1
    rw [← h1]
    congr 1
    · simp [latAdd]
    · unfold bSite; rw [latAdd_comm_oc]
  · -- outside the block the kernel vanishes
    rw [blockAvgKernel_eq_zero_oc, zero_mul]
    intro hY
    refine hx (Finset.mem_image.mpr ?_)
    have hL0 : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
    have e1 := Int.emod_nonneg x.1 hL0.ne'
    have e2 := Int.emod_lt_of_pos x.1 hL0
    have e3 := Int.emod_nonneg x.2 hL0.ne'
    have e4 := Int.emod_lt_of_pos x.2 hL0
    refine ⟨(⟨(x.1 % L).toNat, by omega⟩, ⟨(x.2 % L).toNat, by omega⟩), Finset.mem_univ _, ?_⟩
    have f1 := Int.emod_add_mul_ediv x.1 L
    have f2 := Int.emod_add_mul_ediv x.2 L
    rw [hY]
    unfold bSite latAdd latScale blk coarseOfFine
    simp only
    rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e3]
    exact Prod.ext (by simp only; linarith) (by simp only; linarith)

lemma QQ_rowB (hL : 6 ≤ L) : RowB (QQ L) 1 := fun x S => by
  have h1 : ∀ y, |QQ L x y| ≤ |blockAvgKernel smoothL5Profile1D L (blk L x) y| := fun y => by
    unfold QQ
    split_ifs with h
    · rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (blockAvgKernel_le_one hL x)
    · rw [abs_zero]; exact abs_nonneg _
  have h2 : Summable fun y => |blockAvgKernel smoothL5Profile1D L (blk L x) y| := by
    refine summable_of_ne_finset_zero (s := Finset.univ.image (bSite L (blk L x))) fun y hy => ?_
    rw [abs_eq_zero]
    have h3 := Q_sum_eq hL (blk L x) fun y' => if y' = y then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h3
    rw [tsum_ite_eq, Finset.sum_eq_zero fun p _ => ite_eq_right fun he =>
      hy (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, he⟩)] at h3
    exact h3
  refine (Finset.sum_le_sum fun y _ => h1 y).trans ((h2.sum_le_tsum S fun _ _ => abs_nonneg _).trans ?_)
  have h3 := Q_sum_eq hL (blk L x) fun _ => 1
  simp only [mul_one] at h3
  have h4 : ∀ y, |blockAvgKernel smoothL5Profile1D L (blk L x) y| =
      blockAvgKernel smoothL5Profile1D L (blk L x) y := fun y =>
    abs_of_nonneg (blockAvgKernel_nonneg_sff _ _)
  simp only [h4]
  rw [h3, smoothL5BumpWeight_sum L hL]

/-- The covariance inverts `K_h + Q* Q` on bounded functions. -/
theorem C_cancel (hL : 6 ≤ L) (h : ℕ) {f : LatticeSite → ℝ} {F : ℝ} (hf : ∀ z, |f z| ≤ F)
    (x : LatticeSite) :
    ∑' u, fam.C_ker h x u * ((∑' z, fam.K h u z * f z) + ∑' z, QQ L u z * f z) = f x := by
  have hsum : ∀ u, (∑' z, fam.K h u z * f z) + ∑' z, QQ L u z * f z =
      ∑' z, (fam.K h u z + QQ L u z) * f z := fun u => by
    rw [← ((K_rowB fam h).summable_mul u hf).tsum_add ((QQ_rowB hL).summable_mul u hf)]
    exact tsum_congr fun z => by ring
  have hB : RowB (fun u z => fam.K h u z + QQ L u z) (famKExpConst fam + 1) := fun u S => by
    refine (Finset.sum_le_sum fun z _ => abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (K_rowB fam h u S) (QQ_rowB hL u S)
  simp only [hsum]
  rw [tsum_assoc (C_abs_summable (fam := fam) h x) hB hf]
  have hI : ∀ z, ∑' u, fam.C_ker h x u * (fam.K h u z + QQ L u z) = if z = x then 1 else 0 := fun z => by
    have h1 := fam.KC_plus_QstarQC_eq_I h z x
    simp only [QQ_eq] at h1
    have hC : ∀ y, |fam.C_ker h y x| ≤ covEnvConst fam := fun y =>
      (fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).1 y x
    rw [← h1, ← ((K_rowB fam h).summable_mul z hC).tsum_add ((QQ_rowB hL).summable_mul z hC)]
    refine tsum_congr fun u => ?_
    have h2 : QQ L u z = QQ L z u := by
      unfold QQ
      by_cases hb : blk L z = blk L u
      · rw [ite_eq_left hb, ite_eq_left hb.symm, hb]; ring
      · rw [ite_eq_right hb, ite_eq_right (Ne.symm hb)]
    rw [fam.C_symm h x u, fam.K_symm h u z, h2]; ring
  simp only [hI, ite_mul, one_mul, zero_mul]
  exact tsum_ite_eq x fun z => f z

/-! ### 2. Invariance under the square -/

lemma blockWeight1D_reflect (r : ℕ) (hr : r < L) :
    blockWeight1D smoothL5Profile1D L (L - 1 - r) = blockWeight1D smoothL5Profile1D L r := by
  unfold blockWeight1D blockCenterOffset
  have h1 : ((L - 1 - r : ℕ) : ℝ) = (L : ℝ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h1, ← smoothL5Profile1D.even]
  congr 1; ring

lemma blockAvgKernel_block (w : LatticeSite) (r₁ r₂ : ℕ) (h₁ : r₁ < L) (h₂ : r₂ < L) :
    blockAvgKernel smoothL5Profile1D L w (L * w.1 + r₁, L * w.2 + r₂) =
      blockAvgWeight smoothL5Profile1D L r₁ r₂ := by
  unfold blockAvgKernel
  rw [ite_eq_left (by simp only; omega)]
  simp

/-- The block average commutes with the turns. -/
lemma blockAvgKernel_turn (g : Fin 8) (w x : LatticeSite) :
    blockAvgKernel smoothL5Profile1D L (tC g w) (tF L g x) = blockAvgKernel smoothL5Profile1D L w x := by
  by_cases hw : w = blk L x
  · have hL0 : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
    obtain ⟨r₁, r₂, h₁, h₂, hx⟩ : ∃ r₁ r₂ : ℕ, r₁ < L ∧ r₂ < L ∧ x = (L * w.1 + r₁, L * w.2 + r₂) := by
      have e1 := Int.emod_nonneg x.1 hL0.ne'
      have e2 := Int.emod_lt_of_pos x.1 hL0
      have e3 := Int.emod_nonneg x.2 hL0.ne'
      have e4 := Int.emod_lt_of_pos x.2 hL0
      have f1 := Int.emod_add_mul_ediv x.1 L
      have f2 := Int.emod_add_mul_ediv x.2 L
      refine ⟨(x.1 % L).toNat, (x.2 % L).toNat, by omega, by omega, ?_⟩
      rw [hw]; unfold blk coarseOfFine
      rw [Int.toNat_of_nonneg e1, Int.toNat_of_nonneg e3]
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    subst hx
    rw [blockAvgKernel_block w r₁ r₂ h₁ h₂]
    have hr1 := blockWeight1D_reflect r₁ h₁
    have hr2 := blockWeight1D_reflect r₂ h₂
    have c1 : (((L - 1 - r₁ : ℕ)) : ℤ) = ((L - 1 : ℕ) : ℤ) - r₁ := by omega
    have c2 : (((L - 1 - r₂ : ℕ)) : ℤ) = ((L - 1 : ℕ) : ℤ) - r₂ := by omega
    have k1 : L - 1 - r₁ < L := by omega
    have k2 : L - 1 - r₂ < L := by omega
    have key : ∀ (w' : LatticeSite) (s₁ s₂ : ℕ) (y : LatticeSite), s₁ < L → s₂ < L →
        y = (L * w'.1 + s₁, L * w'.2 + s₂) → blockAvgWeight smoothL5Profile1D L s₁ s₂ =
          blockAvgWeight smoothL5Profile1D L r₁ r₂ →
        blockAvgKernel smoothL5Profile1D L w' y = blockAvgWeight smoothL5Profile1D L r₁ r₂ :=
      fun w' s₁ s₂ y hs₁ hs₂ hy he => by rw [hy, blockAvgKernel_block w' s₁ s₂ hs₁ hs₂, he]
    unfold blockAvgWeight at key ⊢
    fin_cases g
    · exact key _ r₁ r₂ _ h₁ h₂ rfl rfl
    · refine key _ (L - 1 - r₂) r₁ _ k2 h₁ ?_ (by rw [hr2, mul_comm (blockWeight1D smoothL5Profile1D L r₂)])
      simp only [tF, tC, squareAct]; rw [c2]; ext <;> simp only <;> ring
    · refine key _ (L - 1 - r₁) (L - 1 - r₂) _ k1 k2 ?_ (by rw [hr1, hr2])
      simp only [tF, tC, squareAct]; rw [c1, c2]; ext <;> simp only <;> ring
    · refine key _ r₂ (L - 1 - r₁) _ h₂ k1 ?_ (by rw [hr1, mul_comm (blockWeight1D smoothL5Profile1D L r₂)])
      simp only [tF, tC, squareAct]; rw [c1]; ext <;> simp only <;> ring
    · refine key _ r₁ (L - 1 - r₂) _ h₁ k2 ?_ (by rw [hr2])
      simp only [tF, tC, squareAct]; rw [c2]; ext <;> simp only <;> ring
    · refine key _ r₂ r₁ _ h₂ h₁ ?_ (by rw [mul_comm (blockWeight1D smoothL5Profile1D L r₂)])
      simp only [tF, tC, squareAct]
    · refine key _ (L - 1 - r₁) r₂ _ k1 h₂ ?_ (by rw [hr1])
      simp only [tF, tC, squareAct]; rw [c1]; ext <;> simp only <;> ring
    · refine key _ (L - 1 - r₂) (L - 1 - r₁) _ k2 k1 ?_
        (by rw [hr1, hr2, mul_comm (blockWeight1D smoothL5Profile1D L r₂)])
      simp only [tF, tC, squareAct]; rw [c1, c2]; ext <;> simp only <;> ring
  · rw [blockAvgKernel_eq_zero_oc hw, blockAvgKernel_eq_zero_oc]
    rw [blk_tF]
    intro he
    refine hw ?_
    have := congrArg (tC (gInv g)) he
    rwa [tC_inv, tC_inv] at this

/-- Turn of the fine lattice as a bijection. -/
def tFE (L : ℕ) (g : Fin 8) : LatticeSite ≃ LatticeSite where
  toFun := tF L g
  invFun := tF L (gInv g)
  left_inv := tF_inv L g
  right_inv := tF_inv' L g

/-- Turn of the coarse lattice as a bijection. -/
def tCE (g : Fin 8) : LatticeSite ≃ LatticeSite where
  toFun := tC g
  invFun := tC (gInv g)
  left_inv := tC_inv g
  right_inv := tC_inv' g

omit [NeZero L] in
lemma tF_eq_tC (g : Fin 8) (x : LatticeSite) : tF L g x = latAdd (tC g x) (tF L g 0) := by
  fin_cases g <;> simp [tF, tC, squareAct, latAdd] <;> ring_nf <;> trivial

lemma QQ_turn (g : Fin 8) (x y : LatticeSite) : QQ L (tF L g x) (tF L g y) = QQ L x y := by
  unfold QQ
  rw [blk_tF, blk_tF, blockAvgKernel_turn, blockAvgKernel_turn]
  have : (tC g (blk L y) = tC g (blk L x)) ↔ (blk L y = blk L x) := (tCE g).injective.eq_iff
  simp only [this]

/-- **Invariance of the kernels under the square group.** -/
theorem fam_square_inv (hL : 6 ≤ L) (g : Fin 8) : ∀ h : ℕ,
    (∀ x y, fam.K h (tC g x) (tC g y) = fam.K h x y) ∧
    (∀ x y, fam.C_ker h (tF L g x) (tF L g y) = fam.C_ker h x y) ∧
    ∀ x Y, fam.P h (tF L g x) (tC g Y) = fam.P h x Y := by
  have hstep : ∀ h : ℕ, (∀ x y, fam.K h (tC g x) (tC g y) = fam.K h x y) →
      (∀ x y, fam.C_ker h (tF L g x) (tF L g y) = fam.C_ker h x y) ∧
      (∀ x Y, fam.P h (tF L g x) (tC g Y) = fam.P h x Y) ∧
      ∀ X Y, fam.K (h + 1) (tC g X) (tC g Y) = fam.K (h + 1) X Y := by
    intro h hK
    have hKF : ∀ x y, fam.K h (tF L g x) (tF L g y) = fam.K h x y := fun x y => by
      rw [tF_eq_tC g x, tF_eq_tC g y, (fam_trans_inv hL fam h).1, hK]
    have hC : ∀ x y, fam.C_ker h (tF L g x) (tF L g y) = fam.C_ker h x y := fun x y => by
      have hCb : ∀ u v, |fam.C_ker h u v| ≤ covEnvConst fam :=
        (fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).1
      have h1 := C_cancel fam hL h (f := fun z => fam.C_ker h (tF L g z) (tF L g y))
        (fun z => hCb _ _) x
      have h2 : ∀ u, (∑' z, fam.K h u z * fam.C_ker h (tF L g z) (tF L g y)) +
          ∑' z, QQ L u z * fam.C_ker h (tF L g z) (tF L g y) = if u = y then 1 else 0 := fun u => by
        have h3 := fam.KC_plus_QstarQC_eq_I h (tF L g u) (tF L g y)
        simp only [QQ_eq] at h3
        rw [← (tFE L g).tsum_eq fun z => fam.K h (tF L g u) z * fam.C_ker h z (tF L g y),
          ← (tFE L g).tsum_eq fun z => QQ L (tF L g u) z * fam.C_ker h z (tF L g y)] at h3
        have h4 : (tF L g u = tF L g y) ↔ (u = y) := (tFE L g).injective.eq_iff
        simp only [h4] at h3
        rw [← h3]
        congr 1
        · refine tsum_congr fun z => ?_
          change _ = fam.K h (tF L g u) (tF L g z) * _
          rw [hKF]; rfl
        · refine tsum_congr fun z => ?_
          change _ = QQ L (tF L g u) (tF L g z) * _
          rw [QQ_turn]; rfl
      simp only [h2, mul_ite, mul_one, mul_zero] at h1
      rw [tsum_ite_eq] at h1
      exact h1.symm
    have hP : ∀ x Y, fam.P h (tF L g x) (tC g Y) = fam.P h x Y := fun x Y => by
      rw [fam_P_eq_C_Qstar hL fam h, fam_P_eq_C_Qstar hL fam h,
        ← (tFE L g).tsum_eq fun z => fam.C_ker h (tF L g x) z * blockAvgKernel smoothL5Profile1D L (tC g Y) z]
      refine tsum_congr fun z => ?_
      change fam.C_ker h (tF L g x) (tF L g z) * blockAvgKernel smoothL5Profile1D L (tC g Y) (tF L g z) = _
      rw [hC, blockAvgKernel_turn]
    refine ⟨hC, hP, fun X Y => ?_⟩
    rw [← fam.I_sub_QP_eq_Knext h, ← fam.I_sub_QP_eq_Knext h,
      ← (tFE L g).tsum_eq fun z => blockAvgKernel smoothL5Profile1D L (tC g X) z * fam.P h z (tC g Y)]
    have h4 : (tC g X = tC g Y) ↔ (X = Y) := (tCE g).injective.eq_iff
    simp only [h4]
    congr 1
    refine tsum_congr fun z => ?_
    change blockAvgKernel smoothL5Profile1D L (tC g X) (tF L g z) * fam.P h (tF L g z) (tC g Y) = _
    rw [blockAvgKernel_turn, hP]
  have hKall : ∀ h, ∀ x y, fam.K h (tC g x) (tC g y) = fam.K h x y := by
    intro h
    induction h with
    | zero =>
      intro x y
      rw [fam.K_zero, fam.K_zero]
      unfold discreteLaplacian2D
      have h4 : (tC g x = tC g y) ↔ (x = y) := (tCE g).injective.eq_iff
      have h5 : |(tC g x).1 - (tC g y).1| + |(tC g x).2 - (tC g y).2| = |x.1 - y.1| + |x.2 - y.2| := by
        have h6 := latDist_tC g x y
        unfold latDist at h6
        exact_mod_cast h6
      simp only [h4, h5]
    | succ h ih => exact (hstep h ih).2.2
  exact fun h => ⟨hKall h, (hstep h (hKall h)).1, (hstep h (hKall h)).2.1⟩

end Kernels

end PCMMassGap
