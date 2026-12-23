-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitUnif30B
import Mathlib

/-!
# Section 3, the canonical orbit: expansions of the rows and of the predicted angles

Every object of `SectionThreeOrbitPlane30B` has a uniform Taylor expansion through order six in the fields, with
kernels that decay exponentially around its site. The predicted angles need the decay of the
covariance at a rate that does not depend on `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The data that are fixed before the index: frame, block size, operator family, observation, rate of the
fields and decay of the covariance. -/
structure StepCtx (M : PCMGroupRep) (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (L : ℕ)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) (τ : ℝ) : Prop where
  frame : IsLieFrame M T
  six : 6 ≤ L
  wt : ∀ p, spec.b_wt p = smoothL5BumpWeight L p
  τ_pos : 0 < τ
  τ_op : 7 * τ ≤ fam.m_op
  cov : ∃ K : ℝ, 1 ≤ K ∧ ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 → ∀ x y,
    pairNorm A (fam.C_ker h x y, fam.C_ker (h + 1) x y) ≤ K * Real.exp (-(8 * τ) * (latDist x y / L))

section Chain

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} {σ β : ℝ}

/-! ### 1. Kernel sums in the pair norm -/

lemma exp_pow_seven (a : ℝ) : Real.exp a ^ (6 + 1) = Real.exp (7 * a) := by
  rw [← Real.exp_nat_mul]; norm_num

/-- Rows of `X_h` at two consecutive depths. -/
lemma X_pair_sum (H : StepCtx M T L fam spec τ) (h : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, pairNorm A (fam.X_ker h (e, x) y, fam.X_ker (h + 1) (e, x) y) *
      Real.exp (τ * latDist x y) ^ (6 + 1) ≤
        2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist := by
  have hle : ∀ y, Real.exp (τ * latDist x y) ^ (6 + 1) ≤ Real.exp (fam.m_op * latDist x y) := fun y => by
    rw [exp_pow_seven]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right H.τ_op (latDist_nonneg_oc x y)
    linarith
  refine le_trans (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hle y) (pairNorm_nonneg hA _)) ?_
  have hCh := fam.hC_hist
  exact sum_pairNorm_le hA hh (by unfold rowConst; positivity) S (X_row_le fam h e x S)
    (X_row_le fam (h + 1) e x S) (X_row_hist fam h e x S) fun y => (Real.exp_pos _).le

/-- The same sum with the weight in coarse units. -/
lemma X_pair_sum_fine (H : StepCtx M T L fam spec τ) (h : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, pairNorm A (fam.X_ker h (e, x) y, fam.X_ker (h + 1) (e, x) y) *
      Real.exp (τ * (latDist x y / L)) ^ (6 + 1) ≤
        2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist := by
  refine le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _))
    (X_pair_sum H h hA hh e x S)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_self (latDist_nonneg_oc _ _) hL1) H.τ_pos.le)) _

/-- Columns of `X_h`. -/
lemma X_pair_col (H : StepCtx M T L fam spec τ) (h : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, pairNorm A (fam.X_ker h (e, y) x, fam.X_ker (h + 1) (e, y) x) *
      Real.exp (τ * latDist x y) ^ (6 + 1) ≤
        2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist := by
  classical
  have h1 := X_pair_sum H h hA hh e x (S.image (reflE x))
  rw [Finset.sum_image fun a _ b _ hab => (reflE x).injective hab] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) h1
  rw [X_col_eq_row fam h e x y, X_col_eq_row fam (h + 1) e x y, latDist_refl]

lemma X_pair_col_fine (H : StepCtx M T L fam spec τ) (h : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (e : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ y ∈ S, pairNorm A (fam.X_ker h (e, y) x, fam.X_ker (h + 1) (e, y) x) *
      Real.exp (τ * (latDist x y / L)) ^ (6 + 1) ≤
        2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist := by
  refine le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (pairNorm_nonneg hA _))
    (X_pair_col H h hA hh e x S)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_self (latDist_nonneg_oc _ _) hL1) H.τ_pos.le)) _

/-- Rows of `M_h`. -/
lemma M_pair_sum (H : StepCtx M T L fam spec τ) (h : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hh : A * (L : ℝ) ^ (-(h : ℤ)) ≤ 1) (e e' : Fin 4) (x : LatticeSite) (S : Finset LatticeSite) :
    ∑ Z ∈ S, pairNorm A (fam.M_fine h (e, x) (e', Z), fam.M_fine (h + 1) (e, x) (e', Z)) *
      Real.exp (τ * (latDist x (latScale L Z) / L + 2)) ^ (6 + 1) ≤
        Real.exp (14 * τ) * (2 * rowConst fam.m_op fam.C_M + rowConst fam.m_op fam.C_hist) := by
  have hle : ∀ Z, Real.exp (τ * (latDist x (latScale L Z) / L + 2)) ^ (6 + 1) ≤
      Real.exp (14 * τ) * Real.exp (fam.m_op * (latDist x (latScale L Z) / L)) := fun Z => by
    rw [exp_pow_seven, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right H.τ_op
      (div_nonneg (latDist_nonneg_oc x (latScale L Z)) (Nat.cast_nonneg L))
    linarith
  have hCh := fam.hC_hist
  calc _ ≤ ∑ Z ∈ S, Real.exp (14 * τ) * (pairNorm A (fam.M_fine h (e, x) (e', Z),
          fam.M_fine (h + 1) (e, x) (e', Z)) * Real.exp (fam.m_op * (latDist x (latScale L Z) / L))) :=
        Finset.sum_le_sum fun Z _ => by
          have := mul_le_mul_of_nonneg_left (hle Z) (pairNorm_nonneg hA (fam.M_fine h (e, x) (e', Z),
            fam.M_fine (h + 1) (e, x) (e', Z)))
          linarith
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_pairNorm_le hA hh (by unfold rowConst; positivity) S
          (M_row_le fam h e e' x S) (M_row_le fam (h + 1) e e' x S) (M_row_hist fam h e e' x S)
          fun Z => (Real.exp_pos _).le) (Real.exp_pos _).le

/-- Rows of the covariance. The constant depends on `L`. -/
lemma C_pair_sum (H : StepCtx M T L fam spec τ) :
    ∃ K : ℝ, ∀ (h : ℕ) (A : ℝ), 0 ≤ A → A ^ 2 * (L : ℝ) ^ (-(h : ℤ)) ≤ 1 →
      ∀ (x : LatticeSite) (S : Finset LatticeSite),
      ∑ y ∈ S, pairNorm A (fam.C_ker h x y, fam.C_ker (h + 1) x y) *
        Real.exp (τ * (latDist x y / L)) ^ (6 + 1) ≤ K := by
  obtain ⟨K, hK, h1⟩ := H.cov
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  obtain ⟨G, hG, hGs⟩ := exists_lattice_exp_bound (div_pos H.τ_pos hL)
  refine ⟨K * G, fun h A hA hh x S => ?_⟩
  calc _ ≤ ∑ y ∈ S, K * Real.exp (-(τ / L) * latDist x y) := Finset.sum_le_sum fun y _ => by
        rw [exp_pow_seven]
        refine (mul_le_mul_of_nonneg_right (h1 h A hA hh x y) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc, ← Real.exp_add]
        refine le_of_eq ?_
        congr 2; ring
    _ ≤ K * G := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hGs x S) (by linarith)

/-! ### 2. Rows of the coarse field -/

/-- The coarse spins. -/
lemma uV (H : StepCtx M T L fam spec τ) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L Y) 6
      fun x ζ => (pV M T ζ x.2, pV M T ζ x.2) := fun k => by
  refine UT.comp (hasPoly_expMat T 6 k) 
    (F := fun (a : Fin M.dim) (x : DI M L σ β × LatticeSite) (ζ : Leg M.dim → ℝ) =>
      (ζ (.inl (x.2, a)), ζ (.inl (x.2, a)))) (fun a => ?_) fun a x => rfl
  refine UT.leg (K := 1) (by norm_num) 
    (l := fun x : DI M L σ β × LatticeSite => (Sum.inl (x.2, a) : Leg M.dim)) fun x => ?_
  change Real.exp (τ * (latDist (latScale L x.2) (latScale L x.2) / L)) ≤ 1
  rw [latDist_self_oc]; simp

/-- `X' = X_{h+1} V`. -/
lemma uCoarse (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6
      fun x ζ => (pCoarse M T fam x.1.h ζ g e x.2, pCoarse M T fam (x.1.h + 1) ζ g e x.2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h1 := UM.ksM (Φ := frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y))
    (uV (σ := σ) (β := β) H) (fun x (Z : LatticeSite) => (x.1, tC g Z))
    (fun x Z => fam.X_ker (x.1.h + 1) (e, x.2) Z) (fun x Z => fam.X_ker (x.1.h + 1 + 1) (e, x.2) Z)
    (fun x Z => Real.exp (τ * latDist x.2 Z)) (fun x Z => rfl)
    (fun x Z => Real.one_le_exp (mul_nonneg H.τ_pos.le (latDist_nonneg_oc _ _)))
    (fun x Z l => by
      refine lwt_move H.τ_pos.le (le_of_eq ?_) l
      rw [latDist_scale_oc, latDist_tC, mul_div_cancel_left₀ _ hL])
    (fun x S => X_pair_sum H (x.1.h + 1) x.1.hA x.1.hist2 e x.2 S)
  exact h1.smul StepModel.rowWeight

/-- Fine part of `M_h X'`. -/
lemma uNu (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) :
    UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6
      fun x ζ => (pNu M T fam x.1.h ζ g e x.2, pNu M T fam (x.1.h + 1) ζ g e x.2) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine UM.fsum (κ := Fin 4)
    (F := fun e' (x : DI M L σ β × LatticeSite) (ζ : Leg M.dim → ℝ) =>
    (ksM (fun Z => fam.M_fine x.1.h (e, x.2) (e', Z)) fun Z => pCoarse M T fam x.1.h ζ g e' Z,
      ksM (fun Z => fam.M_fine (x.1.h + 1) (e, x.2) (e', Z)) fun Z =>
        pCoarse M T fam (x.1.h + 1) ζ g e' Z)) fun e' => ?_
  exact UM.ksM (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x)
    (uCoarse (σ := σ) (β := β) H g e') (fun x (Z : LatticeSite) => (x.1, Z))
    (fun x Z => fam.M_fine x.1.h (e, x.2) (e', Z)) (fun x Z => fam.M_fine (x.1.h + 1) (e, x.2) (e', Z))
    (fun x Z => Real.exp (τ * (latDist x.2 (latScale L Z) / L + 2))) (fun x Z => rfl)
    (fun x Z => Real.one_le_exp (mul_nonneg H.τ_pos.le (add_nonneg
      (div_nonneg (latDist_nonneg_oc _ _) hL.le) (by norm_num))))
    (fun x Z l => by
      refine lwt_move H.τ_pos.le ?_ l
      have h1 := div_le_div_of_nonneg_right (latDist_tF_coarse (L := L) g x.2 Z) hL.le
      rwa [add_div, mul_div_assoc, div_self hL.ne', mul_one] at h1)
    (fun x S => M_pair_sum H x.1.h x.1.hA x.1.hist1 e e' x.2 S)

/-- Observation part of `M_h X'`. -/
lemma uW (H : StepCtx M T L fam spec τ) (g : Fin 8) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6
      fun x ζ => (pW M T fam x.1.h ζ g x.2, pW M T fam (x.1.h + 1) ζ g x.2) := by
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  refine UM.fsum (κ := Fin 4)
    (F := fun e' (x : DI M L σ β × LatticeSite) (ζ : Leg M.dim → ℝ) =>
    (ksM (fun Z => fam.X_ker (x.1.h + 1) (e', Z) x.2) fun Z => pCoarse M T fam x.1.h ζ g e' Z,
      ksM (fun Z => fam.X_ker (x.1.h + 1 + 1) (e', Z) x.2) fun Z =>
        pCoarse M T fam (x.1.h + 1) ζ g e' Z)) fun e' => ?_
  exact UM.ksM (Φ := frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y))
    (uCoarse (σ := σ) (β := β) H g e') (fun x (Z : LatticeSite) => (x.1, Z))
    (fun x Z => fam.X_ker (x.1.h + 1) (e', Z) x.2) (fun x Z => fam.X_ker (x.1.h + 1 + 1) (e', Z) x.2)
    (fun x Z => Real.exp (τ * latDist x.2 Z)) (fun x Z => rfl)
    (fun x Z => Real.one_le_exp (mul_nonneg H.τ_pos.le (latDist_nonneg_oc _ _)))
    (fun x Z l => by
      refine lwt_move H.τ_pos.le (le_of_eq ?_) l
      rw [latDist_scale_oc, latDist_tC, mul_div_cancel_left₀ _ hL])
    (fun x S => X_pair_col H (x.1.h + 1) x.1.hA x.1.hist2 e' x.2 S)

/-! ### 3. Rows of a fine configuration -/

/-- A family of fine configurations, one for each index and field. -/
abbrev QFam (M : PCMGroupRep) (L : ℕ) (σ β : ℝ) :=
  DI M L σ β → (Leg M.dim → ℝ) → LatticeSite → MatM M × MatM M

/-- `X = X_h q`. -/
lemma uFine (H : StepCtx M T L fam spec τ) {q : QFam M L σ β}
    (hq : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ => q x.1 ζ x.2)
    (g : Fin 8) (e : Fin 4) :
    UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6 fun x ζ =>
      (pFine M fam x.1.h (fun y => (q x.1 ζ y).1) g e x.2,
        pFine M fam (x.1.h + 1) (fun y => (q x.1 ζ y).2) g e x.2) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 := UM.ksM (Φ := frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) hq
    (fun x (y : LatticeSite) => (x.1, tF L g y)) (fun x y => fam.X_ker x.1.h (e, x.2) y)
    (fun x y => fam.X_ker (x.1.h + 1) (e, x.2) y) (fun x y => Real.exp (τ * (latDist x.2 y / L)))
    (fun x y => rfl)
    (fun x y => Real.one_le_exp (mul_nonneg H.τ_pos.le (div_nonneg (latDist_nonneg_oc _ _) hL.le)))
    (fun x y l => lwt_move H.τ_pos.le (le_of_eq (by rw [latDist_tF])) l)
    (fun x S => X_pair_sum_fine H x.1.h x.1.hA x.1.hist1 e x.2 S)
  exact h1.smul StepModel.rowWeight

/-- The spin of the block, seen from a fine site. -/
lemma uVblk (H : StepCtx M T L fam spec τ) (θ : LatticeSite → LatticeSite) :
    UM (frm M L σ β H.τ_pos.le θ) 6
      fun x ζ => (pV M T ζ (blk L (θ x.2)), pV M T ζ (blk L (θ x.2))) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine UM.move (uV (σ := σ) (β := β) H) (fun x : DI M L σ β × LatticeSite => (x.1, blk L (θ x.2)))
    (fun x => rfl) (c := Real.exp (τ * 2)) (Real.one_le_exp (by have := H.τ_pos; positivity))
    fun x l => lwt_move H.τ_pos.le ?_ l
  rw [div_le_iff₀ hL]; exact latDist_blk_le _

lemma uBase (H : StepCtx M T L fam spec τ) :
    UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6
      fun x ζ => (pBase M T L ζ x.2, pBase M T L ζ x.2) := uVblk H fun x => x

/-- The fine rows. -/
lemma uResF (H : StepCtx M T L fam spec τ) {q : QFam M L σ β}
    (hq : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ => q x.1 ζ x.2)
    (g : Fin 8) (e : Fin 4) :
    UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => tF L g x) 6 fun x ζ =>
      (pResF M T fam x.1.h ζ (fun y => (q x.1 ζ y).1) g e x.2,
        pResF M T fam (x.1.h + 1) ζ (fun y => (q x.1 ζ y).2) g e x.2) :=
  ((uFine H hq g e).sub (uNu H g e)).mul (uVblk H fun x => tF L g x).conjTranspose

/-- Block means. -/
lemma uMean (H : StepCtx M T L fam spec τ) {q : QFam M L σ β}
    (hq : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ => q x.1 ζ x.2) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L Y) 6 fun x ζ =>
      (pMean M spec (fun y => (q x.1 ζ y).1) x.2, pMean M spec (fun y => (q x.1 ζ y).2) x.2) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (NeZero.pos L)
  refine UM.fsum (κ := Fin L × Fin L)
    (F := fun p (x : DI M L σ β × LatticeSite) (ζ : Leg M.dim → ℝ) =>
    ((spec.b_wt p : ℂ) • (q x.1 ζ (bSite L x.2 p)).1, (spec.b_wt p : ℂ) • (q x.1 ζ (bSite L x.2 p)).2))
    fun p => UM.smul (spec.b_wt p) 
      (F := fun (x : DI M L σ β × LatticeSite) ζ => q x.1 ζ (bSite L x.2 p)) ?_
  refine UM.move hq (fun x : DI M L σ β × LatticeSite => (x.1, bSite L x.2 p))
    (fun x => rfl) (c := Real.exp (τ * 2)) (Real.one_le_exp (by have := H.τ_pos; positivity))
    fun x l => lwt_move H.τ_pos.le ?_ l
  rw [div_le_iff₀ hL]; exact latDist_bSite_le _ p

omit [NeZero L] in
lemma pMean_one {q : LatticeSite → MatM M} (hq : ∀ y, q y = 1) (Y : LatticeSite) :
    pMean M spec q Y = 1 := by
  unfold pMean
  simp only [hq]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, spec.hb_sum, Complex.ofReal_one, one_smul]

/-- Projected block means. -/
lemma uProj (H : StepCtx M T L fam spec τ) {q : QFam M L σ β}
    (hq : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ => q x.1 ζ x.2)
    (hq0 : ∀ s y, q s (fun _ => 0) y = (1, 1)) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L Y) 6 fun x ζ =>
      (pProj M spec (fun y => (q x.1 ζ y).1) x.2, pProj M spec (fun y => (q x.1 ζ y).2) x.2) := fun k => by
  have h1 := (uMean (spec := spec) H hq).sub (UM.const (1 : MatM M))
  refine (UT.comp (hasPoly_proj M H.frame spec 6 k) (fun j => h1 j) fun j x => ?_).congr fun x ζ => ?_
  · have e1 : pMean M spec (fun y => (q x.1 (fun _ => 0) y).1) x.2 = 1 :=
      pMean_one (fun y => by rw [hq0]) _
    have e2 : pMean M spec (fun y => (q x.1 (fun _ => 0) y).2) x.2 = 1 :=
      pMean_one (fun y => by rw [hq0]) _
    simp only [e1, e2, sub_self]
    unfold matCoord; split_ifs <;> simp
  · have e : ∀ A : MatM M, 1 + matOf (matCoord (A - 1)) = A := fun A => by
      rw [matOf_matCoord]; abel
    simp only [e]; rfl

/-- The observation rows. -/
lemma uResO (H : StepCtx M T L fam spec τ) {q : QFam M L σ β}
    (hq : UM (frm M L σ β H.τ_pos.le fun x : LatticeSite => x) 6 fun x ζ => q x.1 ζ x.2)
    (hq0 : ∀ s y, q s (fun _ => 0) y = (1, 1)) (g : Fin 8) :
    UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6 fun x ζ =>
      (pResO M T fam spec x.1.h ζ (fun y => (q x.1 ζ y).1) g x.2,
        pResO M T fam spec (x.1.h + 1) ζ (fun y => (q x.1 ζ y).2) g x.2) := by
  have hV : UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6
      fun x ζ => (pV M T ζ (tC g x.2), pV M T ζ (tC g x.2)) :=
    (uV (σ := σ) (β := β) H).comap (fun x : DI M L σ β × LatticeSite => (x.1, tC g x.2))
      (fun x => rfl) fun x => rfl
  have hP : UM (frm M L σ β H.τ_pos.le fun Y : LatticeSite => latScale L (tC g Y)) 6
      fun x ζ => (pProj M spec (fun y => (q x.1 ζ y).1) (tC g x.2),
        pProj M spec (fun y => (q x.1 ζ y).2) (tC g x.2)) :=
    (uProj (spec := spec) H hq hq0).comap (fun x : DI M L σ β × LatticeSite => (x.1, tC g x.2))
      (fun x => rfl) fun x => rfl
  exact (((hV.sub hP).smul StepModel.rowWeight).sub (uW H g)).mul hV.conjTranspose

end Chain

end PCMMassGap
