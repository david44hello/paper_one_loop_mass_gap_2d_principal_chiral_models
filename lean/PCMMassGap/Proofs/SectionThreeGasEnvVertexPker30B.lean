-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasSectorGramRows30B
import Mathlib

/-!
# Section 3, the gas of one step: the conditional mean on the torus

The operator `P_h` of `[SharpO4, Lemma 4.1]`, folded to the torus. `X_h P_h = M_h X_{h+1}` on the fine rows and
`1 - Q P_h = X_{h+1}* X_{h+1}` on the observations, so the fine field `P_h y` solves all rows for the output field `y`.
It commutes with the turns about block centers, because it is the unique solution of `(K_h + Q* Q) u = Q* y`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `P_h` on the torus. -/
noncomputable def kerP (x : TorusSite (m * L)) (Y : TorusSite m) : ℝ := foldT m (𝒮.fam.P 𝒮.h (liftSite x)) Y

lemma envv_P_absLe (x : LatticeSite) : AbsLe (𝒮.fam.P 𝒮.h x) 𝒮.fam.C0 := fun S => by
  refine le_trans (Finset.sum_le_sum fun y _ => ?_) ((𝒮.fam.P_row_bounds 𝒮.h).1 x S)
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg 𝒮.fam.hm_op.le (siteDistToCoarse_nonneg _ _)))

lemma envv_P_row (x : TorusSite (m * L)) : ∑ Y, |𝒮.kerP m x Y| ≤ 𝒮.fam.C0 :=
  foldT_abs_sum_le (𝒮.envv_P_absLe _)

lemma envv_P_shift (hL : 6 ≤ L) : ShiftInv (m * L) m (𝒮.fam.P 𝒮.h) := by
  intro k x y
  rw [latScale_periodMul]
  exact (fam_trans_inv hL 𝒮.fam 𝒮.h).2.2 (latScale (m : ℤ) k) x y

/-- `X_h P_h = M_h X_{h+1}`, `[SharpO4, (4.9)]`, on the torus. -/
lemma envv_XP (hL : 6 ≤ L) (f : Fin 4 × TorusSite (m * L)) (Y : TorusSite m) :
    ∑ x, 𝒮.full.kerX m f x * 𝒮.kerP m x Y = ∑ E, 𝒮.full.kerMf m f E * 𝒮.full.kerX' m E Y := by
  have h1 := foldT_comp (n₁ := m * L) (n₂ := m) (A := 𝒮.fam.X_ker 𝒮.h (f.1, liftSite f.2)) (B := 𝒮.fam.P 𝒮.h)
    (𝒮.X_absLe 𝒮.h f.1 (liftSite f.2)) (fun x => 𝒮.envv_P_absLe x) (𝒮.envv_P_shift m hL) Y
  have h2 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (j : Fin 4) z => 𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (j, z))
    (B := fun j z y => 𝒮.fam.X_ker (𝒮.h + 1) (j, z) y)
    (fun j => 𝒮.M_row_absLe 𝒮.h f.1 j (liftSite f.2)) (fun j z => 𝒮.X_absLe (𝒮.h + 1) j z)
    (fun j => 𝒮.X_shiftInv (𝒮.h + 1) m j) Y
  simp_rw [kerX_full_eq, kerX'_full_eq, kerMf_full_eq]
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact foldT_congr (fun y' => (𝒮.fam.completion_4_9_fine 𝒮.h (f.1, liftSite f.2) y').symm) Y

/-- `1 - Q P_h = X_{h+1}* X_{h+1}`, `[SharpO4, (4.9)]`, on the torus. -/
lemma envv_QP (hL : 6 ≤ L) (w Y : TorusSite m) :
    ∑ x, torusQ smoothL5Profile1D L m w x * 𝒮.kerP m x Y =
      (if w = Y then 1 else 0) - ∑ E, 𝒮.full.kerX' m E w * 𝒮.full.kerX' m E Y := by
  obtain ⟨b, hb⟩ := exists_blockAvgKernel_absLe L
  have h1 := foldT_comp (n₁ := m * L) (n₂ := m) (A := blockAvgKernel smoothL5Profile1D L (liftSite w))
    (B := 𝒮.fam.P 𝒮.h) (hb _) (fun x => 𝒮.envv_P_absLe x) (𝒮.envv_P_shift m hL) Y
  have h2 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (j : Fin 4) z => 𝒮.fam.X_ker (𝒮.h + 1) (j, z) (liftSite w))
    (B := fun j z y => 𝒮.fam.X_ker (𝒮.h + 1) (j, z) y)
    (fun j => 𝒮.X_col_absLe (𝒮.h + 1) j (liftSite w)) (fun j z => 𝒮.X_absLe (𝒮.h + 1) j z)
    (fun j => 𝒮.X_shiftInv (𝒮.h + 1) m j) Y
  have h3 : ∑ E, 𝒮.full.kerX' m E w * 𝒮.full.kerX' m E Y = foldT m (fun y' => ∑' p : Fin 4 × LatticeSite,
      𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) (liftSite w) * 𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) y') Y := by
    refine Eq.trans (Finset.sum_congr rfl fun E _ => ?_) h2
    rw [show E = (E.1, E.2) from rfl, 𝒮.kerX'_full_transpose m E.1 E.2 w, 𝒮.kerX'_full_eq m (E.1, E.2) Y]
  have b1 : AbsLe (fun y' => ∑' x, blockAvgKernel smoothL5Profile1D L (liftSite w) x * 𝒮.fam.P 𝒮.h x y') _ :=
    comp_absLe (hb _) (fun x => 𝒮.envv_P_absLe x) 𝒮.fam.hC0
  have b2 : AbsLe (fun y' => ∑' p : Fin 4 × LatticeSite, 𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) (liftSite w) *
      𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) y') _ :=
    comp_absLe (A := fun p : Fin 4 × LatticeSite => 𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) (liftSite w))
      (B := fun p y' => 𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) y')
      (AbsLe.fin_prod fun j => 𝒮.X_col_absLe (𝒮.h + 1) j (liftSite w))
      (fun p => 𝒮.X_absLe (𝒮.h + 1) p.1 p.2) (opC_pos 𝒮.fam).le
  have key : ∀ y', (∑' x, blockAvgKernel smoothL5Profile1D L (liftSite w) x * 𝒮.fam.P 𝒮.h x y') +
      (∑' p : Fin 4 × LatticeSite, 𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) (liftSite w) *
        𝒮.fam.X_ker (𝒮.h + 1) (p.1, p.2) y') = if y' = liftSite w then 1 else 0 := by
    intro y'
    have h4 := 𝒮.fam.completion_4_9_coarse 𝒮.h (liftSite w) y'
    simp_rw [𝒮.fam.completion_4_8_V] at h4
    refine (congrArg (_ + ·) h4).trans ?_
    rw [add_sub_cancel]
    simp only [eq_comm]
  rw [eq_sub_iff_add_eq, h3]
  refine (congrArg (· + _) h1).trans ?_
  rw [foldT_add b1 b2, foldT_congr key]
  unfold foldT
  rw [tsum_fold_single, projTorus_lift]
  simp [eq_comm]

/-- `(K_h + Q* Q) P_h = Q*` on the torus. -/
lemma envv_AP (hL : 6 ≤ L) (x : TorusSite (m * L)) (Y : TorusSite m) :
    ∑ z, torusCondPrec 𝒮.fam 𝒮.h m x z * 𝒮.kerP m z Y = torusQ smoothL5Profile1D L m Y x := by
  have h1 : ∀ z, torusCondPrec 𝒮.fam 𝒮.h m x z = (∑ e, 𝒮.full.kerX m e x * 𝒮.full.kerX m e z) +
      ∑ w, torusQ smoothL5Profile1D L m w x * torusQ smoothL5Profile1D L m w z := fun z => by
    rw [𝒮.secg_full_gram m x z]; rfl
  calc ∑ z, torusCondPrec 𝒮.fam 𝒮.h m x z * 𝒮.kerP m z Y
      = ∑ e, 𝒮.full.kerX m e x * (∑ z, 𝒮.full.kerX m e z * 𝒮.kerP m z Y) +
          ∑ w, torusQ smoothL5Profile1D L m w x * ∑ z, torusQ smoothL5Profile1D L m w z * 𝒮.kerP m z Y := by
        simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => by ring
    _ = (∑ E, (∑ e, 𝒮.full.kerMf m e E * 𝒮.full.kerX m e x) * 𝒮.full.kerX' m E Y) +
          (torusQ smoothL5Profile1D L m Y x -
            ∑ E, (∑ w, 𝒮.full.kerX' m E w * torusQ smoothL5Profile1D L m w x) * 𝒮.full.kerX' m E Y) := by
        congr 1
        · simp_rw [𝒮.envv_XP m hL, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => by ring
        · simp_rw [𝒮.envv_QP m hL, mul_sub, Finset.sum_sub_distrib]
          congr 1
          · simp
          · simp_rw [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => by ring
    _ = _ := by simp_rw [𝒮.torus_MX m hL]; ring

lemma envv_condPrec_coercive (hL : 6 ≤ L) (hhist : 𝒮.fam.C_hist / (𝒮.fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) :
    Coercive (torusCondPrec 𝒮.fam 𝒮.h m) (holePrecLowerConst L) := by
  intro u
  have h2 := torus_cond_prec_posDef hL 𝒮.fam hhist 𝒮.h m u
  have h3 := torusCondPrec_quad_eq 𝒮.fam 𝒮.h m u
  have h4 : ∑ x, ∑ y, u x * torusCondPrec 𝒮.fam 𝒮.h m x y * u y = dotProduct u (torusCondPrec 𝒮.fam 𝒮.h m *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h4, h3]
  have hpos : 0 < 1215000 * (L : ℝ) ^ 2 := by
    have : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  unfold holePrecLowerConst
  rw [inv_mul_eq_div, div_le_iff₀' hpos]; exact h2

/-- `P_h` commutes with the turns. -/
lemma envv_P_turn (hL : 6 ≤ L) (hhist : 𝒮.fam.C_hist / (𝒮.fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (g : Fin 8)
    (x : TorusSite (m * L)) (Y : TorusSite m) : 𝒮.kerP m (fineTurn m L g x) (coarseTurn m g Y) = 𝒮.kerP m x Y := by
  have hA : ∀ a b, torusCondPrec 𝒮.fam 𝒮.h m (fineTurn m L g a) (fineTurn m L g b) = torusCondPrec 𝒮.fam 𝒮.h m a b :=
    fun a b => congrArg₂ (· + ·) (vac_torusK_turn hL 𝒮.fam 𝒮.h _ _ g a b) (vac_torusQstarQ_turn hL g a b)
  have h0 : Matrix.of (torusCondPrec 𝒮.fam 𝒮.h m) *ᵥ
      (fun z => 𝒮.kerP m (fineTurn m L g z) (coarseTurn m g Y) - 𝒮.kerP m z Y) = 0 := by
    funext a
    change ∑ z, torusCondPrec 𝒮.fam 𝒮.h m a z *
      (𝒮.kerP m (fineTurn m L g z) (coarseTurn m g Y) - 𝒮.kerP m z Y) = 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [𝒮.envv_AP m hL, sub_eq_zero]
    calc ∑ z, torusCondPrec 𝒮.fam 𝒮.h m a z * 𝒮.kerP m (fineTurn m L g z) (coarseTurn m g Y)
        = ∑ z, torusCondPrec 𝒮.fam 𝒮.h m (fineTurn m L g a) (fineTurn m L g z) *
            𝒮.kerP m (fineTurn m L g z) (coarseTurn m g Y) := Finset.sum_congr rfl fun z _ => by rw [hA]
      _ = ∑ z, torusCondPrec 𝒮.fam 𝒮.h m (fineTurn m L g a) z * 𝒮.kerP m z (coarseTurn m g Y) :=
          (Equiv.ofBijective _ (fineTurn_bijective m L g)).sum_comp fun z =>
            torusCondPrec 𝒮.fam 𝒮.h m (fineTurn m L g a) z * 𝒮.kerP m z (coarseTurn m g Y)
      _ = torusQ smoothL5Profile1D L m Y a := by rw [𝒮.envv_AP m hL, vac_torusQ_turn hL]
  have h1 := congrFun ((𝒮.envv_condPrec_coercive m hL hhist).eq_zero (holePrecLowerConst_pos hL) h0) x
  exact sub_eq_zero.mp h1

end StepModel

end PCMMassGap
