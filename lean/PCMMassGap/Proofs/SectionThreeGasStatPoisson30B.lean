-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
public import PCMMassGap.Proofs.SectionThreeVacuumLaw30B
public import PCMMassGap.Proofs.SectionThreeGasSpinsCov30B
public import PCMMassGap.Proofs.PhysicalOrder2LayerTelescope30B
public import PCMMassGap.Proofs.WickContractionWinding30B
import Mathlib

/-!
# Section 3, the gas of one step: the interpolated field solves all rows

`[SharpO4, (4.9)]`, `M_h X_{h+1} = (X_h P_h, 1 - Q P_h)`, on the torus.

* `stat_XP`: the fine part, `X_h P_h = M_f X_{h+1}`.
* `stat_QP`: the coarse part, `X_{h+1}* X_{h+1} = 1 - Q P_h`.
* `stat_torusP_turn`: `P_h` commutes with the turns about block centers.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open Classical

/-! ### 1. The turns -/

/-- The interpolation `P_h` commutes with the turns. It is the only solution of `(K_h + Q* Q) P = Q*`. -/
lemma stat_torusP_turn {L : ℕ} (hL : 6 ≤ L) [NeZero L] (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hhist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350) (h m : ℕ) [NeZero m] (g : Fin 8)
    (x : TorusSite (m * L)) (Y : TorusSite m) :
    torusP fam h m (fineTurn m L g x) (coarseTurn m g Y) = torusP fam h m x Y := by
  set u : TorusSite (m * L) → ℝ := fun z =>
    torusP fam h m (fineTurn m L g z) (coarseTurn m g Y) - torusP fam h m z Y with hu
  have hA : ∀ a : TorusSite (m * L), ∑ z, (torusK fam h (m * L) a z + torusQstarQ L m a z) * u z = 0 := by
    intro a
    have h1 := torus_AP_eq_Qstar hL fam h m (fineTurn m L g a) (coarseTurn m g Y)
    have h2 := torus_AP_eq_Qstar hL fam h m a Y
    rw [← (fineTurn_bijective m L g).sum_comp, vac_torusQ_turn hL g Y a, ← h2] at h1
    simp only [hu, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) h1
    have h3 : torusK fam h (m * L) (fineTurn m L g a) (fineTurn m L g z) = torusK fam h (m * L) a z :=
      vac_torusK_turn hL fam h (m * L) _ g a z
    have h4 := vac_torusQstarQ_turn (m := m) hL g a z
    rw [← h3, ← h4]
    rfl
  have h1 := torus_cond_prec_posDef hL fam hhist h m u
  rw [← torusCondPrec_quad_eq] at h1
  have h2 : dotProduct u (torusCondPrec fam h m *ᵥ u) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have h3 : (torusCondPrec fam h m *ᵥ u) a = 0 := hA a
    rw [h3, mul_zero]
  rw [h2, mul_zero] at h1
  have h3 : u x ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun z => u z ^ 2) (fun z _ => sq_nonneg _) (Finset.mem_univ x)).trans h1
  have h4 : u x = 0 := pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _))
  exact sub_eq_zero.mp h4

/-! ### 2. The identities -/

lemma stat_P_absLe {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    AbsLe (fam.P h x) fam.C0 :=
  AbsLe.of_exp fam.hm_op.le (fun z => siteDistToCoarse_nonneg x z) ((fam.P_row_bounds h).1 x)

lemma stat_P_shift {L : ℕ} (hL : 6 ≤ L) (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) :
    ShiftInv (m * L) m (fam.P h) := by
  intro k x z
  rw [latScale_periodMul]
  exact (fam_trans_inv hL fam h).2.2 (latScale (m : ℤ) k) x z

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `X_h P_h = M_f X_{h+1}` on the torus, `[SharpO4, (4.9)]`. -/
lemma stat_XP (hL : 6 ≤ L) (f : Fin 4 × TorusSite (m * L)) (Y : TorusSite m) :
    ∑ y, 𝒮.full.kerX m f y * torusP 𝒮.fam 𝒮.h m y Y = ∑ E, 𝒮.full.kerMf m f E * 𝒮.full.kerX' m E Y := by
  have h1 := foldT_comp (n₁ := m * L) (n₂ := m) (𝒮.X_absLe 𝒮.h f.1 (liftSite f.2))
    (fun z => stat_P_absLe 𝒮.fam 𝒮.h z) (stat_P_shift hL 𝒮.fam 𝒮.h m) Y
  have h2 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (j : Fin 4) z => 𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (j, z))
    (B := fun j z y => 𝒮.fam.X_ker (𝒮.h + 1) (j, z) y)
    (fun j => 𝒮.M_row_absLe 𝒮.h f.1 j (liftSite f.2)) (fun j z => 𝒮.X_absLe (𝒮.h + 1) j z)
    (fun j => 𝒮.X_shiftInv (𝒮.h + 1) m j) Y
  have e1 : ∀ y, 𝒮.full.kerX m f y * torusP 𝒮.fam 𝒮.h m y Y =
      foldT (m * L) (𝒮.fam.X_ker 𝒮.h (f.1, liftSite f.2)) y * foldT m (𝒮.fam.P 𝒮.h (liftSite y)) Y := fun y => by
    rw [kerX_full_eq]; rfl
  have e2 : ∀ E, 𝒮.full.kerMf m f E * 𝒮.full.kerX' m E Y =
      foldT m (fun z => 𝒮.fam.M_fine 𝒮.h (f.1, liftSite f.2) (E.1, z)) E.2 *
        foldT m (𝒮.fam.X_ker (𝒮.h + 1) (E.1, liftSite E.2)) Y := fun E => by
    rw [kerMf_full_eq, kerX'_full_eq]
  rw [Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_congr rfl fun E _ => e2 E, h1]
  refine Eq.trans ?_ h2.symm
  exact foldT_congr (fun z => (𝒮.fam.completion_4_9_fine 𝒮.h (f.1, liftSite f.2) z).symm) Y

/-- `X_{h+1}* X_{h+1} = K_{h+1}` on the coarse torus. -/
lemma stat_coarse_gram (x y : TorusSite m) :
    ∑ E, 𝒮.full.kerX' m E x * 𝒮.full.kerX' m E y = torusK 𝒮.fam (𝒮.h + 1) m x y := by
  have h1 := foldT_comp_fin (n₁ := m) (n₂ := m)
    (A := fun (i : Fin 4) u => 𝒮.fam.X_ker (𝒮.h + 1) (i, u) (liftSite x))
    (B := fun i z y => 𝒮.fam.X_ker (𝒮.h + 1) (i, z) y)
    (fun i => 𝒮.X_col_absLe (𝒮.h + 1) i (liftSite x)) (fun i z => 𝒮.X_absLe (𝒮.h + 1) i z)
    (fun i => 𝒮.X_shiftInv (𝒮.h + 1) m i) y
  have h2 : ∀ E : Fin 4 × TorusSite m, 𝒮.full.kerX' m E x * 𝒮.full.kerX' m E y =
      foldT m (fun u => 𝒮.fam.X_ker (𝒮.h + 1) (E.1, u) (liftSite x)) E.2 *
        foldT m (𝒮.fam.X_ker (𝒮.h + 1) (E.1, liftSite E.2)) y := fun E => by
    rw [← 𝒮.kerX'_full_transpose m E.1 E.2 x, ← 𝒮.kerX'_full_eq m E y]
  rw [Finset.sum_congr rfl fun E _ => h2 E]
  refine h1.trans ?_
  exact foldT_congr (fun z => 𝒮.fam.XstarX_eq_K (𝒮.h + 1) (liftSite x) z) y

/-- `M_c X_{h+1} = 1 - Q P_h` on the torus, `[SharpO4, (4.9)]`. -/
lemma stat_QP (hL : 6 ≤ L) (w Y : TorusSite m) :
    ∑ E, 𝒮.full.kerMc m w E * 𝒮.full.kerX' m E Y =
      (if w = Y then (1 : ℝ) else 0) -
        ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m w x * torusP 𝒮.fam 𝒮.h m x Y := by
  rw [torus_I_sub_QP_eq_Knext hL 𝒮.fam 𝒮.h m w Y, ← 𝒮.stat_coarse_gram m w Y]
  exact Finset.sum_congr rfl fun E _ => by rw [kerMc_eq]

end StepModel

end PCMMassGap
