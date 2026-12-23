-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeReserveIdent30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaDefs30B
import Mathlib

/-!
# Section 3, the canonical orbit: the exact action, kernels

* `ala_torusK_act`: the folded `K_h` does not change under the turns of the torus.
* `ala_XX`, `ala_XX'`: `X* X = K` on the fine and on the coarse torus.
* `ala_core`: sums over the turned rows of an operator `X` with `X* X = K`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. The folded `K_h` -/

section Kernel

variable {L : ℕ} [NeZero L] {fam : ScalarBlockOperatorFamily smoothL5Profile1D L}

lemma ala_torusK_lift (hL : 6 ≤ L) (h n : ℕ) [NeZero n] (u v : LatticeSite) :
    torusK fam h n (projTorus n u) (projTorus n v) =
      ∑' k : LatticeSite, fam.K h u (latAdd v (latScale (n : ℤ) k)) := by
  have e1 : ∀ y : TorusSite n, foldT n (fam.K h (liftSite (projTorus n u))) y = foldT n (fam.K h u) y := by
    intro y
    set j : LatticeSite := (u.1 / (n : ℤ), u.2 / (n : ℤ))
    have hu : u = latAdd (liftSite (projTorus n u)) (latScale (n : ℤ) j) :=
      ((torusLatticeEquiv n).apply_symm_apply u).symm
    unfold foldT
    rw [← (Equiv.addRight j).tsum_eq fun k => fam.K h u (latAdd (liftSite y) (latScale (n : ℤ) k))]
    refine tsum_congr fun k => ?_
    conv_rhs => rw [hu]
    rw [← (fam_trans_inv hL fam h).1 (latScale (n : ℤ) j) (liftSite (projTorus n u))]
    congr 1
    unfold latAdd latScale
    ext <;> simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add] <;> ring
  rw [foldT_proj (n := n) (fam.K h u) v, ← e1]
  rfl

lemma ala_act_proj {n : ℕ} (κ : ZMod n) (g : Fin 8) (x : TorusSite n) :
    squareAct κ g x = projTorus n (latAdd (tC g (cen x)) (cen (squareAct κ g (0 : TorusSite n)))) := by
  rw [proj_add, ← proj_tC, projTorus_cen, projTorus_cen]
  have h1 := squareAct_add κ g (0 : TorusSite n) x
  rw [zero_add] at h1
  rw [h1, add_comm]
  rfl

/-- The folded `K_h` does not change under a turn of the torus about any center. -/
lemma ala_torusK_act (hL : 6 ≤ L) (h n : ℕ) [NeZero n] (κ : ZMod n) (g : Fin 8) (x y : TorusSite n) :
    torusK fam h n (squareAct κ g x) (squareAct κ g y) = torusK fam h n x y := by
  conv_rhs => rw [← projTorus_cen x, ← projTorus_cen y]
  rw [ala_act_proj κ g x, ala_act_proj κ g y, ala_torusK_lift hL, ala_torusK_lift hL, ← (tCE g).tsum_eq]
  refine tsum_congr fun k => ?_
  set c := cen (squareAct κ g (0 : TorusSite n))
  have h1 : latAdd (latAdd (tC g (cen y)) c) (latScale (n : ℤ) (tC g k)) =
      latAdd (tC g (latAdd (cen y) (latScale (n : ℤ) k))) c := by
    have hs : tC g (latScale (n : ℤ) k) = latScale (n : ℤ) (tC g k) := by
      fin_cases g <;> simp [tC, squareAct, latScale]
    rw [tC_add, hs]
    unfold latAdd
    ext <;> simp only <;> ring
  change fam.K h (latAdd (tC g (cen x)) c) (latAdd (latAdd (tC g (cen y)) c) (latScale (n : ℤ) (tC g k))) = _
  rw [h1, (fam_trans_inv hL fam h).1, (fam_square_inv fam hL g h).1]

end Kernel

namespace StepModel

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

/-- `X_h* X_h = K_h` on a torus. -/
lemma ala_XX_gen (h n : ℕ) [NeZero n] (x y : TorusSite n) :
    ∑ f : Fin 4 × TorusSite n, foldT n (𝒮.fam.X_ker h (f.1, liftSite f.2)) x *
      foldT n (𝒮.fam.X_ker h (f.1, liftSite f.2)) y = torusK 𝒮.fam h n x y := by
  have h1 := foldT_comp_fin (n₁ := n) (n₂ := n)
    (A := fun (i : Fin 4) z => 𝒮.fam.X_ker h (i, z) (liftSite x))
    (B := fun i z y => 𝒮.fam.X_ker h (i, z) y)
    (fun i => 𝒮.X_col_absLe h i (liftSite x)) (fun i z => 𝒮.X_absLe h i z)
    (fun i => 𝒮.X_shiftInv h n i) y
  have h2 : ∀ f : Fin 4 × TorusSite n, foldT n (𝒮.fam.X_ker h (f.1, liftSite f.2)) x =
      foldT n (fun z => 𝒮.fam.X_ker h (f.1, z) (liftSite x)) f.2 := fun f =>
    foldT_transpose (𝒮.X_shiftInv h n f.1) f.2 x
  simp_rw [h2]
  rw [h1]
  exact foldT_congr (fun y' => 𝒮.fam.XstarX_eq_K h (liftSite x) y') y

lemma ala_XX (x y : TorusSite (m * L)) :
    ∑ f, 𝒮.full.kerX m f x * 𝒮.full.kerX m f y = torusK 𝒮.fam 𝒮.h (m * L) x y := by
  simp_rw [kerX_full_eq]
  exact 𝒮.ala_XX_gen 𝒮.h (m * L) x y

lemma ala_XX' (x y : TorusSite m) :
    ∑ f, 𝒮.full.kerX' m f x * 𝒮.full.kerX' m f y = torusK 𝒮.fam (𝒮.h + 1) m x y := by
  simp_rw [kerX'_full_eq]
  exact 𝒮.ala_XX_gen (𝒮.h + 1) m x y

lemma ala_rw_sq : rowWeight * rowWeight = 1 / 8 := Real.mul_self_sqrt (by norm_num)

end StepModel

/-! ### 2. Sums over the turned rows -/

/-- Turned rows of an operator `k` with `k* k = K`, when `K` is invariant under the turns. -/
lemma ala_core {S I : Type*} [Fintype S] [Fintype I] {k : I → S → ℝ} {K : S → S → ℝ}
    (hk : ∀ x y, ∑ f, k f x * k f y = K x y) (t : Fin 8 → S ≃ S) (ht : ∀ g x y, K (t g x) (t g y) = K x y)
    (Φ : S → S → ℝ) :
    ∑ p : Fin 8 × I, StepModel.rowWeight * StepModel.rowWeight *
      ∑ x, ∑ y, k p.2 x * k p.2 y * Φ (t p.1 x) (t p.1 y) = ∑ x, ∑ y, K x y * Φ x y := by
  have h1 : ∀ g : Fin 8, ∑ f, ∑ x, ∑ y, k f x * k f y * Φ (t g x) (t g y) = ∑ x, ∑ y, K x y * Φ x y := by
    intro g
    rw [← (t g).sum_comp fun x => ∑ y, K x y * Φ x y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (t g).sum_comp fun y => K (t g x) y * Φ (t g x) y, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [ht, ← hk, Finset.sum_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [StepModel.ala_rw_sq]
  push_cast
  ring

/-- Turned observation rows. -/
lemma ala_core_obs {S : Type*} [Fintype S] (t : Fin 8 → S ≃ S) (Φ : S → ℝ) :
    ∑ o : Fin 8 × S, StepModel.rowWeight * StepModel.rowWeight * Φ (t o.1 o.2) = ∑ y, Φ y := by
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [(t _).sum_comp Φ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [StepModel.ala_rw_sq]
  push_cast
  ring

end PCMMassGap
