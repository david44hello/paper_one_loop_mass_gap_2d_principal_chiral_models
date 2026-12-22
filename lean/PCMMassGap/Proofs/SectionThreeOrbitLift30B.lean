-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitVertex30B
import Mathlib

/-!
# Section 3, the canonical orbit: the torus model is the model on `ℤ²` at periodic fields

`perF y z` unfolds a coarse field `y` and a fine field `z` on the torus to `ℤ²`. Every object of the complete model
`fullModel` at the torus site of a lattice site equals the object of `SectionThreeOrbitPlane30B` at this
lattice site and at the unfolded field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-! ### 1. Projections -/

lemma proj_add {n : ℕ} (x a : LatticeSite) : projTorus n (latAdd x a) = projTorus n x + projTorus n a := by
  unfold projTorus latAdd; ext <;> simp

lemma proj_period {n : ℕ} (x k : LatticeSite) :
    projTorus n (latAdd x (latScale (n : ℤ) k)) = projTorus n x := by
  unfold projTorus latAdd latScale; ext <;> simp

lemma lift_proj {n : ℕ} [NeZero n] (x : LatticeSite) :
    latAdd (liftSite (projTorus n x)) (latScale (n : ℤ) (x.1 / (n : ℤ), x.2 / (n : ℤ))) = x :=
  (torusLatticeEquiv n).apply_symm_apply x

lemma proj_tC {m : ℕ} (g : Fin 8) (Y : LatticeSite) :
    coarseTurn m g (projTorus m Y) = projTorus m (tC g Y) := by
  fin_cases g <;> simp [coarseTurn, tC, squareAct, projTorus]

lemma proj_tF {m L : ℕ} (g : Fin 8) (x : LatticeSite) :
    fineTurn m L g (projTorus (m * L) x) = projTorus (m * L) (tF L g x) := by
  fin_cases g <;> simp [fineTurn, tF, squareAct, projTorus]

lemma latScale_mul (m L : ℕ) (k : LatticeSite) :
    latScale ((m * L : ℕ) : ℤ) k = latScale (L : ℤ) (latScale (m : ℤ) k) := by
  unfold latScale; ext <;> push_cast <;> ring

/-- The block of a torus site. -/
lemma block_proj {m L : ℕ} [NeZero m] [NeZero L] (x : LatticeSite) :
    blockOfFine m L (projTorus (m * L) x) = projTorus m (blk L x) := by
  have h1 := lift_proj (n := m * L) x
  conv_rhs => rw [← h1, latScale_mul, blk_add, proj_period]
  have key : ∀ a : ZMod (m * L), ((a.val / L : ℕ) : ZMod m) = (((a.val : ℤ) / (L : ℤ) : ℤ) : ZMod m) :=
    fun a => by rw [← Int.natCast_div, Int.cast_natCast]
  exact Prod.ext (key _) (key _)

/-! ### 2. Unfolded fields -/

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L}

/-- Unfolding of a coarse and a fine field. -/
def perF {d m L : ℕ} (y : TorusSite m → Fin d → ℝ) (z : TorusSite (m * L) → Fin d → ℝ) : Leg d → ℝ
  | .inl p => y (projTorus m p.1) p.2
  | .inr p => z (projTorus (m * L) p.1) p.2

lemma perF_period {d m : ℕ} (y : TorusSite m → Fin d → ℝ) (z : TorusSite (m * L) → Fin d → ℝ)
    (k : LatticeSite) : shFld L (latScale (m : ℤ) k) (perF (L := L) y z) = perF (L := L) y z := by
  funext x
  rcases x with p | p
  · change y (projTorus m (latAdd p.1 (latScale (m : ℤ) k))) p.2 = _
    rw [proj_period]; rfl
  · change z (projTorus (m * L) (latAdd p.1 (latScale (L : ℤ) (latScale (m : ℤ) k)))) p.2 = _
    rw [← latScale_mul, proj_period]; rfl

/-- The coarse configuration of a coarse field. -/
noncomputable def cfgOf (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {m : ℕ}
    (y : TorusSite m → Fin M.dim → ℝ) : TorusConfig M m := fun Y => expG M T (y Y)

lemma rho_cfgOf (hT : IsLieFrame M T) {m : ℕ} (y : TorusSite m → Fin M.dim → ℝ)
    (z : TorusSite (m * L) → Fin M.dim → ℝ) (Y : LatticeSite) :
    M.ρ (cfgOf T y (projTorus m Y)) = pV M T (perF (L := L) y z) Y := hT.rho_expG_eq _

/-! ### 3. Kernel sums -/

/-- Folding of a row at the torus site of a lattice site. -/
lemma fold_row {n N : ℕ} [NeZero n] {K K₀ : LatticeSite → ℝ} (k₀ : LatticeSite)
    (hK : ∀ y, K (latAdd y (latScale (n : ℤ) k₀)) = K₀ y) (hs : Summable fun y => |K₀ y|)
    (W : TorusSite n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ Y : TorusSite n, ((∑' k : LatticeSite, K₀ (latAdd (liftSite Y) (latScale (n : ℤ) k)) : ℝ) : ℂ) •
      W Y = ksM K fun y => W (projTorus n y) := by
  rw [ksM_fold hs]
  refine ksM_reindex (trE (latScale (n : ℤ) k₀)) (fun y => (hK y).symm) fun y => ?_
  change _ = W (projTorus n (latAdd y (latScale (n : ℤ) k₀)))
  rw [proj_period]

section Torus

variable {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m]

/-- Row of the coarse edge operator. -/
lemma kerX'_sum (e : Fin 4) (Y : LatticeSite) (W : TorusSite m → MatM M) :
    ∑ Z, ((fullModel T fam spec h l).kerX' m (e, projTorus m Y) Z : ℂ) • W Z =
      ksM (fun Z => fam.X_ker (h + 1) (e, Y) Z) fun Z => W (projTorus m Z) := by
  have h1 := lift_proj (n := m) Y
  have hr := fold_row (n := m) (K := fun Z => fam.X_ker (h + 1) (e, Y) Z)
    (K₀ := fun Z => fam.X_ker (h + 1) (e, liftSite (projTorus m Y)) Z)
    (Y.1 / (m : ℤ), Y.2 / (m : ℤ)) (fun y => by
      have h2 := X_shift fam (h + 1) e (liftSite (projTorus m Y)) y
        (latScale (m : ℤ) (Y.1 / (m : ℤ), Y.2 / (m : ℤ)))
      rwa [h1] at h2) (X_row_summable fam (h + 1) e _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun Z _ => ?_
  congr 2
  unfold StepModel.kerX' fullModel
  simp only [ite_true]

/-- Row of the fine edge operator. -/
lemma kerX_sum (e : Fin 4) (x : LatticeSite) (W : TorusSite (m * L) → MatM M) :
    ∑ y, ((fullModel T fam spec h l).kerX m (e, projTorus (m * L) x) y : ℂ) • W y =
      ksM (fun y => fam.X_ker h (e, x) y) fun y => W (projTorus (m * L) y) := by
  have h1 := lift_proj (n := m * L) x
  have hr := fold_row (n := m * L) (K := fun y => fam.X_ker h (e, x) y)
    (K₀ := fun y => fam.X_ker h (e, liftSite (projTorus (m * L) x)) y)
    (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)) (fun y => by
      have h2 := X_shift fam h e (liftSite (projTorus (m * L) x)) y
        (latScale ((m * L : ℕ) : ℤ) (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)))
      rwa [h1] at h2) (X_row_summable fam h e _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 2
  unfold StepModel.kerX fullModel
  simp only [ite_true]

/-- Row of the fine part of `M_h`. -/
lemma kerMf_sum (e e' : Fin 4) (x : LatticeSite) (W : TorusSite m → MatM M) :
    ∑ Z, ((fullModel T fam spec h l).kerMf m (e, projTorus (m * L) x) (e', Z) : ℂ) • W Z =
      ksM (fun Z => fam.M_fine h (e, x) (e', Z)) fun Z => W (projTorus m Z) := by
  have h1 := lift_proj (n := m * L) x
  have hr := fold_row (n := m) (K := fun Z => fam.M_fine h (e, x) (e', Z))
    (K₀ := fun Z => fam.M_fine h (e, liftSite (projTorus (m * L) x)) (e', Z))
    (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)) (fun y => by
      have h2 := M_fine_shift fam h e e' (liftSite (projTorus (m * L) x)) y
        (latScale (m : ℤ) (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)))
      rwa [← latScale_mul, h1] at h2) (M_row_summable fam h e e' _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun Z _ => ?_
  congr 2
  unfold StepModel.kerMf fullModel
  simp only [ite_true]

lemma X_col_summable (h : ℕ) (e : Fin 4) (x : LatticeSite) :
    Summable fun y => |fam.X_ker h (e, y) x| := by
  have h1 := (reflE x).summable_iff.mpr (X_row_summable fam h e x)
  exact h1.congr fun y => by simp only [Function.comp_apply]; rw [X_col_eq_row fam h e x y]

/-- Row of the coarse part of `M_h`. It is a column of `X_{h+1}`. -/
lemma kerMc_sum (e : Fin 4) (Y : LatticeSite) (W : TorusSite m → MatM M) :
    ∑ Z, ((fullModel T fam spec h l).kerMc m (projTorus m Y) (e, Z) : ℂ) • W Z =
      ksM (fun Z => fam.X_ker (h + 1) (e, Z) Y) fun Z => W (projTorus m Z) := by
  have h1 := lift_proj (n := m) Y
  have hr := fold_row (n := m) (K := fun Z => fam.X_ker (h + 1) (e, Z) Y)
    (K₀ := fun Z => fam.X_ker (h + 1) (e, Z) (liftSite (projTorus m Y)))
    (Y.1 / (m : ℤ), Y.2 / (m : ℤ)) (fun y => by
      have h2 := X_shift fam (h + 1) e y (liftSite (projTorus m Y))
        (latScale (m : ℤ) (Y.1 / (m : ℤ), Y.2 / (m : ℤ)))
      rwa [h1] at h2) (X_col_summable (fam := fam) (h + 1) e _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun Z _ => ?_
  congr 2
  unfold StepModel.kerMc fullModel
  simp only [ite_true, fam.completion_4_8_V]

/-- Column of the coarse part of `M_h`. -/
lemma kerMc_col_sum (e : Fin 4) (Y : LatticeSite) (W : TorusSite m → MatM M) :
    ∑ Z, ((fullModel T fam spec h l).kerMc m Z (e, projTorus m Y) : ℂ) • W Z =
      ksM (fun Z => fam.X_ker (h + 1) (e, Y) Z) fun Z => W (projTorus m Z) := by
  rw [← kerX'_sum (T := T) (spec := spec) h l m e Y W]
  refine Finset.sum_congr rfl fun Z _ => ?_
  congr 2
  unfold StepModel.kerMc StepModel.kerX' fullModel
  simp only [ite_true, fam.completion_4_8_V]
  -- both are the periodic sum of the same row
  let neg : LatticeSite ≃ LatticeSite := Equiv.neg LatticeSite
  rw [← neg.tsum_eq]
  refine tsum_congr fun k => ?_
  have h2 := X_shift fam (h + 1) e (latAdd (liftSite (projTorus m Y)) (latScale (m : ℤ) (-k)))
    (liftSite Z) (latScale (m : ℤ) k)
  have h3 : latAdd (latAdd (liftSite (projTorus m Y)) (latScale (m : ℤ) (-k))) (latScale (m : ℤ) k) =
      liftSite (projTorus m Y) := by
    unfold latAdd latScale; ext <;> simp
  rw [h3] at h2
  exact h2.symm

/-! ### 4. The rows -/

variable (hT : IsLieFrame M T) (y : TorusSite m → Fin M.dim → ℝ) (z : TorusSite (m * L) → Fin M.dim → ℝ)

include hT

lemma coarseStack_eq (g : Fin 8) (e : Fin 4) (Y : LatticeSite) :
    (fullModel T fam spec h l).coarseStack m (cfgOf T y) (g, e, projTorus m Y) =
      pCoarse M T fam h (perF (L := L) y z) g e Y := by
  unfold StepModel.coarseStack pCoarse
  simp only
  rw [kerX'_sum h l m e Y fun Z => M.ρ (cfgOf T y (coarseTurn m g Z))]
  congr 2
  funext Z
  rw [proj_tC, rho_cfgOf hT y z]

lemma fineStack_eq {q : TorusConfig M (m * L)} {q' : LatticeSite → MatM M}
    (hq : ∀ x, M.ρ (q (projTorus (m * L) x)) = q' x) (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    (fullModel T fam spec h l).fineStack m q (g, e, projTorus (m * L) x) = pFine M fam h q' g e x := by
  have _ := hT
  unfold StepModel.fineStack pFine
  simp only
  rw [kerX_sum h l m e x fun y => M.ρ (q (fineTurn m L g y))]
  congr 2
  funext y
  rw [proj_tF, hq]

lemma nuOf_eq (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    (fullModel T fam spec h l).nuOf m ((fullModel T fam spec h l).coarseStack m (cfgOf T y))
      (g, e, projTorus (m * L) x) = pNu M T fam h (perF (L := L) y z) g e x := by
  unfold StepModel.nuOf pNu
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only
  rw [kerMf_sum h l m e e' x fun Z =>
    (fullModel T fam spec h l).coarseStack m (cfgOf T y) (g, e', Z)]
  congr 1
  funext Z
  exact coarseStack_eq h l m hT y z g e' Z

lemma wOf_eq (g : Fin 8) (Y : LatticeSite) :
    (fullModel T fam spec h l).wOf m ((fullModel T fam spec h l).coarseStack m (cfgOf T y))
      (g, projTorus m Y) = pW M T fam h (perF (L := L) y z) g Y := by
  unfold StepModel.wOf pW
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e' _ => ?_
  simp only
  rw [kerMc_sum h l m e' Y fun Z => (fullModel T fam spec h l).coarseStack m (cfgOf T y) (g, e', Z)]
  congr 1
  funext Z
  exact coarseStack_eq h l m hT y z g e' Z

lemma resF_eq {q : TorusConfig M (m * L)} {q' : LatticeSite → MatM M}
    (hq : ∀ x, M.ρ (q (projTorus (m * L) x)) = q' x) (g : Fin 8) (e : Fin 4) (x : LatticeSite) :
    (fullModel T fam spec h l).resF m (cfgOf T y) q (g, e, projTorus (m * L) x) =
      pResF M T fam h (perF (L := L) y z) q' g e x := by
  unfold StepModel.resF pResF StepModel.refF
  simp only
  rw [fineStack_eq h l m hT hq, nuOf_eq h l m hT y z, proj_tF, block_proj, rho_cfgOf hT y z]

omit hT in
/-- A site of a block on the torus. -/
lemma blockSite_eq (Y : LatticeSite) (p : Fin L × Fin L) :
    ((((projTorus m Y).1.val * L + p.1.val : ℕ) : ZMod (m * L)),
      (((projTorus m Y).2.val * L + p.2.val : ℕ) : ZMod (m * L))) = projTorus (m * L) (bSite L Y p) := by
  have h1 := lift_proj (n := m) Y
  have h2 : projTorus (m * L) (bSite L Y p) = projTorus (m * L) (bSite L (liftSite (projTorus m Y)) p) := by
    conv_lhs => rw [← h1, bSite_add, ← latScale_mul, proj_period]
  rw [h2]
  unfold projTorus bSite latAdd latScale liftSite
  ext <;> push_cast <;> ring

omit hT in
lemma blockMean_eq {q : TorusConfig M (m * L)} {q' : LatticeSite → MatM M}
    (hq : ∀ x, M.ρ (q (projTorus (m * L) x)) = q' x) (Y : LatticeSite) :
    (fullModel T fam spec h l).blockMean m q (projTorus m Y) = pMean M spec q' Y := by
  unfold StepModel.blockMean blockMatrixMean pMean readTorusBlock fullModel
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [blockSite_eq, hq]

lemma resO_eq {q : TorusConfig M (m * L)} {q' : LatticeSite → MatM M}
    (hq : ∀ x, M.ρ (q (projTorus (m * L) x)) = q' x) (g : Fin 8) (Y : LatticeSite) :
    (fullModel T fam spec h l).resO m (cfgOf T y) q (g, projTorus m Y) =
      pResO M T fam spec h (perF (L := L) y z) q' g Y := by
  unfold StepModel.resO pResO
  simp only
  rw [proj_tC, blockMean_eq h l m hq, wOf_eq h l m hT y z, rho_cfgOf hT y z]
  rfl

/-! ### 5. The angles -/

lemma affF_eq (g : Fin 8) (e : Fin 4) (x : LatticeSite) (a : Fin M.dim) :
    (fullModel T fam spec h l).affF m (cfgOf T y) (g, e, projTorus (m * L) x) a =
      pAffF M T fam h (perF (L := L) y z) g e x a := by
  unfold StepModel.affF pAffF
  rw [resF_eq h l m hT y z (q' := pBase M T L (perF (L := L) y z)) fun x => ?_]
  · rfl
  · unfold StepModel.baseCfg pBase
    rw [block_proj, rho_cfgOf hT y z]

lemma affO_eq (g : Fin 8) (Y : LatticeSite) (a : Fin M.dim) :
    (fullModel T fam spec h l).affO m (cfgOf T y) (g, projTorus m Y) a =
      pAffO M T fam spec h (perF (L := L) y z) g Y a := by
  unfold StepModel.affO pAffO
  rw [resO_eq h l m hT y z (q' := pBase M T L (perF (L := L) y z)) fun x => ?_]
  · rfl
  · unfold StepModel.baseCfg pBase
    rw [block_proj, rho_cfgOf hT y z]

end Torus

end PCMMassGap
