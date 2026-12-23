-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLift30B
import Mathlib

/-!
# Section 3, the canonical orbit: the vertices of the torus model

`anchorAt_eq`: at `b = g⁻²` the sum of the vertices with a given output anchor is `b E + I + b⁻¹ J`, where `E`, `I`, `J`
are the functions `pE`, `pI`, `pJ` on `ℤ²` at the unfolded field `(g Y, g Z)`, shifted to the anchor.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L}

/-! ### 1. Scalar kernel sums -/

/-- Folding of a scalar row at the torus site of a lattice site. -/
lemma fold_scalar {n : ℕ} [NeZero n] {K K₀ : LatticeSite → ℝ} (k₀ : LatticeSite)
    (hK : ∀ y, K (latAdd y (latScale (n : ℤ) k₀)) = K₀ y) (hs : Summable fun y => |K₀ y|)
    (W : TorusSite n → ℝ) :
    ∑ Y : TorusSite n, (∑' k : LatticeSite, K₀ (latAdd (liftSite Y) (latScale (n : ℤ) k))) * W Y =
      ∑' y, K y * W (projTorus n y) := by
  have h1 := (hasSum_periodize_sff hs W).tsum_eq
  simp only [smul_eq_mul] at h1
  rw [← h1, ← (trE (latScale (n : ℤ) k₀)).tsum_eq fun y => K y * W (projTorus n y)]
  refine tsum_congr fun y => ?_
  change _ = K (latAdd y (latScale (n : ℤ) k₀)) * W (projTorus n (latAdd y (latScale (n : ℤ) k₀)))
  rw [hK, proj_period]

section Torus

variable {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m]

lemma kerX_scalar (e : Fin 4) (x : LatticeSite) (W : TorusSite (m * L) → ℝ) :
    ∑ y, (fullModel T fam spec h l).kerX m (e, projTorus (m * L) x) y * W y =
      ∑' y, fam.X_ker h (e, x) y * W (projTorus (m * L) y) := by
  have h1 := lift_proj (n := m * L) x
  have hr := fold_scalar (n := m * L) (K := fun y => fam.X_ker h (e, x) y)
    (K₀ := fun y => fam.X_ker h (e, liftSite (projTorus (m * L) x)) y)
    (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)) (fun y => by
      have h2 := X_shift fam h e (liftSite (projTorus (m * L) x)) y
        (latScale ((m * L : ℕ) : ℤ) (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)))
      rwa [h1] at h2) (X_row_summable fam h e _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold StepModel.kerX fullModel
  simp only [ite_true]

/-- Column of the fine edge operator. -/
lemma kerX_col_scalar (e : Fin 4) (u : LatticeSite) (W : TorusSite (m * L) → ℝ) :
    ∑ x, (fullModel T fam spec h l).kerX m (e, x) (projTorus (m * L) u) * W x =
      ∑' x, fam.X_ker h (e, x) u * W (projTorus (m * L) x) := by
  have h1 := lift_proj (n := m * L) u
  have hr := fold_scalar (n := m * L) (K := fun x => fam.X_ker h (e, x) u)
    (K₀ := fun x => fam.X_ker h (e, x) (liftSite (projTorus (m * L) u)))
    (u.1 / ((m * L : ℕ) : ℤ), u.2 / ((m * L : ℕ) : ℤ)) (fun y => by
      have h2 := X_shift fam h e y (liftSite (projTorus (m * L) u))
        (latScale ((m * L : ℕ) : ℤ) (u.1 / ((m * L : ℕ) : ℤ), u.2 / ((m * L : ℕ) : ℤ)))
      rwa [h1] at h2) (X_col_summable (fam := fam) h e _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  unfold StepModel.kerX fullModel
  simp only [ite_true]
  let neg : LatticeSite ≃ LatticeSite := Equiv.neg LatticeSite
  rw [← neg.tsum_eq]
  refine tsum_congr fun k => ?_
  have h2 := X_shift fam h e (liftSite x)
    (latAdd (liftSite (projTorus (m * L) u)) (latScale ((m * L : ℕ) : ℤ) (-k)))
    (latScale ((m * L : ℕ) : ℤ) k)
  have h3 : latAdd (latAdd (liftSite (projTorus (m * L) u)) (latScale ((m * L : ℕ) : ℤ) (-k)))
      (latScale ((m * L : ℕ) : ℤ) k) = liftSite (projTorus (m * L) u) := by
    unfold latAdd latScale; ext <;> simp
  rw [h3] at h2
  exact h2.symm

lemma C_abs_summable (h : ℕ) (x : LatticeSite) : Summable fun y => |fam.C_ker h x y| := by
  have h1 := ((fam_C_uniform_H_bounds fam h 1 (half_pos fam.hm_C) le_rfl).2.2 x).1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => ?_) h1
  exact le_mul_of_one_le_right (abs_nonneg _)
    (Real.one_le_exp (mul_nonneg (half_pos fam.hm_C).le (latDist_nonneg_oc _ _)))

lemma cov_scalar (hL : 6 ≤ L) (x : LatticeSite) (W : TorusSite (m * L) → ℝ) :
    ∑ y, (fullModel T fam spec h l).cov m (projTorus (m * L) x) y * W y =
      ∑' y, fam.C_ker h x y * W (projTorus (m * L) y) := by
  have h1 := lift_proj (n := m * L) x
  have hr := fold_scalar (n := m * L) (K := fun y => fam.C_ker h x y)
    (K₀ := fun y => fam.C_ker h (liftSite (projTorus (m * L) x)) y)
    (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)) (fun y => by
      have h2 := C_shift fam hL h (liftSite (projTorus (m * L) x)) y
        (latScale (m : ℤ) (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ)))
      rw [← latScale_mul, h1] at h2
      exact h2) (C_abs_summable (fam := fam) h _) W
  rw [← hr]
  refine Finset.sum_congr rfl fun y _ => ?_
  congr 1
  unfold fullModel torusC
  simp [NeZero.ne m]

omit [NeZero L] in
lemma blockAvgKernel_eq_zero_oc [NeZero L] {w x : LatticeSite} (hw : w ≠ blk L x) :
    blockAvgKernel smoothL5Profile1D L w x = 0 := by
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  unfold blockAvgKernel
  refine ite_eq_right fun ⟨h1, h2, h3, h4⟩ => hw ?_
  unfold blk coarseOfFine
  have e1 : x.1 / (L : ℤ) = w.1 := by
    have : x.1 = (x.1 - L * w.1) + L * w.1 := by ring
    rw [this, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  have e2 : x.2 / (L : ℤ) = w.2 := by
    have : x.2 = (x.2 - L * w.2) + L * w.2 := by ring
    rw [this, Int.add_mul_ediv_left _ _ hL.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
  exact Prod.ext e1.symm e2.symm

omit [NeZero L] in
/-- The block average on the torus reads the block of a site. -/
lemma torusQ_proj [NeZero L] (Y : TorusSite m) (x : LatticeSite) :
    torusQ smoothL5Profile1D L m Y (projTorus (m * L) x) =
      if Y = projTorus m (blk L x) then blockAvgKernel smoothL5Profile1D L (blk L x) x else 0 := by
  have h1 := lift_proj (n := m * L) x
  have hm : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
  set k₀ : LatticeSite := (x.1 / ((m * L : ℕ) : ℤ), x.2 / ((m * L : ℕ) : ℤ))
  -- the images of the site
  have h2 : torusQ smoothL5Profile1D L m Y (projTorus (m * L) x) =
      ∑' k : LatticeSite, blockAvgKernel smoothL5Profile1D L (liftSite Y)
        (latAdd x (latScale (L : ℤ) (latScale (m : ℤ) k))) := by
    unfold torusQ
    rw [← (trE k₀).tsum_eq]
    refine tsum_congr fun k => ?_
    change blockAvgKernel smoothL5Profile1D L (liftSite Y)
      (latAdd (liftSite (projTorus (m * L) x)) (latScale ((m * L : ℕ) : ℤ) (latAdd k k₀))) = _
    congr 1
    rw [latAdd_comm_oc k k₀, latScale_add_oc, ← latAdd_assoc_oc, h1, latScale_mul]
  rw [h2]
  by_cases hY : Y = projTorus m (blk L x)
  · rw [ite_eq_left hY]
    have h3 := lift_proj (n := m) (blk L x)
    rw [← hY] at h3
    set j : LatticeSite := ((blk L x).1 / (m : ℤ), (blk L x).2 / (m : ℤ))
    rw [tsum_eq_single (-j) fun k hk => blockAvgKernel_eq_zero_oc fun he => hk ?_]
    · have h4 : latAdd (blk L x) (latScale (m : ℤ) (-j)) = liftSite Y := by
        rw [← h3, latAdd_assoc_oc, ← latScale_add_oc]
        have : latAdd j (-j) = 0 := by simp [latAdd]
        rw [this, latScale_zero_oc, latAdd_zero_oc]
      rw [← h4, blockAvgKernel_shift_oc]
    · rw [blk_add, ← h3, latAdd_assoc_oc, ← latScale_add_oc] at he
      have e1 := congrArg Prod.fst he
      have e2 := congrArg Prod.snd he
      simp only [latAdd, latScale] at e1 e2
      have f1 : (m : ℤ) * (j.1 + k.1) = 0 := by linarith
      have f2 : (m : ℤ) * (j.2 + k.2) = 0 := by linarith
      have g1 := (mul_eq_zero.mp f1).resolve_left hm
      have g2 := (mul_eq_zero.mp f2).resolve_left hm
      exact Prod.ext (by simp only [Prod.fst_neg]; linarith) (by simp only [Prod.snd_neg]; linarith)
  · rw [ite_eq_right hY]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    refine blockAvgKernel_eq_zero_oc fun he => hY ?_
    have h3 := congrArg (projTorus m) he
    rwa [blk_add, proj_period, projTorus_liftSite_sff] at h3

/-! ### 2. The angles -/

variable (hT : IsLieFrame M T) (y : TorusSite m → Fin M.dim → ℝ) (z : TorusSite (m * L) → Fin M.dim → ℝ)

lemma turn_eq_iff (g : Fin 8) (x : LatticeSite) (y' : TorusSite (m * L)) :
    fineTurn m L g y' = projTorus (m * L) x ↔ y' = projTorus (m * L) (tF L (gInv g) x) := by
  constructor
  · intro h1
    have h2 := congrArg (squareAct (((L - 1 : ℕ) : ZMod (m * L))) (gInv g)) h1
    unfold fineTurn at h2
    rw [squareAct_inv] at h2
    rw [h2]
    exact proj_tF (gInv g) x
  · rintro rfl
    rw [proj_tF, tF_inv']

lemma cturn_eq_iff (g : Fin 8) (Y : LatticeSite) (Y' : TorusSite m) :
    coarseTurn m g Y' = projTorus m Y ↔ Y' = projTorus m (tC (gInv g) Y) := by
  constructor
  · intro h1
    have h2 := congrArg (squareAct (0 : ZMod m) (gInv g)) h1
    unfold coarseTurn at h2
    rw [squareAct_inv] at h2
    rw [h2]
    exact proj_tC (gInv g) Y
  · rintro rfl
    rw [proj_tC, tC_inv']

include hT

lemma affGrad_eq (x : LatticeSite) (a : Fin M.dim) :
    (fullModel T fam spec h l).affGrad m (cfgOf T y) (projTorus (m * L) x) a =
      pGrad M T fam spec h (perF (L := L) y z) x a := by
  unfold StepModel.affGrad pGrad
  congr 1
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∀ x' : TorusSite (m * L), (∑ y', if fineTurn m L g y' = projTorus (m * L) x then
        (fullModel T fam spec h l).kerX m (e, x') y' *
          (fullModel T fam spec h l).affF m (cfgOf T y) (g, e, x') a else 0) =
        (fullModel T fam spec h l).kerX m (e, x') (projTorus (m * L) (tF L (gInv g) x)) *
          (fullModel T fam spec h l).affF m (cfgOf T y) (g, e, x') a := fun x' => by
      simp only [turn_eq_iff]
      rw [Finset.sum_ite_eq' Finset.univ]
      simp
    simp only [h1]
    rw [kerX_col_scalar h l m e (tF L (gInv g) x) fun x' =>
      (fullModel T fam spec h l).affF m (cfgOf T y) (g, e, x') a]
    refine tsum_congr fun x' => ?_
    rw [affF_eq h l m hT y z]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    have h1 : ∀ Y : TorusSite m, torusQ smoothL5Profile1D L m (coarseTurn m g Y) (projTorus (m * L) x) *
        (fullModel T fam spec h l).affO m (cfgOf T y) (g, Y) a =
        if Y = projTorus m (tC (gInv g) (blk L x)) then blockAvgKernel smoothL5Profile1D L (blk L x) x *
          (fullModel T fam spec h l).affO m (cfgOf T y) (g, Y) a else 0 := fun Y => by
      rw [torusQ_proj]
      simp only [cturn_eq_iff]
      split_ifs <;> simp
    simp only [h1]
    rw [Finset.sum_ite_eq' Finset.univ]
    simp only [Finset.mem_univ, ite_true]
    rw [affO_eq h l m hT y z]

lemma predMean_eq (hL : 6 ≤ L) (x : LatticeSite) (a : Fin M.dim) :
    (fullModel T fam spec h l).predMean m (cfgOf T y) (projTorus (m * L) x) a =
      pMu M T fam spec h (perF (L := L) y z) x a := by
  unfold StepModel.predMean pMu
  congr 1
  rw [cov_scalar h l m hL x fun y' => (fullModel T fam spec h l).affGrad m (cfgOf T y) y' a]
  exact tsum_congr fun y' => by rw [affGrad_eq h l m hT y z]

end Torus

/-! ### 3. The vertices at a coupling -/

/-- The unfolded field `(g Y, g Z)`. -/
noncomputable def fldOf {m : ℕ} (g : ℝ) (Y : TorusSite m → Fin M.dim → ℝ)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) : Leg M.dim → ℝ :=
  perF (L := L) (fun x a => g * Y x a) fun x a => g * Z (x, a)

section Coupling

variable {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m] (hT : IsLieFrame M T) (hL : 6 ≤ L)
  (hwt : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) {g : ℝ} (hg : 0 < g)
  (Y : TorusSite m → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))

lemma sqrt_coupling {g : ℝ} (hg : 0 < g) : Real.sqrt ((g ^ 2)⁻¹)⁻¹ = g := by
  rw [inv_inv, Real.sqrt_sq hg.le]

include hT hL hg

lemma angle_eq (x : LatticeSite) (a : Fin M.dim) :
    (fullModel T fam spec h l).angle m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
      (projTorus (m * L) x) a = pAng M T fam spec h (fldOf (L := L) g Y Z) x a := by
  unfold StepModel.angle pAng
  rw [sqrt_coupling hg, predMean_eq h l m hT (fun x a => g * Y x a) (fun x a => g * Z (x, a)) hL]
  rfl

lemma spin_eq (x : LatticeSite) :
    (fullModel T fam spec h l).spin m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
      (projTorus (m * L) x) = pG M T fam spec h (fldOf (L := L) g Y Z) x := by
  unfold StepModel.spin pG
  rw [block_proj]
  have h1 : (fullModel T fam spec h l).angle m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
      (projTorus (m * L) x) = pAng M T fam spec h (fldOf (L := L) g Y Z) x :=
    funext fun a => angle_eq h l m hT hL hg Y Z x a
  rw [h1]
  rfl

lemma rho_spin (x : LatticeSite) :
    M.ρ ((fullModel T fam spec h l).spin m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
      (projTorus (m * L) x)) = pQ M T fam spec h (fldOf (L := L) g Y Z) x := by
  rw [spin_eq h l m hT hL hg Y Z]
  unfold pG pQ pV
  rw [map_mul, hT.rho_expG_eq, hT.rho_expG_eq]

omit hT hL hg in
/-- Linear part of a fine row. -/
lemma linF_eq {ξ : TorusSite (m * L) → Fin M.dim → ℝ} {ξ' : LatticeSite → Fin M.dim → ℝ}
    (hξ : ∀ x, ξ (projTorus (m * L) x) = ξ' x) (g' : Fin 8) (e : Fin 4) (x : LatticeSite)
    (a : Fin M.dim) :
    (fullModel T fam spec h l).linF m ξ (g', e, projTorus (m * L) x) a = pLinF M fam h ξ' g' e x a := by
  unfold StepModel.linF pLinF
  simp only
  rw [kerX_scalar h l m e x fun y => ξ (fineTurn m L g' y) a]
  congr 1
  exact tsum_congr fun y => by rw [proj_tF, hξ]

omit hT hg in
lemma linO_eq {ξ : TorusSite (m * L) → Fin M.dim → ℝ} {ξ' : LatticeSite → Fin M.dim → ℝ}
    (hξ : ∀ x, ξ (projTorus (m * L) x) = ξ' x) (g' : Fin 8) (Y' : LatticeSite) (a : Fin M.dim) :
    StepModel.linO (M := M) (L := L) m ξ (g', projTorus m Y') a = pLinO M L ξ' g' Y' a := by
  unfold StepModel.linO pLinO
  congr 2
  simp only
  rw [proj_tC, torusQ_apply_eq hL m _ fun x => ξ x a]
  exact Finset.sum_congr rfl fun p _ => by rw [blockSite_eq, hξ]

/-- Fine row and its stationary square. -/
lemma vertexF_eq (g' : Fin 8) (e : Fin 4) (x : LatticeSite) :
    (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inl (.inl (g', e, projTorus (m * L) x))) +
      (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inr (.inr (.inl (.inl (g', e, projTorus (m * L) x))))) =
      (g ^ 2)⁻¹ * pEF M T fam spec h (fldOf (L := L) g Y Z) g' e x := by
  have e1 := resF_eq (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a) (fun x a => g * Z (x, a))
    (rho_spin (fam := fam) (spec := spec) h l m hT hL hg Y Z) g' e x
  have e2 := fun a => affF_eq (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a)
    (fun x a => g * Z (x, a)) g' e x a
  have e3 := fun a => linF_eq (T := T) (fam := fam) (spec := spec) h l m
    (ξ := (fullModel T fam spec h l).angle m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z)
    (ξ' := pAng M T fam spec h (fldOf (L := L) g Y Z))
    (fun x => funext fun a => angle_eq h l m hT hL hg Y Z x a) g' e x a
  have e4 := fun a => linF_eq (T := T) (fam := fam) (spec := spec) h l m
    (ξ := (fullModel T fam spec h l).predMean m (cfgOf T fun x a => g * Y x a))
    (ξ' := pMu M T fam spec h (fldOf (L := L) g Y Z))
    (fun x => funext fun a => predMean_eq h l m hT _ (fun x a => g * Z (x, a)) hL x a) g' e x a
  simp only [StepModel.vertex, e1, e2, e3, e4]
  unfold pEF fldOf
  ring

/-- Observation row and its stationary square. -/
lemma vertexO_eq (g' : Fin 8) (Y' : LatticeSite) :
    (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inl (.inr (g', projTorus m Y'))) +
      (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inr (.inr (.inl (.inr (g', projTorus m Y'))))) =
      (g ^ 2)⁻¹ * pEO M T fam spec h (fldOf (L := L) g Y Z) g' Y' := by
  have e1 := resO_eq (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a) (fun x a => g * Z (x, a))
    (rho_spin (fam := fam) (spec := spec) h l m hT hL hg Y Z) g' Y'
  have e2 := fun a => affO_eq (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a)
    (fun x a => g * Z (x, a)) g' Y' a
  have e3 := fun a => linO_eq m hL
    (ξ := (fullModel T fam spec h l).angle m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z)
    (ξ' := pAng M T fam spec h (fldOf (L := L) g Y Z))
    (fun x => funext fun a => angle_eq h l m hT hL hg Y Z x a) g' Y' a
  have e4 := fun a => linO_eq m hL
    (ξ := (fullModel T fam spec h l).predMean m (cfgOf T fun x a => g * Y x a))
    (ξ' := pMu M T fam spec h (fldOf (L := L) g Y Z))
    (fun x => funext fun a => predMean_eq h l m hT _ (fun x a => g * Z (x, a)) hL x a) g' Y' a
  simp only [StepModel.vertex, e1, e2, e3, e4]
  unfold pEO fldOf
  ring

/-- Vertex of the projection error. -/
lemma vertexC_eq (g' : Fin 8) (e : Fin 4) (Y' : LatticeSite) :
    (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inr (.inl (g', e, projTorus m Y'))) =
      (g ^ 2)⁻¹ * pEC M T fam spec h (fldOf (L := L) g Y Z) g' e Y' := by
  have e1 := coarseStack_eq (fam := fam) (spec := spec) h l m hT (fun x a => g * Y x a)
    (fun x a => g * Z (x, a)) g' e Y'
  simp only [StepModel.vertex]
  rw [e1, kerMc_col_sum h l m e Y' fun Z' => ((StepModel.rowWeight : ℝ) : ℂ) •
    (fullModel T fam spec h l).projError m ((fullModel T fam spec h l).spin m (g ^ 2)⁻¹
      (cfgOf T fun x a => g * Y x a) Z) (coarseTurn m g' Z')]
  unfold pEC
  congr 2
  · refine congrArg _ (funext fun Z' => ?_)
    unfold StepModel.projError
    rw [proj_tC, blockMean_eq h l m (rho_spin (fam := fam) (spec := spec) h l m hT hL hg Y Z)]
    rfl

/-- Old lists at a fine site. -/
lemma vertexL_eq (x : LatticeSite) :
    (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inr (.inr (.inr (.inl (projTorus (m * L) x))))) =
      listsAt T l (g ^ 2)⁻¹ (fun _ => True) (pCfg M T fam spec h (fldOf (L := L) g Y Z) x) := by
  simp only [StepModel.vertex]
  have e1 : anchoredCfg ((fullModel T fam spec h l).spin m (g ^ 2)⁻¹
      (cfgOf T fun x a => g * Y x a) Z) (projTorus (m * L) x) =
      pCfg M T fam spec h (fldOf (L := L) g Y Z) x := by
    funext u
    unfold anchoredCfg pCfg
    rw [← proj_add, spin_eq h l m hT hL hg Y Z]
  rw [e1]
  rfl

/-- Haar density at a fine site. -/
lemma vertexH_eq (x : LatticeSite) :
    (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z
        (.inr (.inr (.inr (.inr (projTorus (m * L) x))))) =
      logHaar M T (pAng M T fam spec h (fldOf (L := L) g Y Z) x) := by
  simp only [StepModel.vertex]
  unfold logHaar lieElt
  simp only [angle_eq h l m hT hL hg Y Z]
  rfl

end Coupling

end PCMMassGap
