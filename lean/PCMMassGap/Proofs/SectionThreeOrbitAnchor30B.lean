-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLiftEnd30B
import Mathlib

/-!
# Section 3, the canonical orbit: sums of vertices with a given output anchor

`anchorAt_eq`: the vertices of the torus model with output anchor `O` add up to `b E + I + b⁻¹ J` at the unfolded field,
shifted by a lift of `O`. The total vertex is the sum over all anchors.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L}

/-! ### 1. Shifts of the vertices -/

section Shift

variable (h : ℕ) (ζ : Leg M.dim → ℝ) (hL : 6 ≤ L)

omit [NeZero L] in
lemma pLinF_shift {ξ ξ' : LatticeSite → Fin M.dim → ℝ} {a : LatticeSite} (g : Fin 8)
    (hξ : ∀ y, ξ' y = ξ (latAdd y (latScale L (tC g a)))) (e : Fin 4) (x : LatticeSite) (c : Fin M.dim) :
    pLinF M fam h ξ' g e x c = pLinF M fam h ξ g e (latAdd x (latScale L a)) c := by
  unfold pLinF
  congr 1
  rw [← (trE (latScale L a)).tsum_eq fun y =>
    fam.X_ker h (e, latAdd x (latScale L a)) y * ξ (tF L g y) c]
  refine tsum_congr fun y => ?_
  change _ = fam.X_ker h (e, latAdd x (latScale L a)) (latAdd y (latScale L a)) *
    ξ (tF L g (latAdd y (latScale L a))) c
  rw [X_shift, tF_add, hξ]

omit [NeZero L] in
lemma pLinO_shift {ξ ξ' : LatticeSite → Fin M.dim → ℝ} {a : LatticeSite} (g : Fin 8)
    (hξ : ∀ y, ξ' y = ξ (latAdd y (latScale L (tC g a)))) (Y : LatticeSite) (c : Fin M.dim) :
    pLinO M L ξ' g Y c = pLinO M L ξ g (latAdd Y a) c := by
  unfold pLinO
  congr 2
  exact Finset.sum_congr rfl fun p _ => by rw [hξ, tC_add, bSite_add]

include hL

lemma pEF_shift (g : Fin 8) (e : Fin 4) (x a : LatticeSite) :
    pEF M T fam spec h (shFld L (tC g a) ζ) g e x =
      pEF M T fam spec h ζ g e (latAdd x (latScale L a)) := by
  unfold pEF
  have h1 : ∀ c, pLinF M fam h (pAng M T fam spec h (shFld L (tC g a) ζ)) g e x c =
      pLinF M fam h (pAng M T fam spec h ζ) g e (latAdd x (latScale L a)) c := fun c =>
    pLinF_shift h g (fun y => funext fun c => pAng_shift T fam spec h ζ hL _ y c) e x c
  have h2 : ∀ c, pLinF M fam h (pMu M T fam spec h (shFld L (tC g a) ζ)) g e x c =
      pLinF M fam h (pMu M T fam spec h ζ) g e (latAdd x (latScale L a)) c := fun c =>
    pLinF_shift h g (fun y => funext fun c => pMu_shift T fam spec h ζ hL _ y c) e x c
  simp only [h1, h2, pAffF_shift]
  rw [pResF_shift T fam h ζ g fun y => pQ_shift T fam spec h ζ hL (tC g a) y]

lemma pEO_shift (g : Fin 8) (Y a : LatticeSite) :
    pEO M T fam spec h (shFld L (tC g a) ζ) g Y = pEO M T fam spec h ζ g (latAdd Y a) := by
  unfold pEO
  have h1 : ∀ c, pLinO M L (pAng M T fam spec h (shFld L (tC g a) ζ)) g Y c =
      pLinO M L (pAng M T fam spec h ζ) g (latAdd Y a) c := fun c =>
    pLinO_shift g (fun y => funext fun c => pAng_shift T fam spec h ζ hL _ y c) Y c
  have h2 : ∀ c, pLinO M L (pMu M T fam spec h (shFld L (tC g a) ζ)) g Y c =
      pLinO M L (pMu M T fam spec h ζ) g (latAdd Y a) c := fun c =>
    pLinO_shift g (fun y => funext fun c => pMu_shift T fam spec h ζ hL _ y c) Y c
  simp only [h1, h2, pAffO_shift]
  rw [pResO_shift T fam spec h ζ g fun y => pQ_shift T fam spec h ζ hL (tC g a) y]

lemma pEC_shift (g : Fin 8) (e : Fin 4) (Y a : LatticeSite) :
    pEC M T fam spec h (shFld L (tC g a) ζ) g e Y = pEC M T fam spec h ζ g e (latAdd Y a) := by
  unfold pEC
  rw [pCoarse_shift]
  congr 1
  refine ksM_reindex (trE a) (fun Z => (X_shift fam (h + 1) e Y Z a).symm) fun Z => ?_
  change _ = ((StepModel.rowWeight : ℝ) : ℂ) • (pMean M spec (pQ M T fam spec h ζ) (tC g (latAdd Z a)) -
    pProj M spec (pQ M T fam spec h ζ) (tC g (latAdd Z a)))
  rw [tC_add, pMean_shift spec fun y => pQ_shift T fam spec h ζ hL (tC g a) y,
    pProj_shift spec fun y => pQ_shift T fam spec h ζ hL (tC g a) y]

lemma pCfg_shift (O x : LatticeSite) :
    pCfg M T fam spec h (shFld L O ζ) x = pCfg M T fam spec h ζ (latAdd x (latScale L O)) := by
  funext u
  unfold pCfg
  rw [pG_shift T fam spec h ζ hL, latAdd_assoc_oc, latAdd_assoc_oc, latAdd_comm_oc u]

end Shift

/-! ### 2. Sums over torus sites with a given anchor -/

section Torus

variable {σ : ℝ} (h : ℕ) (l : CanonLists M σ) (m : ℕ) [NeZero m]

lemma sum_fine_anchor (f : TorusSite (m * L) → ℝ) (g : Fin 8) (O : LatticeSite) :
    (∑ x, if blockOfFine m L (fineTurn m L g x) = projTorus m O then f x else 0) =
      ∑ p : Fin L × Fin L, f (projTorus (m * L) (bSite L (tC (gInv g) O) p)) := by
  rw [sum_fine_eq_sff m fun x => if blockOfFine m L (fineTurn m L g x) = projTorus m O then f x else 0]
  have h1 : ∀ (O' : TorusSite m) (p : Fin L × Fin L),
      blkSite L m O' ((p.1.val : ℤ), (p.2.val : ℤ)) = projTorus (m * L) (bSite L (liftSite O') p) :=
    fun O' p => rfl
  have h2 : ∀ (O' : TorusSite m) (p : Fin L × Fin L),
      (blockOfFine m L (fineTurn m L g (projTorus (m * L) (bSite L (liftSite O') p))) = projTorus m O) ↔
        O' = projTorus m (tC (gInv g) O) := fun O' p => by
    rw [proj_tF, block_proj, blk_tF, blk_bSite, ← proj_tC, projTorus_liftSite_sff, cturn_eq_iff]
  have h3 : ∀ O' : TorusSite m, (∑ o ∈ blockAnchorSites L (0, 0),
      if blockOfFine m L (fineTurn m L g (blkSite L m O' o)) = projTorus m O then f (blkSite L m O' o)
        else 0) = if O' = projTorus m (tC (gInv g) O) then
          ∑ p : Fin L × Fin L, f (projTorus (m * L) (bSite L (tC (gInv g) O) p)) else 0 := fun O' => by
    rw [sum_anchor_eq_sff fun o => if blockOfFine m L (fineTurn m L g (blkSite L m O' o)) =
      projTorus m O then f (blkSite L m O' o) else 0]
    simp only [h1, h2]
    by_cases hO : O' = projTorus m (tC (gInv g) O)
    · simp only [hO, ite_true]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [← blockSite_eq (L := L) m (tC (gInv g) O) p, ← blockSite_eq (L := L) m
        (liftSite (projTorus m (tC (gInv g) O))) p, projTorus_liftSite_sff]
    · simp only [hO, ite_false, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun O' _ => h3 O', Finset.sum_ite_eq' Finset.univ]
  simp

lemma fineTurn_zero (x : TorusSite (m * L)) : fineTurn m L 0 x = x := rfl

lemma block_corner (Y : TorusSite m) : blockOfFine m L (blockCorner m L Y) = Y := by
  have h1 : blockCorner m L Y = projTorus (m * L) (latScale L (liftSite Y)) := by
    unfold blockCorner projTorus latScale liftSite
    ext <;> push_cast <;> ring
  rw [h1, block_proj]
  have h2 : blk L (latScale L (liftSite Y)) = liftSite Y := by
    have := blk_add (L := L) 0 (liftSite Y)
    rw [show latAdd 0 (latScale L (liftSite Y)) = latScale L (liftSite Y) by simp [latAdd]] at this
    rw [this]
    unfold blk coarseOfFine; simp [latAdd]
  rw [h2, projTorus_liftSite_sff]

lemma sum_coarse_anchor (f : TorusSite m → ℝ) (g : Fin 8) (O : LatticeSite) :
    (∑ Y, if coarseTurn m g Y = projTorus m O then f Y else 0) =
      f (projTorus m (tC (gInv g) O)) := by
  simp only [cturn_eq_iff]
  rw [Finset.sum_ite_eq' Finset.univ]; simp

/-- Sum of the vertices with output anchor `O`. -/
noncomputable def anchorAt (𝒮 : StepModel M L σ) (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) (O : TorusSite m) : ℝ :=
  ∑ i : StepModel.VacIdx m L, if StepModel.vacAnchor m i = O then 𝒮.vertex m b V Z i else 0

lemma anchorVertex_eq (𝒮 : StepModel M L σ) (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    𝒮.anchorVertex m b V Z = anchorAt m 𝒮 b V Z 0 := rfl

lemma totalVertex_eq (𝒮 : StepModel M L σ) (b : ℝ) (V : TorusConfig M m)
    (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)) :
    𝒮.totalVertex m b V Z = ∑ O, anchorAt m 𝒮 b V Z O := by
  unfold StepModel.totalVertex anchorAt
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- **Vertices with a given anchor.** -/
theorem anchorAt_eq (hT : IsLieFrame M T) (hL : 6 ≤ L) {g : ℝ} (hg : 0 < g)
    (Y : TorusSite m → Fin M.dim → ℝ) (Z : EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim))
    (O : LatticeSite) :
    anchorAt m (fullModel T fam spec h l) (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z (projTorus m O) =
      (g ^ 2)⁻¹ * pE M T fam spec h l (shFld L O (fldOf (L := L) g Y Z)) +
        pI M T fam spec h l (shFld L O (fldOf (L := L) g Y Z)) +
        ((g ^ 2)⁻¹)⁻¹ * pJ M T fam spec h l (shFld L O (fldOf (L := L) g Y Z)) := by
  set ζ := fldOf (L := L) g Y Z with hζ
  set v := (fullModel T fam spec h l).vertex m (g ^ 2)⁻¹ (cfgOf T fun x a => g * Y x a) Z with hv
  have hO : ∀ g' : Fin 8, tC g' (tC (gInv g') O) = O := fun g' => tC_inv' g' O
  have hsite : ∀ (g' : Fin 8) (p : Fin L × Fin L), bSite L (tC (gInv g') O) p =
      latAdd (bSite L 0 p) (latScale L (tC (gInv g') O)) := fun g' p => by
    rw [← bSite_add]; congr 1; simp [latAdd]
  -- the fine rows
  have e1 : (∑ f : FineRow m L, if StepModel.vacAnchor m (.inl (.inl f)) = projTorus m O then
        v (.inl (.inl f)) else 0) +
      (∑ f : FineRow m L, if StepModel.vacAnchor m (.inr (.inr (.inl (.inl f)))) = projTorus m O
        then v (.inr (.inr (.inl (.inl f)))) else 0) =
      (g ^ 2)⁻¹ * ∑ g' : Fin 8, ∑ e : Fin 4, ∑ p : Fin L × Fin L,
        pEF M T fam spec h (shFld L O ζ) g' e (bSite L 0 p) := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∀ x : TorusSite (m * L),
        ((if StepModel.vacAnchor m (.inl (.inl (g', e, x)) : StepModel.VacIdx m L) = projTorus m O then
          v (.inl (.inl (g', e, x))) else 0) +
        if StepModel.vacAnchor m (.inr (.inr (.inl (.inl (g', e, x)))) : StepModel.VacIdx m L) =
          projTorus m O then v (.inr (.inr (.inl (.inl (g', e, x))))) else 0) =
        if blockOfFine m L (fineTurn m L g' x) = projTorus m O then
          v (.inl (.inl (g', e, x))) + v (.inr (.inr (.inl (.inl (g', e, x))))) else 0 := fun x => by
      unfold StepModel.vacAnchor StepModel.vacSite
      simp only
      split_ifs <;> simp
    simp only [h1]
    rw [sum_fine_anchor m (fun x => v (.inl (.inl (g', e, x))) + v (.inr (.inr (.inl (.inl (g', e, x)))))) g' O,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hv, vertexF_eq h l m hT hL hg Y Z g' e, ← hζ, hsite, ← pEF_shift h ζ hL, hO]
  -- the observation rows
  have e2 : (∑ o : ObsRow m, if StepModel.vacAnchor (L := L) m (.inl (.inr o)) = projTorus m O then
        v (.inl (.inr o)) else 0) +
      (∑ o : ObsRow m, if StepModel.vacAnchor (L := L) m (.inr (.inr (.inl (.inr o)))) = projTorus m O
        then v (.inr (.inr (.inl (.inr o)))) else 0) =
      (g ^ 2)⁻¹ * ∑ g' : Fin 8, pEO M T fam spec h (shFld L O ζ) g' 0 := by
    rw [← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    have h1 : ∀ Y' : TorusSite m,
        ((if StepModel.vacAnchor m (.inl (.inr (g', Y')) : StepModel.VacIdx m L) = projTorus m O then
          v (.inl (.inr (g', Y'))) else 0) +
        if StepModel.vacAnchor m (.inr (.inr (.inl (.inr (g', Y')))) : StepModel.VacIdx m L) =
          projTorus m O then v (.inr (.inr (.inl (.inr (g', Y'))))) else 0) =
        if coarseTurn m g' Y' = projTorus m O then
          v (.inl (.inr (g', Y'))) + v (.inr (.inr (.inl (.inr (g', Y'))))) else 0 := fun Y' => by
      unfold StepModel.vacAnchor StepModel.vacSite
      simp only [block_corner]
      split_ifs <;> simp
    simp only [h1]
    rw [sum_coarse_anchor m (fun Y' => v (.inl (.inr (g', Y'))) + v (.inr (.inr (.inl (.inr (g', Y')))))) g' O,
      hv, vertexO_eq h l m hT hL hg Y Z g', ← hζ]
    have h2 := pEO_shift (T := T) (fam := fam) (spec := spec) h ζ hL g' 0 (tC (gInv g') O)
    rw [hO, show latAdd 0 (tC (gInv g') O) = tC (gInv g') O by simp [latAdd]] at h2
    rw [h2]
  -- the coarse rows
  have e3 : (∑ E : CoarseRow m, if StepModel.vacAnchor (L := L) m (.inr (.inl E)) = projTorus m O then
        v (.inr (.inl E)) else 0) =
      (g ^ 2)⁻¹ * ∑ g' : Fin 8, ∑ e : Fin 4, pEC M T fam spec h (shFld L O ζ) g' e 0 := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : ∀ Y' : TorusSite m,
        (if StepModel.vacAnchor m (.inr (.inl (g', e, Y')) : StepModel.VacIdx m L) = projTorus m O then
          v (.inr (.inl (g', e, Y'))) else 0) =
        if coarseTurn m g' Y' = projTorus m O then v (.inr (.inl (g', e, Y'))) else 0 := fun Y' => by
      unfold StepModel.vacAnchor StepModel.vacSite
      simp only [block_corner]
    simp only [h1]
    rw [sum_coarse_anchor m (fun Y' => v (.inr (.inl (g', e, Y')))) g' O,
      hv, vertexC_eq h l m hT hL hg Y Z g' e, ← hζ]
    have h2 := pEC_shift (T := T) (fam := fam) (spec := spec) h ζ hL g' e 0 (tC (gInv g') O)
    rw [hO, show latAdd 0 (tC (gInv g') O) = tC (gInv g') O by simp [latAdd]] at h2
    rw [h2]
  -- the sites
  have hO0 : tC (gInv 0) O = O := by simp [tC, squareAct, gInv]
  have e4 : (∑ x : TorusSite (m * L), if StepModel.vacAnchor m (.inr (.inr (.inr (.inl x)))) = projTorus m O then
        v (.inr (.inr (.inr (.inl x)))) else 0) =
      ∑ p : Fin L × Fin L, listsAt T l (g ^ 2)⁻¹ (fun _ => True)
        (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) := by
    have h1 := sum_fine_anchor m (fun x => v (.inr (.inr (.inr (.inl x))))) 0 O
    rw [hO0] at h1
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun p _ => ?_))
    · rfl
    · rw [hv, vertexL_eq h l m hT hL hg Y Z, ← hζ, pCfg_shift h ζ hL, ← bSite_add]
      congr 2; simp [latAdd]
  have e5 : (∑ x : TorusSite (m * L), if StepModel.vacAnchor m (.inr (.inr (.inr (.inr x)))) = projTorus m O then
        v (.inr (.inr (.inr (.inr x)))) else 0) =
      ∑ p : Fin L × Fin L, logHaar M T (pAng M T fam spec h (shFld L O ζ) (bSite L 0 p)) := by
    have h1 := sum_fine_anchor m (fun x => v (.inr (.inr (.inr (.inr x))))) 0 O
    rw [hO0] at h1
    refine Eq.trans ?_ (h1.trans (Finset.sum_congr rfl fun p _ => ?_))
    · rfl
    · rw [hv, vertexH_eq h l m hT hL hg Y Z, ← hζ]
      have h2 : pAng M T fam spec h (shFld L O ζ) (bSite L 0 p) =
          pAng M T fam spec h ζ (bSite L O p) := by
        funext a
        rw [pAng_shift T fam spec h ζ hL, ← bSite_add]
        congr 1; simp [latAdd]
      rw [h2]
  unfold anchorAt
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsplit : ∀ p : Fin L × Fin L, listsAt T l (g ^ 2)⁻¹ (fun _ => True)
      (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) =
      (g ^ 2)⁻¹ * (evalColor T l.P4 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) +
        evalColor T l.P5 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) +
        evalColor T l.P6 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p))) +
      (evalQuad T l.I2 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) +
        evalColor T l.I3 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) +
        evalColor T l.I4 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p))) +
      ((g ^ 2)⁻¹)⁻¹ * evalQuad T l.J2 (fun _ => True) (pCfg M T fam spec h (shFld L O ζ) (bSite L 0 p)) :=
    fun p => by unfold listsAt; ring
  simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum] at e4
  unfold pE pI pJ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [← hv]
  linear_combination e1 + e2 + e3 + e4 + e5

end Torus

end PCMMassGap
