-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitLow30B
import Mathlib

/-!
# Section 3, the canonical orbit: lowest orders of the vertices

The part of the anchored vertex with the prefactor `b` starts at order three, and at order four on fields without
fluctuation (`v1.tex` lines 1180-1185: the cubic term of the coarse field cancels). The other two parts vanish at the zero
field.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix

/-- The matrix of a kernel sum against a fixed matrix. -/
lemma UOM.ksM_inner {Λ X Y κ : Type} {N : ℕ} {D : (Λ → ℝ) → Prop} {k : ℕ}
    {F : X → (Λ → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hF : UOM D w1 0 F) (A : Matrix (Fin N) (Fin N) ℂ)
    (h : UO D w1 k fun x ζ => PCMMassGap.frobInner A (F x ζ)) (t : Y → κ → X) (a : Y → κ → ℝ) {K : ℝ}
    (hK : ∀ y (S : Finset κ), ∑ j ∈ S, |a y j| ≤ K) :
    UO D w1 k fun y ζ => PCMMassGap.frobInner A (PCMMassGap.ksM (a y) fun j => F (t y j) ζ) := by
  obtain ⟨C, r, hC, hr, _, h1⟩ := hF.bound
  have hsum : ∀ y, Summable fun j => |a y j| := fun y => summable_of_sum_le (fun _ => abs_nonneg _) (hK y)
  refine (h.ksum1 t a hK).congr_ev hr fun y ζ hD hζ => ?_
  simp only [UM.frobInner_eq_matCoord, matCoord_ksM, Finset.mul_sum]
  have hs : ∀ i : MatIdx N, Summable fun j => a y j * (matCoord A i * matCoord (F (t y j) ζ) i) := fun i =>
    Summable.of_norm_bounded ((hsum y).mul_right (|matCoord A i| * C)) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1 _ ζ hD hζ i) (abs_nonneg _)) (abs_nonneg _)
  rw [Summable.tsum_finsetSum fun i _ => hs i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

section Energies

variable {M : PCMGroupRep} {T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} {L : ℕ} [NeZero L]
  {fam : ScalarBlockOperatorFamily smoothL5Profile1D L} {spec : GroupObsSpec M L} {τ : ℝ} (h : ℕ)
  {D : (Leg M.dim → ℝ) → Prop} {k : ℕ}

lemma ordEF (H : StepCtx M T L fam spec τ) (hk : k ≤ 2)
    (hang : ∀ a, UO D w1 k fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a - pMu M T fam spec h ζ x a)
    (g : Fin 8) (e : Fin 4) : UO D w1 (k + 2) fun (x : LatticeSite) ζ => pEF M T fam spec h ζ g e x := by
  have hA0 : ∀ a, UO D w1 0 fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a := fun a =>
    (ordAng h H a).mono (Nat.zero_le _)
  have hu0 : ∀ a, UO D w1 0 fun (x : LatticeSite) ζ => uf ζ a (blk L x) := fun a =>
    ((UO.leg1 fun x : LatticeSite => (Sum.inl (blk L x, a) : Leg M.dim))).mono (Nat.zero_le _)
  -- the linear part of the row
  have h1 : Tan T D (fun (x : LatticeSite) ζ => pResF M T fam h ζ (pQ M T fam spec h ζ) g e x) fun x ζ a =>
      pLinF M fam h (pAng M T fam spec h ζ) g e x a + pAffF M T fam h ζ g e x a := by
    refine (tanResF (fam := fam) h (tanQ h H) g e).adjust fun a => ?_
    refine (((UO.ksum_add (hA0 a) (hu0 a) (fun (_ y : LatticeSite) => tF L g y)
      (fun x y => fam.X_ker h (e, x) y) (X_rowB fam h e) 2).smul StepModel.rowWeight).sub
        (loAffF (D := D) h H g e a).2).congr fun x ζ _ _ => ?_
    unfold pLinF lAffF lNu
    ring
  have h2 : ∀ a, UO D w1 k fun (x : LatticeSite) ζ =>
      pLinF M fam h (pAng M T fam spec h ζ) g e x a + pAffF M T fam h ζ g e x a := fun a => by
    refine ((((hang a).ksum_sub (hA0 a) ((ordMu h H a).mono (Nat.zero_le _))
      (fun (_ y : LatticeSite) => tF L g y) (fun x y => fam.X_ker h (e, x) y) (X_rowB fam h e)).smul
        StepModel.rowWeight).add ((loStF (D := D) h H g e a).mono hk)).congr fun x ζ _ _ => ?_
    unfold pLinF
    ring
  have h3 := UO.fsum (D := D) Finset.univ fun (a : Fin M.dim) _ =>
    ((loStF (D := D) (fam := fam) (spec := spec) h H g e a).mul
      (loStF (D := D) (fam := fam) (spec := spec) h H g e a)).mono (show k + 2 ≤ 2 + 2 by omega)
  refine (((h1.sq H.frame.orth hk h2).smul (1 / 2)).add (h3.smul (1 / 2))).congr fun x ζ _ _ => ?_
  unfold pEF
  simp only [sq]

lemma ordEO (H : StepCtx M T L fam spec τ) (hk : k ≤ 2)
    (hang : ∀ a, UO D w1 k fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a - pMu M T fam spec h ζ x a)
    (g : Fin 8) : UO D w1 (k + 2) fun (Y : LatticeSite) ζ => pEO M T fam spec h ζ g Y := by
  have h1 : Tan T D (fun (Y : LatticeSite) ζ => pResO M T fam spec h ζ (pQ M T fam spec h ζ) g Y) fun Y ζ a =>
      pLinO M L (pAng M T fam spec h ζ) g Y a + pAffO M T fam spec h ζ g Y a := by
    refine (tanResO (fam := fam) h H (tanQ h H) g).adjust fun a => ?_
    refine (loAffO (D := D) h H g a).2.neg.congr fun Y ζ _ _ => ?_
    have hsum : ∑ p : Fin L × Fin L, smoothL5BumpWeight L p = 1 := by
      rw [← spec.hb_sum]; exact Finset.sum_congr rfl fun p _ => (H.wt p).symm
    simp only [blk_bSite, mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, hsum]
    unfold pLinO
    ring
  have h2 : ∀ a, UO D w1 k fun (Y : LatticeSite) ζ =>
      pLinO M L (pAng M T fam spec h ζ) g Y a + pAffO M T fam spec h ζ g Y a := fun a => by
    have h3 := (UO.fsum Finset.univ fun (p : Fin L × Fin L) _ => ((hang a).move1
      fun Y : LatticeSite => bSite L (tC g Y) p).smul (smoothL5BumpWeight L p)).smul (-StepModel.rowWeight)
    refine (h3.add ((loStO (D := D) h H g a).mono hk)).congr fun Y ζ _ _ => ?_
    unfold pLinO
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  have h3 := UO.fsum (D := D) Finset.univ fun (a : Fin M.dim) _ =>
    ((loStO (D := D) (fam := fam) (spec := spec) h H g a).mul
      (loStO (D := D) (fam := fam) (spec := spec) h H g a)).mono (show k + 2 ≤ 2 + 2 by omega)
  refine (((h1.sq H.frame.orth hk h2).smul (1 / 2)).add (h3.smul (1 / 2))).congr fun x ζ _ _ => ?_
  unfold pEO
  simp only [sq]

/-- The projection error enters at order four. -/
lemma ordEC (H : StepCtx M T L fam spec τ) (g : Fin 8) (e : Fin 4) :
    UO D w1 4 fun (Y : LatticeSite) ζ => pEC M T fam spec h ζ g e Y := by
  have h1 := tanProj (spec := spec) (D := D) H.frame (tanQ h H)
  have h2 : UOM D w1 2 fun (Y : LatticeSite) ζ => ((StepModel.rowWeight : ℝ) : ℂ) •
      (pMean M spec (pQ M T fam spec h ζ) Y - pProj M spec (pQ M T fam spec h ζ) Y) :=
    h1.1.smul StepModel.rowWeight
  have h3 : ∀ a, UO D w1 3 fun (Y : LatticeSite) ζ => frobInner (T a) (((StepModel.rowWeight : ℝ) : ℂ) •
      (pMean M spec (pQ M T fam spec h ζ) Y - pProj M spec (pQ M T fam spec h ζ) Y)) := fun a =>
    ((projErr_tangent (spec := spec) (D := D) H.frame (tanQ h H) a).smul StepModel.rowWeight).congr
      fun Y ζ _ _ => by rw [frobInner_smul_right_oc]
  have h4 := h2.ksM1 (fun (_ Z : LatticeSite) => tC g Z) (fun Y Z => fam.X_ker (h + 1) (e, Y) Z)
    (X_rowB fam (h + 1) e)
  have h5 := fun a => (h2.mono (Nat.zero_le _)).ksM_inner (T a) (h3 a) (fun (_ Z : LatticeSite) => tC g Z)
    (fun Y Z => fam.X_ker (h + 1) (e, Y) Z) (X_rowB fam (h + 1) e)
  have h6 := tanCoarse (T := T) (fam := fam) (D := D) h g e
  have h7 := UO.fsum (D := D) Finset.univ fun (a : Fin M.dim) _ => (h6.1 a).mul (h5 a)
  refine ((UOM.frobInner h6.2 h4).add h7).congr fun Y ζ _ _ => ?_
  unfold pEC
  set W := ksM (fun Z => fam.X_ker (h + 1) (e, Y) Z) fun Z => ((StepModel.rowWeight : ℝ) : ℂ) •
    (pMean M spec (pQ M T fam spec h ζ) (tC g Z) - pProj M spec (pQ M T fam spec h ζ) (tC g Z)) with hW
  change frobInner (pCoarse M T fam h ζ g e Y - lieElt T _) W + _ = _
  rw [frobInner_comm_oc, frobInner_sub_right_oc, frobInner_comm_oc W, frobInner_comm_oc W]
  unfold lieElt
  rw [frobInner_sum_left_oc]
  simp only [frobInner_smul_left_oc]
  exact sub_add_cancel _ _

/-! ### The lists -/

lemma pG_rho (hT : IsLieFrame M T) (ζ : Leg M.dim → ℝ) (y : LatticeSite) :
    M.ρ (pG M T fam spec h ζ y) = pQ M T fam spec h ζ y := by
  unfold pG pQ pV; rw [map_mul, hT.rho_expG_eq, hT.rho_expG_eq]

/-- Relative coordinates are of order one, uniformly in both sites. -/
lemma ordRel (H : StepCtx M T L fam spec τ) (a : Fin M.dim) :
    UO D w1 1 fun (x : LatticeSite × LatticeSite) ζ =>
      relCoord M T (pCfg M T fam spec h ζ x.1) x.2 a := by
  have h1 := (tanQ (T := T) (fam := fam) (spec := spec) (D := D) h H).order
  have h2 := h1.move1 fun x : LatticeSite × LatticeSite => latAdd x.1 x.2
  have h3 : UOM D w1 1 fun (x : LatticeSite × LatticeSite) ζ =>
      (pQ M T fam spec h ζ (latAdd x.1 (0, 0)))ᴴ - 1 :=
    (h1.conjTranspose.move1 fun x : LatticeSite × LatticeSite => latAdd x.1 (0, 0)).congr
      fun x ζ _ _ => by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
  have h4 := UOM.frobInner (UOM.const (D := D) (w := w1) (T a))
    ((h2.add h3).add ((h2.mul h3).mono (show 1 ≤ 1 + 1 by norm_num)))
  rw [zero_add] at h4
  refine h4.congr fun x ζ _ _ => ?_
  unfold relCoord pCfg
  rw [pG_rho h H.frame, pG_rho h H.frame]
  congr 1
  noncomm_ring

omit [NeZero L] in
lemma one_le_pathWeight {σ u : ℝ} (hσ : 0 ≤ σ) (hu : 0 ≤ u) : 1 ≤ pathWeight σ u := by
  unfold pathWeight
  have h1 : 1 ≤ Real.exp (σ * u) := Real.one_le_exp (mul_nonneg hσ hu)
  have h2 : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
  exact one_le_mul_of_one_le_of_one_le h1 h2

lemma wl1_sum_le {ι : Type} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (c : WeightedL1 ι w) (S : Finset ι) :
    ∑ i ∈ S, |c.coeff i| * w i ≤ weightedL1Norm c :=
  c.summable.sum_le_tsum S fun i _ => mul_nonneg (abs_nonneg _) (hw i)

lemma colorList_sum_le {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ)
    (S : Finset ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) :
    ∑ p ∈ S, |c.coeff p| ≤ weightedL1Norm c := by
  have h1 : ∀ p : (Fin n → Fin M.dim) × (Fin n → LatticeSite), 1 ≤ pathWeight σ (pathParam p.2) := fun p =>
    one_le_pathWeight hσ (zero_le_one.trans (pathParam_ge_one p.2))
  have h2 : ∑ p ∈ S, |c.coeff p| ≤ ∑ p ∈ S, |c.coeff p| * pathWeight σ (pathParam p.2) :=
    Finset.sum_le_sum fun p _ => le_mul_of_one_le_right (abs_nonneg _) (h1 p)
  exact h2.trans (c.summable.sum_le_tsum S fun p _ =>
    mul_nonneg (abs_nonneg _) (zero_le_one.trans (h1 p)))

/-- A list of degree `n` is of order `n`. -/
lemma ordColor (H : StepCtx M T L fam spec τ) {σ : ℝ} (hσ : 0 ≤ σ) {n : ℕ} (c : ColorList M n σ) :
    UO D w1 n fun (x : LatticeSite) ζ => evalColor T c (fun _ => True) (pCfg M T fam spec h ζ x) := by
  have h1 : ∀ i : Fin n, UO D w1 1
      fun (x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite))) ζ =>
        relCoord M T (pCfg M T fam spec h ζ x.1) (x.2.2 i) (x.2.1 i) := fun i =>
    UO.choose (fun a => (ordRel (spec := spec) (fam := fam) (D := D) h H a).move1
      fun x : LatticeSite × ((Fin n → Fin M.dim) × (Fin n → LatticeSite)) => (x.1, x.2.2 i)) fun x => x.2.1 i
  have h2 := UO.fprod (D := D) Finset.univ fun i _ => h1 i
  rw [Finset.card_univ, Fintype.card_fin] at h2
  have hK := colorList_sum_le hσ c
  have h3 := h2.ksum1 (Y := LatticeSite) (κ := (Fin n → Fin M.dim) × (Fin n → LatticeSite))
    (fun x p => (x, p)) (fun _ p => c.coeff p) (fun _ S => hK S)
  refine h3.congr fun x ζ _ _ => ?_
  unfold evalColor
  simp only [ite_true]

/-- A list of packets is of order two. -/
lemma ordQuad (H : StepCtx M T L fam spec τ) {σ : ℝ} (hσ : 0 ≤ σ) (c : FullQuadCoeffSpace σ) :
    UO D w1 2 fun (x : LatticeSite) ζ => evalQuad T c (fun _ => True) (pCfg M T fam spec h ζ x) := by
  let κ : LatticeSite × LatticeSite → ℝ := fun rs => ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)
  have hrel := fun a => ordRel (spec := spec) (fam := fam) (D := D) h H a
  -- the two parts of a packet
  have h1 : UO D w1 2 fun (x : LatticeSite × (LatticeSite × LatticeSite)) ζ =>
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ a, relCoord M T (pCfg M T fam spec h ζ x.1) (squareSym g x.2.1) a *
        relCoord M T (pCfg M T fam spec h ζ x.1) (squareSym g x.2.2) a :=
    (UO.fsum Finset.univ fun g _ => UO.fsum Finset.univ fun a _ =>
      ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, squareSym g x.2.1)).mul
        ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, squareSym g x.2.2))).smul _
  have h2 : UO D w1 2 fun (x : LatticeSite × (LatticeSite × LatticeSite)) ζ =>
      compS M T (pCfg M T fam spec h ζ x.1) :=
    ((UO.fsum unitSteps2D fun e _ => UO.fsum Finset.univ fun a _ =>
      ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, e)).mul
        ((hrel a).move1 fun x : LatticeSite × (LatticeSite × LatticeSite) => (x.1, e))).smul (1 / 4)).congr
      fun x ζ _ _ => by unfold compS; simp only [sq]
  have hK1 : ∀ (S : Finset (LatticeSite × LatticeSite)), ∑ p ∈ S, |c.coeff p| ≤ weightedL1Norm c := fun S => by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (wl1_sum_le (fun p => (quadPacketWeight_pos σ p).le) c S)
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    unfold quadPacketWeight
    exact le_add_of_le_of_nonneg (one_le_pathWeight hσ (by
      have : (0 : ℝ) ≤ ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) := by exact_mod_cast by positivity
      linarith)) (mul_nonneg (by exact_mod_cast abs_nonneg _) (pathWeight_pos (by norm_num)).le)
  have hK2 : ∀ (S : Finset (LatticeSite × LatticeSite)), ∑ p ∈ S, |c.coeff p * κ p| ≤ weightedL1Norm c :=
    fun S => by
      refine le_trans (Finset.sum_le_sum fun p _ => ?_) (wl1_sum_le (fun p => (quadPacketWeight_pos σ p).le) c S)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      unfold quadPacketWeight
      have e : |κ p| = (|(p.1.1 * p.2.1 + p.1.2 * p.2.2 : ℤ)| : ℝ) := by simp only [κ]
      rw [e]
      refine le_trans ?_ (le_add_of_nonneg_left (pathWeight_pos ?_).le)
      · exact le_mul_of_one_le_right (by exact_mod_cast abs_nonneg _) (one_le_pathWeight hσ (by norm_num))
      · have : (0 : ℝ) ≤ ((|p.1.1| + |p.1.2| + |p.2.1| + |p.2.2| : ℤ) : ℝ) := by exact_mod_cast by positivity
        linarith
  have h3 := h1.ksum1 (fun (x : LatticeSite) p => (x, p)) (fun _ p => c.coeff p) fun _ S => hK1 S
  have h4 := h2.ksum1 (fun (x : LatticeSite) p => (x, p)) (fun _ p => c.coeff p * κ p) fun _ S => hK2 S
  obtain ⟨C, r, hC, hr, _, hb⟩ := h1.bound
  have hs1 : Summable fun p => |c.coeff p| := summable_of_sum_le (fun _ => abs_nonneg _) hK1
  have hs2 : Summable fun p => c.coeff p * κ p :=
    (summable_of_sum_le (fun _ => abs_nonneg _) hK2).of_abs
  refine (h3.sub h4).congr_ev hr fun x ζ hD hζ => ?_
  rw [← Summable.tsum_sub]
  · unfold evalQuad
    refine tsum_congr fun p => ?_
    simp only [ite_true]
    unfold quadPacket
    simp only [κ]
    ring
  · refine Summable.of_norm_bounded (hs1.mul_right C) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hb (x, p) ζ hD hζ) (abs_nonneg _)
  · exact hs2.mul_right (compS M T (pCfg M T fam spec h ζ x))

/-! ### The three parts of the anchored vertex -/

/-- **The part with the prefactor `b`.** The order is `k + 2`, if the angles minus the predicted angles are of order
`k ≤ 2`. -/
theorem ordE (H : StepCtx M T L fam spec τ) (hk : k ≤ 2)
    (hang : ∀ a, UO D w1 k fun (x : LatticeSite) ζ => pAng M T fam spec h ζ x a - pMu M T fam spec h ζ x a)
    {σ : ℝ} (hσ : 0 ≤ σ) (l : CanonLists M σ) :
    UO D w1 (k + 2) fun (_ : Unit) ζ => pE M T fam spec h l ζ := by
  have h1 := UO.fsum (D := D) Finset.univ fun (g : Fin 8) _ => UO.fsum Finset.univ fun (e : Fin 4) _ =>
    UO.fsum Finset.univ fun (p : Fin L × Fin L) _ =>
      (ordEF (T := T) (fam := fam) (spec := spec) h H hk hang g e).move1 fun _ : Unit => bSite L 0 p
  have h2 := UO.fsum (D := D) Finset.univ fun (g : Fin 8) _ =>
    (ordEO (T := T) (fam := fam) (spec := spec) h H hk hang g).move1 fun _ : Unit => 0
  have h3 := UO.fsum (D := D) Finset.univ fun (g : Fin 8) _ => UO.fsum Finset.univ fun (e : Fin 4) _ =>
    ((ordEC (T := T) (fam := fam) (spec := spec) (D := D) h H g e).move1 fun _ : Unit => 0).mono
      (show k + 2 ≤ 4 by omega)
  have h4 := UO.fsum (D := D) Finset.univ fun (p : Fin L × Fin L) _ =>
    ((((ordColor (T := T) (fam := fam) (spec := spec) (D := D) h H hσ l.P4).mono (show k + 2 ≤ 4 by omega)).add
      ((ordColor (T := T) (fam := fam) (spec := spec) (D := D) h H hσ l.P5).mono (show k + 2 ≤ 5 by omega))).add
      ((ordColor (T := T) (fam := fam) (spec := spec) (D := D) h H hσ l.P6).mono (show k + 2 ≤ 6 by omega))).move1
        fun _ : Unit => bSite L 0 p
  exact (((h1.add h2).add h3).add h4).congr fun _ ζ _ _ => rfl

/-- All fields: order three. -/
theorem ordE_three (H : StepCtx M T L fam spec τ) {σ : ℝ} (hσ : 0 ≤ σ) (l : CanonLists M σ) :
    UO D w1 3 fun (_ : Unit) ζ => pE M T fam spec h l ζ :=
  ordE h H (k := 1) (by norm_num) (fun a => (ordAng h H a).sub (ordMu h H a)) hσ l

/-- Fields without fluctuation: order four. -/
theorem ordE_four (H : StepCtx M T L fam spec τ) (hD : ∀ ζ, D ζ → ∀ p, ζ (.inr p) = 0) {σ : ℝ} (hσ : 0 ≤ σ)
    (l : CanonLists M σ) : UO D w1 4 fun (_ : Unit) ζ => pE M T fam spec h l ζ := by
  refine ordE h H (k := 2) le_rfl (fun a => ⟨0, 1, le_rfl, one_pos, le_rfl, fun x ζ s hζ _ _ _ _ => ?_⟩) hσ l
  have e : pAng M T fam spec h ζ x a - pMu M T fam spec h ζ x a = 0 := by
    unfold pAng
    rw [hD ζ hζ, add_zero, sub_self]
  change |pAng M T fam spec h ζ x a - pMu M T fam spec h ζ x a| ≤ _
  rw [e, abs_zero, zero_mul]

lemma pCfg_zero (x : LatticeSite) : pCfg M T fam spec h (fun _ => 0) x = fun _ => 1 := by
  funext z
  unfold pCfg pG
  rw [show pAng M T fam spec h (fun _ => 0) (latAdd x z) = 0 from funext (pAng_zero T fam spec h _)]
  change expG M T 0 * expG M T 0 = 1
  rw [expG_zero, mul_one]

omit [NeZero L] in
lemma relCoord_one (x : LatticeSite) (a : Fin M.dim) : relCoord M T (fun _ => 1) x a = 0 := by
  unfold relCoord
  have hone : M.ρ (1 : M.G) = 1 := map_one M.ρ
  rw [hone]; unfold frobInner; simp

omit [NeZero L] in
lemma evalQuad_one {σ : ℝ} (c : FullQuadCoeffSpace σ) : evalQuad T c (fun _ => True) (fun _ => 1) = 0 := by
  unfold evalQuad quadPacket compS; simp [relCoord_one]

omit [NeZero L] in
lemma evalColor_one {σ : ℝ} {n : ℕ} (hn : 0 < n) (c : ColorList M n σ) :
    evalColor T c (fun _ => True) (fun _ => 1) = 0 := by
  unfold evalColor
  simp only [relCoord_one, ite_true]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, zero_pow hn.ne']
  simp

theorem pI_zero (hT : IsLieFrame M T) {σ : ℝ} (l : CanonLists M σ) : pI M T fam spec h l (fun _ => 0) = 0 := by
  unfold pI
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [pCfg_zero, evalQuad_one, evalColor_one (by norm_num), evalColor_one (by norm_num),
    show pAng M T fam spec h (fun _ => 0) (bSite L 0 p) = 0 from funext (pAng_zero T fam spec h _),
    logHaar_zero]
  norm_num

theorem pJ_zero {σ : ℝ} (l : CanonLists M σ) : pJ M T fam spec h l (fun _ => 0) = 0 := by
  unfold pJ
  exact Finset.sum_eq_zero fun p _ => by rw [pCfg_zero, evalQuad_one]

end Energies

end PCMMassGap
