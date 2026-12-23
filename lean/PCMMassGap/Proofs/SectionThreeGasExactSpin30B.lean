-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeGasExactAd30B
import Mathlib

/-!
# Section 3, the gas of one step: multiplication of all spins by fixed elements, the rows

If the output spins and the fine spins are multiplied by `g` from the left and by `h` from the right, then every
stack is multiplied in the same way, and the energies of the rows do not change. The projected block mean follows
inside the tube of the projection. The observation center follows without a condition, since it tests the tube.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Classical Extract

section Rows

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m] (g h : M.G)
  (V : TorusConfig M m) (q : TorusConfig M (m * L))

lemma exa_uni (g : M.G) : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g

lemma exa_uni' (g : M.G) : M.ρ g * (M.ρ g)ᴴ = 1 := rho_mul_conjTranspose M g

lemma exa_uniH (g : M.G) : (M.ρ g)ᴴ * ((M.ρ g)ᴴ)ᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]; exact exa_uni g

/-! ### 1. Stacks -/

lemma exa_coarseStack_two (E : CoarseRow m) :
    𝒮.coarseStack m (exa_two g h V) E = M.ρ g * 𝒮.coarseStack m V E * M.ρ h := by
  unfold StepModel.coarseStack
  simp only [exa_rho_two]
  rw [exa_sum_two, exa_smul_two]

lemma exa_fineStack_two (f : FineRow m L) :
    𝒮.fineStack m (exa_two g h q) f = M.ρ g * 𝒮.fineStack m q f * M.ρ h := by
  unfold StepModel.fineStack
  simp only [exa_rho_two]
  rw [exa_sum_two, exa_smul_two]

variable {g h}

lemma exa_nuOf_two {ζ ζ' : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hz : ∀ E, ζ' E = M.ρ g * ζ E * M.ρ h) (f : FineRow m L) :
    𝒮.nuOf m ζ' f = M.ρ g * 𝒮.nuOf m ζ f * M.ρ h := by
  unfold StepModel.nuOf
  simp only [hz]
  exact exa_sum_two _ _ _ _ _

lemma exa_wOf_two {ζ ζ' : CoarseRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hz : ∀ E, ζ' E = M.ρ g * ζ E * M.ρ h) (o : ObsRow m) :
    𝒮.wOf m ζ' o = M.ρ g * 𝒮.wOf m ζ o * M.ρ h := by
  unfold StepModel.wOf
  simp only [hz]
  exact exa_sum_two _ _ _ _ _

lemma exa_adjOf_two {A A' : FineRow m L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    {B B' : ObsRow m → Matrix (Fin M.repDim) (Fin M.repDim) ℂ} (hA : ∀ f, A' f = M.ρ g * A f * M.ρ h)
    (hB : ∀ o, B' o = M.ρ g * B o * M.ρ h) (E : CoarseRow m) :
    𝒮.adjOf m A' B' E = M.ρ g * 𝒮.adjOf m A B E * M.ρ h := by
  unfold StepModel.adjOf
  simp only [hA, hB]
  rw [exa_sum_two, exa_sum_two, ← add_mul, ← mul_add]

variable (g h)

lemma exa_blockMean_two (Y : TorusSite m) :
    𝒮.blockMean m (exa_two g h q) Y = M.ρ g * 𝒮.blockMean m q Y * M.ρ h := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock
  simp only [exa_rho_two]
  exact exa_sum_two _ _ _ _ _

/-- The block mean lies in the tube of the projection. -/
def exa_InTube (q : TorusConfig M (m * L)) (Y : TorusSite m) : Prop :=
  inObsTube M 𝒮.spec (readTorusBlock m L Y q)

lemma exa_inTube_two (Y : TorusSite m) : exa_InTube 𝒮 m (exa_two g h q) Y ↔ exa_InTube 𝒮 m q Y := by
  have h1 : exa_InTube 𝒮 m (exa_two g h q) Y ↔ ∃ k : M.G,
      frobNormSq (𝒮.blockMean m (exa_two g h q) Y - M.ρ k) < 𝒮.spec.δ ^ 2 := Iff.rfl
  rw [h1, exa_blockMean_two]
  exact exa_tube_two 𝒮.spec g h

variable {q}

lemma exa_projMean_two {Y : TorusSite m} (ht : exa_InTube 𝒮 m q Y) :
    𝒮.spec.proj (𝒮.blockMean m (exa_two g h q) Y) = g * 𝒮.spec.proj (𝒮.blockMean m q Y) * h := by
  rw [exa_blockMean_two]
  exact exa_proj_two 𝒮.spec g h ht

lemma exa_projError_two {Y : TorusSite m} (ht : exa_InTube 𝒮 m q Y) :
    𝒮.projError m (exa_two g h q) Y = M.ρ g * 𝒮.projError m q Y * M.ρ h := by
  unfold StepModel.projError
  rw [exa_projMean_two 𝒮 m g h ht, exa_blockMean_two, map_mul, map_mul, ← sub_mul, ← mul_sub]

omit [NeZero L] in
lemma exa_back_two {N : ℕ} (U Q W A : Matrix (Fin N) (Fin N) ℂ) (hW : W * Wᴴ = 1) :
    U * A * W * (U * Q * W)ᴴ = U * (A * Qᴴ) * Uᴴ := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc _ = U * A * (W * Wᴴ) * Qᴴ * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]

variable (q)

lemma exa_resF_two (f : FineRow m L) :
    𝒮.resF m (exa_two g h V) (exa_two g h q) f = M.ρ g * 𝒮.resF m V q f * (M.ρ g)ᴴ := by
  unfold StepModel.resF
  rw [exa_fineStack_two, exa_nuOf_two 𝒮 m (exa_coarseStack_two 𝒮 m g h V), exa_rho_two, ← sub_mul, ← mul_sub]
  exact exa_back_two _ _ _ _ (exa_uni' h)

variable {q}

lemma exa_resO_two {o : ObsRow m} (ht : exa_InTube 𝒮 m q (coarseTurn m o.1 o.2)) :
    𝒮.resO m (exa_two g h V) (exa_two g h q) o = M.ρ g * 𝒮.resO m V q o * (M.ρ g)ᴴ := by
  unfold StepModel.resO
  rw [exa_projMean_two 𝒮 m g h ht, exa_wOf_two 𝒮 m (exa_coarseStack_two 𝒮 m g h V), exa_rho_two, map_mul, map_mul,
    ← sub_mul, ← mul_sub, exa_smul_two, ← sub_mul, ← mul_sub]
  exact exa_back_two _ _ _ _ (exa_uni' h)

/-! ### 2. Affine and linear parts -/

lemma exa_blockMean_base (Y : TorusSite m) : 𝒮.blockMean m (StepModel.baseCfg (L := L) m V) Y = M.ρ (V Y) := by
  unfold StepModel.blockMean blockMatrixMean readTorusBlock StepModel.baseCfg
  have h1 : ∀ p : Fin L × Fin L, blockOfFine m L (vac_pt m L Y p) = Y := fun p => vac_blockOf_pt Y p
  have h2 : ∑ p : Fin L × Fin L, (𝒮.spec.b_wt p : ℂ) • M.ρ (V Y) = M.ρ (V Y) := by
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, 𝒮.spec.hb_sum, Complex.ofReal_one, one_smul]
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) h2
  exact congrArg (fun Z => (𝒮.spec.b_wt p : ℂ) • M.ρ (V Z)) (h1 p)

lemma exa_inTube_base (Y : TorusSite m) : exa_InTube 𝒮 m (StepModel.baseCfg (L := L) m V) Y := by
  refine ⟨V Y, ?_⟩
  have h1 := exa_blockMean_base 𝒮 m V Y
  unfold StepModel.blockMean at h1
  rw [h1, sub_self]
  simpa [frobNormSq, frobInner] using pow_pos 𝒮.spec.hδ_pos 2

variable (hT : IsLieFrame M 𝒮.T)

include hT in
lemma exa_affF_two (f : FineRow m L) : 𝒮.affF m (exa_two g h V) f = exa_ad 𝒮.T g (𝒮.affF m V f) := by
  have h1 : 𝒮.resF m (exa_two g h V) (StepModel.baseCfg m (exa_two g h V)) f =
      M.ρ g * 𝒮.resF m V (StepModel.baseCfg m V) f * (M.ρ g)ᴴ := exa_resF_two 𝒮 m g h V _ f
  change (fun a => frobInner (𝒮.T a) (𝒮.resF m (exa_two g h V) (StepModel.baseCfg m (exa_two g h V)) f)) = _
  rw [h1]
  exact exa_ad_coord hT g _

include hT in
lemma exa_affO_two (o : ObsRow m) : 𝒮.affO m (exa_two g h V) o = exa_ad 𝒮.T g (𝒮.affO m V o) := by
  have h1 : 𝒮.resO m (exa_two g h V) (StepModel.baseCfg m (exa_two g h V)) o =
      M.ρ g * 𝒮.resO m V (StepModel.baseCfg m V) o * (M.ρ g)ᴴ :=
    exa_resO_two 𝒮 m g h V (exa_inTube_base 𝒮 m V _)
  change (fun a => frobInner (𝒮.T a) (𝒮.resO m (exa_two g h V) (StepModel.baseCfg m (exa_two g h V)) o)) = _
  rw [h1]
  exact exa_ad_coord hT g _

lemma exa_linF_ad (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ξ : TorusSite (m * L) → Fin M.dim → ℝ)
    (f : FineRow m L) : 𝒮.linF m (fun x => exa_ad T g (ξ x)) f = exa_ad T g (𝒮.linF m ξ f) := by
  have h1 : ∀ ξ : TorusSite (m * L) → Fin M.dim → ℝ, 𝒮.linF m ξ f =
      StepModel.rowWeight • ∑ y : TorusSite (m * L), 𝒮.kerX m f.2 y • ξ (fineTurn m L f.1 y) := fun ξ => by
    funext a
    simp only [StepModel.linF, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h1, h1, map_smul, map_sum]
  simp only [map_smul]

lemma exa_linO_ad (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ξ : TorusSite (m * L) → Fin M.dim → ℝ)
    (o : ObsRow m) : StepModel.linO (M := M) (L := L) m (fun x => exa_ad T g (ξ x)) o =
      exa_ad T g (StepModel.linO (M := M) (L := L) m ξ o) := by
  have h1 : ∀ ξ : TorusSite (m * L) → Fin M.dim → ℝ, StepModel.linO (M := M) (L := L) m ξ o =
      -(StepModel.rowWeight • ∑ x : TorusSite (m * L),
        torusQ smoothL5Profile1D L m (coarseTurn m o.1 o.2) x • ξ x) := fun ξ => by
    funext a
    simp only [StepModel.linO, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [h1, h1, map_neg, map_smul, map_sum]
  simp only [map_smul]

/-! ### 3. Energies of the rows -/

omit [NeZero L] in
lemma exa_bondChord_two {n : ℕ} [NeZero n] (q : TorusConfig M n) (e : TorusBond n) :
    torusBondChord M n (exa_two g h q) e = torusBondChord M n q e := exa_chord_two g h _ _

omit [NeZero L] in
lemma exa_mask_two {n : ℕ} [NeZero n] (t r : ℝ) (q : TorusConfig M n) (e : TorusBond n) :
    printedBondMask M n t r (exa_two g h q) e = printedBondMask M n t r q e := by
  unfold printedBondMask
  simp only [exa_bondChord_two]

variable (q)

lemma exa_fineMask_two (t : ℝ) (f : FineRow m L) : 𝒮.fineMask m t (exa_two g h q) f ↔ 𝒮.fineMask m t q f := by
  unfold StepModel.fineMask
  exact Eq.congr_left (exa_mask_two g h t _ (fun y => q (fineTurn m L f.1 y)) _)

lemma exa_coarseMask_two (t : ℝ) (E : CoarseRow m) :
    𝒮.coarseMask m t (exa_two g h V) E ↔ 𝒮.coarseMask m t V E := by
  unfold StepModel.coarseMask
  exact Eq.congr_left (exa_mask_two g h t _ (fun y => V (coarseTurn m E.1 y)) _)

lemma exa_rowChord_two (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    𝒮.rowChord (M.ρ g * X * M.ρ h) = 𝒮.rowChord X := by
  unfold StepModel.rowChord
  rw [exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_rowEnergy_two (d0 t : ℝ) {direct mask mask' : Prop} (hm : mask' ↔ mask)
    (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    𝒮.rowEnergy d0 t direct mask' (M.ρ g * X * M.ρ h) = 𝒮.rowEnergy d0 t direct mask X := by
  unfold StepModel.rowEnergy
  rw [exa_rowChord_two, exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]
  simp only [hm]

lemma exa_zeta_two (t : ℝ) (E : CoarseRow m) :
    𝒮.zeta m t (exa_two g h V) E = M.ρ g * 𝒮.zeta m t V E * M.ρ h := by
  unfold StepModel.zeta
  simp only [exa_coarseStack_two, exa_rowChord_two, exa_coarseMask_two]
  split_ifs
  · rfl
  · rw [exa_smul_two]
  · rfl
  · rw [mul_zero, zero_mul]

lemma exa_obsCenter_two (tag : TorusSite m → Fin L × Fin L) (Y : TorusSite m) :
    𝒮.obsCenter m (exa_two g h q) tag Y = g * 𝒮.obsCenter m q tag Y * h := by
  unfold StepModel.obsCenter
  have h1 := exa_inTube_two 𝒮 m g h q Y
  unfold exa_InTube at h1
  by_cases ht : inObsTube M 𝒮.spec (readTorusBlock m L Y q)
  · rw [ite_eq_left (h1.2 ht), ite_eq_left ht]
    exact exa_projMean_two 𝒮 m g h ht
  · rw [ite_eq_right (fun h => ht (h1.1 h)), ite_eq_right ht]
    rfl

lemma exa_obsStack_two (tag : TorusSite m → Fin L × Fin L) (o : ObsRow m) :
    𝒮.obsStack m (exa_two g h V) (exa_two g h q) tag o = M.ρ g * 𝒮.obsStack m V q tag o * M.ρ h := by
  unfold StepModel.obsStack
  rw [exa_obsCenter_two, exa_rho_two, map_mul, map_mul, ← sub_mul, ← mul_sub, exa_smul_two]

lemma exa_rowF_two (d0 t t' : ℝ) (f : FineRow m L) :
    𝒮.rowF m d0 t t' (exa_two g h V) (exa_two g h q) f = 𝒮.rowF m d0 t t' V q f := by
  unfold StepModel.rowF
  simp only
  rw [exa_nuOf_two 𝒮 m (exa_zeta_two 𝒮 m g h V t'), exa_fineStack_two,
    exa_rowEnergy_two 𝒮 g h d0 t (exa_fineMask_two 𝒮 m g h q t f), exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h),
    exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_rowB_two (t' : ℝ) (tag : TorusSite m → Fin L × Fin L) (o : ObsRow m) :
    𝒮.rowB m t' (exa_two g h V) (exa_two g h q) tag o = 𝒮.rowB m t' V q tag o := by
  unfold StepModel.rowB
  rw [exa_wOf_two 𝒮 m (exa_zeta_two 𝒮 m g h V t'), exa_obsStack_two, ← sub_mul, ← mul_sub,
    exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_rowC_two (d0 t' : ℝ) (E : CoarseRow m) :
    𝒮.rowC m d0 t' (exa_two g h V) E = 𝒮.rowC m d0 t' V E := by
  unfold StepModel.rowC
  rw [exa_zeta_two, exa_coarseStack_two, exa_rowEnergy_two 𝒮 g h d0 t' (exa_coarseMask_two 𝒮 m g h V t' E),
    exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h), exa_norm_two _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_rowU_two (t' : ℝ) (tag : TorusSite m → Fin L × Fin L) (E : CoarseRow m) :
    𝒮.rowU m t' (exa_two g h V) (exa_two g h q) tag E = 𝒮.rowU m t' V q tag E := by
  unfold StepModel.rowU
  rw [exa_zeta_two, exa_coarseStack_two, exa_adjOf_two 𝒮 m (exa_fineStack_two 𝒮 m g h q)
    (exa_obsStack_two 𝒮 m g h V q tag), ← sub_mul, ← mul_sub, exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_rowN_two (t' : ℝ) (E : CoarseRow m) : 𝒮.rowN m t' (exa_two g h V) E = 𝒮.rowN m t' V E := by
  unfold StepModel.rowN
  rw [exa_zeta_two, exa_adjOf_two 𝒮 m (exa_nuOf_two 𝒮 m (exa_zeta_two 𝒮 m g h V t'))
    (exa_wOf_two 𝒮 m (exa_zeta_two 𝒮 m g h V t')), ← sub_mul, ← mul_sub,
    exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h)]

lemma exa_assigned_two (d0 t t' R : ℝ) (tag : TorusSite m → Fin L × Fin L) (Cp : Finset (Seed m L)) :
    𝒮.assignedRows m d0 t t' R (exa_two g h V) (exa_two g h q) tag Cp = 𝒮.assignedRows m d0 t t' R V q tag Cp := by
  unfold StepModel.assignedRows
  simp only [exa_rowF_two, exa_rowB_two, exa_rowC_two, exa_rowU_two, exa_rowN_two]

/-- The product of a coarse stack with the projection errors. -/
lemma exa_uTerm_two {E : CoarseRow m}
    (ht : ∀ W, 𝒮.kerMc m W E.2 ≠ 0 → exa_InTube 𝒮 m q (coarseTurn m E.1 W)) :
    frobInner (𝒮.coarseStack m (exa_two g h V) E) (∑ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m (exa_two g h q) (coarseTurn m E.1 Y))) =
      frobInner (𝒮.coarseStack m V E) (∑ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m q (coarseTurn m E.1 Y))) := by
  have h1 : ∀ Y : TorusSite m, (𝒮.kerMc m Y E.2 : ℂ) • (((StepModel.rowWeight : ℝ) : ℂ) •
      𝒮.projError m (exa_two g h q) (coarseTurn m E.1 Y)) = M.ρ g * ((𝒮.kerMc m Y E.2 : ℂ) •
        (((StepModel.rowWeight : ℝ) : ℂ) • 𝒮.projError m q (coarseTurn m E.1 Y))) * M.ρ h := fun Y => by
    by_cases hY : 𝒮.kerMc m Y E.2 = 0
    · rw [hY, Complex.ofReal_zero, zero_smul, zero_smul, mul_zero, zero_mul]
    · rw [exa_projError_two 𝒮 m g h (ht _ hY), exa_smul_two, exa_smul_two]
  rw [Finset.sum_congr rfl fun Y _ => h1 Y, ← Finset.sum_mul, ← Finset.mul_sum, exa_coarseStack_two,
    exa_inner_two _ _ _ _ (exa_uni g) (exa_uni' h)]

end Rows

end PCMMassGap
