-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeOrbitAlphaAKer30B
public import PCMMassGap.Proofs.SectionThreeOrbitAlphaASq30B
import Mathlib

/-!
# Section 3, the canonical orbit: the exact action, the energy rows

The squares of the residual rows together with the vertex of the projection error are twice the action of the block step
(`ala_energy`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

lemma ala_smul_sum_sq {N : ℕ} {S : Type*} [Fintype S] (w : ℝ) (c : S → ℝ) (A : S → Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq ((w : ℂ) • ∑ y, (c y : ℂ) • A y) = w * w * ∑ x, ∑ y, c x * c y * frobInner (A x) (A y) := by
  unfold frobNormSq
  rw [frobInner_smul_left_sff, frobInner_smul_right_sff, ← mul_assoc, frobInner_sum_left_sff]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [frobInner_smul_left_sff, frobInner_sum_right_sff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [frobInner_smul_right_sff, mul_assoc]

variable {M : PCMGroupRep} (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) {L : ℕ} [NeZero L]
  (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (spec : GroupObsSpec M L) {σ : ℝ} (h : ℕ) (l : CanonLists M σ)
  (n : ℕ) [NeZero n]

lemma ala_fine_energy (hL : 6 ≤ L) (q : TorusConfig M (n * L)) :
    ∑ f, frobNormSq ((fullModel T fam spec h l).fineStack n q f) = 2 * alpKin fam h (n * L) q := by
  set 𝒮 := fullModel T fam spec h l
  have hk : ∀ x y, ∑ f, 𝒮.kerX n f x * 𝒮.kerX n f y = torusK fam h (n * L) x y := 𝒮.ala_XX n
  have h1 := ala_core hk (fTurnE n L) (fun g x y => ala_torusK_act hL h (n * L) _ g x y)
    fun x y => frobInner (M.ρ (q x)) (M.ρ (q y))
  unfold alpKin
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← h1]
  exact Finset.sum_congr rfl fun f _ => ala_smul_sum_sq _ _ _

lemma ala_coarse_energy (hL : 6 ≤ L) (V : TorusConfig M n) :
    ∑ E, frobNormSq ((fullModel T fam spec h l).coarseStack n V E) = 2 * alpKin fam (h + 1) n V := by
  set 𝒮 := fullModel T fam spec h l
  have hk : ∀ x y, ∑ f, 𝒮.kerX' n f x * 𝒮.kerX' n f y = torusK fam (h + 1) n x y := 𝒮.ala_XX' n
  have h1 := ala_core hk (cTurnE n) (fun g x y => ala_torusK_act hL (h + 1) n _ g x y)
    fun x y => frobInner (M.ρ (V x)) (M.ρ (V y))
  unfold alpKin
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← h1]
  exact Finset.sum_congr rfl fun f _ => ala_smul_sum_sq _ _ _

/-- `M* M X_{h+1} = X_{h+1}` on the coarse stack. -/
lemma ala_MM (V : TorusConfig M n) (g : Fin 8) (E : Fin 4 × TorusSite n) :
    ∑ f, ((fullModel T fam spec h l).kerMf n f E : ℂ) •
        ∑ E', ((fullModel T fam spec h l).kerMf n f E' : ℂ) • (fullModel T fam spec h l).coarseStack n V (g, E') +
      ∑ w, ((fullModel T fam spec h l).kerMc n w E : ℂ) •
        ∑ E', ((fullModel T fam spec h l).kerMc n w E' : ℂ) • (fullModel T fam spec h l).coarseStack n V (g, E') =
      (fullModel T fam spec h l).coarseStack n V (g, E) := by
  set 𝒮 := fullModel T fam spec h l
  set P : Fin 4 × TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun E' => 𝒮.coarseStack n V (g, E') with hP
  have hN : ∀ s, ∑ E', (𝒮.kerN n s E' : ℂ) • P E' = 0 := fun s => by
    have h1 : ∑ E', (𝒮.kerN n s E' : ℂ) • P E' = ((StepModel.rowWeight : ℝ) : ℂ) •
        ∑ E', (𝒮.kerN n s E' : ℂ) • ∑ Y, (𝒮.kerX' n E' Y : ℂ) • M.ρ (V (coarseTurn n g Y)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun E' _ => ?_
      rw [hP]
      unfold StepModel.coarseStack
      rw [smul_comm]
    rw [h1, sum_smul_sum_smul]
    have h2 : ∀ Y, ∑ E', 𝒮.kerN n s E' * 𝒮.kerX' n E' Y = 0 := 𝒮.torus_NX n s
    simp [h2]
  have hNN : ∑ s, (𝒮.kerN n s E : ℂ) • ∑ E', (𝒮.kerN n s E' : ℂ) • P E' = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [hN, smul_zero]
  have hc : ∀ E', (∑ f, 𝒮.kerMf n f E * 𝒮.kerMf n f E') + (∑ w, 𝒮.kerMc n w E * 𝒮.kerMc n w E') +
      (∑ s, 𝒮.kerN n s E * 𝒮.kerN n s E') = if E = E' then 1 else 0 := fun E' => by
    simp only [𝒮.kerMc_eq n]
    exact 𝒮.torus_completion n E E'
  change ∑ f, (𝒮.kerMf n f E : ℂ) • ∑ E', (𝒮.kerMf n f E' : ℂ) • P E' +
    ∑ w, (𝒮.kerMc n w E : ℂ) • ∑ E', (𝒮.kerMc n w E' : ℂ) • P E' = P E
  rw [← add_zero (_ + _), ← hNN]
  simp only [sum_smul_sum_smul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [← add_smul, ← Complex.ofReal_add, hc]
  rw [Finset.sum_eq_single E]
  · simp
  · intro E' _ hE; simp [Ne.symm hE]
  · intro hE; exact absurd (Finset.mem_univ _) hE

/-- **The energy rows.** -/
theorem ala_energy (hL : 6 ≤ L) (hw : ∀ p, spec.b_wt p = smoothL5BumpWeight L p) (V : TorusConfig M n)
    (q : TorusConfig M (n * L)) :
    ∑ f, frobNormSq ((fullModel T fam spec h l).resF n V q f) +
      ∑ o, frobNormSq ((fullModel T fam spec h l).resO n V q o) +
      2 * ∑ E : CoarseRow n, frobInner ((fullModel T fam spec h l).coarseStack n V E)
        (∑ Y : TorusSite n, ((fullModel T fam spec h l).kerMc n Y E.2 : ℂ) •
          (((StepModel.rowWeight : ℝ) : ℂ) • (fullModel T fam spec h l).projError n q (coarseTurn n E.1 Y))) =
      2 * alpAction fam spec h n V q := by
  set 𝒮 := fullModel T fam spec h l
  set w : ℂ := ((StepModel.rowWeight : ℝ) : ℂ) with hwdef
  have hg : ∀ g : Fin 8, _ := fun g => ala_square (𝒮.kerMf n) (𝒮.kerMc n) (fun f => 𝒮.fineStack n q (g, f))
    (fun Y => w • (M.ρ (V (coarseTurn n g Y)) - 𝒮.blockMean n q (coarseTurn n g Y)))
    (fun Y => w • 𝒮.projError n q (coarseTurn n g Y)) (fun E => 𝒮.coarseStack n V (g, E))
    (fun E => by
      simp only [𝒮.kerMc_eq n]
      exact 𝒮.full_adjoint n hL hw V q g E)
    (fun E => ala_MM T fam spec h l n V g E)
  have hU : ∀ g Y, w • (M.ρ (V (coarseTurn n g Y)) - 𝒮.blockMean n q (coarseTurn n g Y)) +
      w • 𝒮.projError n q (coarseTurn n g Y) =
      w • (M.ρ (V (coarseTurn n g Y)) - M.ρ (spec.proj (𝒮.blockMean n q (coarseTurn n g Y)))) := fun g Y => by
    rw [← smul_add]
    congr 1
    exact sub_add_sub_cancel _ _ _
  simp only [hU] at hg
  have eF : ∀ f, frobNormSq (𝒮.resF n V q f) =
      frobNormSq (𝒮.fineStack n q f - ∑ E, (𝒮.kerMf n f.2 E : ℂ) • 𝒮.coarseStack n V (f.1, E)) := fun f =>
    frobNormSq_mul_rho_conjTranspose M _ _
  have eO : ∀ o, frobNormSq (𝒮.resO n V q o) =
      frobNormSq (w • (M.ρ (V (coarseTurn n o.1 o.2)) - M.ρ (spec.proj (𝒮.blockMean n q (coarseTurn n o.1 o.2)))) -
        ∑ E, (𝒮.kerMc n o.2 E : ℂ) • 𝒮.coarseStack n V (o.1, E)) := fun o =>
    frobNormSq_mul_rho_conjTranspose M _ _
  have hobs : ∑ o : ObsRow n, frobNormSq (w • (M.ρ (V (coarseTurn n o.1 o.2)) -
      M.ρ (spec.proj (𝒮.blockMean n q (coarseTurn n o.1 o.2))))) =
      ∑ Y, M.chordDist (V Y) (spec.proj (blockMatrixMean M spec (readTorusBlock n L Y q))) ^ 2 := by
    rw [← ala_core_obs (cTurnE n) fun Y =>
      M.chordDist (V Y) (spec.proj (blockMatrixMean M spec (readTorusBlock n L Y q))) ^ 2]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [hwdef]
    unfold frobNormSq
    rw [frobInner_smul_left_sff, frobInner_smul_right_sff, ← mul_assoc]
    congr 1
    exact (Real.sq_sqrt (frobNormSq_nonneg_oc _)).symm
  have hF := ala_fine_energy T fam spec h l n hL q
  have hC := ala_coarse_energy T fam spec h l n hL V
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin 8)) = Finset.univ) fun g _ => hg g
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  simp only [eF, eO]
  rw [Fintype.sum_prod_type] at hF hC hobs
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine hsum.trans ?_
  rw [hF, hC, hobs]
  unfold alpAction
  ring

end PCMMassGap
