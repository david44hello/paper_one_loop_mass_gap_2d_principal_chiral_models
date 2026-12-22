-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionThreeVacuumFacts30B
public import PCMMassGap.Proofs.SectionThreeVacuumFrame30B
public import PCMMassGap.Proofs.SectionThreeVacuumBdd30B
public import PCMMassGap.Proofs.SectionThreeVacuumBall30B
public import PCMMassGap.Proofs.SectionThreeOrbitMeas30B
import Mathlib

/-!
# Section 3, the vacuum part: measurability of the vertices

* `measurable_cutVertex`: a vertex with its cutoffs is measurable in the output spins and the field together.
* `letter_meas`: the same in the regime of the constants.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory Classical

section Joint

variable {M : PCMGroupRep} {L : ℕ} [NeZero L] {σ : ℝ} (𝒮 : StepModel M L σ) (m : ℕ) [NeZero m]

open StepModel in
/-- **A vertex with its cutoffs is jointly measurable.** -/
theorem measurable_cutVertex (hT : IsLieFrame M 𝒮.T)
    (hproj : Measurable fun cfg : (Fin L × Fin L) → M.G => 𝒮.spec.proj (blockMatrixMean M 𝒮.spec cfg)) (b : ℝ)
    (hlist : Measurable fun q : LatticeSite → M.G => listsAt 𝒮.T 𝒮.lists b 𝒮.listCut q) (R : ℕ) (t : ℝ)
    (i : VacIdx m L) :
    Measurable fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim) =>
      𝒮.cutVertex m R t b p.1 i p.2 := by
  let Ω := TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * L) × Fin M.dim)
  have hV : ∀ x, Measurable fun p : Ω => p.1 x := fun x => (measurable_pi_apply x).comp measurable_fst
  have hρV : ∀ x, MMeas fun p : Ω => M.ρ (p.1 x) := fun x => mmeas_rho (hV x)
  have hcs : ∀ E, MMeas fun p : Ω => 𝒮.coarseStack m p.1 E := fun E => by
    unfold StepModel.coarseStack
    exact (MMeas.sum _ fun Z _ => (hρV _).smul _).smul _
  have hnu : ∀ f, MMeas fun p : Ω => 𝒮.nuOf m (𝒮.coarseStack m p.1) f := fun f => by
    unfold StepModel.nuOf
    exact MMeas.sum _ fun E _ => (hcs _).smul _
  have hw : ∀ o, MMeas fun p : Ω => 𝒮.wOf m (𝒮.coarseStack m p.1) o := fun o => by
    unfold StepModel.wOf
    exact MMeas.sum _ fun E _ => (hcs _).smul _
  -- rows of a measurable configuration of the fine spins
  have hfs : ∀ {Q : Ω → TorusConfig M (m * L)}, (∀ x, Measurable fun p => Q p x) → ∀ f,
      MMeas fun p => 𝒮.fineStack m (Q p) f := fun hQ f => by
    unfold StepModel.fineStack
    exact (MMeas.sum _ fun y _ => (mmeas_rho (hQ _)).smul _).smul _
  have hmean : ∀ {Q : Ω → TorusConfig M (m * L)}, (∀ x, Measurable fun p => Q p x) → ∀ Y,
      MMeas fun p => 𝒮.blockMean m (Q p) Y := fun hQ Y => by
    unfold StepModel.blockMean blockMatrixMean readTorusBlock
    exact MMeas.sum _ fun p _ => (mmeas_rho (hQ _)).smul _
  have hpr : ∀ {Q : Ω → TorusConfig M (m * L)}, (∀ x, Measurable fun p => Q p x) → ∀ Y,
      MMeas fun p => M.ρ (𝒮.spec.proj (𝒮.blockMean m (Q p) Y)) := fun {Q} hQ Y => by
    refine mmeas_rho ?_
    have h1 : Measurable fun p : Ω => readTorusBlock m L Y (Q p) := Measurable.of_eval fun k => hQ _
    exact hproj.comp h1
  have hresF : ∀ {Q : Ω → TorusConfig M (m * L)}, (∀ x, Measurable fun p => Q p x) → ∀ f,
      MMeas fun p => 𝒮.resF m p.1 (Q p) f := fun hQ f => by
    unfold StepModel.resF
    exact ((hfs hQ f).sub (hnu f)).mul (hρV _).conjTranspose
  have hresO : ∀ {Q : Ω → TorusConfig M (m * L)}, (∀ x, Measurable fun p => Q p x) → ∀ o,
      MMeas fun p => 𝒮.resO m p.1 (Q p) o := fun hQ o => by
    unfold StepModel.resO
    exact ((((hρV _).sub (hpr hQ _)).smul _).sub (hw o)).mul (hρV _).conjTranspose
  -- the affine rows, the predicted angles, and the fine spins
  have hbase : ∀ x, Measurable fun p : Ω => baseCfg (L := L) m p.1 x := fun x => hV _
  have haffF : ∀ f a, Measurable fun p : Ω => 𝒮.affF m p.1 f a := fun f a => by
    unfold StepModel.affF
    exact (MMeas.const (𝒮.T a)).frobInner (hresF hbase f)
  have haffO : ∀ o a, Measurable fun p : Ω => 𝒮.affO m p.1 o a := fun o a => by
    unfold StepModel.affO
    exact (MMeas.const (𝒮.T a)).frobInner (hresO hbase o)
  have hgrad : ∀ x a, Measurable fun p : Ω => 𝒮.affGrad m p.1 x a := fun x a => by
    unfold StepModel.affGrad
    refine ((Finset.measurable_sum _ fun f _ => Finset.measurable_sum _ fun y _ => ?_).const_mul _).sub
      ((Finset.measurable_sum _ fun o _ => (haffO o a).const_mul _).const_mul _)
    split_ifs
    · exact (haffF f a).const_mul _
    · exact measurable_const
  have hpred : ∀ x a, Measurable fun p : Ω => 𝒮.predMean m p.1 x a := fun x a => by
    unfold StepModel.predMean
    exact (Finset.measurable_sum _ fun y _ => (hgrad y a).const_mul _).neg
  have hcoord : ∀ x a, Measurable fun p : Ω => p.2 (x, a) := fun x a =>
    ((measurable_pi_apply (x, a)).comp (PiLp.continuous_ofLp 2 _).measurable).comp measurable_snd
  have hang : ∀ x a, Measurable fun p : Ω => 𝒮.angle m b p.1 p.2 x a := fun x a => by
    unfold StepModel.angle
    exact (hpred x a).add ((hcoord x a).const_mul _)
  have hspin : ∀ x, Measurable fun p : Ω => 𝒮.spin m b p.1 p.2 x := fun x => by
    unfold StepModel.spin
    exact ((continuous_expG hT).measurable.comp (Measurable.of_eval fun a => hang x a)).mul (hV _)
  have hlinF : ∀ {ξ : Ω → TorusSite (m * L) → Fin M.dim → ℝ}, (∀ x a, Measurable fun p => ξ p x a) → ∀ f a,
      Measurable fun p => 𝒮.linF m (ξ p) f a := fun hξ f a => by
    unfold StepModel.linF
    exact (Finset.measurable_sum _ fun y _ => (hξ _ a).const_mul _).const_mul _
  have hlinO : ∀ {ξ : Ω → TorusSite (m * L) → Fin M.dim → ℝ}, (∀ x a, Measurable fun p => ξ p x a) → ∀ o a,
      Measurable fun p => linO (M := M) (L := L) m (ξ p) o a := fun hξ o a => by
    unfold StepModel.linO
    exact ((Finset.measurable_sum _ fun y _ => (hξ _ a).const_mul _).const_mul _).neg
  have hcut : ∀ x, Measurable fun p : Ω => angleCut (R * t) (𝒮.angle m b p.1 p.2 x) := fun x => by
    unfold StepModel.angleCut
    refine Real.smoothTransition.continuous.measurable.comp (measurable_const.sub ?_)
    exact (Finset.measurable_sum _ fun a _ => (hang x a).pow_const 2).div_const _
  have hvert : Measurable fun p : Ω => 𝒮.vertex m b p.1 p.2 i := by
    match i with
    | .inl (.inl f) =>
      exact (((hresF hspin f).frobInner (hresF hspin f)).sub (Finset.measurable_sum _ fun a _ =>
        ((hlinF hang f a).add (haffF f a)).pow_const 2)).const_mul _
    | .inl (.inr o) =>
      exact (((hresO hspin o).frobInner (hresO hspin o)).sub (Finset.measurable_sum _ fun a _ =>
        ((hlinO hang o a).add (haffO o a)).pow_const 2)).const_mul _
    | .inr (.inl E) =>
      refine (MMeas.frobInner (hcs E) (MMeas.sum _ fun Y _ => MMeas.smul _ (MMeas.smul _ ?_))).const_mul _
      unfold StepModel.projError
      exact (hmean hspin _).sub (hpr hspin _)
    | .inr (.inr (.inl (.inl f))) =>
      exact (Finset.measurable_sum _ fun a _ => ((hlinF hpred f a).add (haffF f a)).pow_const 2).const_mul _
    | .inr (.inr (.inl (.inr o))) =>
      exact (Finset.measurable_sum _ fun a _ => ((hlinO hpred o a).add (haffO o a)).pow_const 2).const_mul _
    | .inr (.inr (.inr (.inl x))) =>
      have h1 : Measurable fun p : Ω => anchoredCfg (𝒮.spin m b p.1 p.2) x := Measurable.of_eval fun z => hspin _
      exact hlist.comp h1
    | .inr (.inr (.inr (.inr x))) =>
      refine (Real.measurable_log.comp ?_).neg
      exact (continuous_logHaar_arg M 𝒮.T).measurable.comp (Measurable.of_eval fun a => hang x a)
  unfold StepModel.cutVertex
  exact (Finset.measurable_prod _ fun x _ => hcut x).mul hvert

end Joint

/-- The vertices with their cutoffs are measurable in the output spins and the field together. The projection of the
block mean is measurable, and all other terms are continuous. -/
theorem letter_meas (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (hT : IsLieFrame M T) (K : O4Consts)
    (d0 : ℝ) {σ : ℝ} (hσ : 0 < σ) : VacRegime M hM T K d0 σ fun 𝒟 _ =>
      ∀ (m : ℕ) [NeZero m] (i : StepModel.VacIdx m 𝒟.L), Measurable
        fun p : TorusConfig M m × EuclideanSpace ℝ (TorusSite (m * 𝒟.L) × Fin M.dim) => 𝒟.cutV m p.1 i p.2 := by
  refine VacRegime.of_frame 0 fun fr hfr B hB => ⟨0, 0, fun Cadm P _ hP ε _ => ?_⟩
  filter_upwards [nums_of_frame (σ := σ) hfr hB Cadm hP] with H' hnum h b lists lists' al ka hD m _ i
  have hN := hnum h b lists lists' al ka hD
  have hTe : fr.T = T := hfr.T_eq
  obtain ⟨hL, δ, hδ, hδ_le, hspec⟩ := hfr.spec_eq
  have hproj : Measurable fun cfg : (Fin fr.L × Fin fr.L) → M.G => fr.spec.proj (blockMatrixMean M fr.spec cfg) := by
    rw [hspec]
    exact smoothL5GroupObsSpec_proj_meas M hM fr.L hL δ hδ _
  have hTf : IsLieFrame M fr.T := hTe ▸ hT
  have hlist := (listsAt_exact hTf hD.inv (hN.one_le_R'.trans hN.R'_le) b (Extract.goodMask_const (M := M)
    (fr.data Cadm P H' h b lists lists' al ka).R)).2.1
  exact measurable_cutVertex (shortModel fr.T fr.fam fr.spec h lists (fr.data Cadm P H' h b lists lists' al ka).R) m
    hTf hproj b hlist _ _ i

end PCMMassGap
