-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Integral.Prod
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel

/-!
# Concrete `ProbabilityTheory.Kernel` for Section 3 Two-Branch Group Observation (§3, §5.3)

Promotes `obsTargetMeasure` and `singleBlockObsMeasure` (from `GroupObservationKernel`) into
actual `ProbabilityTheory.Kernel` objects with proved `IsMarkovKernel` instances and exact
`G_eff`-equivariance:
- `obsTargetKernel M b : Kernel M.G M.G` (`IsMarkovKernel`),
- `singleBlockObsKernel M spec hproj_meas b : Kernel ((Fin L × Fin L) → M.G) M.G` (`IsMarkovKernel`),
- `singleBlockObsKernel_geff_equivariant`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-- `inObsTube M spec` is an OPEN (hence automatically Borel-measurable) subset of
`(Fin L × Fin L) → M.G`, proved directly from continuity of `blockMatrixMean` and `frobNormSq`
without any assumption on `spec.proj`. -/
public lemma isOpen_inObsTube (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L) :
    IsOpen {cfg : (Fin L × Fin L) → M.G | inObsTube M spec cfg} := by
  have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hcont_mean : Continuous (blockMatrixMean M spec) := by
    unfold blockMatrixMean
    exact continuous_finsetSum _ fun p _ =>
      (M.ρ_continuous.comp (continuous_apply p)).const_smul (spec.b_wt p : ℂ)
  have heq : {cfg : (Fin L × Fin L) → M.G | inObsTube M spec cfg} =
      ⋃ g : M.G, {cfg : (Fin L × Fin L) → M.G |
        frobNormSq (blockMatrixMean M spec cfg - M.ρ g) < spec.δ ^ 2} := by
    ext cfg; simp [inObsTube]
  rw [heq]
  refine isOpen_iUnion fun g => isOpen_lt ?_ continuous_const
  exact hcont_frob.comp (hcont_mean.sub continuous_const)

public lemma measurableSet_inObsTube (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) :
    MeasurableSet {cfg : (Fin L × Fin L) → M.G | inObsTube M spec cfg} :=
  (isOpen_inObsTube M spec).measurableSet

public lemma measurable_obsTargetMeasure (M : PCMGroupRep) (b : ℝ) :
    Measurable (obsTargetMeasure M b) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hrew : (fun u : M.G => obsTargetMeasure M b u s) =
      (fun u : M.G => ∫⁻ v, ENNReal.ofReal (obsDensity M b u v) ∂(M.haarProb.restrict s)) := by
    funext u
    unfold obsTargetMeasure
    rw [withDensity_apply _ hs]
  rw [hrew]
  have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hcont_cd : Continuous (fun p : M.G × M.G => M.chordDist p.2 p.1) := by
    unfold PCMGroupRep.chordDist
    exact Real.continuous_sqrt.comp
      (hcont_frob.comp
        ((M.ρ_continuous.comp continuous_snd).sub (M.ρ_continuous.comp continuous_fst)))
  have hcont_dens : Continuous (fun p : M.G × M.G => ENNReal.ofReal (obsDensity M b p.1 p.2)) := by
    unfold obsDensity obsWeight
    exact ENNReal.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (hcont_cd.pow 2))).div_const _)
  have hmeas_dens : Measurable (fun p : M.G × M.G => ENNReal.ofReal (obsDensity M b p.1 p.2)) :=
    hcont_dens.measurable
  exact hmeas_dens.lintegral_prod_right'

/-- Concrete single-target observation Markov kernel `M.G ⇝ M.G` (`§3`). -/
noncomputable def obsTargetKernel (M : PCMGroupRep) (b : ℝ) : Kernel M.G M.G where
  toFun := obsTargetMeasure M b
  measurable' := measurable_obsTargetMeasure M b

public instance obsTargetKernel_isMarkov (M : PCMGroupRep) (b : ℝ) :
    IsMarkovKernel (obsTargetKernel M b) :=
  ⟨fun u => obsTargetMeasure_isProb M b u⟩

/-- Concrete two-branch single-block observation Markov kernel `((Fin L × Fin L) → M.G) ⇝ M.G`
(`§3` "Observation"). -/
noncomputable def singleBlockObsKernel (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (b : ℝ) : Kernel ((Fin L × Fin L) → M.G) M.G where
  toFun := singleBlockObsMeasure M spec b
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have hrew : (fun cfg => singleBlockObsMeasure M spec b cfg s) =
        Set.indicator {cfg | inObsTube M spec cfg}
          (fun cfg => obsTargetMeasure M b (spec.proj (blockMatrixMean M spec cfg)) s) +
        Set.indicator {cfg | inObsTube M spec cfg}ᶜ
          (fun cfg => ∑ p : Fin L × Fin L,
            ENNReal.ofReal (spec.b_wt p) * obsTargetMeasure M b (cfg p) s) := by
      funext cfg
      unfold singleBlockObsMeasure
      by_cases h : inObsTube M spec cfg
      · simp [h, Set.indicator_of_mem, Set.indicator_of_notMem]
      · simp [h, Set.indicator_of_mem, Set.indicator_of_notMem,
          Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    rw [hrew]
    have htube := measurableSet_inObsTube M spec
    have hm1 : Measurable (fun cfg =>
        obsTargetMeasure M b (spec.proj (blockMatrixMean M spec cfg)) s) :=
      ((Measure.measurable_coe hs).comp (measurable_obsTargetMeasure M b)).comp hproj_meas
    have hm2 : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
        ∑ p : Fin L × Fin L, ENNReal.ofReal (spec.b_wt p) * obsTargetMeasure M b (cfg p) s) :=
      Finset.measurable_sum _ fun p _ =>
        measurable_const.mul
          (((Measure.measurable_coe hs).comp (measurable_obsTargetMeasure M b)).comp
            (measurable_pi_apply p))
    exact (hm1.indicator htube).add (hm2.indicator htube.compl)

public instance singleBlockObsKernel_isMarkov (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (b : ℝ) :
    IsMarkovKernel (singleBlockObsKernel M spec hproj_meas b) :=
  ⟨fun cfg => singleBlockObsMeasure_isProb M spec b cfg⟩

/-- Exact `G_eff`-equivariance of `singleBlockObsKernel` (`§3`, `§5.3`). -/
public theorem singleBlockObsKernel_geff_equivariant (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (b : ℝ) (q : EffectiveGroup M.G) (g : C(M.G, ℂ)) (cfg : (Fin L × Fin L) → M.G) :
    ∫ v, g (effectiveAct q v) ∂(singleBlockObsKernel M spec hproj_meas b cfg) =
      ∫ v, g v ∂(singleBlockObsKernel M spec hproj_meas b (fun x => effectiveAct q (cfg x))) :=
  singleBlockObsMeasure_geff_equivariant M spec b q g cfg

end PCMMassGap
