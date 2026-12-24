-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.All
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PCMMassGap.Defs.Core

/-!
# Four facts on the reflection Hilbert space

The Hilbert space, the transfer operator and the operators of the symmetry group are defined in `Defs/All.lean`. Here is how they act
on the classes of observables.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ComplexConjugate
open MeasureTheory

/-! ### Reflection sesquilinear form and `PreInnerProductSpace.Core` -/

/-- `B_μ(F, F)` has zero imaginary part. -/
theorem reflectionForm_self_im (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (F : PosObs M) :
    (reflectionForm M μ F F).im = 0 := by
  have h := reflectionForm_conj_symm M μ F F
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

theorem embedPosObs_inner (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (x y : PosObsSpace M μ) :
    inner ℂ (embedPosObs M μ x) (embedPosObs M μ y) =
      reflectionForm M μ x.toPosObs y.toPosObs := by
  change inner ℂ (↑(SeparationQuotient.mk x) : ReflectionHilbert M μ)
    (↑(SeparationQuotient.mk y) : ReflectionHilbert M μ) = _
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

/-! ### Osterwalder–Schrader shift contraction and transfer operator `T : ℋ →L[ℂ] ℋ` -/

/-- Action of `transferOp` on embedded local observables: `T [F] = [τ F]`. -/
theorem transferOp_embed (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (x : PosObsSpace M μ) :
    transferOp M μ (embedPosObs M μ x) =
      embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs)) := by
  unfold transferOp embedPosObs
  change ((shiftQuotCLM M μ).extend
      (UniformSpace.Completion.toComplL (S := ℂ) :
        SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ))
    (UniformSpace.Completion.toComplL (S := ℂ) (SeparationQuotient.mk x)) = _
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)]
  rfl

/-! ### Unitary `EffectiveGroup M.G` representation and closed symmetry subspaces (§5.2–5.3) -/

/-- Action of `geffOp` on embedded local observables: `U_q [F] = [q · F]`. -/
theorem geffOp_embed (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) (x : PosObsSpace M μ) :
    geffOp M μ hInv q (embedPosObs M μ x) =
      embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)) := by
  unfold geffOp embedPosObs
  change ((geffQuotCLM M μ hInv q).extend
      (UniformSpace.Completion.toComplL (S := ℂ) :
        SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ))
    (UniformSpace.Completion.toComplL (S := ℂ) (SeparationQuotient.mk x)) = _
  rw [ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _)]
  rfl

end PCMMassGap
