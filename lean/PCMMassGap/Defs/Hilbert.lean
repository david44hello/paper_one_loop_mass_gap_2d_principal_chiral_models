-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import PCMMassGap.Defs.Core

/-!
# Reflection-Positive Hilbert Space, Transfer Operator, and Symmetry Sectors (§5.2–5.3)

Concrete Osterwalder–Schrader construction of:
- `PosObs M`: bounded measurable local observables supported in `{x ∈ ℤ² | x₁ ≥ 0}`;
- `RPState M β`: translation-invariant, reflection-invariant, site- and bond-reflection-positive
  DLR Gibbs probability measures on `LatticeConfig M.G`;
- `ReflectionHilbert M μ`: actual complex Hilbert space constructed via
  `PreInnerProductSpace.Core` → `SeparationQuotient` → `UniformSpace.Completion`;
- `transferOp M μ`: actual self-adjoint positive contraction `ℋ →L[ℂ] ℋ` descended from the
  one-step time shift `τ`;
- `geffOp M μ hInv`: actual unitary representation of `EffectiveGroup M.G` on `ℋ`,
  defining `H_inv`, `H_charged = H_invᗮ`, `H_left_inv`, `H_left_charged = H_left_invᗮ`,
  and the closed isotypic subspaces `H_sector π`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators ComplexConjugate
open MeasureTheory

/-! ### Bounded measurable local observables on nonnegative times `{x₁ ≥ 0}` -/

/-- A bounded measurable local observable supported in the nonnegative time half-plane
`{x ∈ ℤ² | 0 ≤ x.1}`. -/
structure PosObs (M : PCMGroupRep) where
  toFun : LocalObs M.G
  meas : Measurable toFun
  supp : ∃ A : Finset LatticeSite, (∀ x ∈ A, 0 ≤ x.1) ∧ SupportedOn A toFun
  bdd : ∃ C : ℝ, 0 ≤ C ∧ BoundedObs C toFun

theorem PosObs.ext {M : PCMGroupRep} {F G : PosObs M} (h : F.toFun = G.toFun) : F = G := by
  cases F; cases G; simp only [PosObs.mk.injEq]; exact h

instance PosObs.instZero (M : PCMGroupRep) : Zero (PosObs M) where
  zero :=
    { toFun := fun _ => 0
      meas := measurable_const
      supp := ⟨∅, fun _ hx => (Finset.notMem_empty _ hx).elim, fun _ _ _ => rfl⟩
      bdd := ⟨0, le_refl 0, fun _ => by simp⟩ }

instance PosObs.instAdd (M : PCMGroupRep) : Add (PosObs M) where
  add F G :=
    { toFun := fun ω => F.toFun ω + G.toFun ω
      meas := F.meas.add G.meas
      supp := by
        rcases F.supp with ⟨A, hA, hFA⟩
        rcases G.supp with ⟨B, hB, hGB⟩
        classical
        refine ⟨A ∪ B, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with hxA | hxB
          · exact hA x hxA
          · exact hB x hxB
        · intro ω₁ ω₂ h
          dsimp only
          rw [hFA ω₁ ω₂ (fun x hx => h x (Finset.mem_union_left B hx)),
              hGB ω₁ ω₂ (fun x hx => h x (Finset.mem_union_right A hx))]
      bdd := by
        rcases F.bdd with ⟨CF, hCF, hFb⟩
        rcases G.bdd with ⟨CG, hCG, hGb⟩
        refine ⟨CF + CG, add_nonneg hCF hCG, fun ω => ?_⟩
        exact le_trans (norm_add_le _ _) (add_le_add (hFb ω) (hGb ω)) }

instance PosObs.instNeg (M : PCMGroupRep) : Neg (PosObs M) where
  neg F :=
    { toFun := fun ω => -F.toFun ω
      meas := F.meas.neg
      supp := by
        rcases F.supp with ⟨A, hA, hFA⟩
        exact ⟨A, hA, fun ω₁ ω₂ h => congrArg Neg.neg (hFA ω₁ ω₂ h)⟩
      bdd := by
        rcases F.bdd with ⟨CF, hCF, hFb⟩
        exact ⟨CF, hCF, fun ω => by simpa [norm_neg] using hFb ω⟩ }

instance PosObs.instSub (M : PCMGroupRep) : Sub (PosObs M) where
  sub F G := F + (-G)

instance PosObs.instSMul (M : PCMGroupRep) : SMul ℂ (PosObs M) where
  smul c F :=
    { toFun := fun ω => c * F.toFun ω
      meas := measurable_const.mul F.meas
      supp := by
        rcases F.supp with ⟨A, hA, hFA⟩
        exact ⟨A, hA, fun ω₁ ω₂ h => congrArg (c * ·) (hFA ω₁ ω₂ h)⟩
      bdd := by
        rcases F.bdd with ⟨CF, hCF, hFb⟩
        refine ⟨‖c‖ * CF, mul_nonneg (norm_nonneg c) hCF, fun ω => ?_⟩
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hFb ω) (norm_nonneg c) }

instance PosObs.instAddCommGroup (M : PCMGroupRep) : AddCommGroup (PosObs M) where
  add_assoc F G H := PosObs.ext (funext fun ω => add_assoc (F.toFun ω) (G.toFun ω) (H.toFun ω))
  zero_add F := PosObs.ext (funext fun ω => zero_add (F.toFun ω))
  add_zero F := PosObs.ext (funext fun ω => add_zero (F.toFun ω))
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel F := PosObs.ext (funext fun ω => neg_add_cancel (F.toFun ω))
  add_comm F G := PosObs.ext (funext fun ω => add_comm (F.toFun ω) (G.toFun ω))
  sub_eq_add_neg _ _ := rfl

instance PosObs.instModule (M : PCMGroupRep) : Module ℂ (PosObs M) where
  one_smul F := PosObs.ext (funext fun ω => one_mul (F.toFun ω))
  mul_smul a b F := PosObs.ext (funext fun ω => mul_assoc a b (F.toFun ω))
  smul_zero a := PosObs.ext (funext fun _ => mul_zero a)
  smul_add a F G := PosObs.ext (funext fun ω => mul_add a (F.toFun ω) (G.toFun ω))
  add_smul a b F := PosObs.ext (funext fun ω => add_mul a b (F.toFun ω))
  zero_smul F := PosObs.ext (funext fun ω => zero_mul (F.toFun ω))

/-- Measurability of `siteReflect` on `LatticeConfig M.G`. -/
theorem measurable_siteReflect (M : PCMGroupRep) :
    Measurable (siteReflect (G := M.G)) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (-x.1, x.2)

/-- Measurability of `shiftLattice dx dy` on `LatticeConfig M.G`. -/
theorem measurable_shiftLattice (M : PCMGroupRep) (dx dy : ℤ) :
    Measurable (shiftLattice (G := M.G) dx dy) :=
  measurable_pi_iff.mpr fun x => measurable_pi_apply (x.1 + dx, x.2 + dy)

/-- Measurability of `effectiveAct q` on `M.G`. -/
theorem measurable_effectiveAct (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    Measurable (effectiveAct q) := by
  induction q using QuotientGroup.induction_on with
  | H p =>
    change Measurable (fun u : M.G => p.1 * u * p.2⁻¹)
    exact ((continuous_const.mul continuous_id).mul continuous_const).measurable

/-- Measurability of `effectiveActConfig q` on `LatticeConfig M.G`. -/
theorem measurable_effectiveActConfig (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    Measurable (effectiveActConfig q) :=
  measurable_pi_iff.mpr fun x => (measurable_effectiveAct M q).comp (measurable_pi_apply x)

/-- One-step forward time shift `τ : PosObs M →ₗ[ℂ] PosObs M`, `(τ F)(ω) = F(shiftLattice 1 0 ω)`. -/
def shiftPosObs (M : PCMGroupRep) : PosObs M →ₗ[ℂ] PosObs M where
  toFun F :=
    { toFun := fun ω => F.toFun (shiftLattice 1 0 ω)
      meas := F.meas.comp (measurable_shiftLattice M 1 0)
      supp := by
        rcases F.supp with ⟨A, hA, hFA⟩
        classical
        refine ⟨A.image (fun x => (x.1 + 1, x.2)), ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          have hx0 := hA x hx
          dsimp only at hx0 ⊢
          omega
        · intro ω₁ ω₂ h
          apply hFA
          intro x hx
          change ω₁ (x.1 + 1, x.2 + 0) = ω₂ (x.1 + 1, x.2 + 0)
          rw [add_zero]
          exact h (x.1 + 1, x.2) (Finset.mem_image_of_mem _ hx)
      bdd := by
        rcases F.bdd with ⟨C, hC, hFb⟩
        exact ⟨C, hC, fun ω => hFb (shiftLattice 1 0 ω)⟩ }
  map_add' _ _ := PosObs.ext rfl
  map_smul' _ _ := PosObs.ext rfl

/-- Pullback action `(q · F)(ω) = F(effectiveActConfig q⁻¹ ω)` of `EffectiveGroup M.G` on `PosObs M`. -/
def geffActPosObs (M : PCMGroupRep) (q : EffectiveGroup M.G) : PosObs M →ₗ[ℂ] PosObs M where
  toFun F :=
    { toFun := fun ω => F.toFun (effectiveActConfig q⁻¹ ω)
      meas := F.meas.comp (measurable_effectiveActConfig M q⁻¹)
      supp := by
        rcases F.supp with ⟨A, hA, hFA⟩
        refine ⟨A, hA, fun ω₁ ω₂ h => ?_⟩
        apply hFA
        intro x hx
        simp [effectiveActConfig, h x hx]
      bdd := by
        rcases F.bdd with ⟨C, hC, hFb⟩
        exact ⟨C, hC, fun ω => hFb (effectiveActConfig q⁻¹ ω)⟩ }
  map_add' _ _ := PosObs.ext rfl
  map_smul' _ _ := PosObs.ext rfl

/-! ### Reflection-positive translation-invariant Gibbs states -/

/-- A translation-invariant, site-reflection-invariant, site- and bond-reflection-positive
infinite-volume DLR Gibbs state at inverse temperature `β ≥ 0` (`§1`, `§5.2`). -/
structure RPState (M : PCMGroupRep) (β : ℝ) where
  hβ : 0 ≤ β
  measure : Measure (LatticeConfig M.G)
  gibbs : IsGibbsState M hβ measure
  transInv : IsTranslationInvariant M measure
  siteReflectInv : Measure.map siteReflect measure = measure
  siteRP : ∀ F : PosObs M,
    0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * F.toFun ω ∂measure).re
  bondRP : ∀ F : PosObs M,
    0 ≤ (∫ ω, star (F.toFun (siteReflect ω)) * (shiftPosObs M F).toFun ω ∂measure).re

instance RPState.isProb (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    IsProbabilityMeasure μ.measure :=
  μ.gibbs.isProb

/-! ### Reflection sesquilinear form and `PreInnerProductSpace.Core` -/

/-- Wrapper equipping `PosObs M` with the reflection pre-inner product of a specific state `μ`. -/
def PosObsSpace (M : PCMGroupRep) {β : ℝ} (_μ : RPState M β) : Type := PosObs M

/-- Coercion from `PosObsSpace M μ` to `PosObs M`. -/
def PosObsSpace.toPosObs {M : PCMGroupRep} {β : ℝ} {μ : RPState M β}
    (x : PosObsSpace M μ) : PosObs M := x

/-- Coercion from `PosObs M` to `PosObsSpace M μ`. -/
def PosObsSpace.ofPosObs {M : PCMGroupRep} {β : ℝ} {μ : RPState M β}
    (F : PosObs M) : PosObsSpace M μ := F

instance PosObsSpace.instAddCommGroup (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    AddCommGroup (PosObsSpace M μ) :=
  inferInstanceAs (AddCommGroup (PosObs M))

instance PosObsSpace.instModule (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    Module ℂ (PosObsSpace M μ) :=
  inferInstanceAs (Module ℂ (PosObs M))

/-- Reflection form `B_μ(F, G) = ∫ conj(F(θ ω)) * G(ω) dμ` on `PosObs M`. -/
noncomputable def reflectionForm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) : ℂ :=
  ∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure

theorem posObs_integrable_prod {M : PCMGroupRep} {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) :
    Integrable (fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω) μ.measure := by
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  rcases G.bdd with ⟨CG, hCG, hGb⟩
  have hmeas : Measurable (fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω) :=
    (continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul G.meas
  refine (integrable_const (CF * CG)).mono' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hCF

theorem siteReflect_involutive {G : Type} (ω : LatticeConfig G) :
    siteReflect (siteReflect ω) = ω := by
  funext x
  simp [siteReflect]

/-- Conjugate symmetry `B_μ(G, F) = conj(B_μ(F, G))` from site-reflection invariance of `μ`. -/
theorem reflectionForm_conj_symm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) :
    reflectionForm M μ G F = starRingEnd ℂ (reflectionForm M μ F G) := by
  unfold reflectionForm
  have hconj : starRingEnd ℂ (∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure) =
      ∫ ω, star (G.toFun ω) * F.toFun (siteReflect ω) ∂μ.measure := by
    have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap
      (posObs_integrable_prod μ F G)
    change Complex.conjCLE.toContinuousLinearMap
      (∫ ω, star (F.toFun (siteReflect ω)) * G.toFun ω ∂μ.measure) = _
    rw [← hcomm]
    congr 1; funext ω
    change starRingEnd ℂ (star (F.toFun (siteReflect ω)) * G.toFun ω) = _
    rw [map_mul]
    simp [mul_comm]
  rw [hconj]
  have hmap := μ.siteReflectInv
  have hmeas : Measurable (fun ω => star (G.toFun (siteReflect ω)) * F.toFun ω) :=
    (continuous_star.measurable.comp (G.meas.comp (measurable_siteReflect M))).mul F.meas
  have hEq : ∫ ω, star (G.toFun (siteReflect ω)) * F.toFun ω ∂μ.measure =
      ∫ ω, star (G.toFun (siteReflect ω)) * F.toFun ω ∂(Measure.map siteReflect μ.measure) := by
    rw [hmap]
  rw [hEq, integral_map (measurable_siteReflect M).aemeasurable hmeas.aestronglyMeasurable]
  congr 1; funext ω
  rw [siteReflect_involutive]

/-- `B_μ(F, F)` has zero imaginary part. -/
theorem reflectionForm_self_im (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (F : PosObs M) :
    (reflectionForm M μ F F).im = 0 := by
  have h := reflectionForm_conj_symm M μ F F
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- `PreInnerProductSpace.Core ℂ` on `PosObsSpace M μ` defined by `reflectionForm`. -/
@[instance_reducible]
noncomputable def reflectionCore (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    PreInnerProductSpace.Core ℂ (PosObsSpace M μ) where
  inner x y := reflectionForm M μ x.toPosObs y.toPosObs
  conj_inner_symm x y := (reflectionForm_conj_symm M μ y.toPosObs x.toPosObs).symm
  re_inner_nonneg x := μ.siteRP x.toPosObs
  add_left x y z := by
    change reflectionForm M μ (x.toPosObs + y.toPosObs) z.toPosObs =
      reflectionForm M μ x.toPosObs z.toPosObs + reflectionForm M μ y.toPosObs z.toPosObs
    unfold reflectionForm
    have hfun : (fun ω => star ((x.toPosObs + y.toPosObs).toFun (siteReflect ω)) * z.toPosObs.toFun ω) =
        fun ω => star (x.toPosObs.toFun (siteReflect ω)) * z.toPosObs.toFun ω +
                 star (y.toPosObs.toFun (siteReflect ω)) * z.toPosObs.toFun ω := by
      funext ω
      change star (x.toPosObs.toFun (siteReflect ω) + y.toPosObs.toFun (siteReflect ω)) *
        z.toPosObs.toFun ω = _
      rw [star_add, add_mul]
    rw [hfun, integral_add (posObs_integrable_prod μ x.toPosObs z.toPosObs)
      (posObs_integrable_prod μ y.toPosObs z.toPosObs)]
  smul_left x y r := by
    change reflectionForm M μ (r • x.toPosObs) y.toPosObs =
      starRingEnd ℂ r * reflectionForm M μ x.toPosObs y.toPosObs
    unfold reflectionForm
    have hfun : (fun ω => star ((r • x.toPosObs).toFun (siteReflect ω)) * y.toPosObs.toFun ω) =
        fun ω => starRingEnd ℂ r * (star (x.toPosObs.toFun (siteReflect ω)) * y.toPosObs.toFun ω) := by
      funext ω
      change star (r * x.toPosObs.toFun (siteReflect ω)) * y.toPosObs.toFun ω = _
      rw [star_mul', mul_assoc]; rfl
    rw [hfun, integral_const_mul]

noncomputable instance PosObsSpace.instSeminormedAddCommGroup (M : PCMGroupRep) {β : ℝ}
    (μ : RPState M β) : SeminormedAddCommGroup (PosObsSpace M μ) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (PosObsSpace M μ) _ _ _ (reflectionCore M μ)

noncomputable instance PosObsSpace.instInnerProductSpace (M : PCMGroupRep) {β : ℝ}
    (μ : RPState M β) : InnerProductSpace ℂ (PosObsSpace M μ) :=
  InnerProductSpace.ofCore (reflectionCore M μ)

theorem posObsSpace_norm_sq (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (x : PosObsSpace M μ) :
    ‖x‖ ^ 2 = (reflectionForm M μ x.toPosObs x.toPosObs).re := by
  have h : inner ℂ x x = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x
  have hre := congrArg Complex.re h
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre.symm

/-- Concrete Osterwalder–Schrader reflection Hilbert space `ℋ(μ)` constructed via
`PreInnerProductSpace.Core` → `SeparationQuotient` → `UniformSpace.Completion` (§5.2). -/
abbrev ReflectionHilbert (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :=
  UniformSpace.Completion (SeparationQuotient (PosObsSpace M μ))

/-- Canonical isometric embedding `PosObsSpace M μ →L[ℂ] ReflectionHilbert M μ` (`F ↦ [F]`). -/
noncomputable def embedPosObs (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    PosObsSpace M μ →L[ℂ] ReflectionHilbert M μ :=
  let mkCLM : PosObsSpace M μ →L[ℂ] SeparationQuotient (PosObsSpace M μ) :=
    { toFun := SeparationQuotient.mk
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := SeparationQuotient.continuous_mk }
  (UniformSpace.Completion.toComplL (S := ℂ)).comp mkCLM

theorem embedPosObs_inner (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (x y : PosObsSpace M μ) :
    inner ℂ (embedPosObs M μ x) (embedPosObs M μ y) =
      reflectionForm M μ x.toPosObs y.toPosObs := by
  change inner ℂ (↑(SeparationQuotient.mk x) : ReflectionHilbert M μ)
    (↑(SeparationQuotient.mk y) : ReflectionHilbert M μ) = _
  rw [UniformSpace.Completion.inner_coe, SeparationQuotient.inner_mk_mk]
  rfl

theorem embedPosObs_norm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) (x : PosObsSpace M μ) :
    ‖embedPosObs M μ x‖ = ‖x‖ := by
  change ‖(↑(SeparationQuotient.mk x) : ReflectionHilbert M μ)‖ = ‖x‖
  rw [UniformSpace.Completion.norm_coe, SeparationQuotient.norm_mk]

/-! ### Osterwalder–Schrader shift contraction and transfer operator `T : ℋ →L[ℂ] ℋ` -/

/-- Symmetry of the time shift `τ` under the reflection form: `B_μ(τ F, G) = B_μ(F, τ G)`. -/
theorem reflectionForm_shift_symm (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F G : PosObs M) :
    reflectionForm M μ (shiftPosObs M F) G = reflectionForm M μ F (shiftPosObs M G) := by
  unfold reflectionForm
  have hmeas : Measurable (fun ω => star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω) :=
    (continuous_star.measurable.comp ((shiftPosObs M F).meas.comp (measurable_siteReflect M))).mul G.meas
  have hEq : ∫ ω, star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω ∂μ.measure =
      ∫ ω, star ((shiftPosObs M F).toFun (siteReflect ω)) * G.toFun ω
        ∂(Measure.map (shiftLattice 1 0) μ.measure) := by
    rw [μ.transInv 1 0]
  rw [hEq, integral_map (measurable_shiftLattice M 1 0).aemeasurable hmeas.aestronglyMeasurable]
  congr 1; funext η
  have hshift : shiftLattice 1 0 (siteReflect (shiftLattice 1 0 η)) = siteReflect η := by
    funext x
    simp only [shiftLattice, siteReflect]
    have hcoord : -(x.1 + 1) + 1 = -x.1 := by omega
    rw [hcoord, add_zero, add_zero]
  change star (F.toFun (shiftLattice 1 0 (siteReflect (shiftLattice 1 0 η)))) *
      G.toFun (shiftLattice 1 0 η) = _
  rw [hshift]
  rfl

/-- Iterates of `τ` stay uniformly bounded in the reflection form by `‖F‖_∞²`. -/
theorem reflectionForm_shift_bdd (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F : PosObs M) :
    ∃ C : ℝ, ∀ k : ℕ,
      (reflectionForm M μ ((shiftPosObs M)^[k] F) ((shiftPosObs M)^[k] F)).re ≤ C := by
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  refine ⟨CF ^ 2, fun k => ?_⟩
  have hiter_bdd : ∀ n : ℕ, BoundedObs CF ((shiftPosObs M)^[n] F).toFun := by
    intro n
    induction n with
    | zero => exact hFb
    | succ n ih =>
      intro ω
      rw [Function.iterate_succ_apply']
      exact ih (shiftLattice 1 0 ω)
  have hle : ‖reflectionForm M μ ((shiftPosObs M)^[k] F) ((shiftPosObs M)^[k] F)‖ ≤ CF ^ 2 := by
    unfold reflectionForm
    calc ‖∫ ω, star (((shiftPosObs M)^[k] F).toFun (siteReflect ω)) *
            ((shiftPosObs M)^[k] F).toFun ω ∂μ.measure‖
        ≤ ∫ ω, ‖star (((shiftPosObs M)^[k] F).toFun (siteReflect ω)) *
            ((shiftPosObs M)^[k] F).toFun ω‖ ∂μ.measure := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, CF ^ 2 ∂μ.measure := by
          apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _)
          refine Filter.Eventually.of_forall fun ω => ?_
          dsimp only
          rw [norm_mul, norm_star, sq]
          exact mul_le_mul (hiter_bdd k _) (hiter_bdd k _) (norm_nonneg _) hCF
      _ = CF ^ 2 := by simp
  exact le_trans (Complex.re_le_norm _) hle

/-- Osterwalder–Schrader contraction on `PosObsSpace M μ`: `‖τ x‖ ≤ ‖x‖` (§5.2). -/
theorem shiftPosObs_contraction (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (x : PosObsSpace M μ) :
    ‖(PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs) : PosObsSpace M μ)‖ ≤ ‖x‖ := by
  let τ : PosObsSpace M μ →ₗ[ℂ] PosObsSpace M μ := shiftPosObs M
  have hτ_symm : ∀ y z : PosObsSpace M μ, inner ℂ (τ y) z = inner ℂ y (τ z) :=
    fun y z => reflectionForm_shift_symm M μ y.toPosObs z.toPosObs
  set a : ℕ → ℝ := fun k => ‖τ^[k] x‖ ^ 2
  have ha0 : ∀ k, 0 ≤ a k := fun k => sq_nonneg _
  have hac : ∀ k, a (k + 1) ^ 2 ≤ a k * a (k + 2) := by
    intro k
    set y := τ^[k] x
    have hy1 : τ^[k + 1] x = τ y := Function.iterate_succ_apply' τ k x
    have hy2 : τ^[k + 2] x = τ (τ y) := by
      rw [Function.iterate_succ_apply', hy1]
    change (‖τ^[k + 1] x‖ ^ 2) ^ 2 ≤ ‖τ^[k] x‖ ^ 2 * ‖τ^[k + 2] x‖ ^ 2
    rw [hy1, hy2]
    have hinner : (‖τ y‖ : ℂ) ^ 2 = inner ℂ y (τ (τ y)) := by
      rw [← hτ_symm y (τ y)]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (τ y)).symm
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (τ (τ y))
    have hnorm_eq : ‖inner ℂ y (τ (τ y))‖ = ‖τ y‖ ^ 2 := by
      rw [← hinner, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq] at hcs
    nlinarith [norm_nonneg y, norm_nonneg (τ y), norm_nonneg (τ (τ y))]
  rcases reflectionForm_shift_bdd M μ x.toPosObs with ⟨C, hC⟩
  have hbdd : ∀ k, a k ≤ C := by
    intro k
    have hk_eq : (τ^[k] x).toPosObs = (shiftPosObs M)^[k] x.toPosObs := by
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        change shiftPosObs M (τ^[n] x).toPosObs = _
        rw [ih]
    change ‖τ^[k] x‖ ^ 2 ≤ C
    rw [posObsSpace_norm_sq, hk_eq]
    exact hC k
  have hle_sq : a 1 ≤ a 0 := by
    by_cases h0 : a 0 = 0
    · have h1 := hac 0
      rw [h0, zero_mul] at h1
      nlinarith [ha0 1]
    · have ha0_pos : 0 < a 0 := lt_of_le_of_ne (ha0 0) (Ne.symm h0)
      by_contra hgt
      push Not at hgt
      have hmono : ∀ n : ℕ, 0 < a n ∧ a 1 * a n ≤ a 0 * a (n + 1) := by
        intro n
        induction n with
        | zero => exact ⟨ha0_pos, by linarith⟩
        | succ m ih =>
          have ham1 : 0 < a (m + 1) := by nlinarith [ih.1, ih.2]
          refine ⟨ham1, ?_⟩
          have hstep := hac m
          have hmul : a 1 * a m * a (m + 1) ≤ a 0 * a m * a (m + 2) := by
            calc a 1 * a m * a (m + 1) = (a 1 * a m) * a (m + 1) := by ring
              _ ≤ (a 0 * a (m + 1)) * a (m + 1) :=
                  mul_le_mul_of_nonneg_right ih.2 (le_of_lt ham1)
              _ = a 0 * a (m + 1) ^ 2 := by ring
              _ ≤ a 0 * (a m * a (m + 2)) :=
                  mul_le_mul_of_nonneg_left hstep (le_of_lt ha0_pos)
              _ = a 0 * a m * a (m + 2) := by ring
          nlinarith [ih.1]
      have hpow : ∀ k : ℕ, a 0 * (a 1 / a 0) ^ k ≤ a k := by
        intro k
        induction k with
        | zero => simp
        | succ n ih =>
          rw [pow_succ]
          have h1 : a 0 * ((a 1 / a 0) ^ n * (a 1 / a 0)) =
              (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) := by ring
          rw [h1]
          have h2 : (a 0 * (a 1 / a 0) ^ n) * (a 1 / a 0) ≤ a n * (a 1 / a 0) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
          have h3 : a n * (a 1 / a 0) ≤ a (n + 1) := by
            rw [mul_div_assoc', div_le_iff₀ ha0_pos]
            linarith [(hmono n).2]
          exact le_trans h2 h3
      set d : ℝ := a 1 / a 0 - 1
      have hd_pos : 0 < d := by
        dsimp only [d]
        have : 1 < a 1 / a 0 := (one_lt_div ha0_pos).mpr hgt
        linarith
      set k : ℕ := Nat.ceil (max 0 C / (a 0 * d)) + 1
      have hbern : 1 + (k : ℝ) * d ≤ (1 + d) ^ k :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ d) k
      have h1d : 1 + d = a 1 / a 0 := by dsimp only [d]; ring
      rw [h1d] at hbern
      have hk_gt : max 0 C / (a 0 * d) < (k : ℝ) := by
        dsimp only [k]
        have := Nat.le_ceil (max 0 C / (a 0 * d))
        push_cast; linarith
      have hmul_gt : max 0 C < (k : ℝ) * (a 0 * d) :=
        (div_lt_iff₀ (mul_pos ha0_pos hd_pos)).mp hk_gt
      have hC_le : C ≤ max 0 C := le_max_right _ _
      have h3 : a 0 * (1 + (k : ℝ) * d) ≤ a 0 * (a 1 / a 0) ^ k :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt ha0_pos)
      have h4 := hpow k
      have h5 := hbdd k
      nlinarith
  change ‖τ x‖ ≤ ‖x‖
  have ha1 : a 1 = ‖τ x‖ ^ 2 := rfl
  have ha0' : a 0 = ‖x‖ ^ 2 := rfl
  nlinarith [norm_nonneg (τ x), norm_nonneg x]

private theorem norm_sub_zero_of_inseparable {M : PCMGroupRep} {β : ℝ} {μ : RPState M β}
    {x y : PosObsSpace M μ} (hxy : Inseparable x y) : ‖x - y‖ = 0 := by
  have hmk : SeparationQuotient.mk x = SeparationQuotient.mk y :=
    SeparationQuotient.mk_eq_mk.mpr hxy
  have hdiff : SeparationQuotient.mk (x - y) = 0 := by
    change SeparationQuotient.mk x - SeparationQuotient.mk y = 0
    rw [hmk, sub_self]
  have h0 : ‖SeparationQuotient.mk (x - y)‖ = 0 := by rw [hdiff, norm_zero]
  rw [← SeparationQuotient.norm_mk (x - y)]
  exact h0

noncomputable def shiftQuotMap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    SeparationQuotient (PosObsSpace M μ) → ReflectionHilbert M μ :=
  SeparationQuotient.lift
    (fun x : PosObsSpace M μ => embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs)))
    (by
      intro x y hxy
      have hnorm0 : ‖x - y‖ = 0 := norm_sub_zero_of_inseparable hxy
      have hsub : ‖(PosObsSpace.ofPosObs (shiftPosObs M (x - y).toPosObs) : PosObsSpace M μ)‖ = 0 :=
        le_antisymm (hnorm0 ▸ shiftPosObs_contraction M μ (x - y)) (norm_nonneg _)
      have hdiff_embed :
          embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs)) -
          embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M y.toPosObs)) = 0 := by
        rw [← map_sub]
        have hnorm_e : ‖embedPosObs M μ
            (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs) -
             PosObsSpace.ofPosObs (shiftPosObs M y.toPosObs))‖ = 0 := by
          rw [embedPosObs_norm]
          have hEq : (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs) -
              PosObsSpace.ofPosObs (shiftPosObs M y.toPosObs) : PosObsSpace M μ) =
              PosObsSpace.ofPosObs (shiftPosObs M (x - y).toPosObs) :=
            (map_sub (shiftPosObs M) x.toPosObs y.toPosObs).symm
          rw [hEq, hsub]
        exact norm_eq_zero.mp hnorm_e
      exact sub_eq_zero.mp hdiff_embed)

/-- Continuous linear shift on `SeparationQuotient (PosObsSpace M μ)` of norm `≤ 1`. -/
noncomputable def shiftQuotCLM (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ :=
  LinearMap.mkContinuous
    { toFun := shiftQuotMap M μ
      map_add' := fun q₁ q₂ => by
        rcases SeparationQuotient.surjective_mk q₁ with ⟨x, rfl⟩
        rcases SeparationQuotient.surjective_mk q₂ with ⟨y, rfl⟩
        change embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M (x + y).toPosObs)) =
          embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs)) +
          embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M y.toPosObs))
        rw [← map_add]
        exact congrArg (embedPosObs M μ) (map_add (shiftPosObs M) x.toPosObs y.toPosObs)
      map_smul' := fun c q => by
        rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
        change embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M (c • x).toPosObs)) =
          c • embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs))
        rw [← map_smul]
        exact congrArg (embedPosObs M μ) (map_smul (shiftPosObs M) c x.toPosObs) }
    1
    (fun q => by
      rcases SeparationQuotient.surjective_mk q with ⟨x, rfl⟩
      rw [one_mul]
      change ‖embedPosObs M μ (PosObsSpace.ofPosObs (shiftPosObs M x.toPosObs))‖ ≤
        ‖SeparationQuotient.mk x‖
      rw [embedPosObs_norm, SeparationQuotient.norm_mk]
      exact shiftPosObs_contraction M μ x)

/-- Concrete one-step time transfer operator `T : ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ`
obtained by extending the Osterwalder–Schrader contraction from `PosObs M` to its Hilbert-space
completion (§5.2). -/
noncomputable def transferOp (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ :=
  (shiftQuotCLM M μ).extend
    (UniformSpace.Completion.toComplL (S := ℂ) :
      SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ)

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

/-- Under `IsGeffInvariant M μ`, `geffActPosObs M q` preserves `reflectionForm`. -/
theorem reflectionForm_geff_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) (F G : PosObs M) :
    reflectionForm M μ (geffActPosObs M q F) (geffActPosObs M q G) =
      reflectionForm M μ F G := by
  unfold reflectionForm
  rcases F.supp with ⟨AF, _, hFAF⟩
  rcases G.supp with ⟨AG, _, hGAG⟩
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  rcases G.bdd with ⟨CG, hCG, hGb⟩
  classical
  let H : LocalObs M.G := fun ω => star (F.toFun (siteReflect ω)) * G.toFun ω
  have hH_meas : Measurable H :=
    (continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul G.meas
  have hH_supp : SupportedOn (AF.image (fun x => (-x.1, x.2)) ∪ AG) H := by
    intro ω₁ ω₂ h
    dsimp only [H]
    have h1 : F.toFun (siteReflect ω₁) = F.toFun (siteReflect ω₂) := by
      apply hFAF
      intro x hx
      exact h (-x.1, x.2) (Finset.mem_union_left AG (Finset.mem_image_of_mem _ hx))
    have h2 : G.toFun ω₁ = G.toFun ω₂ := by
      apply hGAG
      intro x hx
      exact h x (Finset.mem_union_right _ hx)
    rw [h1, h2]
  have hH_bdd : BoundedObs (CF * CG) H := fun ω => by
    dsimp only [H]
    rw [norm_mul, norm_star]
    exact mul_le_mul (hFb _) (hGb _) (norm_nonneg _) hCF
  have hcomm : ∀ ω, siteReflect (effectiveActConfig q⁻¹ ω) =
      effectiveActConfig q⁻¹ (siteReflect ω) := fun _ => rfl
  have hfun : (fun ω => star ((geffActPosObs M q F).toFun (siteReflect ω)) *
      (geffActPosObs M q G).toFun ω) = fun ω => H (effectiveActConfig q⁻¹ ω) := by
    funext ω
    dsimp only [H, geffActPosObs, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← hcomm ω]
  rw [hfun]
  exact hInv q⁻¹ _ H (CF * CG) hH_meas hH_supp hH_bdd

noncomputable def geffQuotMap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    SeparationQuotient (PosObsSpace M μ) → ReflectionHilbert M μ :=
  SeparationQuotient.lift
    (fun x : PosObsSpace M μ => embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)))
    (by
      intro x y hxy
      have hnorm0 : ‖x - y‖ = 0 := norm_sub_zero_of_inseparable hxy
      have hnorm_act :
          ‖(PosObsSpace.ofPosObs (geffActPosObs M q (x - y).toPosObs) : PosObsSpace M μ)‖ = ‖x - y‖ := by
        have h1 := posObsSpace_norm_sq M μ (PosObsSpace.ofPosObs (geffActPosObs M q (x - y).toPosObs))
        have h2 := posObsSpace_norm_sq M μ (x - y)
        have hinv_re : (reflectionForm M μ (geffActPosObs M q (x - y).toPosObs)
            (geffActPosObs M q (x - y).toPosObs)).re =
            (reflectionForm M μ (x - y).toPosObs (x - y).toPosObs).re :=
          congrArg Complex.re (reflectionForm_geff_inv M μ hInv q _ _)
        change ‖PosObsSpace.ofPosObs (geffActPosObs M q (x - y).toPosObs)‖ ^ 2 =
            (reflectionForm M μ (geffActPosObs M q (x - y).toPosObs)
              (geffActPosObs M q (x - y).toPosObs)).re at h1
        nlinarith [hinv_re, norm_nonneg (PosObsSpace.ofPosObs (geffActPosObs M q (x - y).toPosObs) : PosObsSpace M μ),
          norm_nonneg (x - y)]
      have hdiff_embed :
          embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)) -
          embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q y.toPosObs)) = 0 := by
        rw [← map_sub]
        have hne : ‖embedPosObs M μ
            (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs) -
             PosObsSpace.ofPosObs (geffActPosObs M q y.toPosObs))‖ = 0 := by
          rw [embedPosObs_norm]
          have hsub : (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs) -
              PosObsSpace.ofPosObs (geffActPosObs M q y.toPosObs) : PosObsSpace M μ) =
              PosObsSpace.ofPosObs (geffActPosObs M q (x - y).toPosObs) :=
            (map_sub (geffActPosObs M q) x.toPosObs y.toPosObs).symm
          rw [hsub, hnorm_act, hnorm0]
        exact norm_eq_zero.mp hne
      exact sub_eq_zero.mp hdiff_embed)

/-- Continuous linear map of `q ∈ G_eff` on `SeparationQuotient (PosObsSpace M μ)`. -/
noncomputable def geffQuotCLM (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ :=
  LinearMap.mkContinuous
    { toFun := geffQuotMap M μ hInv q
      map_add' := fun s₁ s₂ => by
        rcases SeparationQuotient.surjective_mk s₁ with ⟨x, rfl⟩
        rcases SeparationQuotient.surjective_mk s₂ with ⟨y, rfl⟩
        change embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q (x + y).toPosObs)) =
          embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)) +
          embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q y.toPosObs))
        rw [← map_add]
        exact congrArg (embedPosObs M μ) (map_add (geffActPosObs M q) x.toPosObs y.toPosObs)
      map_smul' := fun c s => by
        rcases SeparationQuotient.surjective_mk s with ⟨x, rfl⟩
        change embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q (c • x).toPosObs)) =
          c • embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs))
        rw [← map_smul]
        exact congrArg (embedPosObs M μ) (map_smul (geffActPosObs M q) c x.toPosObs) }
    1
    (fun s => by
      rcases SeparationQuotient.surjective_mk s with ⟨x, rfl⟩
      rw [one_mul]
      change ‖embedPosObs M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs))‖ ≤
        ‖SeparationQuotient.mk x‖
      rw [embedPosObs_norm, SeparationQuotient.norm_mk]
      have h1 := posObsSpace_norm_sq M μ (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs))
      have h2 := posObsSpace_norm_sq M μ x
      have hinv_re : (reflectionForm M μ (geffActPosObs M q x.toPosObs)
          (geffActPosObs M q x.toPosObs)).re =
          (reflectionForm M μ x.toPosObs x.toPosObs).re :=
        congrArg Complex.re (reflectionForm_geff_inv M μ hInv q _ _)
      change ‖PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs)‖ ^ 2 =
          (reflectionForm M μ (geffActPosObs M q x.toPosObs)
            (geffActPosObs M q x.toPosObs)).re at h1
      nlinarith [hinv_re, norm_nonneg (PosObsSpace.ofPosObs (geffActPosObs M q x.toPosObs) : PosObsSpace M μ),
        norm_nonneg x])

/-- Concrete `EffectiveGroup M.G` unitary operator `U_q : ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ`
for any `G_eff`-invariant reflection-positive state `μ` (§5.2). -/
noncomputable def geffOp (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G) :
    ReflectionHilbert M μ →L[ℂ] ReflectionHilbert M μ :=
  (geffQuotCLM M μ hInv q).extend
    (UniformSpace.Completion.toComplL (S := ℂ) :
      SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ)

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

/-- Concrete closed subspace `ℋ_1` of `G_eff`-invariant vectors in `ReflectionHilbert M μ`. -/
noncomputable def H_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) where
  carrier := {v | ∀ q : EffectiveGroup M.G, geffOp M μ hInv q v = v}
  add_mem' := fun ha hb q => by rw [map_add, ha q, hb q]
  zero_mem' := fun q => map_zero _
  smul_mem' := fun c _ hx q => by rw [map_smul, hx q]

/-- Concrete orthogonal complement `ℋ_1^⊥` of `G_eff`-invariant vectors (§1, Theorem 1.1(b),(e)). -/
noncomputable def H_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) :=
  (H_inv M μ hInv)ᗮ

/-- Concrete closed subspace `ℋ_left` of left-`G`-invariant vectors in `ReflectionHilbert M μ`. -/
noncomputable def H_left_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) where
  carrier := {v | ∀ g : M.G, geffOp M μ hInv (QuotientGroup.mk (g, 1)) v = v}
  add_mem' := fun ha hb g => by rw [map_add, ha g, hb g]
  zero_mem' := fun g => map_zero _
  smul_mem' := fun c _ hx g => by rw [map_smul, hx g]

/-- Concrete orthogonal complement `ℋ_left^⊥` of left-invariant vectors (§1, Theorem 1.1(e)). -/
noncomputable def H_left_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) : Submodule ℂ (ReflectionHilbert M μ) :=
  (H_left_inv M μ hInv)ᗮ

/-- Concrete closed isotypic subspace `ℋ_π` of type `π : EffectiveIrrep M` in
`ReflectionHilbert M μ`, defined as the closure of the span of images of all `G_eff`-intertwiners
`Φ : π.V →ₗ[ℂ] ReflectionHilbert M μ` (§1, Theorem 1.1(c),(d)). -/
noncomputable def H_sector (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (π : EffectiveIrrep M) :
    Submodule ℂ (ReflectionHilbert M μ) :=
  (Submodule.span ℂ
    {w : ReflectionHilbert M μ |
      ∃ (Φ : π.V →ₗ[ℂ] ReflectionHilbert M μ) (v : π.V),
        (∀ q u, Φ (π.rep q u) = geffOp M μ hInv q (Φ u)) ∧ Φ v = w}).topologicalClosure

/-- Spectral gap `m_π` on `H_sector` (uses classical `dite` on `IsGeffInvariant`, whose `else`
branch is unreachable for `β > 0` by `thm_1_1_a_invariance`, given `ScreeningExternalInputs M`). -/
noncomputable def sectorGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (π : EffectiveIrrep M) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then
    spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π))
  else 0

/-- Spectral gap `m_charged` on `H_charged = H_invᗮ`. -/
noncomputable def chargedGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then
    spectralGap (restrictedOpNorm (transferOp M μ) (H_charged M μ hInv))
  else 0

/-- Spectral gap `m_left` on `H_left_charged = H_left_invᗮ`. -/
noncomputable def leftChargedGap (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) : ℝ :=
  open Classical in
  if hInv : IsGeffInvariant M μ.measure then
    spectralGap (restrictedOpNorm (transferOp M μ) (H_left_charged M μ hInv))
  else 0

end PCMMassGap
