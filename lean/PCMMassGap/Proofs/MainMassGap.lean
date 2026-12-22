-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.Hilbert
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.Casimir
public import PCMMassGap.Proofs.PhysicalFoundations
public import PCMMassGap.Proofs.TorusDrift
public import PCMMassGap.Proofs.TerminalEntropy
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2–5.3 Proofs: Theorem 1.1(a)–(e) and `SU(N)` Specialization

Complete proofs of the six main theorems (`thm_1_1_a_invariance` through
`thm_1_1_suN_defining`) on concrete DLR Gibbs states `RPState M β`, concrete
`ReflectionHilbert M μ`, concrete `transferOp M μ`, concrete `EffectiveGroup M.G`
unitary operators `geffOp M μ hInv`, and concrete closed symmetry subspaces
`H_charged`, `H_left_charged`, `H_sector π`.
-/

public section

namespace PCMMassGap.Proofs

open scoped BigOperators ENNReal NNReal Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory

/-! ### Part 1: Compact Haar unimodularity & `EffectiveGroup` Hilbert-space utilities -/

private lemma haarProb_map_mul_left (M : PCMGroupRep) (a : M.G) :
    Measure.map (a * ·) M.haarProb = M.haarProb :=
  MeasureTheory.map_mul_left_eq_self M.haarProb a

private lemma haarProb_map_mul_right (M : PCMGroupRep) (a : M.G) :
    Measure.map (· * a) M.haarProb = M.haarProb := by
  have hm_r : Measurable (fun g : M.G => g * a) := (continuous_id.mul continuous_const).measurable
  set ν : Measure M.G := Measure.map (· * a) M.haarProb
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hm_r MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hν_left : Measure.IsMulLeftInvariant ν := by
    refine ⟨fun x => ?_⟩
    have hm_l : Measurable (fun g : M.G => x * g) := (continuous_const.mul continuous_id).measurable
    have hcomp : (fun g : M.G => x * g) ∘ (fun g => g * a) = (fun g => g * a) ∘ (fun g => x * g) := by
      funext g; simp [mul_assoc]
    change Measure.map (fun g => x * g) (Measure.map (fun g => g * a) M.haarProb) = _
    rw [Measure.map_map hm_l hm_r, hcomp, ← Measure.map_map hm_r hm_l, haarProb_map_mul_left M x]
  have hhaar : M.haarProb.IsHaarMeasure := by
    unfold PCMGroupRep.haarProb; infer_instance
  have hsmul := Measure.isMulLeftInvariant_eq_smul ν M.haarProb
  have huniv := congrArg (fun m : Measure M.G => m Set.univ) hsmul
  simp only [measure_univ, Measure.smul_apply] at huniv
  have hc1 : ν.haarScalarFactor M.haarProb = 1 := by
    have h1 : (ν.haarScalarFactor M.haarProb : ENNReal) = 1 := by
      simpa [NNReal.smul_def, smul_eq_mul, mul_one] using huniv.symm
    exact_mod_cast h1
  rw [hc1, one_smul] at hsmul
  exact hsmul

private lemma continuous_integrable_prob {α E : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E]
    (ν : Measure α) (hν : IsProbabilityMeasure ν)
    {f : α → E} (hf : Continuous f) : Integrable f ν := by
  have : IsProbabilityMeasure ν := hν
  rcases (isCompact_range (continuous_norm.comp hf)).bddAbove with ⟨C, hC⟩
  exact (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC ⟨x, rfl⟩)

private lemma finset_prod_norm_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (hf : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ∏ i ∈ s, ‖f i‖ ≤ C ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons, pow_succ']
    exact mul_le_mul (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi => hf i (Finset.mem_cons_of_mem hi)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _) hC

private lemma continuous_interaction (M : PCMGroupRep) :
    Continuous (fun p : M.G × M.G => M.interaction p.1 p.2) := by
  have heq : (fun p : M.G × M.G => M.interaction p.1 p.2) =
      fun p => ∑ a : Fin M.repDim, ∑ b : Fin M.repDim,
        ((M.ρ p.1 a b).re * (M.ρ p.2 a b).re + (M.ρ p.1 a b).im * (M.ρ p.2 a b).im) := by
    funext p
    unfold PCMGroupRep.interaction frobInner
    rw [Matrix.trace, Complex.re_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (((M.ρ p.1)ᴴ * M.ρ p.2) b b).re = _
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [heq]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  have h1 : Continuous (fun p : M.G × M.G => M.ρ p.1 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (M.ρ_continuous.comp continuous_fst))
  have h2 : Continuous (fun p : M.G × M.G => M.ρ p.2 a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp (M.ρ_continuous.comp continuous_snd))
  exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_re.comp h2)).add
    ((Complex.continuous_im.comp h1).mul (Complex.continuous_im.comp h2))

private lemma continuous_uncurry_comp {α β γ δ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] [TopologicalSpace δ]
    {φ : β → γ → δ} (hφ : Continuous (fun p : β × γ => φ p.1 p.2))
    {f : α → β} {g : α → γ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => φ (f a) (g a)) :=
  hφ.comp (hf.prodMk hg)

private lemma continuous_interaction_comp {α : Type*} [TopologicalSpace α] (M : PCMGroupRep)
    {f g : α → M.G} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => M.interaction (f a) (g a)) :=
  continuous_uncurry_comp (φ := M.interaction) (continuous_interaction M) hf hg

private lemma embedPosObs_norm_le_of_bdd (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (F : PosObs M) (C : ℝ) (hC : 0 ≤ C) (hF : BoundedObs C F.toFun) :
    ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ ≤ C := by
  have : IsProbabilityMeasure μ.measure := μ.gibbs.isProb
  rw [embedPosObs_norm]
  have hsq : ‖(PosObsSpace.ofPosObs F : PosObsSpace M μ)‖ ^ 2 ≤ C ^ 2 := by
    rw [posObsSpace_norm_sq]
    refine le_trans (Complex.re_le_norm _) ?_
    unfold reflectionForm
    calc ‖∫ ω, star (F.toFun (siteReflect ω)) * F.toFun ω ∂μ.measure‖
        ≤ ∫ ω, ‖star (F.toFun (siteReflect ω)) * F.toFun ω‖ ∂μ.measure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, C ^ 2 ∂μ.measure :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun ω => by
              dsimp only; rw [norm_mul, norm_star, sq]
              exact mul_le_mul (hF _) (hF _) (norm_nonneg _) hC)
      _ = C ^ 2 := by simp
  nlinarith [norm_nonneg (PosObsSpace.ofPosObs F : PosObsSpace M μ)]

private lemma integral_haar_mul_left (M : PCMGroupRep) (a : M.G) (f : M.G → ℂ) (hf : Measurable f) :
    ∫ g, f (a * g) ∂M.haarProb = ∫ g, f g ∂M.haarProb := by
  have hm : Measurable (fun g : M.G => a * g) := (continuous_const.mul continuous_id).measurable
  have h := integral_map (μ := M.haarProb) hm.aemeasurable hf.aestronglyMeasurable
  rw [haarProb_map_mul_left M a] at h
  exact h.symm

private lemma integral_haar_mul_right (M : PCMGroupRep) (a : M.G) (f : M.G → ℂ) (hf : Measurable f) :
    ∫ g, f (g * a) ∂M.haarProb = ∫ g, f g ∂M.haarProb := by
  have hm : Measurable (fun g : M.G => g * a) := (continuous_id.mul continuous_const).measurable
  have h := integral_map (μ := M.haarProb) hm.aemeasurable hf.aestronglyMeasurable
  rw [haarProb_map_mul_right M a] at h
  exact h.symm

private lemma measurable_eval_lattice (M : PCMGroupRep) (x : LatticeSite) :
    Measurable (fun ω : LatticeConfig M.G => ω x) :=
  measurable_pi_apply x

private lemma measurable_shiftLeftConfig_prod (M : PCMGroupRep) :
    Measurable (fun p : M.G × LatticeConfig M.G => shiftLeftConfig p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x => ?_
  exact continuous_mul.measurable.comp
    (measurable_fst.prodMk ((measurable_eval_lattice M x).comp measurable_snd))

private lemma measurable_shiftRightConfig_prod (M : PCMGroupRep) :
    Measurable (fun p : M.G × LatticeConfig M.G => shiftRightConfig p.1 p.2) := by
  refine measurable_pi_iff.mpr fun x => ?_
  exact continuous_mul.measurable.comp
    (((measurable_eval_lattice M x).comp measurable_snd).prodMk
      (continuous_inv.measurable.comp measurable_fst))

private lemma measurable_shiftLeftConfig_fixed (M : PCMGroupRep) (a : M.G) :
    Measurable (shiftLeftConfig a : LatticeConfig M.G → LatticeConfig M.G) :=
  (measurable_shiftLeftConfig_prod M).comp (measurable_const.prodMk measurable_id)

private lemma measurable_shiftRightConfig_fixed (M : PCMGroupRep) (b : M.G) :
    Measurable (shiftRightConfig b : LatticeConfig M.G → LatticeConfig M.G) :=
  (measurable_shiftRightConfig_prod M).comp (measurable_const.prodMk measurable_id)

private lemma embedPosObs_denseRange (M : PCMGroupRep) {β : ℝ} (μ : RPState M β) :
    DenseRange (embedPosObs M μ) := by
  have h1 : DenseRange (UniformSpace.Completion.toComplL (S := ℂ) :
      SeparationQuotient (PosObsSpace M μ) →L[ℂ] ReflectionHilbert M μ) :=
    UniformSpace.Completion.denseRange_coe
  have h2 : Function.Surjective (SeparationQuotient.mk : PosObsSpace M μ →
      SeparationQuotient (PosObsSpace M μ)) :=
    SeparationQuotient.surjective_mk
  exact h1.comp h2.denseRange (UniformSpace.Completion.toComplL (S := ℂ)).continuous

private lemma geffOp_inner (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G)
    (x y : ReflectionHilbert M μ) :
    inner ℂ (geffOp M μ hInv q x) (geffOp M μ hInv q y) = inner ℂ x y := by
  have hdense := embedPosObs_denseRange M μ
  have hstep1 : ∀ x₀ : PosObsSpace M μ, ∀ z : ReflectionHilbert M μ,
      inner ℂ (geffOp M μ hInv q (embedPosObs M μ x₀)) (geffOp M μ hInv q z) =
      inner ℂ (embedPosObs M μ x₀) z := by
    intro x₀ z
    let L₁ : ReflectionHilbert M μ →L[ℂ] ℂ :=
      (innerSL ℂ (geffOp M μ hInv q (embedPosObs M μ x₀))).comp (geffOp M μ hInv q)
    let L₂ : ReflectionHilbert M μ →L[ℂ] ℂ := innerSL ℂ (embedPosObs M μ x₀)
    have heq : (L₁ : ReflectionHilbert M μ → ℂ) = L₂ := by
      refine hdense.equalizer L₁.continuous L₂.continuous ?_
      funext y₀
      change inner ℂ (geffOp M μ hInv q (embedPosObs M μ x₀)) (geffOp M μ hInv q (embedPosObs M μ y₀)) =
        inner ℂ (embedPosObs M μ x₀) (embedPosObs M μ y₀)
      rw [geffOp_embed, geffOp_embed, embedPosObs_inner, embedPosObs_inner]
      exact reflectionForm_geff_inv M μ hInv q x₀.toPosObs y₀.toPosObs
    exact congrFun heq z
  have hstep2 : ∀ z : ReflectionHilbert M μ,
      inner ℂ (geffOp M μ hInv q z) (geffOp M μ hInv q y) = inner ℂ z y := by
    intro z
    let L₁ : ReflectionHilbert M μ →L[ℂ] ℂ :=
      (innerSL ℂ (geffOp M μ hInv q y)).comp (geffOp M μ hInv q)
    let L₂ : ReflectionHilbert M μ →L[ℂ] ℂ := innerSL ℂ y
    have heq : (L₁ : ReflectionHilbert M μ → ℂ) = L₂ := by
      refine hdense.equalizer L₁.continuous L₂.continuous ?_
      funext x₀
      change inner ℂ (geffOp M μ hInv q y) (geffOp M μ hInv q (embedPosObs M μ x₀)) =
        inner ℂ y (embedPosObs M μ x₀)
      have hl : inner ℂ (geffOp M μ hInv q y) (geffOp M μ hInv q (embedPosObs M μ x₀)) =
          starRingEnd ℂ (inner ℂ (geffOp M μ hInv q (embedPosObs M μ x₀)) (geffOp M μ hInv q y)) := by
        convert (inner_conj_symm (𝕜 := ℂ) (geffOp M μ hInv q y) (geffOp M μ hInv q (embedPosObs M μ x₀))).symm
      have hr : inner ℂ y (embedPosObs M μ x₀) =
          starRingEnd ℂ (inner ℂ (embedPosObs M μ x₀) y) := by
        convert (inner_conj_symm (𝕜 := ℂ) y (embedPosObs M μ x₀)).symm
      rw [hl, hr, hstep1 x₀ y]
    have hval := congrFun heq z
    change inner ℂ (geffOp M μ hInv q y) (geffOp M μ hInv q z) = inner ℂ y z at hval
    have hl : inner ℂ (geffOp M μ hInv q z) (geffOp M μ hInv q y) =
        starRingEnd ℂ (inner ℂ (geffOp M μ hInv q y) (geffOp M μ hInv q z)) := by
      convert (inner_conj_symm (𝕜 := ℂ) (geffOp M μ hInv q z) (geffOp M μ hInv q y)).symm
    have hr : inner ℂ z y = starRingEnd ℂ (inner ℂ y z) := by
      convert (inner_conj_symm (𝕜 := ℂ) z y).symm
    rw [hl, hr, hval]
  exact hstep2 x

private lemma effectiveAct_one {G : Type*} [Group G] (u : G) :
    effectiveAct (1 : EffectiveGroup G) u = u := by
  change leftRightAct (1 : G × G) u = u
  simp [leftRightAct]

private lemma effectiveAct_mul {G : Type*} [Group G] (q₁ q₂ : EffectiveGroup G) (u : G) :
    effectiveAct (q₁ * q₂) u = effectiveAct q₁ (effectiveAct q₂ u) := by
  induction q₁ using QuotientGroup.induction_on with
  | H p₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H p₂ =>
      change leftRightAct (p₁ * p₂) u = leftRightAct p₁ (leftRightAct p₂ u)
      simp [leftRightAct, mul_assoc]

private lemma geffOp_one (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (x : ReflectionHilbert M μ) :
    geffOp M μ hInv 1 x = x := by
  have heq : (geffOp M μ hInv 1 : ReflectionHilbert M μ → ReflectionHilbert M μ) = id := by
    refine (embedPosObs_denseRange M μ).equalizer (geffOp M μ hInv 1).continuous continuous_id ?_
    funext x₀
    dsimp only [Function.comp_apply, id_eq]
    rw [geffOp_embed]
    congr 1
    apply PosObs.ext
    funext ω
    change x₀.toPosObs.toFun (effectiveActConfig (1 : EffectiveGroup M.G)⁻¹ ω) = x₀.toPosObs.toFun ω
    congr 1; funext s
    simp [effectiveActConfig, effectiveAct_one]
  exact congrFun heq x

private lemma geffOp_mul (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q₁ q₂ : EffectiveGroup M.G)
    (x : ReflectionHilbert M μ) :
    geffOp M μ hInv (q₁ * q₂) x = geffOp M μ hInv q₁ (geffOp M μ hInv q₂ x) := by
  have heq : (geffOp M μ hInv (q₁ * q₂) : ReflectionHilbert M μ → ReflectionHilbert M μ) =
      (geffOp M μ hInv q₁) ∘ (geffOp M μ hInv q₂) := by
    refine (embedPosObs_denseRange M μ).equalizer (geffOp M μ hInv (q₁ * q₂)).continuous
      ((geffOp M μ hInv q₁).continuous.comp (geffOp M μ hInv q₂).continuous) ?_
    funext x₀
    dsimp only [Function.comp_apply]
    rw [geffOp_embed, geffOp_embed, geffOp_embed]
    congr 1
    apply PosObs.ext
    funext ω
    change x₀.toPosObs.toFun (effectiveActConfig (q₁ * q₂)⁻¹ ω) =
      x₀.toPosObs.toFun (effectiveActConfig q₂⁻¹ (effectiveActConfig q₁⁻¹ ω))
    congr 1; funext s
    simp only [effectiveActConfig, mul_inv_rev, effectiveAct_mul]
  exact congrFun heq x

private lemma geffOp_adj (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G)
    (x y : ReflectionHilbert M μ) :
    inner ℂ x (geffOp M μ hInv q y) = inner ℂ (geffOp M μ hInv q⁻¹ x) y := by
  have h1 := geffOp_inner M μ hInv q (geffOp M μ hInv q⁻¹ x) y
  rw [← geffOp_mul, mul_inv_cancel, geffOp_one] at h1
  exact h1

private lemma transferOp_comm_geffOp (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (q : EffectiveGroup M.G)
    (x : ReflectionHilbert M μ) :
    transferOp M μ (geffOp M μ hInv q x) = geffOp M μ hInv q (transferOp M μ x) := by
  have heq : ((transferOp M μ) ∘ (geffOp M μ hInv q) : ReflectionHilbert M μ → ReflectionHilbert M μ) =
      (geffOp M μ hInv q) ∘ (transferOp M μ) := by
    refine (embedPosObs_denseRange M μ).equalizer
      ((transferOp M μ).continuous.comp (geffOp M μ hInv q).continuous)
      ((geffOp M μ hInv q).continuous.comp (transferOp M μ).continuous) ?_
    funext x₀
    dsimp only [Function.comp_apply]
    rw [geffOp_embed, transferOp_embed, transferOp_embed, geffOp_embed]
    congr 1
  exact congrFun heq x

private lemma transferOp_pow_embed (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (n : ℕ) (x : PosObsSpace M μ) :
    ((transferOp M μ) ^ n) (embedPosObs M μ x) =
      embedPosObs M μ (PosObsSpace.ofPosObs ((shiftPosObs M)^[n] x.toPosObs)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change (transferOp M μ) (((transferOp M μ) ^ k) (embedPosObs M μ x)) = _
    rw [ih, transferOp_embed, Function.iterate_succ_apply']
    rfl

private lemma transferOp_maps_H_sector (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (π : EffectiveIrrep M)
    {v : ReflectionHilbert M μ} (hv : v ∈ H_sector M μ hInv π) :
    transferOp M μ v ∈ H_sector M μ hInv π := by
  unfold H_sector at hv ⊢
  set S : Set (ReflectionHilbert M μ) :=
    {w | ∃ (Φ : π.V →ₗ[ℂ] ReflectionHilbert M μ) (u : π.V),
      (∀ q z, Φ (π.rep q z) = geffOp M μ hInv q (Φ z)) ∧ Φ u = w}
  have hmaps_span : ∀ x ∈ Submodule.span ℂ S, transferOp M μ x ∈ Submodule.span ℂ S := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro w ⟨Φ, u, hint, rfl⟩
      refine Submodule.subset_span ⟨(transferOp M μ).toLinearMap.comp Φ, u, ?_, rfl⟩
      intro q z
      dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [hint q z, transferOp_comm_geffOp]
    · simp
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hpre : (Submodule.span ℂ S).topologicalClosure.carrier ⊆
      (transferOp M μ) ⁻¹' (Submodule.span ℂ S).topologicalClosure.carrier := by
    have hsub : (Submodule.span ℂ S : Set (ReflectionHilbert M μ)) ⊆
        (transferOp M μ) ⁻¹' (Submodule.span ℂ S).topologicalClosure.carrier := by
      intro x hx
      exact Submodule.le_topologicalClosure _ (hmaps_span x hx)
    have hclosed : IsClosed ((transferOp M μ) ⁻¹' (Submodule.span ℂ S).topologicalClosure.carrier) :=
      (Submodule.span ℂ S).isClosed_topologicalClosure.preimage (transferOp M μ).continuous
    exact closure_minimal hsub hclosed
  exact hpre hv

private lemma restrictedOpNorm_apply_le {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (T : ℋ →L[ℂ] ℋ) (K : Submodule ℂ ℋ) {v : ℋ} (hv : v ∈ K) :
    ‖T v‖ ≤ restrictedOpNorm T K * ‖v‖ :=
  (T.comp K.subtypeL).le_opNorm ⟨v, hv⟩

private lemma transferOp_pow_norm_le_H_sector (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (π : EffectiveIrrep M)
    (n : ℕ) {v : ReflectionHilbert M μ} (hv : v ∈ H_sector M μ hInv π) :
    ‖((transferOp M μ) ^ n) v‖ ≤
      (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) ^ n * ‖v‖ := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hkv : ((transferOp M μ) ^ k) v ∈ H_sector M μ hInv π := by
      clear ih
      induction k with
      | zero => simpa using hv
      | succ j ihj =>
        rw [pow_succ']
        change transferOp M μ (((transferOp M μ) ^ j) v) ∈ H_sector M μ hInv π
        exact transferOp_maps_H_sector M μ hInv π ihj
    rw [pow_succ', pow_succ']
    change ‖transferOp M μ (((transferOp M μ) ^ k) v)‖ ≤ _
    have hstep : ‖transferOp M μ (((transferOp M μ) ^ k) v)‖ ≤
        restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) *
          ‖((transferOp M μ) ^ k) v‖ :=
      restrictedOpNorm_apply_le (transferOp M μ) (H_sector M μ hInv π) hkv
    have hr_nn : 0 ≤ restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) := by
      unfold restrictedOpNorm
      exact ContinuousLinearMap.opNorm_nonneg _
    calc ‖transferOp M μ (((transferOp M μ) ^ k) v)‖
        ≤ restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) *
            ‖((transferOp M μ) ^ k) v‖ := hstep
      _ ≤ restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) *
            ((restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) ^ k * ‖v‖) :=
          mul_le_mul_of_nonneg_left ih hr_nn
      _ = restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) *
            (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) ^ k * ‖v‖ := by ring

private lemma restrictedOpNorm_mono {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (T : ℋ →L[ℂ] ℋ) {K₁ K₂ : Submodule ℂ ℋ} (hle : K₁ ≤ K₂) :
    restrictedOpNorm T K₁ ≤ restrictedOpNorm T K₂ := by
  unfold restrictedOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (T.comp K₂.subtypeL)) fun x => ?_
  have h := (T.comp K₂.subtypeL).le_opNorm ⟨x.1, hle x.2⟩
  simpa using h

/-! ### Part 2: Theorem 1.1(a) — `EffectiveGroup` invariance of every `RPState` -/

/-- Helper proving Theorem 1.1(a) from `cor_2_2_infinite_screening`'s zero-expectation clause. -/
public theorem thm_1_1_a_invariance_helper (M : PCMGroupRep)
    (hZeroExpect : ∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
      IsGibbsState M (le_of_lt hβ) μ →
      ∀ (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
        Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
        HasZeroLeftOrRightAvg M F →
        ∫ ω, F ω ∂μ = 0) :
    ∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure := by
  intro β hβ μ q A F normF hF_meas hF_supp hF_bdd
  have : IsProbabilityMeasure μ.measure := μ.gibbs.isProb
  set M_bd : ℝ := max 0 normF
  have hM_nn : 0 ≤ M_bd := le_max_left _ _
  have hF_bdd' : BoundedObs M_bd F := fun ω => le_trans (hF_bdd ω) (le_max_right _ _)
  -- Step 1: Left shift invariance ∫ F(L_a ω) dμ = ∫ F(ω) dμ
  have hLeft : ∀ (a : M.G) (G : LocalObs M.G),
      Measurable G → SupportedOn A G → BoundedObs M_bd G →
      ∫ ω, G (shiftLeftConfig a ω) ∂μ.measure = ∫ ω, G ω ∂μ.measure := by
    intro a G hG_meas hG_supp hG_bdd
    set D : LocalObs M.G := fun ω => G (shiftLeftConfig a ω) - G ω
    have hG_shift_meas : Measurable (fun ω => G (shiftLeftConfig a ω)) :=
      hG_meas.comp (measurable_shiftLeftConfig_fixed M a)
    have hD_meas : Measurable D := hG_shift_meas.sub hG_meas
    have hD_supp : SupportedOn A D := fun ω₁ ω₂ h => by
      dsimp only [D]
      rw [hG_supp (shiftLeftConfig a ω₁) (shiftLeftConfig a ω₂) (fun x hx => by simp [shiftLeftConfig, h x hx]),
          hG_supp ω₁ ω₂ h]
    have hD_bdd : BoundedObs (2 * M_bd) D := fun ω => by
      dsimp only [D]
      calc ‖G (shiftLeftConfig a ω) - G ω‖
          ≤ ‖G (shiftLeftConfig a ω)‖ + ‖G ω‖ := norm_sub_le _ _
        _ ≤ M_bd + M_bd := add_le_add (hG_bdd _) (hG_bdd _)
        _ = 2 * M_bd := by ring
    have hD_zero : HasZeroLeftAvg M D := by
      intro ω
      have hg_meas : Measurable (fun g : M.G => G (shiftLeftConfig g ω)) :=
        hG_meas.comp ((measurable_shiftLeftConfig_prod M).comp (measurable_id.prodMk measurable_const))
      have hg_int : Integrable (fun g : M.G => G (shiftLeftConfig g ω)) M.haarProb :=
        (integrable_const M_bd).mono' hg_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => hG_bdd _)
      have hga_eq : (fun g : M.G => G (shiftLeftConfig a (shiftLeftConfig g ω))) =
          fun g => G (shiftLeftConfig (a * g) ω) := by
        funext g; congr 1; funext x; simp [shiftLeftConfig, mul_assoc]
      have hga_int : Integrable (fun g : M.G => G (shiftLeftConfig a (shiftLeftConfig g ω))) M.haarProb := by
        rw [hga_eq]
        exact (integrable_const M_bd).mono'
          (hg_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => hG_bdd _)
      dsimp only [D]
      rw [integral_sub hga_int hg_int, hga_eq,
          integral_haar_mul_left M a (fun g => G (shiftLeftConfig g ω)) hg_meas, sub_self]
    have hD_int0 := hZeroExpect β hβ μ.measure μ.gibbs A D (2 * M_bd)
      hD_meas hD_supp hD_bdd (by positivity) (Or.inl hD_zero)
    have h1_int : Integrable (fun ω => G (shiftLeftConfig a ω)) μ.measure :=
      (integrable_const M_bd).mono' hG_shift_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hG_bdd _)
    have h2_int : Integrable G μ.measure :=
      (integrable_const M_bd).mono' hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hG_bdd _)
    dsimp only [D] at hD_int0
    rw [integral_sub h1_int h2_int] at hD_int0
    exact sub_eq_zero.mp hD_int0
  -- Step 2: Right shift invariance ∫ F(R_b ω) dμ = ∫ F(ω) dμ
  have hRight : ∀ (b : M.G) (G : LocalObs M.G),
      Measurable G → SupportedOn A G → BoundedObs M_bd G →
      ∫ ω, G (shiftRightConfig b ω) ∂μ.measure = ∫ ω, G ω ∂μ.measure := by
    intro b G hG_meas hG_supp hG_bdd
    set D : LocalObs M.G := fun ω => G (shiftRightConfig b ω) - G ω
    have hG_shift_meas : Measurable (fun ω => G (shiftRightConfig b ω)) :=
      hG_meas.comp (measurable_shiftRightConfig_fixed M b)
    have hD_meas : Measurable D := hG_shift_meas.sub hG_meas
    have hD_supp : SupportedOn A D := fun ω₁ ω₂ h => by
      dsimp only [D]
      rw [hG_supp (shiftRightConfig b ω₁) (shiftRightConfig b ω₂) (fun x hx => by simp [shiftRightConfig, h x hx]),
          hG_supp ω₁ ω₂ h]
    have hD_bdd : BoundedObs (2 * M_bd) D := fun ω => by
      dsimp only [D]
      calc ‖G (shiftRightConfig b ω) - G ω‖
          ≤ ‖G (shiftRightConfig b ω)‖ + ‖G ω‖ := norm_sub_le _ _
        _ ≤ M_bd + M_bd := add_le_add (hG_bdd _) (hG_bdd _)
        _ = 2 * M_bd := by ring
    have hD_zero : HasZeroRightAvg M D := by
      intro ω
      have hg_meas : Measurable (fun g : M.G => G (shiftRightConfig g ω)) :=
        hG_meas.comp ((measurable_shiftRightConfig_prod M).comp (measurable_id.prodMk measurable_const))
      have hg_int : Integrable (fun g : M.G => G (shiftRightConfig g ω)) M.haarProb :=
        (integrable_const M_bd).mono' hg_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => hG_bdd _)
      have hgb_eq : (fun g : M.G => G (shiftRightConfig b (shiftRightConfig g ω))) =
          fun g => G (shiftRightConfig (b * g) ω) := by
        funext g; congr 1; funext x; simp [shiftRightConfig, mul_assoc]
      have hgb_int : Integrable (fun g : M.G => G (shiftRightConfig b (shiftRightConfig g ω))) M.haarProb := by
        rw [hgb_eq]
        exact (integrable_const M_bd).mono'
          (hg_meas.comp (continuous_const.mul continuous_id).measurable).aestronglyMeasurable
          (Filter.Eventually.of_forall fun g => hG_bdd _)
      dsimp only [D]
      rw [integral_sub hgb_int hg_int, hgb_eq,
          integral_haar_mul_left M b (fun g => G (shiftRightConfig g ω)) hg_meas, sub_self]
    have hD_int0 := hZeroExpect β hβ μ.measure μ.gibbs A D (2 * M_bd)
      hD_meas hD_supp hD_bdd (by positivity) (Or.inr hD_zero)
    have h1_int : Integrable (fun ω => G (shiftRightConfig b ω)) μ.measure :=
      (integrable_const M_bd).mono' hG_shift_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hG_bdd _)
    have h2_int : Integrable G μ.measure :=
      (integrable_const M_bd).mono' hG_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => hG_bdd _)
    dsimp only [D] at hD_int0
    rw [integral_sub h1_int h2_int] at hD_int0
    exact sub_eq_zero.mp hD_int0
  -- Step 3: Combine via QuotientGroup.induction_on
  induction q using QuotientGroup.induction_on with
  | H p =>
    have hact : (fun ω => F (effectiveActConfig (QuotientGroup.mk p) ω)) =
        fun ω => F (shiftLeftConfig p.1 (shiftRightConfig p.2 ω)) := by
      funext ω; congr 1; funext x
      change p.1 * ω x * p.2⁻¹ = p.1 * (ω x * p.2⁻¹)
      rw [mul_assoc]
    rw [hact]
    have h1 := hLeft p.1 (fun ω => F (shiftRightConfig p.2 ω))
      (hF_meas.comp (measurable_shiftRightConfig_fixed M p.2))
      (fun ω₁ ω₂ h => hF_supp _ _ (fun x hx => by simp [shiftRightConfig, h x hx]))
      (fun ω => hF_bdd' _)
    have hcomp : (fun ω => F (shiftLeftConfig p.1 (shiftRightConfig p.2 ω))) =
        fun ω => F (shiftRightConfig p.2 (shiftLeftConfig p.1 ω)) := by
      funext ω; congr 1; funext x; simp [shiftLeftConfig, shiftRightConfig, mul_assoc]
    rw [hcomp, h1]
    exact hRight p.2 F hF_meas hF_supp hF_bdd'

/-! ### Part 3: Charged-sector screening norm bound & Theorem 1.1(b) -/

/-- Left Haar average `(G_L F)(ω) = ∫ g, F(L_g ω) dg` as a `PosObs M`. -/
private noncomputable def leftAvgPosObs (M : PCMGroupRep) (F : PosObs M) : PosObs M where
  toFun ω := ∫ g : M.G, F.toFun (shiftLeftConfig g ω) ∂M.haarProb
  meas := by
    have hm : Measurable (fun p : LatticeConfig M.G × M.G => F.toFun (shiftLeftConfig p.2 p.1)) :=
      F.meas.comp ((measurable_shiftLeftConfig_prod M).comp measurable_swap)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  supp := by
    rcases F.supp with ⟨A, hA, hFA⟩
    refine ⟨A, hA, fun ω₁ ω₂ h => ?_⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    exact hFA _ _ (fun x hx => by simp [shiftLeftConfig, h x hx])
  bdd := by
    rcases F.bdd with ⟨CF, hCF, hFb⟩
    refine ⟨CF, hCF, fun ω => ?_⟩
    calc ‖∫ g, F.toFun (shiftLeftConfig g ω) ∂M.haarProb‖
        ≤ ∫ g, ‖F.toFun (shiftLeftConfig g ω)‖ ∂M.haarProb := norm_integral_le_integral_norm _
      _ ≤ ∫ _g, CF ∂M.haarProb :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun g => hFb _)
      _ = CF := by simp

/-- Right Haar average `(G_R F)(ω) = ∫ h, F(R_h ω) dh` as a `PosObs M`. -/
private noncomputable def rightAvgPosObs (M : PCMGroupRep) (F : PosObs M) : PosObs M where
  toFun ω := ∫ h : M.G, F.toFun (shiftRightConfig h ω) ∂M.haarProb
  meas := by
    have hm : Measurable (fun p : LatticeConfig M.G × M.G => F.toFun (shiftRightConfig p.2 p.1)) :=
      F.meas.comp ((measurable_shiftRightConfig_prod M).comp measurable_swap)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  supp := by
    rcases F.supp with ⟨A, hA, hFA⟩
    refine ⟨A, hA, fun ω₁ ω₂ h => ?_⟩
    refine integral_congr_ae (Filter.Eventually.of_forall fun h' => ?_)
    exact hFA _ _ (fun x hx => by simp [shiftRightConfig, h x hx])
  bdd := by
    rcases F.bdd with ⟨CF, hCF, hFb⟩
    refine ⟨CF, hCF, fun ω => ?_⟩
    calc ‖∫ h, F.toFun (shiftRightConfig h ω) ∂M.haarProb‖
        ≤ ∫ h, ‖F.toFun (shiftRightConfig h ω)‖ ∂M.haarProb := norm_integral_le_integral_norm _
      _ ≤ ∫ _h, CF ∂M.haarProb :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun h => hFb _)
      _ = CF := by simp

/-- Double Haar average `avgGeffPosObs M F = rightAvgPosObs M (leftAvgPosObs M F)`. -/
private noncomputable def avgGeffPosObs (M : PCMGroupRep) (F : PosObs M) : PosObs M :=
  rightAvgPosObs M (leftAvgPosObs M F)

private lemma sub_leftAvgPosObs_zero (M : PCMGroupRep) (F : PosObs M) :
    HasZeroLeftAvg M (F - leftAvgPosObs M F).toFun := by
  intro ω
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  have h1_meas : Measurable (fun g : M.G => F.toFun (shiftLeftConfig g ω)) :=
    F.meas.comp ((measurable_shiftLeftConfig_prod M).comp (measurable_id.prodMk measurable_const))
  have h1_int : Integrable (fun g : M.G => F.toFun (shiftLeftConfig g ω)) M.haarProb :=
    (integrable_const CF).mono' h1_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => hFb _)
  have hconst : ∀ g : M.G, (leftAvgPosObs M F).toFun (shiftLeftConfig g ω) =
      (leftAvgPosObs M F).toFun ω := by
    intro g
    dsimp only [leftAvgPosObs]
    have hfun : (fun a : M.G => F.toFun (shiftLeftConfig a (shiftLeftConfig g ω))) =
        fun a => F.toFun (shiftLeftConfig (a * g) ω) := by
      funext a; congr 1; funext x; simp [shiftLeftConfig, mul_assoc]
    rw [hfun, integral_haar_mul_right M g (fun a => F.toFun (shiftLeftConfig a ω)) h1_meas]
  have hfun_sub : (fun g : M.G => (F - leftAvgPosObs M F).toFun (shiftLeftConfig g ω)) =
      fun g => F.toFun (shiftLeftConfig g ω) - (leftAvgPosObs M F).toFun ω := by
    funext g
    change F.toFun (shiftLeftConfig g ω) + -(leftAvgPosObs M F).toFun (shiftLeftConfig g ω) = _
    rw [hconst g, sub_eq_add_neg]
  rw [hfun_sub, integral_sub h1_int (integrable_const _)]
  simp [leftAvgPosObs]

private lemma sub_rightAvgPosObs_zero (M : PCMGroupRep) (F : PosObs M) :
    HasZeroRightAvg M (F - rightAvgPosObs M F).toFun := by
  intro ω
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  have h1_meas : Measurable (fun h : M.G => F.toFun (shiftRightConfig h ω)) :=
    F.meas.comp ((measurable_shiftRightConfig_prod M).comp (measurable_id.prodMk measurable_const))
  have h1_int : Integrable (fun h : M.G => F.toFun (shiftRightConfig h ω)) M.haarProb :=
    (integrable_const CF).mono' h1_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun h => hFb _)
  have hconst : ∀ h : M.G, (rightAvgPosObs M F).toFun (shiftRightConfig h ω) =
      (rightAvgPosObs M F).toFun ω := by
    intro h
    dsimp only [rightAvgPosObs]
    have hfun : (fun a : M.G => F.toFun (shiftRightConfig a (shiftRightConfig h ω))) =
        fun a => F.toFun (shiftRightConfig (a * h) ω) := by
      funext a; congr 1; funext x; simp [shiftRightConfig, mul_assoc]
    rw [hfun, integral_haar_mul_right M h (fun a => F.toFun (shiftRightConfig a ω)) h1_meas]
  have hfun_sub : (fun h : M.G => (F - rightAvgPosObs M F).toFun (shiftRightConfig h ω)) =
      fun h => F.toFun (shiftRightConfig h ω) - (rightAvgPosObs M F).toFun ω := by
    funext h
    change F.toFun (shiftRightConfig h ω) + -(rightAvgPosObs M F).toFun (shiftRightConfig h ω) = _
    rw [hconst h, sub_eq_add_neg]
  rw [hfun_sub, integral_sub h1_int (integrable_const _)]
  simp [rightAvgPosObs]

private lemma avgGeffPosObs_geff_inv (M : PCMGroupRep) (F : PosObs M)
    (q : EffectiveGroup M.G) :
    geffActPosObs M q (avgGeffPosObs M F) = avgGeffPosObs M F := by
  apply PosObs.ext
  funext ω
  induction q using QuotientGroup.induction_on with
  | H p =>
    change ∫ h, (∫ g, F.toFun (shiftLeftConfig g (shiftRightConfig h
        (effectiveActConfig (QuotientGroup.mk p)⁻¹ ω))) ∂M.haarProb) ∂M.haarProb =
      ∫ h, (∫ g, F.toFun (shiftLeftConfig g (shiftRightConfig h ω)) ∂M.haarProb) ∂M.haarProb
    have hinner : ∀ h : M.G,
        ∫ g, F.toFun (shiftLeftConfig g (shiftRightConfig h
          (effectiveActConfig (QuotientGroup.mk p)⁻¹ ω))) ∂M.haarProb =
        ∫ g, F.toFun (shiftLeftConfig g (shiftRightConfig (h * p.2⁻¹) ω)) ∂M.haarProb := by
      intro h
      have hfun : (fun g : M.G => F.toFun (shiftLeftConfig g (shiftRightConfig h
          (effectiveActConfig (QuotientGroup.mk p)⁻¹ ω)))) =
          fun g => F.toFun (shiftLeftConfig (g * p.1⁻¹) (shiftRightConfig (h * p.2⁻¹) ω)) := by
        funext g; congr 1; funext x
        change g * ((p.1⁻¹ * ω x * (p.2⁻¹)⁻¹) * h⁻¹) = (g * p.1⁻¹) * (ω x * (h * p.2⁻¹)⁻¹)
        simp [mul_assoc]
      rw [hfun]
      have hm : Measurable (fun g : M.G =>
          F.toFun (shiftLeftConfig g (shiftRightConfig (h * p.2⁻¹) ω))) :=
        F.meas.comp ((measurable_shiftLeftConfig_prod M).comp (measurable_id.prodMk measurable_const))
      exact integral_haar_mul_right M p.1⁻¹ _ hm
    simp_rw [hinner]
    have hm_out : Measurable (fun h : M.G =>
        ∫ g, F.toFun (shiftLeftConfig g (shiftRightConfig h ω)) ∂M.haarProb) := by
      have hm2 : Measurable (fun r : M.G × M.G =>
          F.toFun (shiftLeftConfig r.2 (shiftRightConfig r.1 ω))) :=
        F.meas.comp ((measurable_shiftLeftConfig_prod M).comp
          (measurable_snd.prodMk ((measurable_shiftRightConfig_prod M).comp
            (measurable_fst.prodMk measurable_const))))
      exact hm2.stronglyMeasurable.integral_prod_right'.measurable
    exact integral_haar_mul_right M p.2⁻¹ _ hm_out

private lemma avgGeffPosObs_mem_H_inv (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (F : PosObs M) :
    embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F)) ∈ H_inv M μ hInv := by
  intro q
  rw [geffOp_embed]
  exact congrArg (fun G => embedPosObs M μ (PosObsSpace.ofPosObs G))
    (avgGeffPosObs_geff_inv M F q)

private lemma sub_avgGeffPosObs_mem_H_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (F : PosObs M) :
    embedPosObs M μ (PosObsSpace.ofPosObs (F - avgGeffPosObs M F)) ∈ H_charged M μ hInv := by
  rw [H_charged, Submodule.mem_orthogonal]
  intro w hw
  have hzero : inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) =
      inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F)) := by
    -- Prove that for EVERY x : ReflectionHilbert M μ,
    -- inner ℂ x [avgGeff F] = ∫ h, ∫ g, inner ℂ x (geffOp (g, h)⁻¹ [F]) dg dh
    -- First on embedded G : PosObs M by Fubini, then for general w by density!
    have hFubini : ∀ G : PosObs M,
        inner ℂ (embedPosObs M μ (PosObsSpace.ofPosObs G))
          (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) =
        ∫ h, (∫ g, inner ℂ (embedPosObs M μ (PosObsSpace.ofPosObs G))
          (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
            (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb := by
      intro G
      rcases G.bdd with ⟨CG, hCG, hGb⟩
      rcases F.bdd with ⟨CF, hCF, hFb⟩
      rw [embedPosObs_inner]
      unfold reflectionForm
      -- Pull star (G (θ ω)) inside ∫ h and ∫ g
      have hpull : ∀ ω, star (G.toFun (siteReflect ω)) * (avgGeffPosObs M F).toFun ω =
          ∫ h, (∫ g, star (G.toFun (siteReflect ω)) *
            F.toFun (shiftLeftConfig g (shiftRightConfig h ω)) ∂M.haarProb) ∂M.haarProb := by
        intro ω
        dsimp only [avgGeffPosObs, rightAvgPosObs, leftAvgPosObs]
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        dsimp only
        rw [← integral_const_mul]
      change ∫ ω, star (G.toFun (siteReflect ω)) * (avgGeffPosObs M F).toFun ω ∂μ.measure = _
      simp_rw [hpull]
      -- Swap ∫ ω and ∫ h
      have hswap1 : Integrable (Function.uncurry fun (ω : LatticeConfig M.G) (h : M.G) =>
          ∫ g, star (G.toFun (siteReflect ω)) *
            F.toFun (shiftLeftConfig g (shiftRightConfig h ω)) ∂M.haarProb)
          (μ.measure.prod M.haarProb) := by
        have hm3 : Measurable (fun p : (LatticeConfig M.G × M.G) × M.G =>
            star (G.toFun (siteReflect p.1.1)) *
              F.toFun (shiftLeftConfig p.2 (shiftRightConfig p.1.2 p.1.1))) :=
          (continuous_star.measurable.comp
            (G.meas.comp ((measurable_siteReflect M).comp (measurable_fst.comp measurable_fst)))).mul
          (F.meas.comp ((measurable_shiftLeftConfig_prod M).comp
            (measurable_snd.prodMk ((measurable_shiftRightConfig_prod M).comp
              ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst))))))
        have hm2 := (hm3.stronglyMeasurable.integral_prod_right' (ν := M.haarProb)).measurable
        refine (integrable_const (CG * CF)).mono' hm2.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.uncurry]
        calc ‖∫ g, star (G.toFun (siteReflect p.1)) *
              F.toFun (shiftLeftConfig g (shiftRightConfig p.2 p.1)) ∂M.haarProb‖
            ≤ ∫ g, ‖star (G.toFun (siteReflect p.1)) *
              F.toFun (shiftLeftConfig g (shiftRightConfig p.2 p.1))‖ ∂M.haarProb :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _g, CG * CF ∂M.haarProb :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun g => by
                  dsimp only; rw [norm_mul, norm_star]
                  exact mul_le_mul (hGb _) (hFb _) (norm_nonneg _) hCG)
          _ = CG * CF := by simp
      rw [integral_integral_swap hswap1]
      congr 1; funext h
      -- Swap ∫ ω and ∫ g
      have hswap2 : Integrable (Function.uncurry fun (ω : LatticeConfig M.G) (g : M.G) =>
          star (G.toFun (siteReflect ω)) *
            F.toFun (shiftLeftConfig g (shiftRightConfig h ω)))
          (μ.measure.prod M.haarProb) := by
        have hm : Measurable (fun p : LatticeConfig M.G × M.G =>
            star (G.toFun (siteReflect p.1)) *
              F.toFun (shiftLeftConfig p.2 (shiftRightConfig h p.1))) :=
          (continuous_star.measurable.comp
            (G.meas.comp ((measurable_siteReflect M).comp measurable_fst))).mul
          (F.meas.comp ((measurable_shiftLeftConfig_prod M).comp
            (measurable_snd.prodMk ((measurable_shiftRightConfig_fixed M h).comp measurable_fst))))
        refine (integrable_const (CG * CF)).mono' hm.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_star]
        exact mul_le_mul (hGb _) (hFb _) (norm_nonneg _) hCG
      rw [integral_integral_swap hswap2]
      congr 1; funext g
      rw [geffOp_embed, embedPosObs_inner]
      unfold reflectionForm
      congr 1; funext ω
      congr 1
      change F.toFun (shiftLeftConfig g (shiftRightConfig h ω)) =
        F.toFun (effectiveActConfig ((QuotientGroup.mk (g, h))⁻¹)⁻¹ ω)
      rw [inv_inv]
      congr 1; funext x
      change g * (ω x * h⁻¹) = g * ω x * h⁻¹
      rw [mul_assoc]
    -- Now show ‖inner w [avgGeff F] - inner w [F]‖ < ε for every ε > 0 using density of embedPosObs
    suffices hdiff : ‖inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) -
        inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F))‖ = 0 by
      exact sub_eq_zero.mp (norm_eq_zero.mp hdiff)
    apply le_antisymm _ (norm_nonneg _)
    by_contra hpos
    push Not at hpos
    set δ := ‖inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) -
        inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F))‖
    set R := ‖embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))‖ +
        ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ + 1
    have hR_pos : 0 < R := by dsimp only [R]; positivity
    have hmem : w ∈ closure (Set.range (embedPosObs M μ)) := (embedPosObs_denseRange M μ) w
    rcases Metric.mem_closure_iff.mp hmem (δ / (2 * R)) (by positivity) with ⟨y, ⟨x₀, rfl⟩, hdist⟩
    set G := x₀.toPosObs
    have hinv_const : ∀ g h : M.G,
        inner ℂ w (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
          (embedPosObs M μ (PosObsSpace.ofPosObs F))) =
        inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F)) := by
      intro g h
      rw [geffOp_adj, inv_inv, hw]
    have havg_G := hFubini G
    have hconst_int : inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F)) =
        ∫ h, (∫ g, inner ℂ w (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
          (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb := by
      simp_rw [hinv_const]
      simp
    have hnorm_geff : ∀ q : EffectiveGroup M.G,
        ‖geffOp M μ hInv q (embedPosObs M μ (PosObsSpace.ofPosObs F))‖ =
        ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ := by
      intro q
      have hsq : ‖geffOp M μ hInv q (embedPosObs M μ (PosObsSpace.ofPosObs F))‖ ^ 2 =
          ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ ^ 2 := by
        have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (geffOp M μ hInv q (embedPosObs M μ (PosObsSpace.ofPosObs F)))
        have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
          (embedPosObs M μ (PosObsSpace.ofPosObs F))
        rw [geffOp_inner] at h1
        have hre := congrArg Complex.re (h1.symm.trans h2)
        simpa [← Complex.ofReal_pow] using hre
      nlinarith [norm_nonneg (geffOp M μ hInv q (embedPosObs M μ (PosObsSpace.ofPosObs F))),
        norm_nonneg (embedPosObs M μ (PosObsSpace.ofPosObs F))]
    have hmeas_inner_G : Measurable (fun p : M.G × M.G =>
        inner ℂ (embedPosObs M μ x₀)
          (geffOp M μ hInv (QuotientGroup.mk (p.2, p.1))⁻¹
            (embedPosObs M μ (PosObsSpace.ofPosObs F)))) := by
      have hfun : (fun p : M.G × M.G =>
          inner ℂ (embedPosObs M μ x₀)
            (geffOp M μ hInv (QuotientGroup.mk (p.2, p.1))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F)))) =
          fun p => ∫ ω, star (G.toFun (siteReflect ω)) *
            F.toFun (shiftLeftConfig p.2 (shiftRightConfig p.1 ω)) ∂μ.measure := by
        funext p
        rw [geffOp_embed, embedPosObs_inner]
        unfold reflectionForm
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
        dsimp only
        congr 1
        change F.toFun (effectiveActConfig ((QuotientGroup.mk (p.2, p.1))⁻¹)⁻¹ ω) = _
        rw [inv_inv]; congr 1; funext x
        change p.2 * ω x * p.1⁻¹ = p.2 * (ω x * p.1⁻¹); rw [mul_assoc]
      rw [hfun]
      have hm : Measurable (fun q : (M.G × M.G) × LatticeConfig M.G =>
          star (G.toFun (siteReflect q.2)) *
            F.toFun (shiftLeftConfig q.1.2 (shiftRightConfig q.1.1 q.2))) :=
        (continuous_star.measurable.comp
          (G.meas.comp ((measurable_siteReflect M).comp measurable_snd))).mul
        (F.meas.comp ((measurable_shiftLeftConfig_prod M).comp
          ((measurable_snd.comp measurable_fst).prodMk
            ((measurable_shiftRightConfig_prod M).comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))))
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have hterm2 :
        ‖(∫ h, (∫ g, inner ℂ (embedPosObs M μ x₀)
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb) -
         (∫ h, (∫ g, inner ℂ w
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb)‖ ≤
        ‖embedPosObs M μ x₀ - w‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ := by
      have hint_out1 : Integrable (fun h : M.G => ∫ g, inner ℂ (embedPosObs M μ x₀)
          (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
            (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) M.haarProb := by
        refine (integrable_const (‖embedPosObs M μ x₀‖ *
            ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖)).mono'
          hmeas_inner_G.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable
          (Filter.Eventually.of_forall fun h => ?_)
        calc ‖∫ g, _ ∂M.haarProb‖
            ≤ ∫ g, ‖inner ℂ (embedPosObs M μ x₀)
                (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                  (embedPosObs M μ (PosObsSpace.ofPosObs F)))‖ ∂M.haarProb :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _g, ‖embedPosObs M μ x₀‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ ∂M.haarProb :=
              integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun g => by
                  dsimp only
                  have hcs := norm_inner_le_norm (𝕜 := ℂ) (embedPosObs M μ x₀)
                    (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                      (embedPosObs M μ (PosObsSpace.ofPosObs F)))
                  rwa [hnorm_geff] at hcs)
          _ = ‖embedPosObs M μ x₀‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ := by simp
      have hint_out2 : Integrable (fun h : M.G => ∫ g, inner ℂ w
          (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
            (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) M.haarProb := by
        simp_rw [hinv_const]
        exact integrable_const _
      rw [← integral_sub hint_out1 hint_out2]
      calc ‖∫ h, _ ∂M.haarProb‖
          ≤ ∫ h, ‖(∫ g, inner ℂ (embedPosObs M μ x₀)
                (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                  (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) -
              (∫ g, inner ℂ w
                (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                  (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb)‖ ∂M.haarProb :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _h, ‖embedPosObs M μ x₀ - w‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ ∂M.haarProb := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun h => ?_)
            dsimp only
            have hint_in1 : Integrable (fun g : M.G => inner ℂ (embedPosObs M μ x₀)
                (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                  (embedPosObs M μ (PosObsSpace.ofPosObs F)))) M.haarProb :=
              (integrable_const (‖embedPosObs M μ x₀‖ *
                  ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖)).mono'
                (hmeas_inner_G.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
                (Filter.Eventually.of_forall fun g => by
                  have hcs := norm_inner_le_norm (𝕜 := ℂ) (embedPosObs M μ x₀)
                    (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                      (embedPosObs M μ (PosObsSpace.ofPosObs F)))
                  rwa [hnorm_geff] at hcs)
            have hint_in2 : Integrable (fun g : M.G => inner ℂ w
                (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                  (embedPosObs M μ (PosObsSpace.ofPosObs F)))) M.haarProb := by
              simp_rw [hinv_const]; exact integrable_const _
            rw [← integral_sub hint_in1 hint_in2]
            calc ‖∫ g, _ ∂M.haarProb‖
                ≤ ∫ g, ‖inner ℂ (embedPosObs M μ x₀)
                      (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                        (embedPosObs M μ (PosObsSpace.ofPosObs F))) -
                    inner ℂ w
                      (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                        (embedPosObs M μ (PosObsSpace.ofPosObs F)))‖ ∂M.haarProb :=
                  norm_integral_le_integral_norm _
              _ ≤ ∫ _g, ‖embedPosObs M μ x₀ - w‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ ∂M.haarProb :=
                  integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                    (integrable_const _) (Filter.Eventually.of_forall fun g => by
                      dsimp only
                      have hsub : inner ℂ (embedPosObs M μ x₀)
                            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                              (embedPosObs M μ (PosObsSpace.ofPosObs F))) -
                          inner ℂ w
                            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                              (embedPosObs M μ (PosObsSpace.ofPosObs F))) =
                          inner ℂ (embedPosObs M μ x₀ - w)
                            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                              (embedPosObs M μ (PosObsSpace.ofPosObs F))) :=
                        (inner_sub_left (𝕜 := ℂ) (embedPosObs M μ x₀) w _).symm
                      rw [hsub]
                      have hcs := norm_inner_le_norm (𝕜 := ℂ) (embedPosObs M μ x₀ - w)
                        (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
                          (embedPosObs M μ (PosObsSpace.ofPosObs F)))
                      rwa [hnorm_geff] at hcs)
              _ = ‖embedPosObs M μ x₀ - w‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ := by simp
        _ = ‖embedPosObs M μ x₀ - w‖ * ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖ := by simp
    have havg_x0 :
        inner ℂ (embedPosObs M μ x₀) (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) =
        ∫ h, (∫ g, inner ℂ (embedPosObs M μ x₀)
          (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
            (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb := havg_G
    have hsplit :
        inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) -
        inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs F)) =
        inner ℂ (w - embedPosObs M μ x₀) (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) +
        ((∫ h, (∫ g, inner ℂ (embedPosObs M μ x₀)
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb) -
         (∫ h, (∫ g, inner ℂ w
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb)) := by
      have hsub : inner ℂ (w - embedPosObs M μ x₀)
            (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) =
          inner ℂ w (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) -
          inner ℂ (embedPosObs M μ x₀) (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))) :=
        inner_sub_left (𝕜 := ℂ) w (embedPosObs M μ x₀) _
      rw [hsub, ← havg_x0, ← hconst_int]
      ring
    have hdist' : ‖w - embedPosObs M μ x₀‖ < δ / (2 * R) := by
      simpa [dist_eq_norm, norm_sub_rev] using hdist
    have hbound : δ ≤ ‖w - embedPosObs M μ x₀‖ *
        (‖embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))‖ +
         ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖) := by
      dsimp only [δ]
      rw [hsplit]
      have h1 := norm_add_le
        (inner ℂ (w - embedPosObs M μ x₀) (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))))
        ((∫ h, (∫ g, inner ℂ (embedPosObs M μ x₀)
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb) -
         (∫ h, (∫ g, inner ℂ w
            (geffOp M μ hInv (QuotientGroup.mk (g, h))⁻¹
              (embedPosObs M μ (PosObsSpace.ofPosObs F))) ∂M.haarProb) ∂M.haarProb))
      have h2 := norm_inner_le_norm (𝕜 := ℂ) (w - embedPosObs M μ x₀)
        (embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F)))
      rw [norm_sub_rev (embedPosObs M μ x₀) w] at hterm2
      linarith
    have hlt : ‖w - embedPosObs M μ x₀‖ *
        (‖embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))‖ +
         ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖) < δ := by
      have h1 : ‖w - embedPosObs M μ x₀‖ *
          (‖embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))‖ +
           ‖embedPosObs M μ (PosObsSpace.ofPosObs F)‖) ≤ ‖w - embedPosObs M μ x₀‖ * R := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        dsimp only [R]; linarith
      have h2 : ‖w - embedPosObs M μ x₀‖ * R < (δ / (2 * R)) * R :=
        mul_lt_mul_of_pos_right hdist' hR_pos
      have h3 : (δ / (2 * R)) * R = δ / 2 := by field_simp [ne_of_gt hR_pos]
      linarith
    linarith
  have hsub_embed :
      embedPosObs M μ (PosObsSpace.ofPosObs (F - avgGeffPosObs M F)) =
      embedPosObs M μ (PosObsSpace.ofPosObs F) -
      embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F)) :=
    map_sub (embedPosObs M μ) (PosObsSpace.ofPosObs F) (PosObsSpace.ofPosObs (avgGeffPosObs M F))
  rw [hsub_embed, inner_sub_right, hzero, sub_self]

/-- Quantitative charged-sector operator norm bound `‖T|_{ℋ_1^⊥}‖ ≤ e^{-a}` from screening
decay rate `a > 0`. Reusable for Theorem 1.1(b), (d), and (e). -/
public theorem charged_norm_le_exp_neg_a (M : PCMGroupRep) {β : ℝ} (_hβ : 0 < β)
    (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure)
    {a Cscreen : ℝ} (_ha : 0 < a) (hCscreen : 0 < Cscreen)
    (hScreen : ∀ (A D : Finset LatticeSite) (r : ℕ)
      (F H : LocalObs M.G) (normF normH : ℝ),
      1 ≤ r → SetsSeparatedBy A D r →
      Measurable F → Measurable H →
      SupportedOn A F → SupportedOn D H →
      BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
      HasZeroLeftOrRightAvg M F →
      ‖∫ ω, F ω * H ω ∂μ.measure‖ ≤
        Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a * (r : ℝ)))
    (hOS_symm : ∀ x y : ReflectionHilbert M μ,
      inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y))
    (hOS_dense : ∀ (K : Submodule ℂ (ReflectionHilbert M μ))
      (D_dense : Set (ReflectionHilbert M μ)),
      D_dense ⊆ (K : Set (ReflectionHilbert M μ)) →
      (K : Set (ReflectionHilbert M μ)) ⊆ closure D_dense →
      (∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n →
        ‖((transferOp M μ) ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) →
      restrictedOpNorm (transferOp M μ) K ≤ Real.exp (-a)) :
    restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) ≤ Real.exp (-a) := by
  set D_dense : Set (ReflectionHilbert M μ) :=
    {v | ∃ F : PosObs M, v = embedPosObs M μ (PosObsSpace.ofPosObs (F - avgGeffPosObs M F))}
  have hD_sub : D_dense ⊆ (H_charged M μ hInv : Set (ReflectionHilbert M μ)) := by
    rintro v ⟨F, rfl⟩
    exact sub_avgGeffPosObs_mem_H_charged M μ hInv F
  have hD_dense : (H_charged M μ hInv : Set (ReflectionHilbert M μ)) ⊆ closure D_dense := by
    intro v hv
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hmem := (embedPosObs_denseRange M μ) v
    rcases Metric.mem_closure_iff.mp hmem ε hε with ⟨y, ⟨x₀, rfl⟩, hdist⟩
    set F := x₀.toPosObs
    set u := embedPosObs M μ (PosObsSpace.ofPosObs (F - avgGeffPosObs M F))
    set p := embedPosObs M μ (PosObsSpace.ofPosObs (avgGeffPosObs M F))
    refine ⟨u, ⟨F, rfl⟩, ?_⟩
    have hu_mem : u ∈ H_charged M μ hInv := sub_avgGeffPosObs_mem_H_charged M μ hInv F
    have hp_mem : p ∈ H_inv M μ hInv := avgGeffPosObs_mem_H_inv M μ hInv F
    have horth : inner ℂ (v - u) p = 0 := by
      have hvu : v - u ∈ H_charged M μ hInv := Submodule.sub_mem _ hv hu_mem
      have h1 := (Submodule.mem_orthogonal _ _).mp hvu p hp_mem
      have h2 : inner ℂ (v - u) p = starRingEnd ℂ (inner ℂ p (v - u)) :=
        (inner_conj_symm (𝕜 := ℂ) (v - u) p).symm
      rw [h2, h1, map_zero]
    have hdecomp : v - embedPosObs M μ x₀ = (v - u) - p := by
      have hsub_e : u = embedPosObs M μ x₀ - p :=
        map_sub (embedPosObs M μ) x₀ (PosObsSpace.ofPosObs (avgGeffPosObs M F))
      rw [hsub_e]; abel
    have hpyth : ‖v - embedPosObs M μ x₀‖ ^ 2 = ‖v - u‖ ^ 2 + ‖p‖ ^ 2 := by
      have h1 := @norm_sub_sq ℂ (ReflectionHilbert M μ) _ _ _ (v - u) p
      rw [hdecomp, h1, horth, map_zero]
      ring
    have hle : ‖v - u‖ ≤ ‖v - embedPosObs M μ x₀‖ := by
      nlinarith [norm_nonneg (v - u), norm_nonneg (v - embedPosObs M μ x₀), sq_nonneg ‖p‖]
    rw [dist_eq_norm] at hdist ⊢
    exact lt_of_le_of_lt hle hdist
  refine hOS_dense (H_charged M μ hInv) D_dense hD_sub hD_dense ?_
  rintro v ⟨F, rfl⟩
  set V := F - avgGeffPosObs M F
  rcases F.supp with ⟨A, hA, hFA⟩
  rcases F.bdd with ⟨CF, hCF, hFb⟩
  -- Split V = F₁ + F₂ where F₁ = F - leftAvg F (HasZeroLeftAvg) and F₂ = leftAvg F - avgGeff F (HasZeroRightAvg)
  set F₁ := F - leftAvgPosObs M F
  set F₂ := leftAvgPosObs M F - avgGeffPosObs M F
  have hV_split : V = F₁ + F₂ := by
    apply PosObs.ext; funext ω
    change F.toFun ω + -(avgGeffPosObs M F).toFun ω =
      (F.toFun ω + -(leftAvgPosObs M F).toFun ω) +
      ((leftAvgPosObs M F).toFun ω + -(avgGeffPosObs M F).toFun ω)
    ring
  have hF₁_supp : SupportedOn A F₁.toFun := fun ω₁ ω₂ h => by
    change F.toFun ω₁ + -(leftAvgPosObs M F).toFun ω₁ = F.toFun ω₂ + -(leftAvgPosObs M F).toFun ω₂
    rw [hFA ω₁ ω₂ h]
    congr 2; dsimp only [leftAvgPosObs]; congr 1; funext g
    exact hFA _ _ (fun x hx => by simp [shiftLeftConfig, h x hx])
  have hF₂_supp : SupportedOn A F₂.toFun := fun ω₁ ω₂ h => by
    change (leftAvgPosObs M F).toFun ω₁ + -(avgGeffPosObs M F).toFun ω₁ =
      (leftAvgPosObs M F).toFun ω₂ + -(avgGeffPosObs M F).toFun ω₂
    have hL : ∀ η₁ η₂, (∀ x ∈ A, η₁ x = η₂ x) → (leftAvgPosObs M F).toFun η₁ = (leftAvgPosObs M F).toFun η₂ := by
      intro η₁ η₂ hη; dsimp only [leftAvgPosObs]; congr 1; funext g
      exact hFA _ _ (fun x hx => by simp [shiftLeftConfig, hη x hx])
    rw [hL ω₁ ω₂ h]
    congr 2; dsimp only [avgGeffPosObs, rightAvgPosObs]; congr 1; funext g
    exact hL _ _ (fun x hx => by simp [shiftRightConfig, h x hx])
  have hF₁_bdd : BoundedObs (2 * CF) F₁.toFun := fun ω => by
    change ‖F.toFun ω + -(leftAvgPosObs M F).toFun ω‖ ≤ 2 * CF
    have hL_bdd : ‖(leftAvgPosObs M F).toFun ω‖ ≤ CF := by
      dsimp only [leftAvgPosObs]
      calc ‖∫ g, F.toFun (shiftLeftConfig g ω) ∂M.haarProb‖
          ≤ ∫ g, ‖F.toFun (shiftLeftConfig g ω)‖ ∂M.haarProb := norm_integral_le_integral_norm _
        _ ≤ ∫ _g, CF ∂M.haarProb :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun g => hFb _)
        _ = CF := by simp
    calc ‖F.toFun ω + -(leftAvgPosObs M F).toFun ω‖
        ≤ ‖F.toFun ω‖ + ‖-(leftAvgPosObs M F).toFun ω‖ := norm_add_le _ _
      _ = ‖F.toFun ω‖ + ‖(leftAvgPosObs M F).toFun ω‖ := by rw [norm_neg]
      _ ≤ CF + CF := add_le_add (hFb ω) hL_bdd
      _ = 2 * CF := by ring
  have hF₂_bdd : BoundedObs (2 * CF) F₂.toFun := fun ω => by
    change ‖(leftAvgPosObs M F).toFun ω + -(avgGeffPosObs M F).toFun ω‖ ≤ 2 * CF
    have hL_bdd : ∀ η, ‖(leftAvgPosObs M F).toFun η‖ ≤ CF := fun η => by
      dsimp only [leftAvgPosObs]
      calc ‖∫ g, F.toFun (shiftLeftConfig g η) ∂M.haarProb‖
          ≤ ∫ g, ‖F.toFun (shiftLeftConfig g η)‖ ∂M.haarProb := norm_integral_le_integral_norm _
        _ ≤ ∫ _g, CF ∂M.haarProb :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun g => hFb _)
        _ = CF := by simp
    have hR_bdd : ‖(avgGeffPosObs M F).toFun ω‖ ≤ CF := by
      dsimp only [avgGeffPosObs, rightAvgPosObs]
      calc ‖∫ h, (leftAvgPosObs M F).toFun (shiftRightConfig h ω) ∂M.haarProb‖
          ≤ ∫ h, ‖(leftAvgPosObs M F).toFun (shiftRightConfig h ω)‖ ∂M.haarProb :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _h, CF ∂M.haarProb :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun h => hL_bdd _)
        _ = CF := by simp
    calc ‖(leftAvgPosObs M F).toFun ω + -(avgGeffPosObs M F).toFun ω‖
        ≤ ‖(leftAvgPosObs M F).toFun ω‖ + ‖-(avgGeffPosObs M F).toFun ω‖ := norm_add_le _ _
      _ = ‖(leftAvgPosObs M F).toFun ω‖ + ‖(avgGeffPosObs M F).toFun ω‖ := by rw [norm_neg]
      _ ≤ CF + CF := add_le_add (hL_bdd ω) hR_bdd
      _ = 2 * CF := by ring
  have hV_bdd : BoundedObs (4 * CF) V.toFun := fun ω => by
    rw [hV_split]
    change ‖F₁.toFun ω + F₂.toFun ω‖ ≤ 4 * CF
    calc ‖F₁.toFun ω + F₂.toFun ω‖
        ≤ ‖F₁.toFun ω‖ + ‖F₂.toFun ω‖ := norm_add_le _ _
      _ ≤ 2 * CF + 2 * CF := add_le_add (hF₁_bdd ω) (hF₂_bdd ω)
      _ = 4 * CF := by ring
  refine ⟨16 * Cscreen * (A.card : ℝ) * CF ^ 2 + 1, by positivity, fun n hn => ?_⟩
  -- ‖(T^n) [V]‖² = (inner [V] (T^(2n) [V])).re
  have hpow_symm : ∀ k : ℕ, ∀ x y : ReflectionHilbert M μ,
      inner ℂ (((transferOp M μ) ^ k) x) y = inner ℂ x (((transferOp M μ) ^ k) y) := by
    intro k
    induction k with
    | zero => intro x y; rfl
    | succ j ih =>
      intro x y
      conv_lhs => rw [pow_succ']
      change inner ℂ (transferOp M μ (((transferOp M μ) ^ j) x)) y = _
      rw [hOS_symm, ih]
      conv_rhs => rw [pow_succ]
      rfl
  have hnorm_sq : ‖((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V))‖ ^ 2 =
      (reflectionForm M μ V ((shiftPosObs M)^[2 * n] V)).re := by
    have h1 : inner ℂ (((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V)))
        (((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V))) =
        (‖((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V))‖ : ℂ) ^ 2 := by
      convert inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
        (((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V)))
    rw [hpow_symm n] at h1
    have hpow2 : ((transferOp M μ) ^ n) (((transferOp M μ) ^ n) (embedPosObs M μ (PosObsSpace.ofPosObs V))) =
        ((transferOp M μ) ^ (2 * n)) (embedPosObs M μ (PosObsSpace.ofPosObs V)) := by
      rw [two_mul, pow_add]; rfl
    rw [hpow2, transferOp_pow_embed, embedPosObs_inner] at h1
    have hre := congrArg Complex.re h1
    simp only [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    exact hre.symm
  rw [hnorm_sq]
  -- Evaluate ((shiftPosObs M)^[m] G).toFun ω = G.toFun (shiftLattice m 0 ω)
  have hshift_iter : ∀ (m : ℕ) (G : PosObs M) (ω : LatticeConfig M.G),
      ((shiftPosObs M)^[m] G).toFun ω = G.toFun (shiftLattice (m : ℤ) 0 ω) := by
    intro m G
    induction m with
    | zero =>
      intro ω
      have h0 : shiftLattice (0 : ℤ) 0 ω = ω := by funext x; simp [shiftLattice]
      simp [h0]
    | succ k ih =>
      intro ω
      rw [Function.iterate_succ_apply']
      change ((shiftPosObs M)^[k] G).toFun (shiftLattice 1 0 ω) = _
      rw [ih]
      congr 1; funext x; simp [shiftLattice]; ring_nf
  -- Apply hScreen to τ^{2n} F₁ and τ^{2n} F₂ against θ(V)
  classical
  set A_shift := A.image (fun x => (x.1 + (2 * n : ℤ), x.2))
  set D_refl := A.image (fun x => (-x.1, x.2))
  have hsep : SetsSeparatedBy A_shift D_refl (2 * n) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have ha0 := hA a ha
    have hb0 := hA b hb
    unfold latticeDist
    refine le_trans ?_ (le_max_left _ _)
    dsimp only
    omega
  set H_obs : LocalObs M.G := fun ω => star (V.toFun (siteReflect ω))
  have hH_meas : Measurable H_obs :=
    continuous_star.measurable.comp (V.meas.comp (measurable_siteReflect M))
  have hH_supp : SupportedOn D_refl H_obs := fun ω₁ ω₂ h => by
    dsimp only [H_obs]
    congr 1
    rw [hV_split]
    change F₁.toFun (siteReflect ω₁) + F₂.toFun (siteReflect ω₁) =
      F₁.toFun (siteReflect ω₂) + F₂.toFun (siteReflect ω₂)
    have hsr : ∀ x ∈ A, siteReflect ω₁ x = siteReflect ω₂ x := fun x hx =>
      h (-x.1, x.2) (Finset.mem_image_of_mem _ hx)
    rw [hF₁_supp _ _ hsr, hF₂_supp _ _ hsr]
  have hH_bdd : BoundedObs (4 * CF) H_obs := fun ω => by
    dsimp only [H_obs]; rw [norm_star]; exact hV_bdd _
  have hshift_F1_zero : HasZeroLeftAvg M (fun ω => F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω)) := by
    intro ω
    have hcomm : ∀ g : M.G, shiftLattice (2 * n : ℤ) 0 (shiftLeftConfig g ω) =
        shiftLeftConfig g (shiftLattice (2 * n : ℤ) 0 ω) := fun _ => rfl
    simp_rw [hcomm]
    exact sub_leftAvgPosObs_zero M F (shiftLattice (2 * n : ℤ) 0 ω)
  have hshift_F2_zero : HasZeroRightAvg M (fun ω => F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω)) := by
    intro ω
    have hcomm : ∀ g : M.G, shiftLattice (2 * n : ℤ) 0 (shiftRightConfig g ω) =
        shiftRightConfig g (shiftLattice (2 * n : ℤ) 0 ω) := fun _ => rfl
    simp_rw [hcomm]
    exact sub_rightAvgPosObs_zero M (leftAvgPosObs M F) (shiftLattice (2 * n : ℤ) 0 ω)
  have hcard_le : (A_shift.card : ℝ) ≤ (A.card : ℝ) := by
    exact_mod_cast (Finset.card_image_le : A_shift.card ≤ A.card)
  have hbd1 := hScreen A_shift D_refl (2 * n)
    (fun ω => F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω)) H_obs (2 * CF) (4 * CF)
    (by omega) hsep
    (F₁.meas.comp (measurable_shiftLattice M (2 * n : ℤ) 0)) hH_meas
    (fun ω₁ ω₂ h => hF₁_supp _ _ (fun x hx => by
      change ω₁ (x.1 + (2 * n : ℤ), x.2 + 0) = ω₂ (x.1 + (2 * n : ℤ), x.2 + 0)
      rw [add_zero]; exact h _ (Finset.mem_image_of_mem _ hx)))
    hH_supp (fun ω => hF₁_bdd _) hH_bdd (by positivity) (by positivity) (Or.inl hshift_F1_zero)
  have hbd2 := hScreen A_shift D_refl (2 * n)
    (fun ω => F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω)) H_obs (2 * CF) (4 * CF)
    (by omega) hsep
    (F₂.meas.comp (measurable_shiftLattice M (2 * n : ℤ) 0)) hH_meas
    (fun ω₁ ω₂ h => hF₂_supp _ _ (fun x hx => by
      change ω₁ (x.1 + (2 * n : ℤ), x.2 + 0) = ω₂ (x.1 + (2 * n : ℤ), x.2 + 0)
      rw [add_zero]; exact h _ (Finset.mem_image_of_mem _ hx)))
    hH_supp (fun ω => hF₂_bdd _) hH_bdd (by positivity) (by positivity) (Or.inr hshift_F2_zero)
  have hI_split : reflectionForm M μ V ((shiftPosObs M)^[2 * n] V) =
      (∫ ω, F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω ∂μ.measure) +
      (∫ ω, F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω ∂μ.measure) := by
    unfold reflectionForm
    have hfun : (fun ω => star (V.toFun (siteReflect ω)) * ((shiftPosObs M)^[2 * n] V).toFun ω) =
        fun ω => F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω +
                 F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω := by
      funext ω
      rw [hshift_iter]
      have hV_val : V.toFun (shiftLattice (2 * n : ℤ) 0 ω) =
          F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω) + F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω) := by
        rw [hV_split]; rfl
      have hcast : ((2 * n : ℕ) : ℤ) = (2 * n : ℤ) := by push_cast; rfl
      rw [hcast, hV_val]
      change H_obs ω * (F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω) +
        F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω)) = _
      ring
    rw [hfun]
    have hi1 : Integrable (fun ω => F₁.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω) μ.measure :=
      (integrable_const (2 * CF * (4 * CF))).mono'
        ((F₁.meas.comp (measurable_shiftLattice M (2 * n : ℤ) 0)).mul hH_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]; exact mul_le_mul (hF₁_bdd _) (hH_bdd _) (norm_nonneg _) (by positivity))
    have hi2 : Integrable (fun ω => F₂.toFun (shiftLattice (2 * n : ℤ) 0 ω) * H_obs ω) μ.measure :=
      (integrable_const (2 * CF * (4 * CF))).mono'
        ((F₂.meas.comp (measurable_shiftLattice M (2 * n : ℤ) 0)).mul hH_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]; exact mul_le_mul (hF₂_bdd _) (hH_bdd _) (norm_nonneg _) (by positivity))
    exact integral_add hi1 hi2
  have hnorm_tot : ‖reflectionForm M μ V ((shiftPosObs M)^[2 * n] V)‖ ≤
      (16 * Cscreen * (A.card : ℝ) * CF ^ 2 + 1) * Real.exp (-2 * (n : ℝ) * a) := by
    rw [hI_split]
    have hexp_eq : Real.exp (-a * ((2 * n : ℕ) : ℝ)) = Real.exp (-2 * (n : ℝ) * a) := by
      congr 1; push_cast; ring
    rw [hexp_eq] at hbd1 hbd2
    have hsum := le_trans (norm_add_le _ _) (add_le_add hbd1 hbd2)
    have hcoeff : Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF) +
        Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF) ≤
        16 * Cscreen * (A.card : ℝ) * CF ^ 2 + 1 := by
      have h1 : Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF) +
          Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF) =
          16 * Cscreen * (A_shift.card : ℝ) * CF ^ 2 := by ring
      rw [h1]
      have h2 : 16 * Cscreen * (A_shift.card : ℝ) * CF ^ 2 ≤
          16 * Cscreen * (A.card : ℝ) * CF ^ 2 := by
        have hnn : 0 ≤ 16 * Cscreen * CF ^ 2 := by positivity
        nlinarith
      linarith
    have h3 : (Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF) +
        Cscreen * (A_shift.card : ℝ) * (2 * CF) * (4 * CF)) * Real.exp (-2 * (n : ℝ) * a) ≤
        (16 * Cscreen * (A.card : ℝ) * CF ^ 2 + 1) * Real.exp (-2 * (n : ℝ) * a) :=
      mul_le_mul_of_nonneg_right hcoeff (le_of_lt (Real.exp_pos _))
    linarith
  exact le_trans (Complex.re_le_norm _) hnorm_tot

/-! ### Part 4: Theorem 1.1(c) — Two-slice positivity & sector occurrence -/

/-- For every nontrivial `π : EffectiveIrrep M`, `H_sector M μ hInv π ≤ H_charged M μ hInv`. -/
public lemma H_sector_le_H_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (π : EffectiveIrrep M) (hπ : π.IsNontrivial) :
    H_sector M μ hInv π ≤ H_charged M μ hInv := by
  unfold H_sector H_charged
  refine (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _))
  rw [Submodule.span_le]
  rintro _ ⟨Φ, v, hint, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  set L : π.V →ₗ[ℂ] ℂ :=
    { toFun := fun u => inner ℂ w (Φ u)
      map_add' := fun u₁ u₂ => by rw [map_add]; exact inner_add_right (𝕜 := ℂ) w (Φ u₁) (Φ u₂)
      map_smul' := fun c u => by rw [map_smul]; exact inner_smul_right (𝕜 := ℂ) w (Φ u) c }
  have hL_inv : ∀ (q : EffectiveGroup M.G) (u : π.V), L (π.rep q u) = L u := by
    intro q u
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hint q u, geffOp_adj, hw q⁻¹]
  set W : Submodule ℂ π.V := LinearMap.ker L
  have hW_inv : ∀ q, ∀ u ∈ W, π.rep q u ∈ W := by
    intro q u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [hL_inv q u, hu]
  rcases π.irreducible W hW_inv with hbot | htop
  · exfalso
    rcases hπ with ⟨q, u, hne⟩
    have hdiff : L (π.rep q u - u) = 0 := by
      rw [map_sub, hL_inv q u, sub_self]
    have hmem : π.rep q u - u ∈ W := hdiff
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne (sub_eq_zero.mp hmem)
  · have hvW : v ∈ W := by rw [htop]; trivial
    exact hvW

/-- If `πL` is nontrivial and acts trivially on the right factor `(1, h)`, then
`H_sector M μ hInv πL ≤ H_left_charged M μ hInv`. -/
public lemma H_sector_le_H_left_charged (M : PCMGroupRep) {β : ℝ} (μ : RPState M β)
    (hInv : IsGeffInvariant M μ.measure) (πL : EffectiveIrrep M)
    (hπL : πL.IsNontrivial)
    (hright : ∀ (h : M.G) (v : πL.V), πL.rep (QuotientGroup.mk (1, h)) v = v) :
    H_sector M μ hInv πL ≤ H_left_charged M μ hInv := by
  unfold H_sector H_left_charged
  refine (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _))
  rw [Submodule.span_le]
  rintro _ ⟨Φ, v, hint, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_orthogonal]
  intro w hw
  set L : πL.V →ₗ[ℂ] ℂ :=
    { toFun := fun u => inner ℂ w (Φ u)
      map_add' := fun u₁ u₂ => by rw [map_add]; exact inner_add_right (𝕜 := ℂ) w (Φ u₁) (Φ u₂)
      map_smul' := fun c u => by rw [map_smul]; exact inner_smul_right (𝕜 := ℂ) w (Φ u) c }
  have hL_inv : ∀ (q : EffectiveGroup M.G) (u : πL.V), L (πL.rep q u) = L u := by
    intro q u
    induction q using QuotientGroup.induction_on with
    | H p =>
      have hdecomp : (QuotientGroup.mk p : EffectiveGroup M.G) =
          (QuotientGroup.mk (p.1, (1 : M.G)) : EffectiveGroup M.G) *
          (QuotientGroup.mk ((1 : M.G), p.2) : EffectiveGroup M.G) := by
        rw [← QuotientGroup.mk_mul]
        congr 1; ext <;> simp
      rw [hdecomp, map_mul]
      change L (πL.rep (QuotientGroup.mk (p.1, (1 : M.G)))
        (πL.rep (QuotientGroup.mk ((1 : M.G), p.2)) u)) = L u
      rw [hright p.2 u]
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hint, geffOp_adj]
      have hinv_eq : (QuotientGroup.mk (p.1, (1 : M.G)) : EffectiveGroup M.G)⁻¹ =
          QuotientGroup.mk (p.1⁻¹, (1 : M.G)) := by
        rw [← QuotientGroup.mk_inv]; congr 1; ext <;> simp
      rw [hinv_eq, hw p.1⁻¹]
  set W : Submodule ℂ πL.V := LinearMap.ker L
  have hW_inv : ∀ q, ∀ u ∈ W, πL.rep q u ∈ W := by
    intro q u hu
    rw [LinearMap.mem_ker] at hu ⊢
    rw [hL_inv q u, hu]
  rcases πL.irreducible W hW_inv with hbot | htop
  · exfalso
    rcases hπL with ⟨q, u, hne⟩
    have hdiff : L (πL.rep q u - u) = 0 := by
      rw [map_sub, hL_inv q u, sub_self]
    have hmem : πL.rep q u - u ∈ W := hdiff
    rw [hbot, Submodule.mem_bot] at hmem
    exact hne (sub_eq_zero.mp hmem)
  · have hvW : v ∈ W := by rw [htop]; trivial
    exact hvW

private lemma interaction_geff_inv (M : PCMGroupRep) (q : EffectiveGroup M.G) (u v : M.G) :
    M.interaction (effectiveAct q u) (effectiveAct q v) = M.interaction u v := by
  induction q using QuotientGroup.induction_on with
  | H p =>
    unfold PCMGroupRep.interaction frobInner
    change (((M.ρ (p.1 * u * p.2⁻¹))ᴴ * M.ρ (p.1 * v * p.2⁻¹)).trace).re = _
    rw [map_mul, map_mul, map_mul, map_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    have h1 : (M.ρ p.1)ᴴ * M.ρ p.1 = 1 := M.ρ_unitary p.1
    have h2 : M.ρ p.2⁻¹ * (M.ρ p.2⁻¹)ᴴ = 1 := by
      have hct : (M.ρ p.2⁻¹)ᴴ = M.ρ p.2 := by
        calc (M.ρ p.2⁻¹)ᴴ = (M.ρ p.2⁻¹)ᴴ * 1 := (Matrix.mul_one _).symm
          _ = (M.ρ p.2⁻¹)ᴴ * (M.ρ p.2⁻¹ * M.ρ p.2) := by rw [← map_mul, inv_mul_cancel, map_one]
          _ = ((M.ρ p.2⁻¹)ᴴ * M.ρ p.2⁻¹) * M.ρ p.2 := (Matrix.mul_assoc _ _ _).symm
          _ = 1 * M.ρ p.2 := by rw [M.ρ_unitary p.2⁻¹]
          _ = M.ρ p.2 := Matrix.one_mul _
      rw [hct, ← map_mul, inv_mul_cancel, map_one]
    have hmul : (M.ρ p.2⁻¹)ᴴ * ((M.ρ u)ᴴ * (M.ρ p.1)ᴴ) * (M.ρ p.1 * M.ρ v * M.ρ p.2⁻¹) =
        (M.ρ p.2⁻¹)ᴴ * ((M.ρ u)ᴴ * M.ρ v) * M.ρ p.2⁻¹ := by
      calc (M.ρ p.2⁻¹)ᴴ * ((M.ρ u)ᴴ * (M.ρ p.1)ᴴ) * (M.ρ p.1 * M.ρ v * M.ρ p.2⁻¹)
          = (M.ρ p.2⁻¹)ᴴ * (M.ρ u)ᴴ * ((M.ρ p.1)ᴴ * M.ρ p.1) * M.ρ v * M.ρ p.2⁻¹ := by
            simp [Matrix.mul_assoc]
        _ = (M.ρ p.2⁻¹)ᴴ * ((M.ρ u)ᴴ * M.ρ v) * M.ρ p.2⁻¹ := by
            rw [h1, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, h2, Matrix.one_mul]

private lemma interaction_symm (M : PCMGroupRep) (u v : M.G) :
    M.interaction u v = M.interaction v u := by
  unfold PCMGroupRep.interaction frobInner
  have h1 : ((M.ρ u)ᴴ * M.ρ v)ᴴ = (M.ρ v)ᴴ * M.ρ u := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h2 : ((M.ρ v)ᴴ * M.ρ u).trace = star ((M.ρ u)ᴴ * M.ρ v).trace := by
    rw [← Matrix.trace_conjTranspose, h1]
  rw [h2, Complex.star_def, Complex.conj_re]

/-- Every `g ∈ matrixPolySubalgebra M k` is a finite sum of products of 1-site continuous functions. -/
private lemma matrixPoly_sum_prod (M : PCMGroupRep) (k : ℕ)
    (g : C(Fin k → M.G, ℂ)) (hg : g ∈ matrixPolySubalgebra M k) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (h : Fin n → Fin k → C(M.G, ℂ)),
      ∀ u : Fin k → M.G, g u = ∑ s : Fin n, c s * ∏ i : Fin k, h s i (u i) := by
  unfold matrixPolySubalgebra at hg
  change g ∈ Algebra.adjoin ℂ _ at hg
  refine Algebra.adjoin_induction
    (p := fun x _ => ∃ (n : ℕ) (c : Fin n → ℂ) (h : Fin n → Fin k → C(M.G, ℂ)),
      ∀ u : Fin k → M.G, x u = ∑ s : Fin n, c s * ∏ i : Fin k, h s i (u i))
    ?_ ?_ ?_ ?_ hg
  · rintro x ⟨j, a, b, h | h⟩
    · refine ⟨1, fun _ => 1, fun _ i =>
        if i = j then ⟨fun g => M.ρ g a b,
          (continuous_apply b).comp ((continuous_apply a).comp M.ρ_continuous)⟩
        else ⟨fun _ => 1, continuous_const⟩, fun u => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      rw [h u, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    · refine ⟨1, fun _ => 1, fun _ i =>
        if i = j then ⟨fun g => star (M.ρ g a b),
          continuous_star.comp ((continuous_apply b).comp ((continuous_apply a).comp M.ρ_continuous))⟩
        else ⟨fun _ => 1, continuous_const⟩, fun u => ?_⟩
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      rw [h u, Finset.prod_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  · intro r
    refine ⟨1, fun _ => r, fun _ _ => ⟨fun _ => 1, continuous_const⟩, fun u => ?_⟩
    simp
  · rintro x y _ _ ⟨n₁, c₁, h₁, hx⟩ ⟨n₂, c₂, h₂, hy⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append h₁ h₂, fun u => ?_⟩
    change x u + y u = _
    rw [hx u, hy u, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp [Fin.append_right]
  · rintro x y _ _ ⟨n₁, c₁, h₁, hx⟩ ⟨n₂, c₂, h₂, hy⟩
    let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
    refine ⟨n₁ * n₂, fun s => c₁ (e s).1 * c₂ (e s).2,
      fun s i => h₁ (e s).1 i * h₂ (e s).2 i, fun u => ?_⟩
    change x u * y u = _
    rw [hx u, hy u, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finProdFinEquiv (m := n₁) (n := n₂)) _ _ fun p => ?_
    have he : e (finProdFinEquiv p) = p := Equiv.symm_apply_apply _ p
    rw [he]
    have hprod : (∏ i : Fin k, (h₁ p.1 i * h₂ p.2 i) (u i)) =
        (∏ i : Fin k, h₁ p.1 i (u i)) * (∏ i : Fin k, h₂ p.2 i (u i)) := by
      rw [← Finset.prod_mul_distrib]; rfl
    rw [hprod]; ring

private abbrev CoordIdx (M : PCMGroupRep) (k : ℕ) :=
  Fin k × Fin M.repDim × Fin M.repDim × Bool

private noncomputable def coordFn (M : PCMGroupRep) {k : ℕ}
    (α : CoordIdx M k) (u : Fin k → M.G) : ℝ :=
  if α.2.2.2 then (M.ρ (u α.1) α.2.1 α.2.2.1).im
  else (M.ρ (u α.1) α.2.1 α.2.2.1).re

private lemma continuous_coordFn (M : PCMGroupRep) {k : ℕ} (α : CoordIdx M k) :
    Continuous (coordFn M (k := k) α) := by
  unfold coordFn
  have hentry : Continuous (fun u : Fin k → M.G => M.ρ (u α.1) α.2.1 α.2.2.1) :=
    (continuous_apply α.2.2.1).comp ((continuous_apply α.2.1).comp
      (M.ρ_continuous.comp (continuous_apply α.1)))
  split_ifs
  · exact Complex.continuous_im.comp hentry
  · exact Complex.continuous_re.comp hentry

private lemma sum_interaction_eq_sum_coordFn (M : PCMGroupRep) {k : ℕ}
    (u v : Fin k → M.G) :
    ∑ j : Fin k, M.interaction (u j) (v j) =
      ∑ α : CoordIdx M k, coordFn M α u * coordFn M α v := by
  have hsite : ∀ j : Fin k, M.interaction (u j) (v j) =
      ∑ a : Fin M.repDim, ∑ b : Fin M.repDim,
        ((M.ρ (u j) a b).re * (M.ρ (v j) a b).re +
         (M.ρ (u j) a b).im * (M.ρ (v j) a b).im) := by
    intro j
    unfold PCMGroupRep.interaction frobInner
    rw [Matrix.trace, Complex.re_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    change (((M.ρ (u j))ᴴ * M.ρ (v j)) b b).re = _
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hsite]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [coordFn, add_comm]

/-- Every `g ∈ matrixPolySubalgebra M k` is a finite `ℂ`-linear combination of list products
of the real coordinate functions `coordFn M α`. -/
private lemma matrixPoly_mem_coordMonomials (M : PCMGroupRep) (k : ℕ)
    (g : C(Fin k → M.G, ℂ)) (hg : g ∈ matrixPolySubalgebra M k) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (α : Fin n → List (CoordIdx M k)),
      ∀ u : Fin k → M.G,
        g u = ∑ s : Fin n, c s * ((α s).map (fun idx => ((coordFn M idx u : ℝ) : ℂ))).prod := by
  unfold matrixPolySubalgebra at hg
  change g ∈ Algebra.adjoin ℂ _ at hg
  refine Algebra.adjoin_induction
    (p := fun x _ => ∃ (n : ℕ) (c : Fin n → ℂ) (α : Fin n → List (CoordIdx M k)),
      ∀ u : Fin k → M.G,
        x u = ∑ s : Fin n, c s * ((α s).map (fun idx => ((coordFn M idx u : ℝ) : ℂ))).prod)
    ?_ ?_ ?_ ?_ hg
  · rintro x ⟨j, a, b, h | h⟩
    · refine ⟨2, ![1, Complex.I], ![[(j, a, b, false)], [(j, a, b, true)]], fun u => ?_⟩
      rw [h u, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
        coordFn, Bool.false_eq_true, ↓reduceIte]
      exact (Complex.re_add_im (M.ρ (u j) a b)).symm.trans (by ring)
    · refine ⟨2, ![1, -Complex.I], ![[(j, a, b, false)], [(j, a, b, true)]], fun u => ?_⟩
      rw [h u, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_mul,
        coordFn, Bool.false_eq_true, ↓reduceIte]
      have hstar : star (M.ρ (u j) a b) =
          ((M.ρ (u j) a b).re : ℂ) - ((M.ρ (u j) a b).im : ℂ) * Complex.I := by
        rw [Complex.star_def]; apply Complex.ext <;> simp
      rw [hstar]; ring
  · intro r
    refine ⟨1, fun _ => r, fun _ => [], fun u => ?_⟩
    simp
  · rintro x y _ _ ⟨n₁, c₁, α₁, hx⟩ ⟨n₂, c₂, α₂, hy⟩
    refine ⟨n₁ + n₂, Fin.append c₁ c₂, Fin.append α₁ α₂, fun u => ?_⟩
    change x u + y u = _
    rw [hx u, hy u, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]
  · rintro x y _ _ ⟨n₁, c₁, α₁, hx⟩ ⟨n₂, c₂, α₂, hy⟩
    let e := (finProdFinEquiv (m := n₁) (n := n₂)).symm
    refine ⟨n₁ * n₂, fun s => c₁ (e s).1 * c₂ (e s).2,
      fun s => α₁ (e s).1 ++ α₂ (e s).2, fun u => ?_⟩
    change x u * y u = _
    rw [hx u, hy u, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finProdFinEquiv (m := n₁) (n := n₂)) _ _ fun p => ?_
    have he : e (finProdFinEquiv p) = p := Equiv.symm_apply_apply _ p
    rw [he, List.map_append, List.prod_append]
    ring

set_option maxHeartbeats 800000 in
/-- Strict positivity of the two-slice exponential-kernel double Haar integral for any
nonzero `f ∈ matrixPolySubalgebra M k` with `haarL2Sq M f = 1` (`§5.3`). -/
private lemma two_slice_positivity_integral_pos (M : PCMGroupRep) {β : ℝ} (hβ : 0 < β)
    {k : ℕ} (f : C(Fin k → M.G, ℂ)) (hf_poly : f ∈ matrixPolySubalgebra M k)
    (hf_norm : haarL2Sq M f = 1) :
    0 < (∫ u : Fin k → M.G, ∫ v : Fin k → M.G,
      ((Real.exp (β * ∑ j : Fin k, M.interaction (u j) (v j)) : ℝ) : ℂ) *
        star (f u) * f v
      ∂(M.productHaar (Fin k)) ∂(M.productHaar (Fin k))).re := by
  have : IsProbabilityMeasure (M.productHaar (Fin k)) := inferInstance
  -- Compact sup bound on f
  have hbdd_f : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ u : Fin k → M.G, ‖f u‖ ≤ Cf := by
    have hcomp : IsCompact (Set.range (fun u : Fin k → M.G => ‖f u‖)) :=
      isCompact_range (continuous_norm.comp f.continuous)
    rcases hcomp.bddAbove with ⟨Cf, hCf⟩
    refine ⟨max 0 Cf, le_max_left _ _, fun u => le_trans (hCf ⟨u, rfl⟩) (le_max_right _ _)⟩
  rcases hbdd_f with ⟨Cf, hCf_nn, hCf⟩
  set lam := M.productHaar (Fin k)
  have hlam_prob : IsProbabilityMeasure lam := inferInstance
  have : IsFiniteMeasureOnCompacts lam := inferInstance
  have hlam_prod_prob : IsProbabilityMeasure (lam.prod lam) := Measure.prod.instIsProbabilityMeasure lam lam
  have : IsFiniteMeasureOnCompacts (lam.prod lam) := inferInstance
  set K : (Fin k → M.G) → (Fin k → M.G) → ℝ := fun u v => ∑ j : Fin k, M.interaction (u j) (v j)
  set MK : ℝ := (k : ℝ) * (M.repDim : ℝ)
  have hK_bdd : ∀ u v, |K u v| ≤ MK := fun u v => by
    calc |∑ j : Fin k, M.interaction (u j) (v j)|
        ≤ ∑ j : Fin k, |M.interaction (u j) (v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin k, (M.repDim : ℝ) :=
          Finset.sum_le_sum fun j _ => interaction_abs_le_repDim M _ _
      _ = MK := by simp [MK]
  -- Define degree-m nonnegative coefficient c m
  set c : ℕ → ℝ := fun m =>
    ∑ α : Fin m → CoordIdx M k,
      ‖∫ u : Fin k → M.G, (∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * f u ∂lam‖ ^ 2
  have hc_nn : ∀ m, 0 ≤ c m := fun m => Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- Compute degree-m double integral = Complex.ofReal (c m)
  have hterm_eq : ∀ m : ℕ,
      (∫ u : Fin k → M.G, ∫ v : Fin k → M.G,
        (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v ∂lam ∂lam) = ((c m : ℝ) : ℂ) := by
    intro m
    have hpow : ∀ u v : Fin k → M.G,
        (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v =
        ∑ α : Fin m → CoordIdx M k,
          ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u)) *
          ((∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v) := by
      intro u v
      have hKeq : K u v = ∑ α : CoordIdx M k, coordFn M α u * coordFn M α v :=
        sum_interaction_eq_sum_coordFn M u v
      rw [hKeq, Fintype.sum_pow]
      push_cast
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.prod_mul_distrib]
      ring
    simp_rw [hpow]
    have hcoord_bdd : ∀ α : CoordIdx M k, ∀ u, ‖((coordFn M α u : ℝ) : ℂ)‖ ≤ 1 := by
      intro α u
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hentry_le : ‖M.ρ (u α.1) α.2.1 α.2.2.1‖ ≤ 1 := by
        have h1 : ‖M.ρ (u α.1) α.2.1 α.2.2.1‖ ^ 2 ≤ 1 := by
          have hu := M.ρ_unitary (u α.1)
          have hdiag := congrArg (fun A => (A α.2.2.1 α.2.2.1).re) hu
          rw [Matrix.one_apply_eq, Complex.one_re, Matrix.mul_apply, Complex.re_sum] at hdiag
          have hle := Finset.single_le_sum (f := fun i : Fin M.repDim =>
              ((M.ρ (u α.1))ᴴ α.2.2.1 i * M.ρ (u α.1) i α.2.2.1).re)
            (fun i _ => by
              simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
                Complex.conj_re, Complex.conj_im]
              nlinarith [sq_nonneg (M.ρ (u α.1) i α.2.2.1).re, sq_nonneg (M.ρ (u α.1) i α.2.2.1).im])
            (Finset.mem_univ α.2.1)
          have heq : ((M.ρ (u α.1))ᴴ α.2.2.1 α.2.1 * M.ρ (u α.1) α.2.1 α.2.2.1).re =
              ‖M.ρ (u α.1) α.2.1 α.2.2.1‖ ^ 2 := by
            simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
              Complex.conj_re, Complex.conj_im, Complex.sq_norm, Complex.normSq_apply]
            ring
          linarith
        nlinarith [norm_nonneg (M.ρ (u α.1) α.2.1 α.2.2.1)]
      unfold coordFn
      split_ifs
      · exact le_trans (Complex.abs_im_le_norm _) hentry_le
      · exact le_trans (Complex.abs_re_le_norm _) hentry_le
    have hint_v : ∀ (u : Fin k → M.G) (α : Fin m → CoordIdx M k),
        Integrable (fun v =>
          ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u)) *
          ((∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v)) lam := by
      intro u α
      have hcont : Continuous (fun v =>
          ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u)) *
          ((∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v)) :=
        continuous_const.mul ((continuous_finsetProd _ fun t _ =>
          Complex.continuous_ofReal.comp (continuous_coordFn M (α t))).mul f.continuous)
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_u : ∀ α : Fin m → CoordIdx M k,
        Integrable (fun u => ∫ v,
          ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u)) *
          ((∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v) ∂lam) lam := by
      intro α
      simp_rw [integral_const_mul]
      have hcont : Continuous (fun u =>
          ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u)) *
          ∫ v, (∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v ∂lam) :=
        ((continuous_finsetProd _ fun t _ =>
          Complex.continuous_ofReal.comp (continuous_coordFn M (α t))).mul
          (continuous_star.comp f.continuous)).mul continuous_const
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp_rw [integral_finsetSum _ (fun α _ => hint_v _ α)]
    rw [integral_finsetSum _ (fun α _ => hint_u α)]
    dsimp only [c]
    push_cast
    refine Finset.sum_congr rfl fun α _ => ?_
    simp_rw [integral_const_mul, integral_mul_const]
    set z : ℂ := ∫ v, (∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v ∂lam
    have hconj : ∫ u, (∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * star (f u) ∂lam =
        starRingEnd ℂ z := by
      have hint_z : Integrable (fun v => (∏ t : Fin m, ((coordFn M (α t) v : ℝ) : ℂ)) * f v) lam :=
        ((continuous_finsetProd _ fun t _ =>
          Complex.continuous_ofReal.comp (continuous_coordFn M (α t))).mul
          f.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint_z
      change _ = Complex.conjCLE.toContinuousLinearMap z
      rw [← hcomm]
      congr 1; funext u
      change _ = starRingEnd ℂ ((∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * f u)
      rw [map_mul, map_prod]
      simp [Complex.conj_ofReal]
    rw [hconj, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  -- Bound c m ≤ MK ^ m * Cf ^ 2 so the series is summable
  have hc_le : ∀ m : ℕ, c m ≤ MK ^ m * Cf ^ 2 := by
    intro m
    have hcm_eq : c m = (∫ u : Fin k → M.G, ∫ v : Fin k → M.G,
        (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v ∂lam ∂lam).re := by
      rw [hterm_eq m, Complex.ofReal_re]
    rw [hcm_eq]
    refine le_trans (Complex.re_le_norm _) ?_
    calc ‖∫ u, ∫ v, (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v ∂lam ∂lam‖
        ≤ ∫ u, ‖∫ v, (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v ∂lam‖ ∂lam :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u, MK ^ m * Cf ^ 2 ∂lam := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          calc ‖∫ v, (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v ∂lam‖
              ≤ ∫ v, ‖(((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v‖ ∂lam :=
                norm_integral_le_integral_norm _
            _ ≤ ∫ _v, MK ^ m * Cf ^ 2 ∂lam := by
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  (integrable_const _) (Filter.Eventually.of_forall fun v => ?_)
                dsimp only
                rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_pow]
                have hpow_le : |K u v| ^ m ≤ MK ^ m :=
                  pow_le_pow_left₀ (abs_nonneg _) (hK_bdd u v) m
                have hff : ‖f u‖ * ‖f v‖ ≤ Cf ^ 2 := by
                  rw [sq]; exact mul_le_mul (hCf u) (hCf v) (norm_nonneg _) hCf_nn
                have h1 : |K u v| ^ m * ‖f u‖ * ‖f v‖ = |K u v| ^ m * (‖f u‖ * ‖f v‖) := by ring
                rw [h1]
                exact mul_le_mul hpow_le hff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (pow_nonneg (by dsimp only [MK]; positivity) m)
            _ = MK ^ m * Cf ^ 2 := by simp
      _ = MK ^ m * Cf ^ 2 := by simp
  have hsumm_bound : Summable (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) := by
    have h1 := (Real.summable_pow_div_factorial (β * MK)).mul_right (Cf ^ 2)
    refine h1.congr fun m => ?_
    rw [mul_pow]; ring
  have hsumm : Summable (fun m : ℕ => β ^ m / (Nat.factorial m : ℝ) * c m) :=
    Summable.of_nonneg_of_le
      (fun m => mul_nonneg (div_nonneg (pow_nonneg (le_of_lt hβ) m) (Nat.cast_nonneg _)) (hc_nn m))
      (fun m => mul_le_mul_of_nonneg_left (hc_le m)
        (div_nonneg (pow_nonneg (le_of_lt hβ) m) (Nat.cast_nonneg _)))
      hsumm_bound
  -- Express double integral as tsum via integral_tsum on lam.prod lam
  have hdouble_eq :
      (∫ u : Fin k → M.G, ∫ v : Fin k → M.G,
        ((Real.exp (β * K u v) : ℝ) : ℂ) * star (f u) * f v ∂lam ∂lam).re =
      ∑' m : ℕ, (β ^ m / (Nat.factorial m : ℝ)) * c m := by
    have hK_cont : Continuous (fun p : (Fin k → M.G) × (Fin k → M.G) => K p.1 p.2) := by
      dsimp only [K]
      exact continuous_finsetSum _ fun j _ =>
        continuous_interaction_comp M
          ((continuous_apply j).comp continuous_fst)
          ((continuous_apply j).comp continuous_snd)
    have hK_meas : Measurable (fun p : (Fin k → M.G) × (Fin k → M.G) => K p.1 p.2) := by
      dsimp only [K]
      exact Finset.measurable_sum _ fun j _ =>
        (continuous_interaction_comp M
          ((continuous_apply j).comp continuous_fst)
          ((continuous_apply j).comp continuous_snd)).measurable
    have hint_prod : Integrable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
        ((Real.exp (β * K p.1 p.2) : ℝ) : ℂ) * star (f p.1) * f p.2) (lam.prod lam) := by
      have hm : Measurable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
          ((Real.exp (β * K p.1 p.2) : ℝ) : ℂ) * star (f p.1) * f p.2) :=
        ((Complex.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp (measurable_const.mul hK_meas))).mul
          (continuous_star.measurable.comp (f.continuous.measurable.comp measurable_fst))).mul
          (f.continuous.measurable.comp measurable_snd)
      refine (integrable_const (Real.exp (β * MK) * Cf ^ 2)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]
      have he : Real.exp (β * K p.1 p.2) ≤ Real.exp (β * MK) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le (hK_bdd p.1 p.2)) (le_of_lt hβ))
      have hf2 : ‖f p.1‖ * ‖f p.2‖ ≤ Cf ^ 2 := by
        rw [sq]; exact mul_le_mul (hCf p.1) (hCf p.2) (norm_nonneg _) hCf_nn
      calc Real.exp (β * K p.1 p.2) * ‖f p.1‖ * ‖f p.2‖
          = Real.exp (β * K p.1 p.2) * (‖f p.1‖ * ‖f p.2‖) := by ring
        _ ≤ Real.exp (β * MK) * Cf ^ 2 :=
            mul_le_mul he hf2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_of_lt (Real.exp_pos _))
    rw [← integral_prod _ hint_prod]
    have hfun_tsum : (fun p : (Fin k → M.G) × (Fin k → M.G) =>
        ((Real.exp (β * K p.1 p.2) : ℝ) : ℂ) * star (f p.1) * f p.2) =
        fun p => ∑' m : ℕ, (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
          (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2) := by
      funext p
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      have hsum_real : Summable (fun m : ℕ => (β * K p.1 p.2) ^ m / (Nat.factorial m : ℝ)) :=
        Real.summable_pow_div_factorial _
      have hsum_c : Summable (fun m : ℕ => (((β * K p.1 p.2) ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ)) :=
        Complex.ofRealCLM.summable hsum_real
      rw [Complex.ofReal_tsum, ← tsum_mul_right, ← tsum_mul_right]
      congr 1; funext m
      rw [mul_pow]; push_cast; ring
    rw [hfun_tsum]
    have hf_meas : ∀ m : ℕ, AEStronglyMeasurable
        (fun p : (Fin k → M.G) × (Fin k → M.G) =>
          (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)) (lam.prod lam) := fun m =>
      (((continuous_const.mul (Complex.continuous_ofReal.comp (hK_cont.pow m))).mul
        (continuous_star.comp (f.continuous.comp continuous_fst))).mul
        (f.continuous.comp continuous_snd)).aestronglyMeasurable
    have hsum_int : ∑' m : ℕ, ∫⁻ p, ‖(((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
        (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)‖ₑ ∂(lam.prod lam) ≠ ⊤ := by
      have hle_m : ∀ m : ℕ, ∫⁻ p, ‖(((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
          (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)‖ₑ ∂(lam.prod lam) ≤
          ENNReal.ofReal (β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) := by
        intro m
        calc ∫⁻ p, ‖(((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
              (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)‖ₑ ∂(lam.prod lam)
            ≤ ∫⁻ _p, ENNReal.ofReal (β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) ∂(lam.prod lam) := by
              apply lintegral_mono; intro p
              dsimp only
              rw [← enorm_norm, Real.enorm_eq_ofReal (norm_nonneg _)]
              apply ENNReal.ofReal_le_ofReal
              rw [norm_mul, norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_pow]
              have hpow_le : |K p.1 p.2| ^ m ≤ MK ^ m :=
                pow_le_pow_left₀ (abs_nonneg _) (hK_bdd p.1 p.2) m
              have hff : ‖f p.1‖ * ‖f p.2‖ ≤ Cf ^ 2 := by
                rw [sq]; exact mul_le_mul (hCf p.1) (hCf p.2) (norm_nonneg _) hCf_nn
              have h1 : β ^ m / (Nat.factorial m : ℝ) * |K p.1 p.2| ^ m * ‖f p.1‖ * ‖f p.2‖ =
                  (β ^ m / (Nat.factorial m : ℝ)) * (|K p.1 p.2| ^ m * (‖f p.1‖ * ‖f p.2‖)) := by ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hpow_le hff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (pow_nonneg (by dsimp only [MK]; positivity) m))
                (by positivity)
          _ = ENNReal.ofReal (β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) := by simp
      have htot : ∑' m : ℕ, ∫⁻ p, ‖(((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
          (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)‖ₑ ∂(lam.prod lam) ≤
          ENNReal.ofReal (∑' m : ℕ, β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) := by
        calc ∑' m, _ ≤ ∑' m, ENNReal.ofReal (β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) :=
              ENNReal.tsum_le_tsum hle_m
          _ = ENNReal.ofReal (∑' m, β ^ m / (Nat.factorial m : ℝ) * (MK ^ m * Cf ^ 2)) :=
              (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsumm_bound).symm
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top htot
    rw [integral_tsum hf_meas hsum_int]
    have heach : ∀ m : ℕ,
        (∫ p : (Fin k → M.G) × (Fin k → M.G),
          (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2) ∂(lam.prod lam)) =
        ((β ^ m / (Nat.factorial m : ℝ) * c m : ℝ) : ℂ) := by
      intro m
      have hint_m : Integrable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
          (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            (((K p.1 p.2) ^ m : ℝ) : ℂ) * star (f p.1) * f p.2)) (lam.prod lam) :=
        (((continuous_const.mul (Complex.continuous_ofReal.comp (hK_cont.pow m))).mul
          (continuous_star.comp (f.continuous.comp continuous_fst))).mul
          (f.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [integral_prod _ hint_m]
      have hinner_eq : ∀ u : Fin k → M.G,
          ∫ v, (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v) ∂lam =
          ((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            ∫ v, ((((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v) ∂lam := by
        intro u
        have h1 : (fun v => (((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
            (((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v)) =
            fun v => ((β ^ m / (Nat.factorial m : ℝ) : ℝ) : ℂ) *
              ((((K u v) ^ m : ℝ) : ℂ) * star (f u) * f v) := funext fun v => by ring
        rw [h1, integral_const_mul]
      simp_rw [hinner_eq]
      rw [integral_const_mul, hterm_eq m, ← Complex.ofReal_mul]
    simp_rw [heach]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  rw [hdouble_eq]
  -- Show ∃ m₀, 0 < c m₀ using star f ∈ matrixPolySubalgebra M k and haarL2Sq M f = 1
  have hpos : ∃ m₀ : ℕ, 0 < c m₀ := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ (m : ℕ) (α : Fin m → CoordIdx M k),
        ∫ u : Fin k → M.G, (∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * f u ∂lam = 0 := by
      intro m α
      have hcm0 : c m = 0 := le_antisymm (hall m) (hc_nn m)
      have hsq0 : ‖∫ u, (∏ t : Fin m, ((coordFn M (α t) u : ℝ) : ℂ)) * f u ∂lam‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hcm0 α (Finset.mem_univ α)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hstar_mem : star f ∈ matrixPolySubalgebra M k := star_mem hf_poly
    rcases matrixPoly_mem_coordMonomials M k (star f) hstar_mem with ⟨n, coeff, α, hstar_eq⟩
    have hlist_prod : ∀ (L : List (CoordIdx M k)) (u : Fin k → M.G),
        (L.map (fun idx => ((coordFn M idx u : ℝ) : ℂ))).prod =
        ∏ t : Fin L.length, ((coordFn M (L.get t) u : ℝ) : ℂ) := by
      intro L u
      induction L with
      | nil => simp
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, ih]
        exact (Fin.prod_univ_succ (fun t : Fin (a :: l).length =>
          ((coordFn M ((a :: l).get t) u : ℝ) : ℂ))).symm
    have hhaar0 : ∫ u : Fin k → M.G, star (f u) * f u ∂lam = 0 := by
      have hfun : (fun u : Fin k → M.G => star (f u) * f u) =
          fun u => ∑ s : Fin n, coeff s * ((∏ t : Fin (α s).length, ((coordFn M ((α s).get t) u : ℝ) : ℂ)) * f u) := by
        funext u
        change (star f) u * f u = _
        rw [hstar_eq u, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hlist_prod (α s) u]; ring
      rw [hfun]
      have hint_s : ∀ s : Fin n, Integrable
          (fun u : Fin k → M.G => coeff s * ((∏ t : Fin (α s).length, ((coordFn M ((α s).get t) u : ℝ) : ℂ)) * f u)) lam :=
        fun s =>
          (continuous_const.mul ((continuous_finsetProd _ fun t _ =>
            Complex.continuous_ofReal.comp (continuous_coordFn M ((α s).get t))).mul
            f.continuous)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum _ (fun s _ => hint_s s)]
      apply Finset.sum_eq_zero
      intro s _
      rw [integral_const_mul, hall0 (α s).length (fun t => (α s).get t), mul_zero]
    have hhaar1 : (∫ u : Fin k → M.G, star (f u) * f u ∂lam).re = 1 := by
      have hfun : (fun u : Fin k → M.G => star (f u) * f u) =
          fun u => ((‖f u‖ ^ 2 : ℝ) : ℂ) := by
        funext u
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
      exact hf_norm
    rw [hhaar0, Complex.zero_re] at hhaar1
    norm_num at hhaar1
  exact exp_series_strict_pos β hβ c hc_nn hpos hsumm

/-- Two-slice finite region `Λ_01 = {(0, 2j), (1, 2j) | j < k}` (`§5.3`). -/
private def twoSliceSites (k : ℕ) : Finset LatticeSite :=
  (Finset.univ.image (fun j : Fin k => ((0 : ℤ), (2 * j.val : ℤ)))) ∪
  (Finset.univ.image (fun j : Fin k => ((1 : ℤ), (2 * j.val : ℤ))))

private lemma mem_twoSliceSites {k : ℕ} {x : LatticeSite} :
    x ∈ twoSliceSites k ↔
      (∃ j : Fin k, x = ((0 : ℤ), (2 * j.val : ℤ))) ∨
      (∃ j : Fin k, x = ((1 : ℤ), (2 * j.val : ℤ))) := by
  unfold twoSliceSites
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨j, h⟩ | ⟨j, h⟩)
    · exact Or.inl ⟨j, h.symm⟩
    · exact Or.inr ⟨j, h.symm⟩
  · rintro (⟨j, h⟩ | ⟨j, h⟩)
    · exact Or.inl ⟨j, h.symm⟩
    · exact Or.inr ⟨j, h.symm⟩

private lemma dlrSubgraph_unpinned_twoSlice {M : PCMGroupRep} {β : ℝ} (hβ : 0 ≤ β)
    (k : ℕ) (ω : LatticeConfig M.G) :
    (dlrSubgraph M hβ (twoSliceSites k) ω).unpinned = twoSliceSites k := by
  ext x
  simp only [FiniteSubgraphData.unpinned, dlrSubgraph, Finset.mem_sdiff, Finset.mem_union,
    latticeBoundary]
  tauto

private lemma measurable_uncurry_main {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {φ : β → γ → δ} (hφ : Measurable (Function.uncurry φ))
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => φ (f x) (g x)) :=
  hφ.comp (hf.prodMk hg)

private lemma measurable_interaction_main {α : Type*} [MeasurableSpace α] (M : PCMGroupRep)
    {f g : α → M.G} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => M.interaction (f x) (g x)) := by
  have hcont : Continuous (Function.uncurry M.interaction) := by
    unfold Function.uncurry PCMGroupRep.interaction frobInner
    refine Complex.continuous_re.comp ?_
    change Continuous (fun p : M.G × M.G => ∑ i : Fin M.repDim, ((M.ρ p.1)ᴴ * M.ρ p.2) i i)
    refine continuous_finsetSum _ fun i _ => ?_
    have h1 : Continuous (fun p : M.G × M.G => (M.ρ p.1)ᴴ) :=
      continuous_pi fun r => continuous_pi fun c =>
        continuous_star.comp ((continuous_apply r).comp ((continuous_apply c).comp
          (M.ρ_continuous.comp continuous_fst)))
    have h2 : Continuous (fun p : M.G × M.G => M.ρ p.2) := M.ρ_continuous.comp continuous_snd
    exact (continuous_apply i).comp ((continuous_apply i).comp (h1.matrix_mul h2))
  exact measurable_uncurry_main hcont.measurable hf hg

/-- Inverse-Boltzmann positive-time `G_eff`-invariant multiplier on `k` spaced sites `(0, 2j)`:
`m(ω) = exp(-β ∑_j (Φ(ω(0, 2j), ω(1, 2j)) + Φ(ω(0, 2j), ω(0, 2j+1)) + Φ(ω(0, 2j), ω(0, 2j-1))))`. -/
private noncomputable def twoSliceMult (M : PCMGroupRep) (β : ℝ) (k : ℕ)
    (ω : LatticeConfig M.G) : ℝ :=
  Real.exp (-β * ∑ j : Fin k,
    (M.interaction (ω (0, (2 * j.val : ℤ))) (ω (1, (2 * j.val : ℤ))) +
     M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) + 1)) +
     M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) - 1))))

private lemma twoSliceMult_geff_inv (M : PCMGroupRep) (β : ℝ) (k : ℕ)
    (q : EffectiveGroup M.G) (ω : LatticeConfig M.G) :
    twoSliceMult M β k (effectiveActConfig q ω) = twoSliceMult M β k ω := by
  unfold twoSliceMult
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [effectiveActConfig, interaction_geff_inv]

set_option maxHeartbeats 800000 in
/-- Complete proof helper for Theorem 1.1(c) (`thm_1_1_c_sector_occurrence_and_gap`). -/
public theorem thm_1_1_c_sector_occurrence_and_gap_helper (M : PCMGroupRep)
    {β : ℝ} (hβ : 0 < β) (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure)
    (π : EffectiveIrrep M) (hπ : π.IsNontrivial)
    (hChargedLtOne : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1)
    (R : TypeRealization M π) :
    H_sector M μ hInv π ≠ ⊥ ∧
    0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) ∧
    restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) < 1 ∧
    0 < spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) := by
  have : IsProbabilityMeasure μ.measure := μ.gibbs.isProb
  have hlt1 : restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) < 1 :=
    lt_of_le_of_lt (restrictedOpNorm_mono (transferOp M μ) (H_sector_le_H_charged M μ hInv π hπ))
      hChargedLtOne
  -- Construct a G_eff-intertwiner Ψ : π.V →ₗ[ℂ] ReflectionHilbert M μ using R.htype and twoSliceMult
  set k := R.k
  rcases R.htype with ⟨Φ₀, v₀, hf_eq, hΦ_poly, hΦ_eq⟩
  set A_mult : Finset LatticeSite :=
    Finset.univ.biUnion fun j : Fin k =>
      {((0 : ℤ), (2 * j.val : ℤ)), ((1 : ℤ), (2 * j.val : ℤ)),
       ((0 : ℤ), (2 * j.val : ℤ) + 1), ((0 : ℤ), (2 * j.val : ℤ) - 1)}
  have hA_mult_pos : ∀ x ∈ A_mult, 0 ≤ x.1 := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨j, _, hxj⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxj
    rcases hxj with rfl | rfl | rfl | rfl <;> norm_num
  have hmult_meas : Measurable (twoSliceMult M β k) := by
    unfold twoSliceMult
    refine Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum _ fun j _ => ?_))
    have m1 := measurable_interaction_main M
      (measurable_eval_lattice M ((0 : ℤ), (2 * j.val : ℤ)))
      (measurable_eval_lattice M ((1 : ℤ), (2 * j.val : ℤ)))
    have m2 := measurable_interaction_main M
      (measurable_eval_lattice M ((0 : ℤ), (2 * j.val : ℤ)))
      (measurable_eval_lattice M ((0 : ℤ), (2 * j.val : ℤ) + 1))
    have m3 := measurable_interaction_main M
      (measurable_eval_lattice M ((0 : ℤ), (2 * j.val : ℤ)))
      (measurable_eval_lattice M ((0 : ℤ), (2 * j.val : ℤ) - 1))
    exact (m1.add m2).add m3
  have hmult_bdd : ∀ ω : LatticeConfig M.G,
      twoSliceMult M β k ω ≤ Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) := by
    intro ω
    unfold twoSliceMult
    apply Real.exp_le_exp.mpr
    have hsum : -(3 * (k : ℝ) * (M.repDim : ℝ)) ≤
        ∑ j : Fin k,
          (M.interaction (ω (0, (2 * j.val : ℤ))) (ω (1, (2 * j.val : ℤ))) +
           M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) + 1)) +
           M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) - 1))) := by
      have hle : ∑ _j : Fin k, (-(3 * (M.repDim : ℝ))) ≤
          ∑ j : Fin k,
            (M.interaction (ω (0, (2 * j.val : ℤ))) (ω (1, (2 * j.val : ℤ))) +
             M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) + 1)) +
             M.interaction (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) - 1))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h1 := neg_le_of_abs_le (interaction_abs_le_repDim M (ω (0, (2 * j.val : ℤ))) (ω (1, (2 * j.val : ℤ))))
        have h2 := neg_le_of_abs_le (interaction_abs_le_repDim M (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) + 1)))
        have h3 := neg_le_of_abs_le (interaction_abs_le_repDim M (ω (0, (2 * j.val : ℤ))) (ω (0, (2 * j.val : ℤ) - 1)))
        linarith
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      linarith
    nlinarith
  have hmult_supp : ∀ ω₁ ω₂ : LatticeConfig M.G, (∀ x ∈ A_mult, ω₁ x = ω₂ x) →
      twoSliceMult M β k ω₁ = twoSliceMult M β k ω₂ := by
    intro ω₁ ω₂ h
    unfold twoSliceMult
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ω₁ (0, (2 * j.val : ℤ)) = ω₂ (0, (2 * j.val : ℤ)) :=
      h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
    have h1 : ω₁ (1, (2 * j.val : ℤ)) = ω₂ (1, (2 * j.val : ℤ)) :=
      h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
    have h2 : ω₁ (0, (2 * j.val : ℤ) + 1) = ω₂ (0, (2 * j.val : ℤ) + 1) :=
      h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
    have h3 : ω₁ (0, (2 * j.val : ℤ) - 1) = ω₂ (0, (2 * j.val : ℤ) - 1) :=
      h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)
    rw [h0, h1, h2, h3]
  set read0 : LatticeConfig M.G → (Fin k → M.G) := fun ω j => ω (0, (2 * j.val : ℤ))
  have hread0_meas : Measurable read0 :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply ((0 : ℤ), (2 * j.val : ℤ))
  let mkObs : π.V → PosObs M := fun v =>
    { toFun := fun ω => ((twoSliceMult M β k ω : ℝ) : ℂ) * Φ₀ v (read0 ω)
      meas := (Complex.continuous_ofReal.measurable.comp hmult_meas).mul
        ((Φ₀ v).continuous.measurable.comp hread0_meas)
      supp := ⟨A_mult, hA_mult_pos, fun ω₁ ω₂ h => by
        dsimp only
        rw [hmult_supp ω₁ ω₂ h]
        congr 2
        funext j
        exact h _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, by simp⟩)⟩
      bdd := by
        have hcomp : IsCompact (Set.range (fun u : Fin k → M.G => ‖Φ₀ v u‖)) :=
          isCompact_range (continuous_norm.comp (Φ₀ v).continuous)
        rcases hcomp.bddAbove with ⟨Cv, hCv⟩
        set C := max 0 Cv
        refine ⟨Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) * C, by positivity, fun ω => ?_⟩
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by unfold twoSliceMult; exact le_of_lt (Real.exp_pos _))]
        exact mul_le_mul (hmult_bdd ω) (le_trans (hCv ⟨read0 ω, rfl⟩) (le_max_right _ _))
          (norm_nonneg _) (le_of_lt (Real.exp_pos _)) }
  let Ψ : π.V →ₗ[ℂ] ReflectionHilbert M μ :=
    { toFun := fun v => embedPosObs M μ (PosObsSpace.ofPosObs (mkObs v))
      map_add' := fun v₁ v₂ => by
        rw [← map_add]
        congr 1; apply PosObs.ext; funext ω
        change ((twoSliceMult M β k ω : ℝ) : ℂ) * (Φ₀ (v₁ + v₂)) (read0 ω) =
          ((twoSliceMult M β k ω : ℝ) : ℂ) * (Φ₀ v₁) (read0 ω) +
          ((twoSliceMult M β k ω : ℝ) : ℂ) * (Φ₀ v₂) (read0 ω)
        rw [map_add, ContinuousMap.add_apply]; ring
      map_smul' := fun c v => by
        rw [← map_smul]
        congr 1; apply PosObs.ext; funext ω
        change ((twoSliceMult M β k ω : ℝ) : ℂ) * (Φ₀ (c • v)) (read0 ω) =
          c * (((twoSliceMult M β k ω : ℝ) : ℂ) * (Φ₀ v) (read0 ω))
        rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul]; ring }
  have hΨ_int : ∀ q u, Ψ (π.rep q u) = geffOp M μ hInv q (Ψ u) := by
    intro q u
    dsimp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [geffOp_embed]
    congr 1; apply PosObs.ext; funext ω
    change ((twoSliceMult M β k ω : ℝ) : ℂ) * Φ₀ (π.rep q u) (read0 ω) =
      ((twoSliceMult M β k (effectiveActConfig q⁻¹ ω) : ℝ) : ℂ) *
        Φ₀ u (read0 (effectiveActConfig q⁻¹ ω))
    rw [twoSliceMult_geff_inv, hΦ_eq q u (read0 ω)]
    rfl
  set F : PosObs M := mkObs v₀
  set w : ReflectionHilbert M μ := Ψ v₀
  have hw_mem : w ∈ H_sector M μ hInv π :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ψ, v₀, hΨ_int, rfl⟩)
  -- Show 0 < (inner ℂ w (transferOp M μ w)).re via two-slice DLR conditioning on twoSliceSites k
  have hinner_pos : 0 < (inner ℂ w (transferOp M μ w)).re := by
    have hinner_eq : inner ℂ w (transferOp M μ w) =
        ∫ ω, star (F.toFun (siteReflect ω)) * (shiftPosObs M F).toFun ω ∂μ.measure := by
      dsimp only [w, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [transferOp_embed, embedPosObs_inner]
      rfl
    rw [hinner_eq]
    set G_obs : LocalObs M.G := fun ω => star (F.toFun (siteReflect ω)) * (shiftPosObs M F).toFun ω
    have hG_meas : Measurable G_obs :=
      (continuous_star.measurable.comp (F.meas.comp (measurable_siteReflect M))).mul
        (shiftPosObs M F).meas
    rcases F.bdd with ⟨CF, hCF, hFb⟩
    have hG_bdd : BoundedObs (CF * CF) G_obs := fun ω => by
      dsimp only [G_obs]; rw [norm_mul, norm_star]
      exact mul_le_mul (hFb _) (hFb _) (norm_nonneg _) hCF
    have hdlr := μ.gibbs.dlr_eq (twoSliceSites k) G_obs (fun _ => 1) (CF * CF) 1
      hG_meas measurable_const hG_bdd (fun _ => by simp) (fun _ _ _ => rfl)
    have hlhs : ∫ ω, G_obs ω ∂μ.measure = ∫ ω, G_obs ω * 1 ∂μ.measure := by
      congr 1; funext ω; ring
    have hrhs : ∫ ω, finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs * 1 ∂μ.measure =
        ∫ ω, finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs ∂μ.measure := by
      congr 1; funext ω; ring
    rw [hlhs, hdlr, hrhs]
    -- Strictly positive double-Haar integral I_pos
    set I_pos : ℝ := (∫ u : Fin k → M.G, ∫ v : Fin k → M.G,
      ((Real.exp (β * ∑ j : Fin k, M.interaction (u j) (v j)) : ℝ) : ℂ) *
        star ((Φ₀ v₀) u) * (Φ₀ v₀) v
      ∂(M.productHaar (Fin k)) ∂(M.productHaar (Fin k))).re
    have hI_pos : 0 < I_pos :=
      two_slice_positivity_integral_pos M hβ (Φ₀ v₀) (hΦ_poly v₀) (by
        have hfun : (fun u => ‖(Φ₀ v₀) u‖ ^ 2) = fun u => ‖R.f u‖ ^ 2 := by
          funext u; rw [hf_eq u]
        unfold haarL2Sq; rw [hfun]; exact R.hhaar)
    set c_low : ℝ := Real.exp (-(7 * (k : ℝ) * β * (M.repDim : ℝ)))
    have hc_low_pos : 0 < c_low := Real.exp_pos _
    -- Pointwise lower bound: ∀ ω, c_low * I_pos ≤ (finVolExpect M (dlrSubgraph ... ω) G_obs).re
    have hpt_lower : ∀ ω : LatticeConfig M.G,
        c_low * I_pos ≤
          (finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs).re := by
      intro ω
      classical
      set Λ := twoSliceSites k
      set bdyΛ := latticeBoundary Λ
      set G_sub := dlrSubgraph M (le_of_lt hβ) Λ ω
      have hdisj : Disjoint Λ bdyΛ := Finset.disjoint_sdiff
      have hunp : G_sub.unpinned = Λ := dlrSubgraph_unpinned_twoSlice (le_of_lt hβ) k ω
      set E_bdy : ℝ :=
        ∑ x ∈ bdyΛ,
          ((if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) +
           (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))
      -- Bijection e01 : Fin k ⊕ Fin k ≃ {x // x ∈ G_sub.unpinned}
      let e01 : Fin k ⊕ Fin k ≃ {x // x ∈ G_sub.unpinned} :=
        { toFun := fun s => match s with
            | Sum.inl j => ⟨(0, (2 * j.val : ℤ)), by
                rw [hunp, mem_twoSliceSites]; exact Or.inl ⟨j, rfl⟩⟩
            | Sum.inr j => ⟨(1, (2 * j.val : ℤ)), by
                rw [hunp, mem_twoSliceSites]; exact Or.inr ⟨j, rfl⟩⟩
          invFun := fun y =>
            let hy : y.1 ∈ Λ := (Finset.ext_iff.mp hunp y.1).mp y.2
            if h0 : y.1.1 = 0 then
              Sum.inl ⟨(y.1.2 / 2).toNat, by
                rcases mem_twoSliceSites.mp hy with ⟨j, hj⟩ | ⟨j, hj⟩
                · rw [hj]; dsimp only; omega
                · rw [hj] at h0; norm_num at h0⟩
            else
              Sum.inr ⟨(y.1.2 / 2).toNat, by
                rcases mem_twoSliceSites.mp hy with ⟨j, hj⟩ | ⟨j, hj⟩
                · rw [hj] at h0; exact (h0 rfl).elim
                · rw [hj]; dsimp only; omega⟩
          left_inv := fun s => by
            cases s with
            | inl j =>
              dsimp only
              simp only [↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
            | inr j =>
              dsimp only
              have h10 : (1 : ℤ) ≠ 0 := by norm_num
              simp only [h10, ↓reduceDIte]
              congr 1; apply Fin.ext; dsimp only; omega
          right_inv := fun y => by
            have hy : y.1 ∈ Λ := (Finset.ext_iff.mp hunp y.1).mp y.2
            rcases mem_twoSliceSites.mp hy with ⟨j, hj⟩ | ⟨j, hj⟩
            · apply Subtype.ext
              dsimp only
              have h0 : y.1.1 = 0 := by rw [hj]
              simp only [h0, ↓reduceDIte]
              rw [hj]; ext
              dsimp only; omega
            · apply Subtype.ext
              dsimp only
              have h10 : y.1.1 ≠ 0 := by rw [hj]; norm_num
              simp only [h10, ↓reduceDIte]
              rw [hj]; ext
              dsimp only; omega }
      -- Exact edge cancellation & upper bound on finVolBoltzmann M G_sub η
      have hboltz_props : ∀ η : {x // x ∈ G_sub.unpinned} → M.G,
          let ω' := G_sub.extendConfig η
          finVolBoltzmann M G_sub η * twoSliceMult M β k (siteReflect ω') *
            twoSliceMult M β k (shiftLattice 1 0 ω') =
            Real.exp E_bdy * Real.exp (β * ∑ j : Fin k,
              M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ)))) ∧
          finVolBoltzmann M G_sub η ≤ Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)) := by
        intro η
        set ω' := G_sub.extendConfig η
        have hω'_out : ∀ x : LatticeSite, x ∉ Λ → ω' x = ω x := by
          intro x hx
          have hx' : x ∉ G_sub.unpinned := by rwa [hunp]
          dsimp only [ω', FiniteSubgraphData.extendConfig]
          simp [hx']
          rfl
        have hnot_odd : ∀ (a : ℤ) (j : Fin k), (a, (2 * j.val : ℤ) + 1) ∉ Λ ∧
            (a, (2 * j.val : ℤ) - 1) ∉ Λ := by
          intro a j
          constructor <;> (intro h; rcases mem_twoSliceSites.mp h with ⟨j', hj'⟩ | ⟨j', hj'⟩ <;>
            (have := congrArg Prod.snd hj'; dsimp only at this; omega))
        have hnot_m1 : ∀ j : Fin k, ((-1 : ℤ), (2 * j.val : ℤ)) ∉ Λ := by
          intro j h; rcases mem_twoSliceSites.mp h with ⟨j', hj'⟩ | ⟨j', hj'⟩ <;>
            (have := congrArg Prod.fst hj'; dsimp only at this; norm_num at this)
        have hnot_2 : ∀ j : Fin k, ((2 : ℤ), (2 * j.val : ℤ)) ∉ Λ := by
          intro j h; rcases mem_twoSliceSites.mp h with ⟨j', hj'⟩ | ⟨j', hj'⟩ <;>
            (have := congrArg Prod.fst hj'; dsimp only at this; norm_num at this)
        have hmem_bdy : ∀ x : LatticeSite, x ∉ Λ →
            ((x.1 + 1, x.2) ∈ Λ ∨ (x.1 - 1, x.2) ∈ Λ ∨ (x.1, x.2 + 1) ∈ Λ ∨ (x.1, x.2 - 1) ∈ Λ) →
            x ∈ bdyΛ := by
          intro x hx hnbr
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ?_, hx⟩
          rcases hnbr with h | h | h | h
          · exact ⟨(x.1 + 1, x.2), h, by simp⟩
          · exact ⟨(x.1 - 1, x.2), h, by simp⟩
          · exact ⟨(x.1, x.2 + 1), h, by simp⟩
          · exact ⟨(x.1, x.2 - 1), h, by simp⟩
        -- Express the full Boltzmann exponent as E_bdy + 7k explicit edges
        set f_dlr : LatticeSite → ℝ := fun x =>
          (if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) +
          (if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0)
        have hexp_exact : ∑ x ∈ G_sub.sites, f_dlr x =
            E_bdy +
            β * ∑ j : Fin k,
              (M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) +
               M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
               M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
               M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)) +
               M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
               M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) +
               M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ)))) := by
          have hsplit : ∑ x ∈ G_sub.sites, f_dlr x = (∑ x ∈ Λ, f_dlr x) + (∑ x ∈ bdyΛ, f_dlr x) :=
            Finset.sum_union hdisj
          -- Part A: ∑ x ∈ Λ, f_dlr x
          have hΛ_disj : Disjoint
              (Finset.univ.image (fun j : Fin k => ((0 : ℤ), (2 * j.val : ℤ))))
              (Finset.univ.image (fun j : Fin k => ((1 : ℤ), (2 * j.val : ℤ)))) := by
            rw [Finset.disjoint_left]
            intro x hx0 hx1
            rcases Finset.mem_image.mp hx0 with ⟨j0, _, rfl⟩
            rcases Finset.mem_image.mp hx1 with ⟨j1, _, h⟩
            have := congrArg Prod.fst h; norm_num at this
          have hΛ_eq : ∑ x ∈ Λ, f_dlr x =
              β * ∑ j : Fin k,
                (M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1))) := by
            change ∑ x ∈ _ ∪ _, f_dlr x = _
            rw [Finset.sum_union hΛ_disj,
                Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Prod.snd h; dsimp only at this; omega)),
                Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Prod.snd h; dsimp only at this; omega)),
                ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            have h10 : ((1 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.sites :=
              Finset.mem_union_left bdyΛ (mem_twoSliceSites.mpr (Or.inr ⟨j, rfl⟩))
            have h0p : ((0 : ℤ), (2 * j.val : ℤ) + 1) ∈ G_sub.sites :=
              Finset.mem_union_right Λ (hmem_bdy _ (hnot_odd 0 j).1 (Or.inr (Or.inr (Or.inr (by
                have : (2 * j.val : ℤ) + 1 - 1 = (2 * j.val : ℤ) := by omega
                rw [this]; exact mem_twoSliceSites.mpr (Or.inl ⟨j, rfl⟩))))))
            have h20 : ((2 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.sites :=
              Finset.mem_union_right Λ (hmem_bdy _ (hnot_2 j) (Or.inr (Or.inl (by
                norm_num; exact mem_twoSliceSites.mpr (Or.inr ⟨j, rfl⟩)))))
            have h1p : ((1 : ℤ), (2 * j.val : ℤ) + 1) ∈ G_sub.sites :=
              Finset.mem_union_right Λ (hmem_bdy _ (hnot_odd 1 j).1 (Or.inr (Or.inr (Or.inr (by
                have : (2 * j.val : ℤ) + 1 - 1 = (2 * j.val : ℤ) := by omega
                rw [this]; exact mem_twoSliceSites.mpr (Or.inr ⟨j, rfl⟩))))))
            dsimp only [f_dlr]
            have hz1 : ((0 : ℤ) + 1, (2 * j.val : ℤ)) = ((1 : ℤ), (2 * j.val : ℤ)) := by norm_num
            have hz2 : ((1 : ℤ) + 1, (2 * j.val : ℤ)) = ((2 : ℤ), (2 * j.val : ℤ)) := by norm_num
            rw [hz1, hz2]
            simp only [h10, h0p, h20, h1p, ↓reduceIte]
            ring
          -- Part B: ∑ x ∈ bdyΛ, f_dlr x - E_bdy
          have hbdy_eq : (∑ x ∈ bdyΛ, f_dlr x) - E_bdy =
              β * ∑ j : Fin k,
                (M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ)))) := by
            dsimp only [E_bdy]
            rw [← Finset.sum_sub_distrib]
            have hsplit2 :
                ∑ x ∈ bdyΛ, (f_dlr x -
                  ((if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) +
                   (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))) =
                (∑ x ∈ bdyΛ,
                  ((if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
                   (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0))) +
                (∑ x ∈ bdyΛ,
                  ((if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
                   (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0))) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by dsimp only [f_dlr]; ring
            rw [hsplit2]
            -- X-entry sum = ∑ j, β * interaction (ω' (-1, 2j)) (ω' (0, 2j))
            have hEX_eq :
                ∑ x ∈ bdyΛ,
                  ((if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
                   (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0)) =
                ∑ j : Fin k, β * M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) := by
              set SX : Finset LatticeSite := Finset.univ.image (fun j : Fin k => ((-1 : ℤ), (2 * j.val : ℤ)))
              have hSX_sub : SX ⊆ bdyΛ := by
                intro x hx
                rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
                exact hmem_bdy _ (hnot_m1 j) (Or.inl (by norm_num; exact mem_twoSliceSites.mpr (Or.inl ⟨j, rfl⟩)))
              have hzero : ∀ x ∈ bdyΛ, x ∉ SX →
                  (if (x.1 + 1, x.2) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) -
                  (if (x.1 + 1, x.2) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1 + 1, x.2)) else 0) = 0 := by
                intro x hx hxS
                have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hx).2
                have hy_notΛ : (x.1 + 1, x.2) ∉ Λ := by
                  intro hmem
                  rcases mem_twoSliceSites.mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩
                  · apply hxS; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
                    ext
                    · have := congrArg Prod.fst hj; dsimp only at this; omega
                    · have := congrArg Prod.snd hj; dsimp only at this; omega
                  · apply hx_notΛ; apply mem_twoSliceSites.mpr; left; refine ⟨j, ?_⟩
                    ext
                    · have := congrArg Prod.fst hj; dsimp only at this; omega
                    · have := congrArg Prod.snd hj; dsimp only at this; omega
                have hiff : (x.1 + 1, x.2) ∈ G_sub.sites ↔ (x.1 + 1, x.2) ∈ bdyΛ := by
                  change (x.1 + 1, x.2) ∈ Λ ∪ bdyΛ ↔ _; simp [hy_notΛ]
                rw [hω'_out x hx_notΛ, hω'_out (x.1 + 1, x.2) hy_notΛ]
                by_cases hy : (x.1 + 1, x.2) ∈ bdyΛ
                · have hyS := hiff.mpr hy; simp [hy, hyS]
                · have hyS := mt hiff.mp hy; simp [hy, hyS]
              rw [← Finset.sum_subset hSX_sub hzero,
                  Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Prod.snd h; dsimp only at this; omega))]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hz : ((-1 : ℤ) + 1, (2 * j.val : ℤ)) = ((0 : ℤ), (2 * j.val : ℤ)) := by norm_num
              rw [hz]
              have hyΛ : ((0 : ℤ), (2 * j.val : ℤ)) ∈ Λ := mem_twoSliceSites.mpr (Or.inl ⟨j, rfl⟩)
              have hyS : ((0 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.sites := Finset.mem_union_left bdyΛ hyΛ
              have hy_notB : ((0 : ℤ), (2 * j.val : ℤ)) ∉ bdyΛ := Finset.disjoint_left.mp hdisj hyΛ
              simp [hyS, hy_notB]
            -- Y-entry sum = ∑ j, (β * interaction (0, 2j-1) (0, 2j) + β * interaction (1, 2j-1) (1, 2j))
            have hEY_eq :
                ∑ x ∈ bdyΛ,
                  ((if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
                   (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0)) =
                ∑ j : Fin k,
                  (β * M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) +
                   β * M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ)))) := by
              set SY0 : Finset LatticeSite := Finset.univ.image (fun j : Fin k => ((0 : ℤ), (2 * j.val : ℤ) - 1))
              set SY1 : Finset LatticeSite := Finset.univ.image (fun j : Fin k => ((1 : ℤ), (2 * j.val : ℤ) - 1))
              have hSY_disj : Disjoint SY0 SY1 := by
                rw [Finset.disjoint_left]
                intro x hx0 hx1
                rcases Finset.mem_image.mp hx0 with ⟨j0, _, rfl⟩
                rcases Finset.mem_image.mp hx1 with ⟨j1, _, h⟩
                have := congrArg Prod.fst h; norm_num at this
              have hSY_sub : SY0 ∪ SY1 ⊆ bdyΛ := by
                intro x hx
                rcases Finset.mem_union.mp hx with hx0 | hx1
                · rcases Finset.mem_image.mp hx0 with ⟨j, _, rfl⟩
                  exact hmem_bdy _ (hnot_odd 0 j).2 (Or.inr (Or.inr (Or.inl (by
                    have : (2 * j.val : ℤ) - 1 + 1 = (2 * j.val : ℤ) := by omega
                    rw [this]; exact mem_twoSliceSites.mpr (Or.inl ⟨j, rfl⟩)))))
                · rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
                  exact hmem_bdy _ (hnot_odd 1 j).2 (Or.inr (Or.inr (Or.inl (by
                    have : (2 * j.val : ℤ) - 1 + 1 = (2 * j.val : ℤ) := by omega
                    rw [this]; exact mem_twoSliceSites.mpr (Or.inr ⟨j, rfl⟩)))))
              have hzero : ∀ x ∈ bdyΛ, x ∉ SY0 ∪ SY1 →
                  (if (x.1, x.2 + 1) ∈ G_sub.sites then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0) -
                  (if (x.1, x.2 + 1) ∈ bdyΛ then β * M.interaction (ω x) (ω (x.1, x.2 + 1)) else 0) = 0 := by
                intro x hx hxS
                have hx_notΛ : x ∉ Λ := (Finset.mem_sdiff.mp hx).2
                have hy_notΛ : (x.1, x.2 + 1) ∉ Λ := by
                  intro hmem
                  apply hxS
                  rcases mem_twoSliceSites.mp hmem with ⟨j, hj⟩ | ⟨j, hj⟩
                  · apply Finset.mem_union_left; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
                    ext
                    · have := congrArg Prod.fst hj; dsimp only at this; omega
                    · have := congrArg Prod.snd hj; dsimp only at this; omega
                  · apply Finset.mem_union_right; refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
                    ext
                    · have := congrArg Prod.fst hj; dsimp only at this; omega
                    · have := congrArg Prod.snd hj; dsimp only at this; omega
                have hiff : (x.1, x.2 + 1) ∈ G_sub.sites ↔ (x.1, x.2 + 1) ∈ bdyΛ := by
                  change (x.1, x.2 + 1) ∈ Λ ∪ bdyΛ ↔ _; simp [hy_notΛ]
                rw [hω'_out x hx_notΛ, hω'_out (x.1, x.2 + 1) hy_notΛ]
                by_cases hy : (x.1, x.2 + 1) ∈ bdyΛ
                · have hyS := hiff.mpr hy; simp [hy, hyS]
                · have hyS := mt hiff.mp hy; simp [hy, hyS]
              rw [← Finset.sum_subset hSY_sub hzero, Finset.sum_union hSY_disj,
                  Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Prod.snd h; dsimp only at this; omega)),
                  Finset.sum_image (fun i _ j _ h => Fin.ext (by have := congrArg Prod.snd h; dsimp only at this; omega)),
                  ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hz0 : ((0 : ℤ), (2 * j.val : ℤ) - 1 + 1) = ((0 : ℤ), (2 * j.val : ℤ)) := by ext <;> norm_num
              have hz1 : ((1 : ℤ), (2 * j.val : ℤ) - 1 + 1) = ((1 : ℤ), (2 * j.val : ℤ)) := by ext <;> norm_num
              rw [hz0, hz1]
              have hy0Λ : ((0 : ℤ), (2 * j.val : ℤ)) ∈ Λ := mem_twoSliceSites.mpr (Or.inl ⟨j, rfl⟩)
              have hy1Λ : ((1 : ℤ), (2 * j.val : ℤ)) ∈ Λ := mem_twoSliceSites.mpr (Or.inr ⟨j, rfl⟩)
              have hy0S : ((0 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.sites := Finset.mem_union_left bdyΛ hy0Λ
              have hy1S : ((1 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.sites := Finset.mem_union_left bdyΛ hy1Λ
              have hy0B : ((0 : ℤ), (2 * j.val : ℤ)) ∉ bdyΛ := Finset.disjoint_left.mp hdisj hy0Λ
              have hy1B : ((1 : ℤ), (2 * j.val : ℤ)) ∉ bdyΛ := Finset.disjoint_left.mp hdisj hy1Λ
              simp [hy0S, hy1S, hy0B, hy1B]
            rw [hEX_eq, hEY_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hsplit]
          have hadd : (∑ x ∈ Λ, f_dlr x) + (∑ x ∈ bdyΛ, f_dlr x) =
              E_bdy + ((∑ x ∈ Λ, f_dlr x) + ((∑ x ∈ bdyΛ, f_dlr x) - E_bdy)) := by ring
          rw [hadd, hΛ_eq, hbdy_eq, ← mul_add, ← Finset.sum_add_distrib]
          congr 2; refine Finset.sum_congr rfl fun j _ => by ring
        have hboltz_eq : finVolBoltzmann M G_sub η = Real.exp (∑ x ∈ G_sub.sites, f_dlr x) := rfl
        constructor
        · -- Cancellation with twoSliceMult(θ ω') * twoSliceMult(τ ω')
          rw [hboltz_eq, hexp_exact]
          unfold twoSliceMult
          rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          have htheta : ∀ j : Fin k,
              M.interaction (siteReflect ω' (0, (2 * j.val : ℤ))) (siteReflect ω' (1, (2 * j.val : ℤ))) +
              M.interaction (siteReflect ω' (0, (2 * j.val : ℤ))) (siteReflect ω' (0, (2 * j.val : ℤ) + 1)) +
              M.interaction (siteReflect ω' (0, (2 * j.val : ℤ))) (siteReflect ω' (0, (2 * j.val : ℤ) - 1)) =
              M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
              M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
              M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) := by
            intro j
            simp only [siteReflect, neg_zero]
            rw [interaction_symm M (ω' (0, (2 * j.val : ℤ))) (ω' (-1, (2 * j.val : ℤ))),
                interaction_symm M (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) - 1))]
          have htau : ∀ j : Fin k,
              M.interaction (shiftLattice 1 0 ω' (0, (2 * j.val : ℤ))) (shiftLattice 1 0 ω' (1, (2 * j.val : ℤ))) +
              M.interaction (shiftLattice 1 0 ω' (0, (2 * j.val : ℤ))) (shiftLattice 1 0 ω' (0, (2 * j.val : ℤ) + 1)) +
              M.interaction (shiftLattice 1 0 ω' (0, (2 * j.val : ℤ))) (shiftLattice 1 0 ω' (0, (2 * j.val : ℤ) - 1)) =
              M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
              M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)) +
              M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ))) := by
            intro j
            simp only [shiftLattice, zero_add, add_zero]
            have h11 : (1 : ℤ) + 1 = 2 := by norm_num
            rw [h11, interaction_symm M (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) - 1))]
          simp_rw [htheta, htau]
          have hcancel :
              (∑ j : Fin k,
                (M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ))))) -
              (∑ j : Fin k,
                (M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))))) -
              (∑ j : Fin k,
                (M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ))))) =
              ∑ j : Fin k, M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) := by
            rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [← hcancel]; ring
        · -- Upper bound finVolBoltzmann M G_sub η ≤ exp(E_bdy + 7 k β repDim)
          rw [hboltz_eq, hexp_exact]
          apply Real.exp_le_exp.mpr
          have hsum_le :
              ∑ j : Fin k,
                (M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)) +
                 M.interaction (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))) +
                 M.interaction (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ)))) ≤
              7 * (k : ℝ) * (M.repDim : ℝ) := by
            calc _ ≤ ∑ _j : Fin k, (7 * (M.repDim : ℝ)) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have h1 := le_of_abs_le (interaction_abs_le_repDim M (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))))
                  have h2 := le_of_abs_le (interaction_abs_le_repDim M (ω' (0, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ) + 1)))
                  have h3 := le_of_abs_le (interaction_abs_le_repDim M (ω' (1, (2 * j.val : ℤ))) (ω' (2, (2 * j.val : ℤ))))
                  have h4 := le_of_abs_le (interaction_abs_le_repDim M (ω' (1, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ) + 1)))
                  have h5 := le_of_abs_le (interaction_abs_le_repDim M (ω' (-1, (2 * j.val : ℤ))) (ω' (0, (2 * j.val : ℤ))))
                  have h6 := le_of_abs_le (interaction_abs_le_repDim M (ω' (0, (2 * j.val : ℤ) - 1)) (ω' (0, (2 * j.val : ℤ))))
                  have h7 := le_of_abs_le (interaction_abs_le_repDim M (ω' (1, (2 * j.val : ℤ) - 1)) (ω' (1, (2 * j.val : ℤ))))
                  linarith
              _ = 7 * (k : ℝ) * (M.repDim : ℝ) := by simp; ring
          nlinarith
      -- Change variables from {x // x ∈ G_sub.unpinned} → M.G to (Fin k → M.G) × (Fin k → M.G)
      set lam := M.productHaar (Fin k)
      have hlam_prob : IsProbabilityMeasure lam := inferInstance
      have : IsFiniteMeasureOnCompacts lam := inferInstance
      have hlam_prod_prob : IsProbabilityMeasure (lam.prod lam) := Measure.prod.instIsProbabilityMeasure lam lam
      have : IsFiniteMeasureOnCompacts (lam.prod lam) := inferInstance
      set φ01 : ((Fin k → M.G) × (Fin k → M.G)) ≃ ({x // x ∈ G_sub.unpinned} → M.G) :=
        (Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm.trans
          (Equiv.piCongrLeft (fun _ => M.G) e01)
      have hmp01 : MeasurePreserving φ01 (lam.prod lam) (M.productHaar {x // x ∈ G_sub.unpinned}) :=
        (measurePreserving_piCongrLeft (fun _ => M.haarProb) e01).comp
          (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin k => M.haarProb))
      have hφ01_meas : Measurable φ01 := by
        refine measurable_pi_iff.mpr fun y => ?_
        cases h : e01.symm y with
        | inl j =>
          have hfun : (fun p : (Fin k → M.G) × (Fin k → M.G) => φ01 p y) = fun p => p.1 j := by
            funext p
            have h1 := Equiv.piCongrLeft_apply_apply (fun _ => M.G) e01
              ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p) (e01.symm y)
            rw [e01.apply_symm_apply] at h1
            change (Equiv.piCongrLeft (fun _ => M.G) e01
              ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p)) y = p.1 j
            rw [h1, h]; rfl
          rw [hfun]
          exact (measurable_pi_apply j).comp measurable_fst
        | inr j =>
          have hfun : (fun p : (Fin k → M.G) × (Fin k → M.G) => φ01 p y) = fun p => p.2 j := by
            funext p
            have h1 := Equiv.piCongrLeft_apply_apply (fun _ => M.G) e01
              ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p) (e01.symm y)
            rw [e01.apply_symm_apply] at h1
            change (Equiv.piCongrLeft (fun _ => M.G) e01
              ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p)) y = p.2 j
            rw [h1, h]; rfl
          rw [hfun]
          exact (measurable_pi_apply j).comp measurable_snd
      have hread_01 : ∀ (p : (Fin k → M.G) × (Fin k → M.G)) (j : Fin k),
          G_sub.extendConfig (φ01 p) (0, (2 * j.val : ℤ)) = p.1 j ∧
          G_sub.extendConfig (φ01 p) (1, (2 * j.val : ℤ)) = p.2 j := by
        intro p j
        constructor
        · dsimp only [FiniteSubgraphData.extendConfig]
          have hx : ((0 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.unpinned := (e01 (Sum.inl j)).2
          simp only [hx, ↓reduceDIte]
          have h1 := Equiv.piCongrLeft_apply_apply (fun _ => M.G) e01
            ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p) (Sum.inl j)
          exact h1
        · dsimp only [FiniteSubgraphData.extendConfig]
          have hx : ((1 : ℤ), (2 * j.val : ℤ)) ∈ G_sub.unpinned := (e01 (Sum.inr j)).2
          simp only [hx, ↓reduceDIte]
          have h1 := Equiv.piCongrLeft_apply_apply (fun _ => M.G) e01
            ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => M.G)).symm p) (Sum.inr j)
          exact h1
      -- Measurability of finVolBoltzmann M G_sub and G_obs ∘ extendConfig
      have hext_meas : ∀ z : LatticeSite,
          Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η z) := by
        intro z; unfold FiniteSubgraphData.extendConfig
        by_cases hzu : z ∈ G_sub.unpinned
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if hx : z ∈ G_sub.unpinned then η ⟨z, hx⟩ else G_sub.pinValues z) =
              fun η => η ⟨z, hzu⟩ := by funext η; simp [hzu]
          rw [hfun]; exact measurable_pi_apply (⟨z, hzu⟩ : {x // x ∈ G_sub.unpinned})
        · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
              if hx : z ∈ G_sub.unpinned then η ⟨z, hx⟩ else G_sub.pinValues z) =
              fun _ => G_sub.pinValues z := by funext η; simp [hzu]
          rw [hfun]; exact measurable_const
      have hboltz_meas : Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => finVolBoltzmann M G_sub η) := by
        unfold finVolBoltzmann
        refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_)
        · by_cases hx : (x.1 + 1, x.2) ∈ G_sub.sites
          · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
                if (x.1 + 1, x.2) ∈ G_sub.sites then
                  G_sub.edgeCoupling x (x.1 + 1, x.2) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
                else 0) = fun η =>
                  G_sub.edgeCoupling x (x.1 + 1, x.2) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2)) := by
              funext η; simp [hx]
            rw [hfun]
            exact measurable_const.mul (measurable_interaction_main M (hext_meas x) (hext_meas (x.1 + 1, x.2)))
          · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
                if (x.1 + 1, x.2) ∈ G_sub.sites then
                  G_sub.edgeCoupling x (x.1 + 1, x.2) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2))
                else 0) = fun _ => 0 := by funext η; simp [hx]
            rw [hfun]; exact measurable_const
        · by_cases hx : (x.1, x.2 + 1) ∈ G_sub.sites
          · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
                if (x.1, x.2 + 1) ∈ G_sub.sites then
                  G_sub.edgeCoupling x (x.1, x.2 + 1) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
                else 0) = fun η =>
                  G_sub.edgeCoupling x (x.1, x.2 + 1) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1)) := by
              funext η; simp [hx]
            rw [hfun]
            exact measurable_const.mul (measurable_interaction_main M (hext_meas x) (hext_meas (x.1, x.2 + 1)))
          · have hfun : (fun η : {x // x ∈ G_sub.unpinned} → M.G =>
                if (x.1, x.2 + 1) ∈ G_sub.sites then
                  G_sub.edgeCoupling x (x.1, x.2 + 1) *
                    M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1))
                else 0) = fun _ => 0 := by funext η; simp [hx]
            rw [hfun]; exact measurable_const
      have hZ_pos : 0 < finVolZ M G_sub := by
        unfold finVolZ
        have hlo : ∀ η, Real.exp (E_bdy - 7 * (k : ℝ) * β * (M.repDim : ℝ)) ≤ finVolBoltzmann M G_sub η := by
          intro η
          have h1 := (hboltz_props η).1
          have h2 : twoSliceMult M β k (siteReflect (G_sub.extendConfig η)) ≤
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) := hmult_bdd _
          have h3 : twoSliceMult M β k (shiftLattice 1 0 (G_sub.extendConfig η)) ≤
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) := hmult_bdd _
          have h4 : Real.exp (-(k : ℝ) * β * (M.repDim : ℝ)) ≤
              Real.exp (β * ∑ j : Fin k, M.interaction (G_sub.extendConfig η (0, (2 * j.val : ℤ)))
                (G_sub.extendConfig η (1, (2 * j.val : ℤ)))) := by
            apply Real.exp_le_exp.mpr
            have hs : -((k : ℝ) * (M.repDim : ℝ)) ≤ ∑ j : Fin k,
                M.interaction (G_sub.extendConfig η (0, (2 * j.val : ℤ)))
                  (G_sub.extendConfig η (1, (2 * j.val : ℤ))) := by
              calc -((k : ℝ) * (M.repDim : ℝ)) = ∑ _j : Fin k, (-(M.repDim : ℝ)) := by simp
                _ ≤ _ := Finset.sum_le_sum fun j _ => neg_le_of_abs_le (interaction_abs_le_repDim M _ _)
            nlinarith
          have hmul_le : finVolBoltzmann M G_sub η *
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) *
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) ≥
              Real.exp E_bdy * Real.exp (-(k : ℝ) * β * (M.repDim : ℝ)) := by
            have hbf_nn : 0 ≤ finVolBoltzmann M G_sub η := le_of_lt (Real.exp_pos _)
            have htw_nn : 0 ≤ twoSliceMult M β k (shiftLattice 1 0 (G_sub.extendConfig η)) :=
              le_of_lt (Real.exp_pos _)
            have ha := mul_le_mul_of_nonneg_left h2 hbf_nn
            have hb := mul_le_mul ha h3 htw_nn (mul_nonneg hbf_nn (le_of_lt (Real.exp_pos _)))
            have hc := mul_le_mul_of_nonneg_left h4 (le_of_lt (Real.exp_pos E_bdy))
            linarith
          have hcancel : Real.exp (E_bdy - 7 * (k : ℝ) * β * (M.repDim : ℝ)) *
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) *
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) =
              Real.exp E_bdy * Real.exp (-(k : ℝ) * β * (M.repDim : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hpos_m : 0 < Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) *
              Real.exp (3 * (k : ℝ) * β * (M.repDim : ℝ)) := by positivity
          nlinarith
        have hint : Integrable (fun η => finVolBoltzmann M G_sub η) (M.productHaar {x // x ∈ G_sub.unpinned}) :=
          (integrable_const (Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)))).mono'
            hboltz_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun η => by
              rw [Real.norm_of_nonneg (by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _))]
              exact (hboltz_props η).2)
        have hmono := integral_mono (integrable_const _) hint hlo
        simp only [integral_const, probReal_univ, one_smul] at hmono
        exact lt_of_lt_of_le (Real.exp_pos _) hmono
      have hZ_le : finVolZ M G_sub ≤ Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)) := by
        unfold finVolZ
        have hint : Integrable (fun η => finVolBoltzmann M G_sub η) (M.productHaar {x // x ∈ G_sub.unpinned}) :=
          (integrable_const (Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)))).mono'
            hboltz_meas.aestronglyMeasurable
            (Filter.Eventually.of_forall fun η => by
              rw [Real.norm_of_nonneg (by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _))]
              exact (hboltz_props η).2)
        have hmono := integral_mono hint (integrable_const _) (fun η => (hboltz_props η).2)
        simpa only [integral_const, probReal_univ, one_smul] using hmono
      -- Evaluate numerator via hmp01.map_eq + integral_map + integral_prod
      have hnum_eq :
          (∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
            ∂(M.productHaar {x // x ∈ G_sub.unpinned})).re =
          Real.exp E_bdy * I_pos := by
        have hG_ext_meas : Measurable (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_obs (G_sub.extendConfig η)) :=
          hG_meas.comp (measurable_pi_iff.mpr hext_meas)
        set g_η : ({x // x ∈ G_sub.unpinned} → M.G) → ℂ :=
          fun η => ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
        have hg_η_meas : Measurable g_η :=
          (Complex.continuous_ofReal.measurable.comp hboltz_meas).mul hG_ext_meas
        change (∫ η, g_η η ∂(M.productHaar {x // x ∈ G_sub.unpinned})).re = _
        rw [← hmp01.map_eq, integral_map hφ01_meas.aemeasurable hg_η_meas.aestronglyMeasurable]
        have hfun : (fun p : (Fin k → M.G) × (Fin k → M.G) =>
            ((finVolBoltzmann M G_sub (φ01 p) : ℝ) : ℂ) * G_obs (G_sub.extendConfig (φ01 p))) =
            fun p => ((Real.exp E_bdy : ℝ) : ℂ) *
              (((Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) : ℝ) : ℂ) *
                star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2) := by
          funext p
          set ω' := G_sub.extendConfig (φ01 p)
          have hcanc := (hboltz_props (φ01 p)).1
          have hread_θ : read0 (siteReflect ω') = p.1 := by
            funext j; simp only [read0, siteReflect, neg_zero]; exact (hread_01 p j).1
          have hread_τ : read0 (shiftLattice 1 0 ω') = p.2 := by
            funext j; simp only [read0, shiftLattice, zero_add, add_zero]; exact (hread_01 p j).2
          have hG_val : G_obs ω' =
              ((twoSliceMult M β k (siteReflect ω') * twoSliceMult M β k (shiftLattice 1 0 ω') : ℝ) : ℂ) *
                star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2 := by
            dsimp only [G_obs, F, mkObs, shiftPosObs, LinearMap.coe_mk, AddHom.coe_mk]
            rw [hread_θ, hread_τ, star_mul', Complex.star_def, Complex.conj_ofReal]
            push_cast; ring
          rw [hG_val]
          have hrearr : ((finVolBoltzmann M G_sub (φ01 p) : ℝ) : ℂ) *
              (((twoSliceMult M β k (siteReflect ω') * twoSliceMult M β k (shiftLattice 1 0 ω') : ℝ) : ℂ) *
                star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2) =
              ((finVolBoltzmann M G_sub (φ01 p) * twoSliceMult M β k (siteReflect ω') *
                twoSliceMult M β k (shiftLattice 1 0 ω') : ℝ) : ℂ) *
                star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2 := by
            push_cast; ring
          rw [hrearr, hcanc]
          have hsum_eq : ∑ j : Fin k, M.interaction (ω' (0, (2 * j.val : ℤ))) (ω' (1, (2 * j.val : ℤ))) =
              ∑ j : Fin k, M.interaction (p.1 j) (p.2 j) :=
            Finset.sum_congr rfl fun j _ => by dsimp only [ω']; rw [(hread_01 p j).1, (hread_01 p j).2]
          rw [hsum_eq]
          push_cast; ring
        rw [hfun, integral_const_mul]
        have hint_p : Integrable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
            ((Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) : ℝ) : ℂ) *
              star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2) (lam.prod lam) := by
          have hK_meas : Measurable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
              ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) :=
            Finset.measurable_sum _ fun j _ =>
              measurable_interaction_main M
                ((measurable_pi_apply j).comp measurable_fst)
                ((measurable_pi_apply j).comp measurable_snd)
          have hm : Measurable (fun p : (Fin k → M.G) × (Fin k → M.G) =>
              ((Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) : ℝ) : ℂ) *
                star ((Φ₀ v₀) p.1) * (Φ₀ v₀) p.2) :=
            ((Complex.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul hK_meas))).mul
              (continuous_star.measurable.comp ((Φ₀ v₀).continuous.measurable.comp measurable_fst))).mul
              ((Φ₀ v₀).continuous.measurable.comp measurable_snd)
          refine (integrable_const (Real.exp (β * ((k : ℝ) * (M.repDim : ℝ))) * R.supNorm ^ 2)).mono'
            hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
          rw [norm_mul, norm_mul, norm_star, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt (Real.exp_pos _)), ← hf_eq p.1, ← hf_eq p.2]
          have hsum_le : ∑ j : Fin k, M.interaction (p.1 j) (p.2 j) ≤ (k : ℝ) * (M.repDim : ℝ) := by
            calc _ ≤ ∑ _j : Fin k, (M.repDim : ℝ) :=
                  Finset.sum_le_sum fun j _ => le_of_abs_le (interaction_abs_le_repDim M _ _)
              _ = (k : ℝ) * (M.repDim : ℝ) := by simp
          have he : Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) ≤
              Real.exp (β * ((k : ℝ) * (M.repDim : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hβ))
          have hf2 : ‖R.f p.1‖ * ‖R.f p.2‖ ≤ R.supNorm ^ 2 := by
            rw [sq]; exact mul_le_mul (R.hbound p.1) (R.hbound p.2) (norm_nonneg _) (by linarith [R.hsup])
          calc Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) * ‖R.f p.1‖ * ‖R.f p.2‖
              = Real.exp (β * ∑ j : Fin k, M.interaction (p.1 j) (p.2 j)) * (‖R.f p.1‖ * ‖R.f p.2‖) := by ring
            _ ≤ Real.exp (β * ((k : ℝ) * (M.repDim : ℝ))) * R.supNorm ^ 2 :=
                mul_le_mul he hf2 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_of_lt (Real.exp_pos _))
        rw [integral_prod _ hint_p, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      unfold finVolExpect
      rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hnum_eq]
      have hratio : c_low ≤ (finVolZ M G_sub)⁻¹ * Real.exp E_bdy := by
        have h1 : (Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)))⁻¹ ≤ (finVolZ M G_sub)⁻¹ :=
          inv_anti₀ hZ_pos hZ_le
        have h2 : (Real.exp (E_bdy + 7 * (k : ℝ) * β * (M.repDim : ℝ)))⁻¹ * Real.exp E_bdy = c_low := by
          dsimp only [c_low]; rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
        have h3 := mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos E_bdy))
        linarith
      calc c_low * I_pos ≤ ((finVolZ M G_sub)⁻¹ * Real.exp E_bdy) * I_pos :=
            mul_le_mul_of_nonneg_right hratio (le_of_lt hI_pos)
        _ = (finVolZ M G_sub)⁻¹ * (Real.exp E_bdy * I_pos) := by ring
    -- Integrate hpt_lower over μ (handling integrability cleanly: if not integrable, contradiction?
    -- Wait: we need integrability of ω ↦ finVolExpect M (dlrSubgraph ... ω) G_obs to use hpt_lower!
    -- Actually, finVolExpect depends ONLY on the finite boundary bdyΛ of twoSliceSites k and is CONTINUOUS!)
    have hdlr_int : Integrable (fun ω => finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs) μ.measure := by
      have hbdd_e : ∀ ω, ‖finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs‖ ≤ CF * CF := by
        intro ω
        set G_sub := dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω
        have hZ_pos_ω : 0 < finVolZ M G_sub := by
          -- Reuse bounded-below continuity on compact G^{unpinned}
          have hne_zero : 0 < (finVolExpect M G_sub G_obs).re ∨ finVolZ M G_sub ≠ 0 := by
            left; exact lt_of_lt_of_le (mul_pos hc_low_pos hI_pos) (hpt_lower ω)
          -- Actually prove 0 < finVolZ M G_sub directly in 5 lines!
          unfold finVolZ
          set M_e := (G_sub.sites.card : ℝ) * 2 * β * (M.repDim : ℝ)
          have hlo : ∀ η, Real.exp (-M_e) ≤ finVolBoltzmann M G_sub η := by
            intro η; unfold finVolBoltzmann; apply Real.exp_le_exp.mpr
            have h1 : ∑ _x ∈ G_sub.sites, (-(β * (M.repDim : ℝ)) + -(β * (M.repDim : ℝ))) ≤
                ∑ x ∈ G_sub.sites,
                  ((if (x.1 + 1, x.2) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1 + 1, x.2) *
                      M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2)) else 0) +
                   (if (x.1, x.2 + 1) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1, x.2 + 1) *
                      M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1)) else 0)) := by
              refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
              · split_ifs
                · have hc := neg_le_of_abs_le (interaction_abs_le_repDim M (G_sub.extendConfig η x)
                    (G_sub.extendConfig η (x.1 + 1, x.2)))
                  change -(β * (M.repDim : ℝ)) ≤ β * _; nlinarith
                · have : 0 ≤ β * (M.repDim : ℝ) := by positivity
                  linarith
              · split_ifs
                · have hc := neg_le_of_abs_le (interaction_abs_le_repDim M (G_sub.extendConfig η x)
                    (G_sub.extendConfig η (x.1, x.2 + 1)))
                  change -(β * (M.repDim : ℝ)) ≤ β * _; nlinarith
                · have : 0 ≤ β * (M.repDim : ℝ) := by positivity
                  linarith
            simp only [Finset.sum_const, nsmul_eq_mul] at h1
            dsimp only [M_e]; linarith
          have hhi : ∀ η, finVolBoltzmann M G_sub η ≤ Real.exp M_e := by
            intro η; unfold finVolBoltzmann; apply Real.exp_le_exp.mpr
            have h1 : ∑ x ∈ G_sub.sites,
                  ((if (x.1 + 1, x.2) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1 + 1, x.2) *
                      M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1 + 1, x.2)) else 0) +
                   (if (x.1, x.2 + 1) ∈ G_sub.sites then G_sub.edgeCoupling x (x.1, x.2 + 1) *
                      M.interaction (G_sub.extendConfig η x) (G_sub.extendConfig η (x.1, x.2 + 1)) else 0)) ≤
                ∑ _x ∈ G_sub.sites, (β * (M.repDim : ℝ) + β * (M.repDim : ℝ)) := by
              refine Finset.sum_le_sum fun x _ => add_le_add ?_ ?_
              · split_ifs
                · have hc := le_of_abs_le (interaction_abs_le_repDim M (G_sub.extendConfig η x)
                    (G_sub.extendConfig η (x.1 + 1, x.2)))
                  change β * _ ≤ β * (M.repDim : ℝ); nlinarith
                · positivity
              · split_ifs
                · have hc := le_of_abs_le (interaction_abs_le_repDim M (G_sub.extendConfig η x)
                    (G_sub.extendConfig η (x.1, x.2 + 1)))
                  change β * _ ≤ β * (M.repDim : ℝ); nlinarith
                · positivity
            simp only [Finset.sum_const, nsmul_eq_mul] at h1
            dsimp only [M_e]; linarith
          have hint_b : Integrable (finVolBoltzmann M G_sub) (M.productHaar {x // x ∈ G_sub.unpinned}) := by
            have hc_ext : ∀ z, Continuous (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η z) := by
              intro z; unfold FiniteSubgraphData.extendConfig
              by_cases hzu : z ∈ G_sub.unpinned
              · simp only [hzu, ↓reduceDIte]; exact continuous_apply (⟨z, hzu⟩ : {x // x ∈ G_sub.unpinned})
              · simp only [hzu, ↓reduceDIte]; exact continuous_const
            have hcont : Continuous (finVolBoltzmann M G_sub) := by
              unfold finVolBoltzmann
              refine Real.continuous_exp.comp (continuous_finsetSum _ fun x _ => Continuous.add ?_ ?_)
              · by_cases hx : (x.1 + 1, x.2) ∈ G_sub.sites
                · simp only [hx, ↓reduceIte]
                  exact continuous_const.mul (continuous_interaction_comp M (hc_ext x) (hc_ext (x.1 + 1, x.2)))
                · simp only [hx, ↓reduceIte]; exact continuous_const
              · by_cases hx : (x.1, x.2 + 1) ∈ G_sub.sites
                · simp only [hx, ↓reduceIte]
                  exact continuous_const.mul (continuous_interaction_comp M (hc_ext x) (hc_ext (x.1, x.2 + 1)))
                · simp only [hx, ↓reduceIte]; exact continuous_const
            exact continuous_integrable_prob (M.productHaar {x // x ∈ G_sub.unpinned}) inferInstance hcont
          have hmono := integral_mono (integrable_const _) hint_b hlo
          simp only [integral_const, probReal_univ, one_smul] at hmono
          exact lt_of_lt_of_le (Real.exp_pos _) hmono
        unfold finVolExpect
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hZ_pos_ω)]
        have hnum_le : ‖∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
            ∂(M.productHaar {x // x ∈ G_sub.unpinned})‖ ≤ finVolZ M G_sub * (CF * CF) := by
          calc ‖∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
                ∂(M.productHaar {x // x ∈ G_sub.unpinned})‖
              ≤ ∫ η, ‖((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)‖
                ∂(M.productHaar {x // x ∈ G_sub.unpinned}) := norm_integral_le_integral_norm _
            _ ≤ ∫ η, finVolBoltzmann M G_sub η * (CF * CF)
                ∂(M.productHaar {x // x ∈ G_sub.unpinned}) := by
                have hint_b : Integrable (fun η => finVolBoltzmann M G_sub η * (CF * CF))
                    (M.productHaar {x // x ∈ G_sub.unpinned}) := by
                  have hc_ext : ∀ z, Continuous (fun η : {x // x ∈ G_sub.unpinned} → M.G => G_sub.extendConfig η z) := by
                    intro z; unfold FiniteSubgraphData.extendConfig
                    by_cases hzu : z ∈ G_sub.unpinned
                    · simp only [hzu, ↓reduceDIte]; exact continuous_apply (⟨z, hzu⟩ : {x // x ∈ G_sub.unpinned})
                    · simp only [hzu, ↓reduceDIte]; exact continuous_const
                  have hcont : Continuous (fun η => finVolBoltzmann M G_sub η) := by
                    unfold finVolBoltzmann
                    refine Real.continuous_exp.comp (continuous_finsetSum _ fun x _ => Continuous.add ?_ ?_)
                    · by_cases hx : (x.1 + 1, x.2) ∈ G_sub.sites
                      · simp only [hx, ↓reduceIte]
                        exact continuous_const.mul (continuous_interaction_comp M (hc_ext x) (hc_ext (x.1 + 1, x.2)))
                      · simp only [hx, ↓reduceIte]; exact continuous_const
                    · by_cases hx : (x.1, x.2 + 1) ∈ G_sub.sites
                      · simp only [hx, ↓reduceIte]
                        exact continuous_const.mul (continuous_interaction_comp M (hc_ext x) (hc_ext (x.1, x.2 + 1)))
                      · simp only [hx, ↓reduceIte]; exact continuous_const
                  exact (continuous_integrable_prob (M.productHaar {x // x ∈ G_sub.unpinned}) inferInstance hcont).mul_const (CF * CF)
                refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  hint_b (Filter.Eventually.of_forall fun η => ?_)
                dsimp only
                rw [norm_mul, Complex.norm_real,
                    Real.norm_of_nonneg (by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _))]
                exact mul_le_mul_of_nonneg_left (hG_bdd _)
                  (by unfold finVolBoltzmann; exact le_of_lt (Real.exp_pos _))
            _ = finVolZ M G_sub * (CF * CF) := integral_mul_const _ _
        calc (finVolZ M G_sub)⁻¹ * ‖∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
              ∂(M.productHaar {x // x ∈ G_sub.unpinned})‖
            ≤ (finVolZ M G_sub)⁻¹ * (finVolZ M G_sub * (CF * CF)) :=
              mul_le_mul_of_nonneg_left hnum_le (inv_nonneg.mpr (le_of_lt hZ_pos_ω))
          _ = CF * CF := inv_mul_cancel_left₀ (ne_of_gt hZ_pos_ω) _
      -- Measurability of ω ↦ finVolExpect M (dlrSubgraph ... ω) G_obs via fixed-unpinned Fubini!
      have hdlr_meas : Measurable (fun ω => finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs) := by
        -- Notice unpinned = twoSliceSites k does not depend on ω!
        set Λ := twoSliceSites k
        have hunp_eq : ∀ ω, (dlrSubgraph M (le_of_lt hβ) Λ ω).unpinned = Λ :=
          fun ω => dlrSubgraph_unpinned_twoSlice (le_of_lt hβ) k ω
        let extFun : LatticeConfig M.G → ({x // x ∈ Λ} → M.G) → LatticeConfig M.G :=
          fun ω η x => if hx : x ∈ Λ then η ⟨x, hx⟩ else ω x
        have hext_joint : Measurable (Function.uncurry extFun) := by
          refine measurable_pi_iff.mpr fun x => ?_
          dsimp only [Function.uncurry, extFun]
          by_cases hx : x ∈ Λ
          · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                if h : x ∈ Λ then p.2 ⟨x, h⟩ else p.1 x) = fun p => p.2 ⟨x, hx⟩ := by
              funext p; simp [hx]
            rw [hfun]; exact (measurable_pi_apply (⟨x, hx⟩ : {y // y ∈ Λ})).comp measurable_snd
          · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                if h : x ∈ Λ then p.2 ⟨x, h⟩ else p.1 x) = fun p => p.1 x := by
              funext p; simp [hx]
            rw [hfun]; exact (measurable_pi_apply x).comp measurable_fst
        let boltzFun : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) → ℝ := fun p =>
          let ω' := extFun p.1 p.2
          Real.exp (∑ x ∈ Λ ∪ latticeBoundary Λ,
            ((if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ω' x) (ω' (x.1 + 1, x.2)) else 0) +
             (if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then β * M.interaction (ω' x) (ω' (x.1, x.2 + 1)) else 0)))
        have hboltz_joint : Measurable boltzFun := by
          dsimp only [boltzFun]
          refine Real.continuous_exp.measurable.comp (Finset.measurable_sum _ fun x _ => Measurable.add ?_ ?_)
          · by_cases hx : (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ
            · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                  if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
                    β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1 + 1, x.2)) else 0) =
                  fun p => β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1 + 1, x.2)) := by
                funext p; simp [hx]
              rw [hfun]
              exact measurable_const.mul (measurable_interaction_main M
                ((measurable_pi_apply x).comp hext_joint)
                ((measurable_pi_apply (x.1 + 1, x.2)).comp hext_joint))
            · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                  if (x.1 + 1, x.2) ∈ Λ ∪ latticeBoundary Λ then
                    β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1 + 1, x.2)) else 0) =
                  fun _ => 0 := by funext p; simp [hx]
              rw [hfun]; exact measurable_const
          · by_cases hx : (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ
            · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                  if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
                    β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1, x.2 + 1)) else 0) =
                  fun p => β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1, x.2 + 1)) := by
                funext p; simp [hx]
              rw [hfun]
              exact measurable_const.mul (measurable_interaction_main M
                ((measurable_pi_apply x).comp hext_joint)
                ((measurable_pi_apply (x.1, x.2 + 1)).comp hext_joint))
            · have hfun : (fun p : LatticeConfig M.G × ({x // x ∈ Λ} → M.G) =>
                  if (x.1, x.2 + 1) ∈ Λ ∪ latticeBoundary Λ then
                    β * M.interaction (extFun p.1 p.2 x) (extFun p.1 p.2 (x.1, x.2 + 1)) else 0) =
                  fun _ => 0 := by funext p; simp [hx]
              rw [hfun]; exact measurable_const
        have hfinVol_eq : (fun ω => finVolExpect M (dlrSubgraph M (le_of_lt hβ) Λ ω) G_obs) =
            fun ω => ((∫ η : {x // x ∈ Λ} → M.G, boltzFun (ω, η) ∂(M.productHaar {x // x ∈ Λ}) : ℝ) : ℂ)⁻¹ *
              ∫ η : {x // x ∈ Λ} → M.G, ((boltzFun (ω, η) : ℝ) : ℂ) * G_obs (extFun ω η)
                ∂(M.productHaar {x // x ∈ Λ}) := by
          funext ω
          set G_sub := dlrSubgraph M (le_of_lt hβ) Λ ω
          let eΛ : {x // x ∈ Λ} ≃ {x // x ∈ G_sub.unpinned} :=
            Equiv.subtypeEquivRight (fun x => (Finset.ext_iff.mp (hunp_eq ω) x).symm)
          have hmpΛ := measurePreserving_piCongrLeft (fun _ => M.haarProb) eΛ
          have hφΛ_meas : Measurable (Equiv.piCongrLeft (fun _ => M.G) eΛ) :=
            measurable_pi_iff.mpr fun y => by
              have hfun : (fun η : {x // x ∈ Λ} → M.G => (Equiv.piCongrLeft (fun _ => M.G) eΛ η) y) =
                  fun η => η (eΛ.symm y) := by
                funext η
                have h := Equiv.piCongrLeft_apply_apply (fun _ => M.G) eΛ η (eΛ.symm y)
                rwa [eΛ.apply_symm_apply] at h
              rw [hfun]; exact measurable_pi_apply (eΛ.symm y)
          have hext_eq : ∀ η : {x // x ∈ Λ} → M.G,
              G_sub.extendConfig (MeasurableEquiv.piCongrLeft (fun _ => M.G) eΛ η) = extFun ω η := by
            intro η; funext x
            dsimp only [FiniteSubgraphData.extendConfig, extFun]
            by_cases hx : x ∈ Λ
            · have hx' : x ∈ G_sub.unpinned := (Finset.ext_iff.mp (hunp_eq ω) x).mpr hx
              simp only [hx, hx', ↓reduceDIte]
              exact Equiv.piCongrLeft_apply_apply (fun _ => M.G) eΛ η ⟨x, hx⟩
            · have hx' : x ∉ G_sub.unpinned := fun h => hx ((Finset.ext_iff.mp (hunp_eq ω) x).mp h)
              simp only [hx, hx', ↓reduceDIte]; rfl
          have hZ_change : finVolZ M G_sub =
              ∫ η : {x // x ∈ Λ} → M.G, boltzFun (ω, η) ∂(M.productHaar {x // x ∈ Λ}) := by
            unfold finVolZ
            set gZ : ({x // x ∈ G_sub.unpinned} → M.G) → ℝ := fun η => finVolBoltzmann M G_sub η
            have hgZ_meas : AEStronglyMeasurable gZ (Measure.map (MeasurableEquiv.piCongrLeft (fun _ => M.G) eΛ) (M.productHaar {x // x ∈ Λ})) := by
              set back : ({x // x ∈ G_sub.unpinned} → M.G) → ({x // x ∈ Λ} → M.G) := fun η y => η (eΛ y)
              have hback_meas : Measurable back := measurable_pi_iff.mpr fun y => measurable_pi_apply (eΛ y)
              have hm1 : Measurable (fun η => boltzFun (ω, back η)) :=
                hboltz_joint.comp (measurable_const.prodMk hback_meas)
              exact hm1.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun η => by
                dsimp only [gZ, finVolBoltzmann, boltzFun, back]
                have hback : G_sub.extendConfig η = extFun ω (fun y => η (eΛ y)) := by
                  funext x; dsimp only [FiniteSubgraphData.extendConfig, extFun]
                  by_cases hx : x ∈ Λ
                  · have hx' : x ∈ G_sub.unpinned := (Finset.ext_iff.mp (hunp_eq ω) x).mpr hx
                    simp only [hx, hx', ↓reduceDIte]; rfl
                  · have hx' : x ∉ G_sub.unpinned := fun h => hx ((Finset.ext_iff.mp (hunp_eq ω) x).mp h)
                    simp only [hx, hx', ↓reduceDIte]; rfl
                rw [hback]; rfl)
            change ∫ η, gZ η ∂(M.productHaar {x // x ∈ G_sub.unpinned}) = _
            unfold PCMGroupRep.productHaar at hgZ_meas ⊢
            rw [← hmpΛ.map_eq, integral_map (MeasurableEquiv.measurable _).aemeasurable hgZ_meas]
            congr 1; funext η; dsimp only [gZ, finVolBoltzmann, boltzFun]; rw [hext_eq η]; rfl
          have hnum_change :
              ∫ η, ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
                ∂(M.productHaar {x // x ∈ G_sub.unpinned}) =
              ∫ η : {x // x ∈ Λ} → M.G, ((boltzFun (ω, η) : ℝ) : ℂ) * G_obs (extFun ω η)
                ∂(M.productHaar {x // x ∈ Λ}) := by
            set gN : ({x // x ∈ G_sub.unpinned} → M.G) → ℂ :=
              fun η => ((finVolBoltzmann M G_sub η : ℝ) : ℂ) * G_obs (G_sub.extendConfig η)
            have hgN_meas : AEStronglyMeasurable gN (Measure.map (MeasurableEquiv.piCongrLeft (fun _ => M.G) eΛ) (M.productHaar {x // x ∈ Λ})) := by
              set back : ({x // x ∈ G_sub.unpinned} → M.G) → ({x // x ∈ Λ} → M.G) := fun η y => η (eΛ y)
              have hback_meas : Measurable back := measurable_pi_iff.mpr fun y => measurable_pi_apply (eΛ y)
              have hm1 : Measurable (fun η => ((boltzFun (ω, back η) : ℝ) : ℂ) * G_obs (extFun ω (back η))) :=
                (Complex.continuous_ofReal.measurable.comp (hboltz_joint.comp (measurable_const.prodMk hback_meas))).mul
                  (hG_meas.comp (hext_joint.comp (measurable_const.prodMk hback_meas)))
              exact hm1.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun η => by
                dsimp only [gN, finVolBoltzmann, boltzFun, back]
                have hback : G_sub.extendConfig η = extFun ω (fun y => η (eΛ y)) := by
                  funext x; dsimp only [FiniteSubgraphData.extendConfig, extFun]
                  by_cases hx : x ∈ Λ
                  · have hx' : x ∈ G_sub.unpinned := (Finset.ext_iff.mp (hunp_eq ω) x).mpr hx
                    simp only [hx, hx', ↓reduceDIte]; rfl
                  · have hx' : x ∉ G_sub.unpinned := fun h => hx ((Finset.ext_iff.mp (hunp_eq ω) x).mp h)
                    simp only [hx, hx', ↓reduceDIte]; rfl
                rw [hback]; rfl)
            change ∫ η, gN η ∂(M.productHaar {x // x ∈ G_sub.unpinned}) = _
            unfold PCMGroupRep.productHaar at hgN_meas ⊢
            rw [← hmpΛ.map_eq, integral_map (MeasurableEquiv.measurable _).aemeasurable hgN_meas]
            congr 1; funext η; dsimp only [gN, finVolBoltzmann, boltzFun]; rw [hext_eq η]; rfl
          unfold finVolExpect
          rw [hZ_change, hnum_change]
        rw [hfinVol_eq]
        have hmZ : Measurable (fun ω => ∫ η : {x // x ∈ Λ} → M.G, boltzFun (ω, η)
            ∂(M.productHaar {x // x ∈ Λ})) :=
          hboltz_joint.stronglyMeasurable.integral_prod_right'.measurable
        have hmN : Measurable (fun ω => ∫ η : {x // x ∈ Λ} → M.G,
            ((boltzFun (ω, η) : ℝ) : ℂ) * G_obs (extFun ω η)
            ∂(M.productHaar {x // x ∈ Λ})) :=
          ((Complex.continuous_ofReal.measurable.comp hboltz_joint).mul
            (hG_meas.comp hext_joint)).stronglyMeasurable.integral_prod_right'.measurable
        exact ((Complex.continuous_ofReal.measurable.comp hmZ).inv).mul hmN
      exact (integrable_const (CF * CF)).mono' hdlr_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall hbdd_e)
    have hre_eq : (∫ ω, finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs ∂μ.measure).re =
        ∫ ω, (finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs).re ∂μ.measure :=
      (Complex.reCLM.integral_comp_comm hdlr_int).symm
    rw [hre_eq]
    have hmono := integral_mono (integrable_const (c_low * I_pos))
      (Complex.reCLM.integrable_comp hdlr_int) hpt_lower
    have hconst : ∫ _ω, c_low * I_pos ∂μ.measure = c_low * I_pos := by simp
    change 0 < ∫ ω, Complex.reCLM (finVolExpect M (dlrSubgraph M (le_of_lt hβ) (twoSliceSites k) ω) G_obs) ∂μ.measure
    exact lt_of_lt_of_le (mul_pos hc_low_pos hI_pos) (by linarith)
  -- Deduce all 4 claims from hinner_pos and hlt1
  have hw_ne0 : w ≠ 0 := by
    intro h0; rw [h0, inner_zero_left, Complex.zero_re] at hinner_pos; linarith
  have hne_bot : H_sector M μ hInv π ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mem_bot] at hw_mem; exact hw_ne0 hw_mem
  have hr_pos : 0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) := by
    have h1 : (inner ℂ w (transferOp M μ w)).re ≤ ‖inner ℂ w (transferOp M μ w)‖ :=
      Complex.re_le_norm _
    have h2 : ‖inner ℂ w (transferOp M μ w)‖ ≤ ‖w‖ * ‖transferOp M μ w‖ :=
      norm_inner_le_norm (𝕜 := ℂ) w (transferOp M μ w)
    have h3 : ‖transferOp M μ w‖ ≤ restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) * ‖w‖ :=
      restrictedOpNorm_apply_le (transferOp M μ) (H_sector M μ hInv π) hw_mem
    have h4 : 0 < restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) * ‖w‖ ^ 2 := by
      have h5 : ‖w‖ * ‖transferOp M μ w‖ ≤
          ‖w‖ * (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π) * ‖w‖) :=
        mul_le_mul_of_nonneg_left h3 (norm_nonneg w)
      linarith
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne0)
    by_contra hle; push Not at hle
    nlinarith
  have hgap_pos : 0 < spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) := by
    unfold spectralGap
    have hlog_neg : Real.log (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) < 0 :=
      Real.log_neg hr_pos hlt1
    linarith
  exact ⟨hne_bot, hr_pos, hlt1, hgap_pos⟩

/-! ### Part 5: Theorem 1.1(d) — Uniform logarithmic mass-gap law in every fixed nontrivial sector -/

private lemma frobInner_cauchy_schwarz {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A B ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hfrob_nn : ∀ X : Matrix (Fin N) (Fin N) ℂ, 0 ≤ frobNormSq X := by
    intro X; unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ ((Xᴴ * X) i i).re
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (X j i).re, sq_nonneg (X j i).im]
  have hfrob_symm : frobInner B A = frobInner A B := by
    unfold frobInner
    have h1 : (Bᴴ * A)ᴴ = Aᴴ * B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
      rw [← Matrix.trace_conjTranspose, h1]
    rw [h2, Complex.star_def, Complex.conj_re]
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * frobNormSq A - 2 * t * frobInner A B + frobNormSq B := by
    intro t
    have hnn := hfrob_nn (((t : ℂ) • A) - B)
    have hexp : frobNormSq (((t : ℂ) • A) - B) =
        t ^ 2 * frobNormSq A - 2 * t * frobInner A B + frobNormSq B := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
      simp only [smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      have htsq2 : ((t : ℂ) * (t : ℂ)).im = 0 := by
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
      rw [htsq2, zero_mul, sub_zero]
      unfold frobInner at hfrob_symm
      rw [hfrob_symm]; ring
    linarith
  have hA := hfrob_nn A
  have hB := hfrob_nn B
  by_cases hA0 : frobNormSq A = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * t * frobInner A B + frobNormSq B := by
      intro t; have := hquad t; rw [hA0] at this; linarith
    have hAB0 : frobInner A B = 0 := by
      by_contra hne
      have := hlin ((frobNormSq B + 1) / (2 * frobInner A B))
      have hcalc : -2 * ((frobNormSq B + 1) / (2 * frobInner A B)) * frobInner A B + frobNormSq B = -1 := by
        field_simp [hne]; ring
      linarith
    rw [hAB0, hA0, Real.sqrt_zero, zero_mul]
  · have hA_pos : 0 < frobNormSq A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hquad (frobInner A B / frobNormSq A)
    have hsq : frobInner A B ^ 2 ≤ frobNormSq A * frobNormSq B := by
      have hcalc : (frobInner A B / frobNormSq A) ^ 2 * frobNormSq A -
          2 * (frobInner A B / frobNormSq A) * frobInner A B + frobNormSq B =
          (frobNormSq A * frobNormSq B - frobInner A B ^ 2) / frobNormSq A := by
        field_simp [ne_of_gt hA_pos]; ring
      rw [hcalc] at hmin
      have hnum : 0 ≤ frobNormSq A * frobNormSq B - frobInner A B ^ 2 := by
        have := (div_nonneg_iff.mp hmin)
        rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1
        · linarith
      linarith
    have hprod : (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) ^ 2 =
        frobNormSq A * frobNormSq B := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]
    have hprod_nn : 0 ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith

private lemma chordDist_triangle (M : PCMGroupRep) (u v w : M.G) :
    M.chordDist u w ≤ M.chordDist u v + M.chordDist v w := by
  unfold PCMGroupRep.chordDist
  set A := M.ρ u - M.ρ v
  set B := M.ρ v - M.ρ w
  have hsum : M.ρ u - M.ρ w = A + B := by dsimp only [A, B]; abel
  rw [hsum]
  have hfrob_nn : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq X := by
    intro X; unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    change 0 ≤ ((Xᴴ * X) i i).re
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (X j i).re, sq_nonneg (X j i).im]
  have hfrob_symm : frobInner B A = frobInner A B := by
    unfold frobInner
    have h1 : (Bᴴ * A)ᴴ = Aᴴ * B := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : (Aᴴ * B).trace = star (Bᴴ * A).trace := by
      rw [← Matrix.trace_conjTranspose, h1]
    rw [h2, Complex.star_def, Complex.conj_re]
  have hexp : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Complex.add_re]
    unfold frobInner at hfrob_symm
    linarith
  have hcs := frobInner_cauchy_schwarz A B
  have hsq : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt (hfrob_nn A), Real.sq_sqrt (hfrob_nn B)]
    linarith
  calc Real.sqrt (frobNormSq (A + B))
      ≤ Real.sqrt ((Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma finset_sum_sq_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, a i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, a i ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 =
        (s.card : ℝ) * a i ^ 2 - 2 * a i * (∑ j ∈ s, a j) + ∑ j ∈ s, a j ^ 2 := by
      intro i _
      have hsub : ∀ j ∈ s, (a i - a j) ^ 2 = a i ^ 2 - 2 * a i * a j + a j ^ 2 := fun j _ => by ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ s, 2 * a i * ∑ j ∈ s, a j = 2 * (∑ i ∈ s, a i) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h2]; ring
  linarith

/-- Block-averaged observable on `k` spatially separated `L^N × L^N` ancestral blocks
with common time origin `ox : ℤ` and spatial spacing `d_sep : ℕ`. -/
private noncomputable def ancestralBlockExpect (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (β H : ℝ) (N : ℕ)
    (ox : ℤ) (d_sep : ℕ) (k : ℕ) (g : (Fin k → M.G) → ℂ) (ω : LatticeConfig M.G) : ℂ :=
  ∫ u : Fin k → M.G, g u
    ∂(Measure.pi fun i : Fin k =>
        B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω))

private lemma measurable_readAncestralBlock (M : PCMGroupRep) (L N : ℕ) (ox oy : ℤ) :
    Measurable (fun ω : LatticeConfig M.G => readAncestralBlock (G := M.G) L N ox oy ω) :=
  measurable_pi_iff.mpr fun p => measurable_pi_apply (ox + (p.1.val : ℤ), oy + (p.2.val : ℤ))

private lemma ancestralBlockExpect_prod (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (β H : ℝ) (N : ℕ)
    (ox : ℤ) (d_sep : ℕ) (k : ℕ) (h : Fin k → C(M.G, ℂ)) (ω : LatticeConfig M.G) :
    ancestralBlockExpect M B β H N ox d_sep k (fun u => ∏ i : Fin k, h i (u i)) ω =
      ∏ i : Fin k, ∫ x : M.G, h i x
        ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) := by
  unfold ancestralBlockExpect
  exact integral_fintype_prod_eq_prod (fun i x => h i x)

private lemma ancestralBlockExpect_poly_meas_and_geff (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (β H : ℝ) (N : ℕ)
    (ox : ℤ) (d_sep : ℕ) (k : ℕ)
    (g : C(Fin k → M.G, ℂ)) (hg : g ∈ matrixPolySubalgebra M k) :
    Measurable (ancestralBlockExpect M B β H N ox d_sep k g) ∧
    (∀ (q : EffectiveGroup M.G) (ω : LatticeConfig M.G),
      ancestralBlockExpect M B β H N ox d_sep k (fun u => g (fun i => effectiveAct q (u i))) ω =
      ancestralBlockExpect M B β H N ox d_sep k g (effectiveActConfig q ω)) := by
  rcases matrixPoly_sum_prod M k g hg with ⟨n, c, h, hg_eq⟩
  have hfactor : ∀ (f : Fin k → C(M.G, ℂ)) (ω : LatticeConfig M.G),
      ancestralBlockExpect M B β H N ox d_sep k (fun u => ∏ i, f i (u i)) ω =
        ∏ i : Fin k, ∫ x, f i x
          ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) :=
    fun f ω => ancestralBlockExpect_prod M B β H N ox d_sep k f ω
  have hsum_eq : ∀ ω : LatticeConfig M.G,
      ancestralBlockExpect M B β H N ox d_sep k g ω =
        ∑ s : Fin n, c s * ∏ i : Fin k, ∫ x, h s i x
          ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) := by
    intro ω
    unfold ancestralBlockExpect
    have hfun : (fun u : Fin k → M.G => g u) =
        fun u => ∑ s : Fin n, c s * ∏ i : Fin k, h s i (u i) := funext hg_eq
    have hint_s : ∀ s : Fin n, Integrable (fun u : Fin k → M.G => c s * ∏ i : Fin k, h s i (u i))
        (Measure.pi fun i : Fin k =>
          B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) := fun s =>
      (continuous_const.mul (continuous_finsetProd _ fun i _ =>
        (h s i).continuous.comp (continuous_apply i))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hfun, integral_finsetSum _ (fun s _ => hint_s s)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_const_mul]
    congr 1
    exact ancestralBlockExpect_prod M B β H N ox d_sep k (h s) ω
  constructor
  · have hfun_ω : ancestralBlockExpect M B β H N ox d_sep k g =
        fun ω => ∑ s : Fin n, c s * ∏ i : Fin k, ∫ x, h s i x
          ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) :=
      funext hsum_eq
    rw [hfun_ω]
    refine Finset.measurable_sum _ fun s _ => measurable_const.mul (Finset.measurable_prod _ fun i _ => ?_)
    have hm1 : Measurable (fun cfg : AncestralSite B.L N → M.G =>
        ∫ x, h s i x ∂(B.ancestralKernel β H N cfg)) := by
      have hm_prod : Measurable (fun p : (AncestralSite B.L N → M.G) × M.G => h s i p.2) :=
        (h s i).continuous.measurable.comp measurable_snd
      exact (hm_prod.stronglyMeasurable.integral_kernel_prod_right' (κ := B.ancestralKernel β H N)).measurable
    exact hm1.comp (measurable_readAncestralBlock M B.L N ox ((i.val : ℤ) * (d_sep : ℤ)))
  · intro q ω
    have hcont_act : Continuous (effectiveAct q : M.G → M.G) := by
      induction q using QuotientGroup.induction_on with
      | H p =>
        change Continuous (fun u : M.G => p.1 * u * p.2⁻¹)
        exact (continuous_const.mul continuous_id).mul continuous_const
    let h_act : Fin n → Fin k → C(M.G, ℂ) :=
      fun s i => ⟨fun x => h s i (effectiveAct q x), (h s i).continuous.comp hcont_act⟩
    have hLHS : ancestralBlockExpect M B β H N ox d_sep k (fun u => g (fun i => effectiveAct q (u i))) ω =
        ∑ s : Fin n, c s * ∏ i : Fin k, ∫ x, h_act s i x
          ∂(B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) := by
      unfold ancestralBlockExpect
      have hfun : (fun u : Fin k → M.G => g (fun i => effectiveAct q (u i))) =
          fun u => ∑ s : Fin n, c s * ∏ i : Fin k, h_act s i (u i) := by
        funext u; exact hg_eq (fun i => effectiveAct q (u i))
      have hint_s : ∀ s : Fin n, Integrable (fun u : Fin k → M.G => c s * ∏ i : Fin k, h_act s i (u i))
          (Measure.pi fun i : Fin k =>
            B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)) := fun s =>
        (continuous_const.mul (continuous_finsetProd _ fun i _ =>
          (h_act s i).continuous.comp (continuous_apply i))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      rw [hfun, integral_finsetSum _ (fun s _ => hint_s s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_const_mul]
      congr 1
      exact ancestralBlockExpect_prod M B β H N ox d_sep k (h_act s) ω
    rw [hLHS, hsum_eq (effectiveActConfig q ω)]
    refine Finset.sum_congr rfl fun s _ => congrArg (c s * ·) (Finset.prod_congr rfl fun i _ => ?_)
    exact B.ancestral_geff_equivariant β H N q (h s i)
      (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)

private def singleBlockSites (L N : ℕ) (ox oy : ℤ) : Finset LatticeSite :=
  ((Finset.range (L ^ N)) ×ˢ (Finset.range (L ^ N))).image (fun p => (ox + (p.1 : ℤ), oy + (p.2 : ℤ)))

private def kBlockSites (L N : ℕ) (ox : ℤ) (d_sep k : ℕ) : Finset LatticeSite :=
  Finset.univ.biUnion fun i : Fin k => singleBlockSites L N ox ((i.val : ℤ) * (d_sep : ℤ))

set_option maxHeartbeats 800000 in
/-- Complete proof helper for Theorem 1.1(d) (`thm_1_1_d_sector_log_law`). -/
public theorem thm_1_1_d_sector_log_law_helper (M : PCMGroupRep)
    (S : ScreeningExternalInputs M)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (DR : DriftExternalInputs M B PT) (_ET : EffectiveTypesExternalInputs M)
    (hCor22 : ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A D : Finset LatticeSite) (r : ℕ)
          (F H : LocalObs M.G) (normF normH : ℝ),
          1 ≤ r → SetsSeparatedBy A D r →
          Measurable F → Measurable H →
          SupportedOn A F → SupportedOn D H →
          BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
          HasZeroLeftOrRightAvg M F →
          ‖∫ ω, F ω * H ω ∂μ‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ))) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
          Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ∫ ω, F ω ∂μ = 0))
    (hCor32 : (∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀) →
      ∃ (β₀ Clog : ℝ), 16 ≤ β₀ ∧ 0 < Clog ∧
        ∀ β ≥ β₀,
          let H := Real.sqrt β
          let N := Nat.floor ((β - H) / blockGamma M B.L)
          let b_term := blockCouplingSeq M B β H N N
          B.H0 ≤ H ∧
          blockHj M B.L H N ≤ β ∧
          (∀ k ≤ N,
            blockHj M B.L H (N - k) / 2 ≤ blockCouplingSeq M B β H N k ∧
            blockCouplingSeq M B β H N k ≤ 2 * blockHj M B.L H (N - k)) ∧
          |b_term - H| ≤ Clog * Real.log β ∧
          |(N : ℝ) * Real.log (B.L : ℝ) - (8 * Real.pi / M.cG) * β| ≤
            (8 * Real.pi / M.cG) * Real.sqrt β + Real.log (B.L : ℝ) ∧
          (∀ (m : ℕ) [NeZero m], IsAdmittedPeriodAt B.C_adm β m →
            let W_m := B.terminalWeight m N H b_term
            let Z_m := ∫ V, W_m V ∂(M.productHaar (TorusSite m))
            0 < Z_m ∧
            (torusGibbsMeasure M (torusDim m B.L N) β).bind (B.iteratedBlockKernel m β H N) =
              (M.productHaar (TorusSite m)).withDensity
                (fun V => ENNReal.ofReal (W_m V / Z_m))) ∧
          (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
            0 ≤ B.terminalWeight m N H b_term V ∧
            B.terminalWeight m N H b_term V ≤
              Real.exp (B.CW * (m : ℝ) ^ 2 -
                B.cW * H * torusCappedChordSum M (terminalCutoff B.P H) V)) ∧
          (∀ (m : ℕ) [NeZero m] (V : TorusConfig M m),
            torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
            Real.exp (-B.CW * (m : ℝ) ^ 2) ≤ B.terminalWeight m N H b_term V))
    (hLem52 : ∀ π : EffectiveIrrep M, Nonempty (TypeRealization M π))
    (hOS : (∀ (β : ℝ) (μ : RPState M β),
      (∀ x y : ReflectionHilbert M μ,
        inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) ∧
      (∀ x : ReflectionHilbert M μ, 0 ≤ (inner ℂ x (transferOp M μ x)).re) ∧
      (∀ x : ReflectionHilbert M μ, ‖transferOp M μ x‖ ≤ ‖x‖)) ∧
    (∀ (β : ℝ) (μ : RPState M β)
      (K : Submodule ℂ (ReflectionHilbert M μ)) (D_dense : Set (ReflectionHilbert M μ)) (a : ℝ),
      (∀ x y, inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) →
      0 < a →
      D_dense ⊆ (K : Set (ReflectionHilbert M μ)) →
      (K : Set (ReflectionHilbert M μ)) ⊆ closure D_dense →
      (∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n → ‖((transferOp M μ) ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) →
      restrictedOpNorm (transferOp M μ) K ≤ Real.exp (-a)) ∧
    (∀ (r supNorm : ℝ) (ℓ : ℕ), 0 ≤ r → r ≤ 1 → 1 ≤ supNorm → 1 ≤ ℓ →
      (1 / 2 : ℝ) ≤ supNorm ^ 2 * r ^ (2 * ℓ + 1) →
      0 < r ∧ spectralGap r ≤ Real.log (2 * supNorm ^ 2) / (2 * (ℓ : ℝ) + 1))) :
    ∀ π : EffectiveIrrep M, π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (sectorGap M μ π) / β)
        (8 * Real.pi / M.cG) := by
  rcases hCor22 with ⟨a, Casymp, β₀_s, hCasymp, hβ₀_s, ha_pos, ha_rate, hScreen, hZero⟩
  have hInvAll : ∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure :=
    thm_1_1_a_invariance_helper M hZero
  have hDrift := prop_4_2_drift_proof M B PT DR
  rcases hCor32 hDrift with ⟨β₀_b, Clog, hβ₀_b, _hClog, hBlock⟩
  rcases lemma_5_1_terminal_entropy_proof M B with ⟨Cent, hCent, hEnt_bd, hEnt_decay⟩
  intro π hπ ε hε
  obtain ⟨R⟩ := hLem52 π
  set k := R.k
  rcases R.htype with ⟨Φ₀, v₀, hf_eq, hΦ_poly, hΦ_eq⟩
  have hk1 : 1 ≤ k := R.hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hsup1 : 1 ≤ R.supNorm := R.hsup
  have hsup_pos : 0 < R.supNorm := by linarith
  -- Decompose star (Φ₀ v₀) * (Φ₀ v₀) ∈ matrixPolySubalgebra M k into exact 1-site products
  have hff_mem : star (Φ₀ v₀) * (Φ₀ v₀) ∈ matrixPolySubalgebra M k :=
    mul_mem (star_mem (hΦ_poly v₀)) (hΦ_poly v₀)
  rcases matrixPoly_sum_prod M k (star (Φ₀ v₀) * (Φ₀ v₀)) hff_mem with ⟨n_p, c_p, h_p, hff_eq⟩
  -- Uniform compact sup bound M_h ≥ 1 on all 1-site continuous factors h_p s i
  have hMh_ex : ∃ M_h : ℝ, 1 ≤ M_h ∧ ∀ (s : Fin n_p) (i : Fin k) (x : M.G), ‖h_p s i x‖ ≤ M_h := by
    have heach : ∀ (s : Fin n_p) (i : Fin k), ∃ C : ℝ, ∀ x : M.G, ‖h_p s i x‖ ≤ C := fun s i => by
      have hcomp := isCompact_range (continuous_norm.comp (h_p s i).continuous)
      rcases hcomp.bddAbove with ⟨C, hC⟩
      exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
    choose C_hi hC_hi using heach
    refine ⟨1 + ∑ s : Fin n_p, ∑ i : Fin k, max 0 (C_hi s i), ?_, fun s i x => ?_⟩
    · have : 0 ≤ ∑ s : Fin n_p, ∑ i : Fin k, max 0 (C_hi s i) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _
      linarith
    · have h1 : C_hi s i ≤ max 0 (C_hi s i) := le_max_right _ _
      have h2 : max 0 (C_hi s i) ≤ ∑ i' : Fin k, max 0 (C_hi s i') :=
        Finset.single_le_sum (fun _ _ => le_max_left _ _) (Finset.mem_univ i)
      have h3 : (∑ i' : Fin k, max 0 (C_hi s i')) ≤ ∑ s' : Fin n_p, ∑ i' : Fin k, max 0 (C_hi s' i') :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => le_max_left _ _) (Finset.mem_univ s)
      linarith [hC_hi s i x]
  rcases hMh_ex with ⟨M_h, hMh1, hMh⟩
  -- Choose H₁ so that the 3-step L² alignment error ≤ 1/4
  set C_lip_tot : ℝ := 2 * R.supNorm ^ 2 * (9 * (k : ℝ) ^ 2 * R.lipConst ^ 2) + 1
  have hClip_pos : 0 < C_lip_tot := by dsimp only [C_lip_tot]; positivity
  rcases hEnt_decay (1 / (4 * C_lip_tot)) (by positivity) with ⟨H₁, hH₁_ge, hH₁_bd⟩
  -- Choose uniform threshold β₀ (independent of μ!)
  set c_coeff : ℝ := 8 * Real.pi / M.cG
  have hc_pos : 0 < c_coeff := div_pos (mul_pos (by norm_num) Real.pi_pos) M.cG_pos
  have hlog2s_pos : 0 < Real.log (2 * R.supNorm ^ 2) := by
    apply Real.log_pos; nlinarith
  set C_err_lo : ℝ := c_coeff + Real.log (B.L : ℝ) + |Real.log (Real.log (2 * R.supNorm ^ 2))| + 1
  set β_upper : ℝ := max β₀_s ((2 * Casymp / ε) ^ 4 + 16)
  set β_lower : ℝ := max (max β₀_b (H₁ ^ 2)) (max ((2 * C_err_lo / ε) ^ 2 + 16) ((2 * Real.log (B.L : ℝ) / c_coeff + 4) ^ 2 + 16))
  set β_thr : ℝ := max β_upper β_lower
  have hβ_thr_pos : 0 < β_thr := by
    have h1 : (16 : ℝ) ≤ (2 * Casymp / ε) ^ 4 + 16 := by
      have : 0 ≤ (2 * Casymp / ε) ^ 4 := pow_nonneg (by positivity) 4
      linarith
    have h2 : (16 : ℝ) ≤ β_upper := le_trans h1 (le_max_right _ _)
    have h3 : β_upper ≤ β_thr := le_max_left _ _
    linarith
  refine ⟨β_thr, hβ_thr_pos, fun β hβ μ => ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le hβ_thr_pos hβ
  have hβ_ge16 : 16 ≤ β := by
    have h1 : (16 : ℝ) ≤ (2 * Casymp / ε) ^ 4 + 16 := by
      have : 0 ≤ (2 * Casymp / ε) ^ 4 := pow_nonneg (by positivity) 4
      linarith
    have h2 : (16 : ℝ) ≤ β_upper := le_trans h1 (le_max_right _ _)
    linarith [le_max_left β_upper β_lower]
  have hInv : IsGeffInvariant M μ.measure := hInvAll β hβ_pos μ
  have : IsProbabilityMeasure μ.measure := μ.gibbs.isProb
  -- Unfold sectorGap using dif_pos hInv
  have hgap_eq : sectorGap M μ π =
      spectralGap (restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)) := by
    unfold sectorGap
    simp only [hInv, ↓reduceDIte]
  dsimp only
  rw [hgap_eq]
  set r := restrictedOpNorm (transferOp M μ) (H_sector M μ hInv π)
  -- Step 1: Screening upper bound on r ≤ exp(-a β), giving -log(spectralGap r) / β < c_coeff + ε
  have hcharged_le : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) ≤ Real.exp (-a β) :=
    charged_norm_le_exp_neg_a M hβ_pos μ hInv (ha_pos β hβ_pos) S.hCscreen
      (hScreen β hβ_pos μ.measure μ.gibbs) (hOS.1 β μ).1
      (fun K D_dense h1 h2 h3 => hOS.2.1 β μ K D_dense (a β) (hOS.1 β μ).1 (ha_pos β hβ_pos) h1 h2 h3)
  have hr_le_exp : r ≤ Real.exp (-a β) :=
    le_trans (restrictedOpNorm_mono (transferOp M μ) (H_sector_le_H_charged M μ hInv π hπ)) hcharged_le
  have hcharged_lt1 : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1 :=
    lt_of_le_of_lt hcharged_le (Real.exp_lt_one_iff.mpr (by linarith [ha_pos β hβ_pos]))
  have hocc := thm_1_1_c_sector_occurrence_and_gap_helper M hβ_pos μ hInv π hπ hcharged_lt1 R
  have hr_pos : 0 < r := hocc.2.1
  have hr_lt1 : r < 1 := hocc.2.2.1
  have hm_pos : 0 < spectralGap r := hocc.2.2.2
  have hm_ge_a : a β ≤ spectralGap r := by
    unfold spectralGap
    have hlog := Real.log_le_log hr_pos hr_le_exp
    rw [Real.log_exp] at hlog
    linarith
  have hupper_lim : -Real.log (spectralGap r) / β < c_coeff + ε := by
    have hβ_s : β₀_s ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hrate := ha_rate β hβ_s
    have hlog_le : -Real.log (spectralGap r) ≤ -Real.log (a β) := by
      have := Real.log_le_log (ha_pos β hβ_pos) hm_ge_a
      linarith
    have h1 : -Real.log (spectralGap r) ≤ c_coeff * β + Casymp * Real.sqrt (β * Real.log β) :=
      le_trans hlog_le hrate
    -- Show Casymp * sqrt(β log β) / β < ε using log β ≤ 2 * β^(1/2) → sqrt(β log β) / β ≤ √2 * β^(-1/4)
    have hlogβ_le : Real.log β ≤ 2 * β ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div (le_of_lt hβ_pos) (by norm_num : (0 : ℝ) < 1 / 2)
      have heq : β ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * β ^ (1 / 2 : ℝ) := by ring
      rwa [heq] at h
    have hβ_4 : (2 * Casymp / ε) ^ 4 < β := by
      have h1' : (2 * Casymp / ε) ^ 4 + 16 ≤ β_upper := le_max_right _ _
      have h2' : β_upper ≤ β := le_trans (le_max_left _ _) hβ
      linarith
    have hsqrt_lt : Casymp * Real.sqrt (β * Real.log β) < ε * β := by
      have hsq_lt : (Casymp * Real.sqrt (β * Real.log β)) ^ 2 < (ε * β) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hβ_pos) (Real.log_nonneg (by linarith))), mul_pow]
        have hβ_half_sq : (β ^ (1 / 2 : ℝ)) ^ 2 = β := by
          rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hβ_pos)]
        have hβ_rpow_pos : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
        have h1' : Casymp ^ 2 * (β * Real.log β) ≤ Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogβ_le (le_of_lt hβ_pos)) (sq_nonneg _)
        have h2' : (2 * Casymp ^ 2) < ε ^ 2 * β ^ (1 / 2 : ℝ) := by
          have hpow2 : (2 * Casymp / ε) ^ 2 < β ^ (1 / 2 : ℝ) := by
            have hlhs_nn : 0 ≤ (2 * Casymp / ε) ^ 2 := by positivity
            have hsq4 : ((2 * Casymp / ε) ^ 2) ^ 2 = (2 * Casymp / ε) ^ 4 := by ring
            have hlt_sq : ((2 * Casymp / ε) ^ 2) ^ 2 < (β ^ (1 / 2 : ℝ)) ^ 2 := by
              rw [hsq4, hβ_half_sq]; exact hβ_4
            nlinarith
          have h3 : (2 * Casymp / ε) ^ 2 = 4 * Casymp ^ 2 / ε ^ 2 := by ring
          rw [h3, div_lt_iff₀ (sq_pos_of_pos hε)] at hpow2
          nlinarith [sq_pos_of_pos hCasymp]
        have h3' : Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) < ε ^ 2 * β ^ 2 := by
          have heq1 : Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) = (2 * Casymp ^ 2) * (β * β ^ (1 / 2 : ℝ)) := by ring
          have heq2 : ε ^ 2 * β ^ 2 = (ε ^ 2 * β ^ (1 / 2 : ℝ)) * (β * β ^ (1 / 2 : ℝ)) := by
            calc ε ^ 2 * β ^ 2 = ε ^ 2 * (β * β) := by ring
              _ = ε ^ 2 * (β * (β ^ (1 / 2 : ℝ)) ^ 2) := by rw [hβ_half_sq]
              _ = (ε ^ 2 * β ^ (1 / 2 : ℝ)) * (β * β ^ (1 / 2 : ℝ)) := by ring
          rw [heq1, heq2]
          exact mul_lt_mul_of_pos_right h2' (mul_pos hβ_pos hβ_rpow_pos)
        linarith
      nlinarith [mul_nonneg (le_of_lt hCasymp) (Real.sqrt_nonneg (β * Real.log β)), mul_pos hε hβ_pos]
    rw [div_lt_iff₀ hβ_pos]
    linarith
  -- Step 2: Lower bound on -log(spectralGap r) / β > c_coeff - ε via 3-step L² alignment
  have hβ_b : β₀_b ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_H1 : H₁ ^ 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hBlk := hBlock β hβ_b
  set H : ℝ := Real.sqrt β
  set N : ℕ := Nat.floor ((β - H) / blockGamma M B.L)
  set ℓ : ℕ := B.L ^ N
  have hH_ge_H1 : H₁ ≤ H := by
    have hH1_nn : 0 ≤ H₁ := le_trans (by linarith [B.hH0]) hH₁_ge
    calc H₁ = Real.sqrt (H₁ ^ 2) := (Real.sqrt_sq hH1_nn).symm
      _ ≤ Real.sqrt β := Real.sqrt_le_sqrt hβ_H1
  have hH_ent := hH₁_bd H hH_ge_H1
  have hAdm : AdmittedTerminalDepth M B β H N := ⟨hBlk.1, rfl, hBlk.2.1, hBlk.2.2.1⟩
  have hEnt_time : terminalSqEdgeExpect M B μ.measure β H N .time ≤
      Cent * Real.log H / (H * terminalCutoff B.P H) :=
    hEnt_bd β hβ_pos H N .time hAdm hH_ent.1 hH_ent.2.1 hBlk.2.2.2.2.2.1 μ.measure μ.gibbs μ.transInv
  have hℓ_pos : 1 ≤ ℓ := Nat.one_le_pow N B.L (by linarith [B.hL])
  -- Choose spatial separation sep_gap ≥ 1 so separated-block Haar subtraction error ≤ 1/8
  set C_sum : ℝ := ∑ s : Fin n_p, ‖c_p s‖
  set A_sep_num : ℝ := 16 * ((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen *
      ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) + 2
  set sep_gap : ℕ := Nat.ceil (Real.log A_sep_num / a β) + 1
  have hsep_ge1 : 1 ≤ sep_gap := Nat.le_add_left 1 _
  set d_sep : ℕ := ℓ + sep_gap
  -- Build U = θ F_X (from ox = 1 - ℓ) and V = F_0 (from ox = 0), both PosObs M in H_sector
  set oxX : ℤ := 1 - (ℓ : ℤ)
  set oxW1 : ℤ := 1
  set oxW2 : ℤ := 1 + (ℓ : ℤ)
  set oxY : ℤ := 1 + 2 * (ℓ : ℤ)
  have hQ_supp : ∀ (ox : ℤ) (g : C(Fin k → M.G, ℂ)),
      SupportedOn (kBlockSites B.L N ox d_sep k) (ancestralBlockExpect M B β H N ox d_sep k g) := by
    intro ox g ω₁ ω₂ h
    unfold ancestralBlockExpect
    congr 1; congr 1; funext i; congr 1
    funext p
    exact h _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨(p.1.val, p.2.val),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.2, Finset.mem_range.mpr p.2.2⟩, rfl⟩⟩)
  have hQ_bdd : ∀ (ox : ℤ) (g : C(Fin k → M.G, ℂ)) (Cg : ℝ), 0 ≤ Cg → (∀ u, ‖g u‖ ≤ Cg) →
      BoundedObs Cg (ancestralBlockExpect M B β H N ox d_sep k g) := by
    intro ox g Cg hCg hg ω
    unfold ancestralBlockExpect
    calc ‖∫ u, g u ∂_‖ ≤ ∫ u, ‖g u‖ ∂_ := norm_integral_le_integral_norm _
      _ ≤ ∫ _u, Cg ∂_ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun u => hg u)
      _ = Cg := by simp
  let mkPos_U : π.V → PosObs M := fun v =>
    { toFun := fun ω => ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ v) (siteReflect ω)
      meas := (ancestralBlockExpect_poly_meas_and_geff M B β H N oxX d_sep k (Φ₀ v) (hΦ_poly v)).1.comp
        (measurable_siteReflect M)
      supp := by
        refine ⟨(kBlockSites B.L N oxX d_sep k).image (fun x => (-x.1, x.2)), ?_, ?_⟩
        · intro y hy
          rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
          rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
          rcases Finset.mem_image.mp hxi with ⟨p, hp, rfl⟩
          rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
          have hp1' : p.1 < ℓ := Finset.mem_range.mp hp1
          dsimp only [oxX]; omega
        · intro ω₁ ω₂ h
          apply hQ_supp oxX (Φ₀ v)
          intro x hx
          exact h (-x.1, x.2) (Finset.mem_image_of_mem _ hx)
      bdd := by
        have hcomp := isCompact_range (continuous_norm.comp (Φ₀ v).continuous)
        rcases hcomp.bddAbove with ⟨Cv, hCv⟩
        exact ⟨max 0 Cv, le_max_left _ _, fun ω =>
          hQ_bdd oxX (Φ₀ v) (max 0 Cv) (le_max_left _ _)
            (fun u => le_trans (hCv ⟨u, rfl⟩) (le_max_right _ _)) (siteReflect ω)⟩ }
  let mkPos_V : π.V → PosObs M := fun v =>
    { toFun := fun ω => ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ v) ω
      meas := (ancestralBlockExpect_poly_meas_and_geff M B β H N 0 d_sep k (Φ₀ v) (hΦ_poly v)).1
      supp := by
        refine ⟨kBlockSites B.L N 0 d_sep k, ?_, hQ_supp 0 (Φ₀ v)⟩
        intro y hy
        rcases Finset.mem_biUnion.mp hy with ⟨i, _, hyi⟩
        rcases Finset.mem_image.mp hyi with ⟨p, _, rfl⟩
        dsimp only; omega
      bdd := by
        have hcomp := isCompact_range (continuous_norm.comp (Φ₀ v).continuous)
        rcases hcomp.bddAbove with ⟨Cv, hCv⟩
        exact ⟨max 0 Cv, le_max_left _ _, fun ω =>
          hQ_bdd 0 (Φ₀ v) (max 0 Cv) (le_max_left _ _)
            (fun u => le_trans (hCv ⟨u, rfl⟩) (le_max_right _ _)) ω⟩ }
  let Ψ_U : π.V →ₗ[ℂ] ReflectionHilbert M μ :=
    { toFun := fun v => embedPosObs M μ (PosObsSpace.ofPosObs (mkPos_U v))
      map_add' := fun v₁ v₂ => by
        rw [← map_add]; congr 1; apply PosObs.ext; funext ω
        change ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ (v₁ + v₂)) (siteReflect ω) =
          ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ v₁) (siteReflect ω) +
          ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ v₂) (siteReflect ω)
        unfold ancestralBlockExpect
        have hadd : (fun u => (Φ₀ (v₁ + v₂)) u) = fun u => (Φ₀ v₁) u + (Φ₀ v₂) u := by
          funext u; rw [map_add]; rfl
        rw [hadd]
        exact integral_add
          ((Φ₀ v₁).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((Φ₀ v₂).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c v => by
        rw [← map_smul]; congr 1; apply PosObs.ext; funext ω
        change ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ (c • v)) (siteReflect ω) =
          c * ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ v) (siteReflect ω)
        unfold ancestralBlockExpect
        have hsm : (fun u => (Φ₀ (c • v)) u) = fun u => c * (Φ₀ v) u := by
          funext u; rw [map_smul]; rfl
        rw [hsm]
        exact integral_const_mul c _ }
  let Ψ_V : π.V →ₗ[ℂ] ReflectionHilbert M μ :=
    { toFun := fun v => embedPosObs M μ (PosObsSpace.ofPosObs (mkPos_V v))
      map_add' := fun v₁ v₂ => by
        rw [← map_add]; congr 1; apply PosObs.ext; funext ω
        change ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ (v₁ + v₂)) ω =
          ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ v₁) ω +
          ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ v₂) ω
        unfold ancestralBlockExpect
        have hadd : (fun u => (Φ₀ (v₁ + v₂)) u) = fun u => (Φ₀ v₁) u + (Φ₀ v₂) u := by
          funext u; rw [map_add]; rfl
        rw [hadd]
        exact integral_add
          ((Φ₀ v₁).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((Φ₀ v₂).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c v => by
        rw [← map_smul]; congr 1; apply PosObs.ext; funext ω
        change ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ (c • v)) ω =
          c * ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ v) ω
        unfold ancestralBlockExpect
        have hsm : (fun u => (Φ₀ (c • v)) u) = fun u => c * (Φ₀ v) u := by
          funext u; rw [map_smul]; rfl
        rw [hsm]
        exact integral_const_mul c _ }
  have hΨ_U_int : ∀ q u, Ψ_U (π.rep q u) = geffOp M μ hInv q (Ψ_U u) := by
    intro q u
    dsimp only [Ψ_U, LinearMap.coe_mk, AddHom.coe_mk]
    rw [geffOp_embed]; congr 1; apply PosObs.ext; funext ω
    change ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ (π.rep q u)) (siteReflect ω) =
      ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ u) (siteReflect (effectiveActConfig q⁻¹ ω))
    have hcomm : siteReflect (effectiveActConfig q⁻¹ ω) = effectiveActConfig q⁻¹ (siteReflect ω) := by
      funext x; rfl
    have h1 := (ancestralBlockExpect_poly_meas_and_geff M B β H N oxX d_sep k (Φ₀ u) (hΦ_poly u)).2
      q⁻¹ (siteReflect ω)
    rw [hcomm, ← h1]
    unfold ancestralBlockExpect
    congr 1; funext w; exact hΦ_eq q u w
  have hΨ_V_int : ∀ q u, Ψ_V (π.rep q u) = geffOp M μ hInv q (Ψ_V u) := by
    intro q u
    dsimp only [Ψ_V, LinearMap.coe_mk, AddHom.coe_mk]
    rw [geffOp_embed]; congr 1; apply PosObs.ext; funext ω
    change ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ (π.rep q u)) ω =
      ancestralBlockExpect M B β H N 0 d_sep k (Φ₀ u) (effectiveActConfig q⁻¹ ω)
    have h1 := (ancestralBlockExpect_poly_meas_and_geff M B β H N 0 d_sep k (Φ₀ u) (hΦ_poly u)).2
      q⁻¹ ω
    rw [← h1]
    unfold ancestralBlockExpect
    congr 1; funext w; exact hΦ_eq q u w
  set uVec : ReflectionHilbert M μ := Ψ_U v₀
  set vVec : ReflectionHilbert M μ := Ψ_V v₀
  have hu_mem : uVec ∈ H_sector M μ hInv π :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ψ_U, v₀, hΨ_U_int, rfl⟩)
  have hv_mem : vVec ∈ H_sector M μ hInv π :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Ψ_V, v₀, hΨ_V_int, rfl⟩)
  have hnorm_U : ‖uVec‖ ≤ R.supNorm :=
    embedPosObs_norm_le_of_bdd M μ (mkPos_U v₀) R.supNorm (le_of_lt hsup_pos) fun ω =>
      hQ_bdd oxX (Φ₀ v₀) R.supNorm (le_of_lt hsup_pos)
        (fun u => by rw [← hf_eq u]; exact R.hbound u) (siteReflect ω)
  have hnorm_V : ‖vVec‖ ≤ R.supNorm :=
    embedPosObs_norm_le_of_bdd M μ (mkPos_V v₀) R.supNorm (le_of_lt hsup_pos) fun ω =>
      hQ_bdd 0 (Φ₀ v₀) R.supNorm (le_of_lt hsup_pos)
        (fun u => by rw [← hf_eq u]; exact R.hbound u) ω
  -- Express inner ℂ uVec ((T ^ (2ℓ + 1)) vVec) = ∫ ω, star (F_X ω) * F_Y ω ∂μ
  set F_X : LatticeConfig M.G → ℂ := ancestralBlockExpect M B β H N oxX d_sep k (Φ₀ v₀)
  set F_Y : LatticeConfig M.G → ℂ := ancestralBlockExpect M B β H N oxY d_sep k (Φ₀ v₀)
  have hinner_XY : inner ℂ uVec (((transferOp M μ) ^ (2 * ℓ + 1)) vVec) =
      ∫ ω, star (F_X ω) * F_Y ω ∂μ.measure := by
    dsimp only [uVec, vVec, Ψ_U, Ψ_V, LinearMap.coe_mk, AddHom.coe_mk]
    rw [transferOp_pow_embed, embedPosObs_inner]
    unfold reflectionForm
    have hshift_iter : ∀ (m : ℕ) (G : PosObs M) (ω : LatticeConfig M.G),
        ((shiftPosObs M)^[m] G).toFun ω = G.toFun (shiftLattice (m : ℤ) 0 ω) := by
      intro m G
      induction m with
      | zero =>
        intro ω
        have h0 : shiftLattice (0 : ℤ) 0 ω = ω := by funext x; simp [shiftLattice]
        simp [h0]
      | succ j ih =>
        intro ω; rw [Function.iterate_succ_apply']
        change ((shiftPosObs M)^[j] G).toFun (shiftLattice 1 0 ω) = _
        rw [ih]; congr 1; funext x; simp [shiftLattice]; ring_nf
    congr 1; funext ω
    dsimp only [PosObsSpace.ofPosObs, PosObsSpace.toPosObs]
    rw [hshift_iter]
    dsimp only [mkPos_U, mkPos_V, F_X, F_Y]
    rw [siteReflect_involutive]
    congr 1
    unfold ancestralBlockExpect
    congr 1; congr 1; funext i; congr 1; funext p
    simp only [readAncestralBlock, shiftLattice, oxY, add_zero, zero_add]
    congr 1; apply Prod.ext
    · push_cast; ring
    · rfl
  -- Part A of overlap: Separated-block Haar subtraction gives (∫ ω, ancestralBlockExpect oxX (star f * f) ω ∂μ).re ≥ 7/8
  set I_diag : ℂ := ∫ ω, ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω ∂μ.measure
  have hHaar_sub : ‖I_diag - 1‖ ≤ (1 / 8 : ℝ) := by
    have hsum_ω : ∀ ω, ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω =
        ∑ s : Fin n_p, c_p s * ∏ i : Fin k,
          ∫ x, h_p s i x ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω)) := by
      intro ω
      unfold ancestralBlockExpect
      have hfun : (fun u : Fin k → M.G => (star (Φ₀ v₀) * (Φ₀ v₀)) u) =
          fun u => ∑ s : Fin n_p, c_p s * ∏ i : Fin k, h_p s i (u i) := funext hff_eq
      change ∫ u, (star (Φ₀ v₀) * (Φ₀ v₀)) u ∂_ = _
      rw [hfun]
      refine (integral_finsetSum Finset.univ fun s _ =>
        continuous_integrable_prob _ (Measure.pi.instIsProbabilityMeasure _)
          (continuous_const.mul (continuous_finsetProd _ fun i _ =>
            (h_p s i).continuous.comp (continuous_apply i)))).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [integral_const_mul]; congr 1
      exact ancestralBlockExpect_prod M B β H N oxX d_sep k (h_p s) ω
    have h1_eq : (1 : ℂ) = ∑ s : Fin n_p, c_p s * ∏ i : Fin k, ∫ x, h_p s i x ∂M.haarProb := by
      have hhaar1 : ∫ u : Fin k → M.G, (star (Φ₀ v₀) * (Φ₀ v₀)) u ∂(M.productHaar (Fin k)) = 1 := by
        have hfun : (fun u : Fin k → M.G => (star (Φ₀ v₀) * (Φ₀ v₀)) u) =
            fun u => ((‖R.f u‖ ^ 2 : ℝ) : ℂ) := by
          funext u
          change star ((Φ₀ v₀) u) * (Φ₀ v₀) u = _
          rw [← hf_eq u, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hfun, integral_complex_ofReal]
        have := R.hhaar
        unfold haarL2Sq at this
        rw [this]
        exact Complex.ofReal_one
      rw [← hhaar1]
      have hfun : (fun u : Fin k → M.G => (star (Φ₀ v₀) * (Φ₀ v₀)) u) =
          fun u => ∑ s : Fin n_p, c_p s * ∏ i : Fin k, h_p s i (u i) := funext hff_eq
      change ∫ u, (star (Φ₀ v₀) * (Φ₀ v₀)) u ∂_ = _
      rw [hfun]
      refine (integral_finsetSum Finset.univ fun s _ =>
        continuous_integrable_prob (M.productHaar (Fin k)) inferInstance
          (continuous_const.mul (continuous_finsetProd _ fun i _ =>
            (h_p s i).continuous.comp (continuous_apply i)))).trans ?_
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Pi.mul_apply, Function.comp_apply]
      rw [integral_const_mul]; congr 1
      exact integral_fintype_prod_eq_prod (fun i x => h_p s i x)
    -- Bound each term ‖∫ ω, (∏_i A_{s,i}(ω) - ∏_i μ_{s,i}) ∂μ‖ via telescoping + hScreen
    have hterm_meas : ∀ (s : Fin n_p) (i : Fin k),
        Measurable (fun ω : LatticeConfig M.G =>
          ∫ x, h_p s i x ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω))) := by
      intro s i
      have hm1 : Measurable (fun cfg : AncestralSite B.L N → M.G =>
          ∫ x, h_p s i x ∂(B.ancestralKernel β H N cfg)) := by
        have hm_p : Measurable (fun p : (AncestralSite B.L N → M.G) × M.G => h_p s i p.2) :=
          (h_p s i).continuous.measurable.comp measurable_snd
        exact (hm_p.stronglyMeasurable.integral_kernel_prod_right' (κ := B.ancestralKernel β H N)).measurable
      exact hm1.comp (measurable_readAncestralBlock M B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)))
    have hterm_bdd : ∀ (s : Fin n_p) (i : Fin k) (ω : LatticeConfig M.G),
        ‖∫ x, h_p s i x ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω))‖ ≤ M_h := by
      intro s i ω
      calc ‖∫ x, h_p s i x ∂_‖ ≤ ∫ x, ‖h_p s i x‖ ∂_ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, M_h ∂_ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x => hMh s i x)
        _ = M_h := by simp
    have hμ_bdd : ∀ (s : Fin n_p) (i : Fin k), ‖∫ x, h_p s i x ∂M.haarProb‖ ≤ M_h := by
      intro s i
      calc ‖∫ x, h_p s i x ∂M.haarProb‖ ≤ ∫ x, ‖h_p s i x‖ ∂M.haarProb := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, M_h ∂M.haarProb := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall fun x => hMh s i x)
        _ = M_h := by simp
    have hprod_diff : ∀ s : Fin n_p,
        ‖(∫ ω, (∏ i : Fin k, ∫ x, h_p s i x
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω))) ∂μ.measure) -
          ∏ i : Fin k, ∫ x, h_p s i x ∂M.haarProb‖ ≤
        (k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) * Real.exp (-a β * (sep_gap : ℝ)) := by
      intro s
      set A_fn : Fin k → LatticeConfig M.G → ℂ := fun i ω =>
        ∫ x, h_p s i x ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω))
      set μ_val : Fin k → ℂ := fun i => ∫ x, h_p s i x ∂M.haarProb
      -- Telescoping identity: ∏ A_i - ∏ μ_i = ∑ j : Fin k, (∏_{i < j} μ_i) * (A_j - μ_j) * (∏_{i > j} A_i)
      have htelesc : ∀ (m : ℕ) (a_v b_v : Fin m → ℂ),
          (∏ i : Fin m, a_v i) - (∏ i : Fin m, b_v i) =
            ∑ j : Fin m,
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => i < j), b_v i) *
              (a_v j - b_v j) *
              (∏ i ∈ Finset.univ.filter (fun i : Fin m => j < i), a_v i) := by
        intro m
        induction m with
        | zero => intro a_v b_v; simp
        | succ m ih =>
          intro a_v b_v
          rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
          have hsplit : a_v 0 * (∏ i : Fin m, a_v i.succ) - b_v 0 * (∏ i : Fin m, b_v i.succ) =
              (a_v 0 - b_v 0) * (∏ i : Fin m, a_v i.succ) +
              b_v 0 * ((∏ i : Fin m, a_v i.succ) - (∏ i : Fin m, b_v i.succ)) := by ring
          rw [hsplit, ih (fun i => a_v i.succ) (fun i => b_v i.succ), Finset.mul_sum]
          congr 1
          · have hlt0 : Finset.univ.filter (fun i : Fin (m + 1) => i < 0) = ∅ := by
              ext i; simp
            have hgt0 : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => 0 < i), a_v i =
                ∏ i : Fin m, a_v i.succ := by
              symm
              refine Finset.prod_nbij (fun i : Fin m => i.succ) ?_ ?_ ?_ ?_
              · intro i _; simp
              · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                refine ⟨x.pred (ne_of_gt hx), Finset.mem_coe.mpr (Finset.mem_univ _), Fin.succ_pred x (ne_of_gt hx)⟩
              · intro _ _; rfl
            rw [hlt0, Finset.prod_empty, one_mul, hgt0]
          · refine Finset.sum_congr rfl fun j _ => ?_
            have hlt : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j.succ), b_v i =
                b_v 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin m => i < j), b_v i.succ := by
              have hmem0 : (0 : Fin (m + 1)) ∈ Finset.univ.filter (fun i : Fin (m + 1) => i < j.succ) := by
                simp
              rw [← Finset.mul_prod_erase _ _ hmem0]
              congr 1
              symm
              refine Finset.prod_nbij (fun i : Fin m => i.succ) ?_ ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨Fin.succ_ne_zero i, Fin.succ_lt_succ_iff.mpr hi⟩
              · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                refine ⟨x.pred hx.1, ?_, Fin.succ_pred x hx.1⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Fin.succ_lt_succ_iff.mp (by rw [Fin.succ_pred]; exact hx.2)
              · intro _ _; rfl
            have hgt : ∏ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.succ < i), a_v i =
                ∏ i ∈ Finset.univ.filter (fun i : Fin m => j < i), a_v i.succ := by
              symm
              refine Finset.prod_nbij (fun i : Fin m => i.succ) ?_ ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact Fin.succ_lt_succ_iff.mpr hi
              · intro i₁ _ i₂ _ h; exact Fin.succ_injective _ h
              · intro x hx
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
                have hx0 : x ≠ 0 := by intro h0; subst h0; exact (Fin.not_lt_zero _ hx).elim
                refine ⟨x.pred hx0, ?_, Fin.succ_pred x hx0⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Fin.succ_lt_succ_iff.mp (by rw [Fin.succ_pred]; exact hx)
              · intro _ _; rfl
            rw [hlt, hgt]; ring
      have hint_prod : Integrable (fun ω => ∏ i : Fin k, A_fn i ω) μ.measure := by
        refine (integrable_const (M_h ^ k)).mono'
          (Finset.measurable_prod _ fun i _ => hterm_meas s i).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_prod]
        simpa using finset_prod_norm_le_pow Finset.univ (fun i => A_fn i ω) M_h (by linarith)
          (fun i _ => hterm_bdd s i ω)
      have hconst_int : ∏ i : Fin k, μ_val i = ∫ _ω, (∏ i : Fin k, μ_val i) ∂μ.measure := by simp
      rw [hconst_int, ← integral_sub hint_prod (integrable_const _)]
      have hfun_tel : (fun ω => (∏ i : Fin k, A_fn i ω) - (∏ i : Fin k, μ_val i)) =
          fun ω => ∑ j : Fin k,
            (∏ i ∈ Finset.univ.filter (fun i : Fin k => i < j), μ_val i) *
            ((A_fn j ω - μ_val j) * (∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), A_fn i ω)) := by
        funext ω
        rw [htelesc k (fun i => A_fn i ω) μ_val]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfun_tel, integral_finsetSum _ (fun j _ => by
        refine (integrable_const (M_h ^ k * (2 * M_h * M_h ^ k))).mono'
          (measurable_const.mul (((hterm_meas s j).sub measurable_const).mul
            (Finset.measurable_prod _ fun i _ => hterm_meas s i))).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_mul, norm_mul, norm_prod, norm_prod]
        have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i < j), ‖μ_val i‖ ≤ M_h ^ k := by
          calc _ ≤ M_h ^ (Finset.univ.filter (fun i : Fin k => i < j)).card :=
                finset_prod_norm_le_pow _ μ_val M_h (by linarith) (fun i _ => hμ_bdd s i)
            _ ≤ M_h ^ k := pow_le_pow_right₀ hMh1 (by
                have := Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => i < j)
                simpa using this)
        have h2 : ‖A_fn j ω - μ_val j‖ ≤ 2 * M_h := by
          calc ‖A_fn j ω - μ_val j‖ ≤ ‖A_fn j ω‖ + ‖μ_val j‖ := norm_sub_le _ _
            _ ≤ M_h + M_h := add_le_add (hterm_bdd s j ω) (hμ_bdd s j)
            _ = 2 * M_h := by ring
        have h3 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), ‖A_fn i ω‖ ≤ M_h ^ k := by
          calc _ ≤ M_h ^ (Finset.univ.filter (fun i : Fin k => j < i)).card :=
                finset_prod_norm_le_pow _ (fun i => A_fn i ω) M_h (by linarith) (fun i _ => hterm_bdd s i ω)
            _ ≤ M_h ^ k := pow_le_pow_right₀ hMh1 (by
                have := Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun i => j < i)
                simpa using this)
        exact mul_le_mul h1 (mul_le_mul h2 h3 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity))
          (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)) (by positivity))]
      calc ‖∑ j : Fin k, ∫ ω, _ ∂μ.measure‖
          ≤ ∑ j : Fin k, ‖∫ ω, (∏ i ∈ Finset.univ.filter (fun i : Fin k => i < j), μ_val i) *
              ((A_fn j ω - μ_val j) * (∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), A_fn i ω)) ∂μ.measure‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin k, (S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) * Real.exp (-a β * (sep_gap : ℝ))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [integral_const_mul, norm_mul, norm_prod]
            -- Show A_fn j ω - μ_val j has HasZeroLeftAvg
            have hzero_j : HasZeroLeftAvg M (fun ω => A_fn j ω - μ_val j) := by
              intro ω
              set cfg := readAncestralBlock B.L N oxX ((j.val : ℤ) * (d_sep : ℤ)) ω
              have hact_eq : ∀ g : M.G, A_fn j (shiftLeftConfig g ω) =
                  ∫ x, h_p s j (g * x) ∂(B.ancestralKernel β H N cfg) := by
                intro g
                have h1 := (B.ancestral_geff_equivariant β H N (QuotientGroup.mk (g, (1 : M.G)))
                  (h_p s j) cfg).symm
                have hleft_cfg : (fun p => effectiveAct (QuotientGroup.mk (g, (1 : M.G))) (cfg p)) =
                    readAncestralBlock B.L N oxX ((j.val : ℤ) * (d_sep : ℤ)) (shiftLeftConfig g ω) := by
                  funext p; change g * cfg p * 1⁻¹ = g * cfg p; simp
                rw [hleft_cfg] at h1
                dsimp only [A_fn]
                rw [h1]
                congr 1; funext x; change h_p s j (g * x * 1⁻¹) = h_p s j (g * x); simp
              have hfun_g : (fun g : M.G => A_fn j (shiftLeftConfig g ω) - μ_val j) =
                  fun g => (∫ x, h_p s j (g * x) ∂(B.ancestralKernel β H N cfg)) - μ_val j := by
                funext g; rw [hact_eq g]
              rw [hfun_g]
              have hcont_gx : Continuous (fun p : M.G × M.G => h_p s j (p.1 * p.2)) :=
                (h_p s j).continuous.comp continuous_mul
              have hswap : Integrable (Function.uncurry fun g x : M.G => h_p s j (g * x))
                  (M.haarProb.prod (B.ancestralKernel β H N cfg)) :=
                continuous_integrable_prob _
                  (Measure.prod.instIsProbabilityMeasure M.haarProb (B.ancestralKernel β H N cfg))
                  hcont_gx
              have hint1 : Integrable (fun g : M.G => ∫ x, h_p s j (g * x) ∂(B.ancestralKernel β H N cfg)) M.haarProb :=
                (integrable_const M_h).mono'
                  (hcont_gx.measurable.stronglyMeasurable.integral_prod_right'.measurable.aestronglyMeasurable)
                  (Filter.Eventually.of_forall fun g => by
                    rw [← hact_eq g]; exact hterm_bdd s j (shiftLeftConfig g ω))
              rw [integral_sub hint1 (integrable_const _), integral_integral_swap hswap]
              have hinner : ∀ x : M.G, ∫ g, h_p s j (g * x) ∂M.haarProb = μ_val j := fun x =>
                integral_haar_mul_right M x (h_p s j) (h_p s j).continuous.measurable
              simp_rw [hinner]
              simp
            -- Apply hScreen on block j vs blocks {i > j}
            set Aj := singleBlockSites B.L N oxX ((j.val : ℤ) * (d_sep : ℤ))
            set Dj := (Finset.univ.filter (fun i : Fin k => j < i)).biUnion
              (fun i => singleBlockSites B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)))
            have hAj_card : (Aj.card : ℝ) ≤ (ℓ : ℝ) ^ 2 := by
              have h1 : Aj.card ≤ ℓ * ℓ := by
                dsimp only [Aj, singleBlockSites]
                calc _ ≤ ((Finset.range (B.L ^ N)) ×ˢ (Finset.range (B.L ^ N))).card := Finset.card_image_le
                  _ = ℓ * ℓ := by rw [Finset.card_product, Finset.card_range]
              calc (Aj.card : ℝ) ≤ ((ℓ * ℓ : ℕ) : ℝ) := by exact_mod_cast h1
                _ = (ℓ : ℝ) ^ 2 := by push_cast; ring
            have hsep_j : SetsSeparatedBy Aj Dj sep_gap := by
              intro x hx y hy
              rcases Finset.mem_image.mp hx with ⟨px, hpx, rfl⟩
              rcases Finset.mem_product.mp hpx with ⟨_, hpx2⟩
              rcases Finset.mem_biUnion.mp hy with ⟨i, hi, hyi⟩
              have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
              rcases Finset.mem_image.mp hyi with ⟨py, hpy, rfl⟩
              rcases Finset.mem_product.mp hpy with ⟨_, hpy2⟩
              have hpx2' : px.2 < ℓ := Finset.mem_range.mp hpx2
              unfold latticeDist
              refine le_trans ?_ (le_max_right _ _)
              dsimp only [d_sep]
              have hij1 : (j.val : ℤ) + 1 ≤ (i.val : ℤ) := by omega
              have hd_nn : (0 : ℤ) ≤ (ℓ + sep_gap : ℕ) := by omega
              have hmul_le : ((j.val : ℤ) + 1) * ((ℓ + sep_gap : ℕ) : ℤ) ≤
                  (i.val : ℤ) * ((ℓ + sep_gap : ℕ) : ℤ) :=
                mul_le_mul_of_nonneg_right hij1 hd_nn
              have hmul_exp : (j.val : ℤ) * ((ℓ : ℤ) + (sep_gap : ℤ)) + ((ℓ : ℤ) + (sep_gap : ℤ)) ≤
                  (i.val : ℤ) * ((ℓ : ℤ) + (sep_gap : ℤ)) := by
                push_cast at hmul_le; linarith
              push_cast
              omega
            set c_pre : ℕ := (Finset.univ.filter (fun i : Fin k => i < j)).card
            set c_post : ℕ := (Finset.univ.filter (fun i : Fin k => j < i)).card
            have hcard_sum : c_pre + c_post ≤ k := by
              have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => i < j))
                  (Finset.univ.filter (fun i : Fin k => j < i)) := by
                rw [Finset.disjoint_left]
                intro i h1 h2
                have := (Finset.mem_filter.mp h1).2
                have := (Finset.mem_filter.mp h2).2
                exact lt_asymm ‹i < j› ‹j < i›
              have hun : (Finset.univ.filter (fun i : Fin k => i < j) ∪
                  Finset.univ.filter (fun i : Fin k => j < i)).card ≤ k := by
                simpa using Finset.card_le_card
                  (Finset.subset_univ (Finset.univ.filter (fun i : Fin k => i < j) ∪
                    Finset.univ.filter (fun i : Fin k => j < i)))
              rwa [Finset.card_union_of_disjoint hdisj] at hun
            have hpre_le : ∏ i ∈ Finset.univ.filter (fun i : Fin k => i < j), ‖μ_val i‖ ≤ M_h ^ c_pre :=
              finset_prod_norm_le_pow _ μ_val M_h (by linarith) (fun i _ => hμ_bdd s i)
            have hpost_bdd : BoundedObs (M_h ^ c_post)
                (fun ω => ∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), A_fn i ω) := fun ω => by
              rw [norm_prod]
              exact finset_prod_norm_le_pow _ (fun i => A_fn i ω) M_h (by linarith) (fun i _ => hterm_bdd s i ω)
            have hscr_j := hScreen β hβ_pos μ.measure μ.gibbs Aj Dj sep_gap
              (fun ω => A_fn j ω - μ_val j)
              (fun ω => ∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), A_fn i ω)
              (2 * M_h) (M_h ^ c_post) hsep_ge1 hsep_j
              ((hterm_meas s j).sub measurable_const)
              (Finset.measurable_prod _ fun i _ => hterm_meas s i)
              (fun ω₁ ω₂ h => by
                dsimp only [A_fn]; congr 1; congr 1; congr 1; funext p
                exact h _ (Finset.mem_image.mpr ⟨(p.1.val, p.2.val),
                  Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.2, Finset.mem_range.mpr p.2.2⟩, rfl⟩))
              (fun ω₁ ω₂ h => Finset.prod_congr rfl fun i hi => by
                dsimp only [A_fn]; congr 1; congr 1; funext p
                exact h _ (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨(p.1.val, p.2.val),
                  Finset.mem_product.mpr ⟨Finset.mem_range.mpr p.1.2, Finset.mem_range.mpr p.2.2⟩, rfl⟩⟩))
              (fun ω => by
                calc ‖A_fn j ω - μ_val j‖ ≤ ‖A_fn j ω‖ + ‖μ_val j‖ := norm_sub_le _ _
                  _ ≤ M_h + M_h := add_le_add (hterm_bdd s j ω) (hμ_bdd s j)
                  _ = 2 * M_h := by ring)
              hpost_bdd (by positivity) (by positivity) (Or.inl hzero_j)
            have hpow_comb : M_h ^ c_pre * (2 * M_h * M_h ^ c_post) ≤ 2 * M_h ^ (k + 1) := by
              have h1 : M_h ^ c_pre * (2 * M_h * M_h ^ c_post) = 2 * M_h ^ (c_pre + c_post + 1) := by
                rw [pow_succ, pow_add]; ring
              rw [h1]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMh1 (by omega)) (by norm_num)
            have hmul_j := mul_le_mul hpre_le hscr_j (norm_nonneg _) (by positivity)
            calc (∏ i ∈ Finset.univ.filter (fun i : Fin k => i < j), ‖μ_val i‖) *
                  ‖∫ ω, (A_fn j ω - μ_val j) *
                    (∏ i ∈ Finset.univ.filter (fun i : Fin k => j < i), A_fn i ω) ∂μ.measure‖
                ≤ M_h ^ c_pre * (S.Cscreen * (Aj.card : ℝ) * (2 * M_h) * M_h ^ c_post *
                    Real.exp (-a β * (sep_gap : ℝ))) := hmul_j
              _ = S.Cscreen * (Aj.card : ℝ) * (M_h ^ c_pre * (2 * M_h * M_h ^ c_post)) *
                    Real.exp (-a β * (sep_gap : ℝ)) := by ring
              _ ≤ S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) *
                    Real.exp (-a β * (sep_gap : ℝ)) := by
                  have hC := S.hCscreen
                  have hexp := Real.exp_pos (-a β * (sep_gap : ℝ))
                  have h1 : S.Cscreen * (Aj.card : ℝ) ≤ S.Cscreen * ((ℓ : ℝ) ^ 2) :=
                    mul_le_mul_of_nonneg_left hAj_card (le_of_lt hC)
                  have h2 : S.Cscreen * (Aj.card : ℝ) * (M_h ^ c_pre * (2 * M_h * M_h ^ c_post)) ≤
                      S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) :=
                    mul_le_mul h1 hpow_comb (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_right h2 (le_of_lt hexp)
        _ = (k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) * Real.exp (-a β * (sep_gap : ℝ)) := by
            simp; ring
    -- Combine across s : Fin n_p
    have hI_eq : I_diag = ∑ s : Fin n_p, c_p s * ∫ ω, (∏ i : Fin k, ∫ x, h_p s i x
        ∂(B.ancestralKernel β H N (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω))) ∂μ.measure := by
      dsimp only [I_diag]
      simp_rw [hsum_ω]
      rw [integral_finsetSum _ (fun s _ => by
        refine (integrable_const (‖c_p s‖ * M_h ^ k)).mono'
          (measurable_const.mul (Finset.measurable_prod _ fun i _ => hterm_meas s i)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_mul, norm_prod]
        exact mul_le_mul_of_nonneg_left (by
          simpa using finset_prod_norm_le_pow Finset.univ
            (fun i => ∫ x, h_p s i x ∂(B.ancestralKernel β H N
              (readAncestralBlock B.L N oxX ((i.val : ℤ) * (d_sep : ℤ)) ω)))
            M_h (by linarith) (fun i _ => hterm_bdd s i ω)) (norm_nonneg _))]
      refine Finset.sum_congr rfl fun s _ => integral_const_mul _ _
    rw [hI_eq, h1_eq, ← Finset.sum_sub_distrib]
    have hMh_pos : (0 : ℝ) < M_h := by linarith
    have hCscr_pos : 0 < S.Cscreen := S.hCscreen
    have hCsum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hA_pos : 0 < A_sep_num := by dsimp only [A_sep_num]; positivity
    have hexp_small : Real.exp (-a β * (sep_gap : ℝ)) ≤ 1 / A_sep_num := by
      have hceil : Real.log A_sep_num / a β ≤ (sep_gap : ℝ) := by
        dsimp only [sep_gap]
        have := Nat.le_ceil (Real.log A_sep_num / a β)
        push_cast; linarith
      have hmul : Real.log A_sep_num ≤ a β * (sep_gap : ℝ) := by
        have := (div_le_iff₀ (ha_pos β hβ_pos)).mp hceil
        linarith
      calc Real.exp (-a β * (sep_gap : ℝ)) ≤ Real.exp (-Real.log A_sep_num) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / A_sep_num := by rw [Real.exp_neg, Real.exp_log hA_pos, one_div]
    calc ‖∑ s : Fin n_p, (c_p s * _ - c_p s * _)‖
        ≤ ∑ s : Fin n_p, ‖c_p s * _ - c_p s * _‖ := norm_sum_le _ _
      _ ≤ ∑ s : Fin n_p, ‖c_p s‖ *
            ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) * Real.exp (-a β * (sep_gap : ℝ))) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← mul_sub, norm_mul]
          exact mul_le_mul_of_nonneg_left (hprod_diff s) (norm_nonneg _)
      _ = C_sum * ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1))) *
            Real.exp (-a β * (sep_gap : ℝ)) := by
          rw [← Finset.sum_mul]; dsimp only [C_sum]; ring
      _ ≤ C_sum * ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1))) * (1 / A_sep_num) :=
          mul_le_mul_of_nonneg_left hexp_small (by positivity)
      _ ≤ (1 / 8 : ℝ) := by
          rw [mul_one_div, div_le_iff₀ hA_pos]
          have hnp_ge : (1 : ℝ) ≤ (n_p : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (n_p : ℝ) := Nat.cast_nonneg _
            linarith only [this]
          have hnn : 0 ≤ (k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) := by positivity
          have hle : C_sum ≤ ((n_p : ℝ) + 1) * (C_sum + 1) := by
            calc C_sum ≤ 1 * (C_sum + 1) := by linarith only []
              _ ≤ ((n_p : ℝ) + 1) * (C_sum + 1) := mul_le_mul_of_nonneg_right hnp_ge (by linarith only [hCsum_nn])
          have h1 : C_sum * ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1))) ≤
              ((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) := by
            have hm := mul_le_mul_of_nonneg_right hle hnn
            calc C_sum * ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)))
                ≤ ((n_p : ℝ) + 1) * (C_sum + 1) * ((k : ℝ) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1))) := hm
              _ = ((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) := by ring
          have h2 : 8 * (((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1))) ≤
              16 * ((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) + 2 := by
            have : 0 ≤ ((n_p : ℝ) + 1) * (k : ℝ) * (C_sum + 1) * S.Cscreen * ((ℓ : ℝ) ^ 2) * (2 * M_h ^ (k + 1)) := by positivity
            linarith only [this]
          dsimp only [A_sep_num]
          linarith only [h1, h2]
  -- Part B of overlap: 3-step L² alignment bounds ‖∫ star(F_X) F_Y ∂μ - I_diag‖ ≤ 3/8
  have hAlign : ‖(∫ ω, star (F_X ω) * F_Y ω ∂μ.measure) - I_diag‖ ≤ (3 / 8 : ℝ) := by
    have hFX_meas : Measurable F_X :=
      (ancestralBlockExpect_poly_meas_and_geff M B β H N oxX d_sep k (Φ₀ v₀) (hΦ_poly v₀)).1
    have hFY_meas : Measurable F_Y :=
      (ancestralBlockExpect_poly_meas_and_geff M B β H N oxY d_sep k (Φ₀ v₀) (hΦ_poly v₀)).1
    have hFF_meas : Measurable (ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀))) :=
      (ancestralBlockExpect_poly_meas_and_geff M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) hff_mem).1
    have hint_XY : Integrable (fun ω => star (F_X ω) * F_Y ω) μ.measure :=
      (integrable_const (R.supNorm ^ 2)).mono'
        ((continuous_star.measurable.comp hFX_meas).mul hFY_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul, norm_star, sq]
          exact mul_le_mul
            (hQ_bdd oxX (Φ₀ v₀) R.supNorm (le_of_lt hsup_pos) (fun u => by rw [← hf_eq u]; exact R.hbound u) ω)
            (hQ_bdd oxY (Φ₀ v₀) R.supNorm (le_of_lt hsup_pos) (fun u => by rw [← hf_eq u]; exact R.hbound u) ω)
            (norm_nonneg _) (le_of_lt hsup_pos))
    have hint_diag : Integrable (ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀))) μ.measure :=
      (integrable_const (R.supNorm ^ 2)).mono' hFF_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω =>
          hQ_bdd oxX (star (Φ₀ v₀) * (Φ₀ v₀)) (R.supNorm ^ 2) (by positivity)
            (fun u => by
              change ‖star ((Φ₀ v₀) u) * (Φ₀ v₀) u‖ ≤ R.supNorm ^ 2
              rw [norm_mul, norm_star, sq, ← hf_eq u]
              exact mul_le_mul (R.hbound u) (R.hbound u) (norm_nonneg _) (le_of_lt hsup_pos)) ω)
    dsimp only [I_diag]
    rw [← integral_sub hint_XY hint_diag]
    -- Pointwise bound using 3-step chord triangle inequality + (x - 2c)² ≥ 0
    set Q_at : ℤ → Fin k → LatticeConfig M.G → Measure M.G := fun ox i ω =>
      B.ancestralKernel β H N (readAncestralBlock B.L N ox ((i.val : ℤ) * (d_sep : ℤ)) ω)
    set stepTerm : ℤ → ℤ → Fin k → LatticeConfig M.G → ℝ := fun ox₁ ox₂ i ω =>
      ∫ a, ∫ b, M.chordDist a b ^ 2 ∂(Q_at ox₂ i ω) ∂(Q_at ox₁ i ω)
    have hpt_align : ∀ ω : LatticeConfig M.G,
        ‖star (F_X ω) * F_Y ω - ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω‖ ≤
        (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
          ∑ i : Fin k, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) := by
      intro ω
      set μX := Measure.pi (fun i : Fin k => Q_at oxX i ω)
      set μW1 := Measure.pi (fun i : Fin k => Q_at oxW1 i ω)
      set μW2 := Measure.pi (fun i : Fin k => Q_at oxW2 i ω)
      set μY := Measure.pi (fun i : Fin k => Q_at oxY i ω)
      have : IsProbabilityMeasure μX := Measure.pi.instIsProbabilityMeasure _
      have : IsFiniteMeasureOnCompacts μX := inferInstance
      have : IsProbabilityMeasure μW1 := Measure.pi.instIsProbabilityMeasure _
      have : IsFiniteMeasureOnCompacts μW1 := inferInstance
      have : IsProbabilityMeasure μW2 := Measure.pi.instIsProbabilityMeasure _
      have : IsFiniteMeasureOnCompacts μW2 := inferInstance
      have : IsProbabilityMeasure μY := Measure.pi.instIsProbabilityMeasure _
      have : IsFiniteMeasureOnCompacts μY := inferInstance
      have hdiff_int : star (F_X ω) * F_Y ω -
          ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω =
          ∫ u, ∫ v, star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u) ∂μY ∂μX := by
        have h1 : star (F_X ω) * F_Y ω = ∫ u, ∫ v, star ((Φ₀ v₀) u) * (Φ₀ v₀) v ∂μY ∂μX := by
          dsimp only [F_X, F_Y, ancestralBlockExpect]
          have hconj : star (∫ u, (Φ₀ v₀) u ∂μX) = ∫ u, star ((Φ₀ v₀) u) ∂μX := by
            have hint : Integrable (fun u => (Φ₀ v₀) u) μX :=
              continuous_integrable_prob μX inferInstance (Φ₀ v₀).continuous
            have hcomm := ContinuousLinearMap.integral_comp_comm Complex.conjCLE.toContinuousLinearMap hint
            exact hcomm.symm
          rw [hconj, ← integral_mul_const]
          congr 1; funext u
          rw [← integral_const_mul]
        have h2 : ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω =
            ∫ u, ∫ _v, star ((Φ₀ v₀) u) * (Φ₀ v₀) u ∂μY ∂μX := by
          dsimp only [ancestralBlockExpect]
          congr 1; funext u
          simp
        rw [h1, h2]
        have hi1 : Integrable (fun u => ∫ v, star ((Φ₀ v₀) u) * (Φ₀ v₀) v ∂μY) μX := by
          simp_rw [integral_const_mul]
          exact ((continuous_star.comp (Φ₀ v₀).continuous).mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (fun u => ∫ _v, star ((Φ₀ v₀) u) * (Φ₀ v₀) u ∂μY) μX := by
          simp only [integral_const, probReal_univ, one_smul]
          exact ((continuous_star.comp (Φ₀ v₀).continuous).mul (Φ₀ v₀).continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_sub hi1 hi2]
        congr 1; funext u
        rw [← integral_sub
          (((Φ₀ v₀).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
            (star ((Φ₀ v₀) u)))
          (integrable_const _)]
        congr 1; funext v; ring
      rw [hdiff_int]
      have hstep_norm : ‖∫ u, ∫ v, star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u) ∂μY ∂μX‖ ≤
          ∫ u, ∫ w1, ∫ w2, ∫ v,
            ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2))
            ∂μY ∂μW2 ∂μW1 ∂μX := by
        have hbound_pt : ∀ u w1 w2 v : Fin k → M.G,
            ‖star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u)‖ ≤
            (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2) := by
          intro u w1 w2 v
          rw [norm_mul, norm_star, ← hf_eq u, ← hf_eq v]
          have hfu : ‖R.f u‖ ≤ R.supNorm := R.hbound u
          have hlip : ‖R.f v - R.f u‖ ≤ R.lipConst *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i)) := by
            have h1 := R.hlip v u
            have h2 : ∑ i : Fin k, M.chordDist (v i) (u i) ≤
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hsym : M.chordDist (v i) (u i) = M.chordDist (u i) (v i) := by
                have hsq1 := chordDist_sq_eq_interaction M (v i) (u i)
                have hsq2 := chordDist_sq_eq_interaction M (u i) (v i)
                rw [interaction_symm] at hsq1
                have hnn1 : 0 ≤ M.chordDist (v i) (u i) := by unfold PCMGroupRep.chordDist; exact Real.sqrt_nonneg _
                have hnn2 : 0 ≤ M.chordDist (u i) (v i) := by unfold PCMGroupRep.chordDist; exact Real.sqrt_nonneg _
                nlinarith only [hsq1, hsq2, hnn1, hnn2]
              rw [hsym]
              have ht1 := chordDist_triangle M (u i) (w1 i) (v i)
              have ht2 := chordDist_triangle M (w1 i) (w2 i) (v i)
              linarith only [ht1, ht2]
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 R.hlip_nonneg)
          have hlip_sq : ‖R.f v - R.f u‖ ^ 2 ≤ 3 * (k : ℝ) * R.lipConst ^ 2 *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2) := by
            have hsq1 : ‖R.f v - R.f u‖ ^ 2 ≤ (R.lipConst *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hlip 2
            rw [mul_pow] at hsq1
            have hcs := finset_sum_sq_le_card_mul_sum_sq Finset.univ
              (fun i : Fin k => M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i))
            simp only [Finset.card_univ, Fintype.card_fin] at hcs
            have h3sq : ∀ i : Fin k,
                (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i)) ^ 2 ≤
                3 * (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) := by
              intro i
              nlinarith only [sq_nonneg (M.chordDist (u i) (w1 i) - M.chordDist (w1 i) (w2 i)),
                sq_nonneg (M.chordDist (w1 i) (w2 i) - M.chordDist (w2 i) (v i)),
                sq_nonneg (M.chordDist (u i) (w1 i) - M.chordDist (w2 i) (v i))]
            have hsum3 : ∑ i : Fin k,
                (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i)) ^ 2 ≤
                3 * ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2) := by
              rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => h3sq i
            have h2 : (∑ i : Fin k, (M.chordDist (u i) (w1 i) + M.chordDist (w1 i) (w2 i) + M.chordDist (w2 i) (v i))) ^ 2 ≤
                3 * (k : ℝ) * ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2) := by
              have hmul_k := mul_le_mul_of_nonneg_left hsum3 (le_of_lt hk_pos)
              linarith only [hcs, hmul_k]
            have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg R.lipConst)
            linarith only [hsq1, h3]
          have htrick : R.supNorm * ‖R.f v - R.f u‖ ≤ (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * ‖R.f v - R.f u‖ ^ 2 := by
            nlinarith only [sq_nonneg (2 * R.supNorm * ‖R.f v - R.f u‖ - 1 / 2)]
          have hprod_le : ‖R.f u‖ * ‖R.f v - R.f u‖ ≤ R.supNorm * ‖R.f v - R.f u‖ :=
            mul_le_mul_of_nonneg_right hfu (norm_nonneg _)
          have hmul_sq := mul_le_mul_of_nonneg_left hlip_sq (by positivity : (0 : ℝ) ≤ 2 * R.supNorm ^ 2)
          linarith only [hprod_le, htrick, hmul_sq]
        -- Continuous chordDist on M.G × M.G for integrability on compact spaces
        have hcd_cont : Continuous (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) := by
          have hfun : (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) =
              fun p => 2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2 :=
            funext fun p => chordDist_sq_eq_interaction M p.1 p.2
          rw [hfun]
          exact continuous_const.sub (continuous_const.mul (continuous_interaction M))
        have hcd_comp : ∀ {α : Type} [TopologicalSpace α] {f g : α → M.G},
            Continuous f → Continuous g → Continuous (fun a => M.chordDist (f a) (g a) ^ 2) :=
          fun hf hg => continuous_uncurry_comp (φ := fun a b => M.chordDist a b ^ 2) hcd_cont hf hg
        have hdom_v : ∀ (u w1 w2 : Fin k → M.G), Integrable (fun v : Fin k → M.G =>
            (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) μY := fun u w1 w2 =>
          continuous_integrable_prob μY inferInstance
            (by
              refine Continuous.add continuous_const (Continuous.mul continuous_const ?_)
              exact continuous_finsetSum _ fun i _ =>
                Continuous.add continuous_const (hcd_comp continuous_const (continuous_apply i)))
        have hstep_v : ∀ (u w1 w2 : Fin k → M.G),
            ‖∫ v, star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u) ∂μY‖ ≤
            ∫ v, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY := fun u w1 w2 =>
          le_trans (norm_integral_le_integral_norm _)
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (hdom_v u w1 w2) (Filter.Eventually.of_forall fun v => hbound_pt u w1 w2 v))
        -- Integrate hstep_v over w2, w1, u using boundedness of chordDist^2 ≤ 4 * repDim
        have hcd_le : ∀ a b : M.G, M.chordDist a b ^ 2 ≤ 4 * (M.repDim : ℝ) := fun a b => by
          rw [chordDist_sq_eq_interaction]; linarith [neg_le_of_abs_le (interaction_abs_le_repDim M a b)]
        set M_dom : ℝ := (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
            ((k : ℝ) * (12 * (M.repDim : ℝ)))
        have hdom_w2 : ∀ (u w1 : Fin k → M.G), Integrable (fun w2 : Fin k → M.G => ∫ v,
            ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY) μW2 := by
          intro u w1
          have hm : Measurable (fun w2 : Fin k → M.G => ∫ v,
              ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2)) ∂μY) := by
            have hc : Continuous (fun p : (Fin k → M.G) × (Fin k → M.G) =>
                (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                  ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (p.1 i) ^ 2 +
                    M.chordDist (p.1 i) (p.2 i) ^ 2)) :=
              continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
                (continuous_const.add (hcd_comp continuous_const ((continuous_apply i).comp continuous_fst))).add
                  (hcd_comp ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd))))
            exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := μY)).measurable
          refine (integrable_const M_dom).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w2 => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun v => by
            have : 0 ≤ ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) :=
              Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            positivity)]
          calc ∫ v, _ ∂μY ≤ ∫ _v, M_dom ∂μY :=
                integral_mono (hdom_v u w1 w2) (integrable_const _) fun v => by
                  dsimp only [M_dom]
                  have hs : ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) ≤
                      (k : ℝ) * (12 * (M.repDim : ℝ)) := by
                    calc _ ≤ ∑ _i : Fin k, (12 * (M.repDim : ℝ)) :=
                          Finset.sum_le_sum fun i _ => by linarith [hcd_le (u i) (w1 i), hcd_le (w1 i) (w2 i), hcd_le (w2 i) (v i)]
                      _ = (k : ℝ) * (12 * (M.repDim : ℝ)) := by simp
                  have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2))
                  linarith
            _ = M_dom := by simp
        have hstep_w2 : ∀ (u w1 : Fin k → M.G),
            ‖∫ v, star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u) ∂μY‖ ≤
            ∫ w2, ∫ v, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2 := by
          intro u w1
          have hmono := integral_mono (integrable_const _) (hdom_w2 u w1) (fun w2 => hstep_v u w1 w2)
          simpa using hmono
        have hdom_w1 : ∀ (u : Fin k → M.G), Integrable (fun w1 : Fin k → M.G => ∫ w2, ∫ v,
            ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2) μW1 := by
          intro u
          have hm : Measurable (fun w1 : Fin k → M.G => ∫ w2, ∫ v,
              ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2) := by
            have hc : Continuous (fun p : ((Fin k → M.G) × (Fin k → M.G)) × (Fin k → M.G) =>
                (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                  ∑ i : Fin k, (M.chordDist (u i) (p.1.1 i) ^ 2 + M.chordDist (p.1.1 i) (p.1.2 i) ^ 2 +
                    M.chordDist (p.1.2 i) (p.2 i) ^ 2)) :=
              continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
                ((hcd_comp continuous_const ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).add
                  (hcd_comp ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
                    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).add
                  (hcd_comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
                    ((continuous_apply i).comp continuous_snd))))
            exact ((hc.measurable.stronglyMeasurable.integral_prod_right' (ν := μY)).integral_prod_right' (ν := μW2)).measurable
          refine (integrable_const M_dom).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w1 => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun w2 => integral_nonneg fun v => by
            have : 0 ≤ ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) :=
              Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            positivity)]
          calc ∫ w2, _ ∂μW2 ≤ ∫ _w2, M_dom ∂μW2 :=
                integral_mono (hdom_w2 u w1) (integrable_const _) fun w2 => by
                  calc ∫ v, _ ∂μY ≤ ∫ _v, M_dom ∂μY :=
                        integral_mono (hdom_v u w1 w2) (integrable_const _) fun v => by
                          dsimp only [M_dom]
                          have hs : ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) ≤
                              (k : ℝ) * (12 * (M.repDim : ℝ)) := by
                            calc _ ≤ ∑ _i : Fin k, (12 * (M.repDim : ℝ)) :=
                                  Finset.sum_le_sum fun i _ => by linarith [hcd_le (u i) (w1 i), hcd_le (w1 i) (w2 i), hcd_le (w2 i) (v i)]
                              _ = (k : ℝ) * (12 * (M.repDim : ℝ)) := by simp
                          have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2))
                          linarith
                    _ = M_dom := by simp
            _ = M_dom := by simp
        have hstep_w1 : ∀ u,
            ‖∫ v, star ((Φ₀ v₀) u) * ((Φ₀ v₀) v - (Φ₀ v₀) u) ∂μY‖ ≤
            ∫ w1, ∫ w2, ∫ v, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2 ∂μW1 := by
          intro u
          have hmono := integral_mono (integrable_const _) (hdom_w1 u) (fun w1 => hstep_w2 u w1)
          simpa using hmono
        have hdom_u : Integrable (fun u : Fin k → M.G => ∫ w1, ∫ w2, ∫ v,
            ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2 ∂μW1) μX := by
          have hm : Measurable (fun u : Fin k → M.G => ∫ w1, ∫ w2, ∫ v,
              ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2)) ∂μY ∂μW2 ∂μW1) := by
            have hc : Continuous (fun p : (((Fin k → M.G) × (Fin k → M.G)) × (Fin k → M.G)) × (Fin k → M.G) =>
                (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                  ∑ i : Fin k, (M.chordDist (p.1.1.1 i) (p.1.1.2 i) ^ 2 + M.chordDist (p.1.1.2 i) (p.1.2 i) ^ 2 +
                    M.chordDist (p.1.2 i) (p.2 i) ^ 2)) :=
              continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
                ((hcd_comp ((continuous_apply i).comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))
                  ((continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))).add
                  (hcd_comp ((continuous_apply i).comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
                    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)))).add
                  (hcd_comp ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
                    ((continuous_apply i).comp continuous_snd))))
            exact (((hc.measurable.stronglyMeasurable.integral_prod_right' (ν := μY)).integral_prod_right' (ν := μW2)).integral_prod_right' (ν := μW1)).measurable
          refine (integrable_const M_dom).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun w1 => integral_nonneg fun w2 => integral_nonneg fun v => by
            have : 0 ≤ ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) :=
              Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
            positivity)]
          calc ∫ w1, _ ∂μW1 ≤ ∫ _w1, M_dom ∂μW1 :=
                integral_mono (hdom_w1 u) (integrable_const _) fun w1 => by
                  calc ∫ w2, _ ∂μW2 ≤ ∫ _w2, M_dom ∂μW2 :=
                        integral_mono (hdom_w2 u w1) (integrable_const _) fun w2 => by
                          calc ∫ v, _ ∂μY ≤ ∫ _v, M_dom ∂μY :=
                                integral_mono (hdom_v u w1 w2) (integrable_const _) fun v => by
                                  dsimp only [M_dom]
                                  have hs : ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) ≤
                                      (k : ℝ) * (12 * (M.repDim : ℝ)) := by
                                    calc _ ≤ ∑ _i : Fin k, (12 * (M.repDim : ℝ)) :=
                                          Finset.sum_le_sum fun i _ => by linarith [hcd_le (u i) (w1 i), hcd_le (w1 i) (w2 i), hcd_le (w2 i) (v i)]
                                      _ = (k : ℝ) * (12 * (M.repDim : ℝ)) := by simp
                                  have hmul := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2))
                                  linarith
                            _ = M_dom := by simp
                    _ = M_dom := by simp
            _ = M_dom := by simp
        exact le_trans (norm_integral_le_integral_norm _)
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            hdom_u (Filter.Eventually.of_forall hstep_w1))
      -- Evaluate the 4-fold integral of the sum by reducing each coordinate i via measurePreserving_eval
      have heval_4 :
          ∫ u, ∫ w1, ∫ w2, ∫ v,
            ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2))
            ∂μY ∂μW2 ∂μW1 ∂μX =
          (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
            ∑ i : Fin k, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) := by
        have hcd_cont : Continuous (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) := by
          have hfun : (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) =
              fun p => 2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2 :=
            funext fun p => chordDist_sq_eq_interaction M p.1 p.2
          rw [hfun]
          exact continuous_const.sub (continuous_const.mul (continuous_interaction M))
        -- Helper: integrate chordDist(a i, b i)^2 against μ1 × μ2 = stepTerm
        have hcd_comp : ∀ {α : Type} [TopologicalSpace α] {f g : α → M.G},
            Continuous f → Continuous g → Continuous (fun a => M.chordDist (f a) (g a) ^ 2) :=
          fun hf hg => continuous_uncurry_comp (φ := fun a b => M.chordDist a b ^ 2) hcd_cont hf hg
        have heval_pair : ∀ (ox₁ ox₂ : ℤ) (i : Fin k),
            ∫ u, ∫ v, M.chordDist (u i) (v i) ^ 2
              ∂(Measure.pi fun j : Fin k => Q_at ox₂ j ω)
              ∂(Measure.pi fun j : Fin k => Q_at ox₁ j ω) =
            stepTerm ox₁ ox₂ i ω := by
          intro ox₁ ox₂ i
          have hmp2 := measurePreserving_eval (fun j : Fin k => Q_at ox₂ j ω) i
          have hmp1 := measurePreserving_eval (fun j : Fin k => Q_at ox₁ j ω) i
          have hinner : ∀ u : Fin k → M.G,
              ∫ v, M.chordDist (u i) (v i) ^ 2 ∂(Measure.pi fun j : Fin k => Q_at ox₂ j ω) =
              ∫ b, M.chordDist (u i) b ^ 2 ∂(Q_at ox₂ i ω) := by
            intro u
            rw [← hmp2.map_eq, integral_map (measurable_pi_apply i).aemeasurable
              (hcd_comp continuous_const continuous_id).aestronglyMeasurable]
          simp_rw [hinner]
          have hm_out : Measurable (fun a : M.G => ∫ b, M.chordDist a b ^ 2 ∂(Q_at ox₂ i ω)) :=
            (hcd_cont.measurable.stronglyMeasurable.integral_prod_right' (ν := Q_at ox₂ i ω)).measurable
          dsimp only [stepTerm]
          rw [← hmp1.map_eq, integral_map (measurable_pi_apply i).aemeasurable hm_out.aestronglyMeasurable]
        -- Pull constant 1/8, multiplicative constant, and Finset.sum out of all 4 integrals
        have hstep_in : ∀ u w1 w2 : Fin k → M.G,
            ∫ v, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                M.chordDist (w2 i) (v i) ^ 2)) ∂μY =
            (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY) := by
          intro u w1 w2
          have hi_cd : ∀ i : Fin k, Integrable (fun v : Fin k → M.G => M.chordDist (w2 i) (v i) ^ 2) μY := fun i =>
            continuous_integrable_prob μY inferInstance (hcd_comp continuous_const (continuous_apply i))
          have hi_t : ∀ i : Fin k, Integrable (fun v : Fin k → M.G =>
              M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 + M.chordDist (w2 i) (v i) ^ 2) μY := fun i =>
            (integrable_const _).add (hi_cd i)
          have hi_sum : Integrable (fun v : Fin k → M.G =>
              2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  M.chordDist (w2 i) (v i) ^ 2)) μY :=
            (integrable_finsetSum Finset.univ fun i _ => hi_t i).const_mul _
          rw [integral_add (integrable_const _) hi_sum,
            integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi_t i]
          simp only [integral_const, probReal_univ, one_smul]
          congr 2; refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_add (integrable_const _) (hi_cd i)]
          simp
        simp_rw [hstep_in]
        have hstep_w2 : ∀ u w1 : Fin k → M.G,
            ∫ w2, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY)) ∂μW2 =
            (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 +
                (∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) + stepTerm oxW2 oxY i ω) := by
          intro u w1
          have hi_cd2 : ∀ i : Fin k, Integrable (fun w2 : Fin k → M.G => M.chordDist (w1 i) (w2 i) ^ 2) μW2 := fun i =>
            continuous_integrable_prob μW2 inferInstance (hcd_comp continuous_const (continuous_apply i))
          have hi_last : ∀ i : Fin k, Integrable (fun w2 : Fin k → M.G => ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY) μW2 := by
            intro i
            have hc2 : Continuous (fun p : (Fin k → M.G) × (Fin k → M.G) => M.chordDist (p.1 i) (p.2 i) ^ 2) :=
              hcd_comp ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
            have hm := (hc2.measurable.stronglyMeasurable.integral_prod_right' (ν := μY)).measurable
            refine (integrable_const (4 * (M.repDim : ℝ))).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w2 => ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            have hi_v : Integrable (fun v : Fin k → M.G => M.chordDist (w2 i) (v i) ^ 2) μY :=
              continuous_integrable_prob μY inferInstance (hcd_comp continuous_const (continuous_apply i))
            calc ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY ≤ ∫ _v, 4 * (M.repDim : ℝ) ∂μY :=
                  integral_mono hi_v (integrable_const _) fun v => by
                    rw [chordDist_sq_eq_interaction]; linarith only [neg_le_of_abs_le (interaction_abs_le_repDim M (w2 i) (v i))]
              _ = 4 * (M.repDim : ℝ) := by simp
          have hi_term : ∀ i : Fin k, Integrable (fun w2 : Fin k → M.G =>
              M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY) μW2 := fun i =>
            ((integrable_const _).add (hi_cd2 i)).add (hi_last i)
          have hi_sum2 : Integrable (fun w2 : Fin k → M.G =>
              2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2 +
                  ∫ v, M.chordDist (w2 i) (v i) ^ 2 ∂μY)) μW2 :=
            (integrable_finsetSum Finset.univ fun i _ => hi_term i).const_mul _
          rw [integral_add (integrable_const _) hi_sum2,
              integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi_term i]
          simp only [integral_const, probReal_univ, one_smul]
          congr 2; refine Finset.sum_congr rfl fun i _ => ?_
          have hi_ab2 : Integrable (fun w2 : Fin k → M.G =>
              M.chordDist (u i) (w1 i) ^ 2 + M.chordDist (w1 i) (w2 i) ^ 2) μW2 :=
            (integrable_const _).add (hi_cd2 i)
          rw [integral_add hi_ab2 (hi_last i),
              integral_add (integrable_const _) (hi_cd2 i),
              heval_pair oxW2 oxY i]
          simp
        simp_rw [hstep_w2]
        have hstep_w1 : ∀ u : Fin k → M.G,
            ∫ w1, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 +
                (∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) + stepTerm oxW2 oxY i ω)) ∂μW1 =
            (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, ((∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1) +
                stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) := by
          intro u
          have hi_cd1 : ∀ i : Fin k, Integrable (fun w1 : Fin k → M.G => M.chordDist (u i) (w1 i) ^ 2) μW1 := fun i =>
            continuous_integrable_prob μW1 inferInstance (hcd_comp continuous_const (continuous_apply i))
          have hi_mid : ∀ i : Fin k, Integrable (fun w1 : Fin k → M.G => ∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) μW1 := by
            intro i
            have hc1 : Continuous (fun p : (Fin k → M.G) × (Fin k → M.G) => M.chordDist (p.1 i) (p.2 i) ^ 2) :=
              hcd_comp ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
            have hm := (hc1.measurable.stronglyMeasurable.integral_prod_right' (ν := μW2)).measurable
            refine (integrable_const (4 * (M.repDim : ℝ))).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun w1 => ?_)
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
            have hi_w2 : Integrable (fun w2 : Fin k → M.G => M.chordDist (w1 i) (w2 i) ^ 2) μW2 :=
              continuous_integrable_prob μW2 inferInstance (hcd_comp continuous_const (continuous_apply i))
            calc ∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2 ≤ ∫ _w2, 4 * (M.repDim : ℝ) ∂μW2 :=
                  integral_mono hi_w2 (integrable_const _) fun w2 => by
                    rw [chordDist_sq_eq_interaction]; linarith only [neg_le_of_abs_le (interaction_abs_le_repDim M (w1 i) (w2 i))]
              _ = 4 * (M.repDim : ℝ) := by simp
          have hi_term : ∀ i : Fin k, Integrable (fun w1 : Fin k → M.G =>
              M.chordDist (u i) (w1 i) ^ 2 + (∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) +
                stepTerm oxW2 oxY i ω) μW1 := fun i =>
            ((hi_cd1 i).add (hi_mid i)).add (integrable_const _)
          have hi_sum1 : Integrable (fun w1 : Fin k → M.G =>
              2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
                ∑ i : Fin k, (M.chordDist (u i) (w1 i) ^ 2 +
                  (∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) + stepTerm oxW2 oxY i ω)) μW1 :=
            (integrable_finsetSum Finset.univ fun i _ => hi_term i).const_mul _
          rw [integral_add (integrable_const _) hi_sum1,
              integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi_term i]
          simp only [integral_const, probReal_univ, one_smul]
          congr 2; refine Finset.sum_congr rfl fun i _ => ?_
          have hi_ab1 : Integrable (fun w1 : Fin k → M.G =>
              M.chordDist (u i) (w1 i) ^ 2 + ∫ w2, M.chordDist (w1 i) (w2 i) ^ 2 ∂μW2) μW1 :=
            (hi_cd1 i).add (hi_mid i)
          rw [integral_add hi_ab1 (integrable_const _),
              integral_add (hi_cd1 i) (hi_mid i),
              heval_pair oxW1 oxW2 i]
          simp
        simp_rw [hstep_w1]
        have hi_u : ∀ i : Fin k, Integrable (fun u : Fin k → M.G => ∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1) μX := by
          intro i
          have hc0 : Continuous (fun p : (Fin k → M.G) × (Fin k → M.G) => M.chordDist (p.1 i) (p.2 i) ^ 2) :=
            hcd_comp ((continuous_apply i).comp continuous_fst) ((continuous_apply i).comp continuous_snd)
          have hm := (hc0.measurable.stronglyMeasurable.integral_prod_right' (ν := μW1)).measurable
          refine (integrable_const (4 * (M.repDim : ℝ))).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
          rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
          have hi_w1 : Integrable (fun w1 : Fin k → M.G => M.chordDist (u i) (w1 i) ^ 2) μW1 :=
            continuous_integrable_prob μW1 inferInstance (hcd_comp continuous_const (continuous_apply i))
          calc ∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1 ≤ ∫ _w1, 4 * (M.repDim : ℝ) ∂μW1 :=
                integral_mono hi_w1 (integrable_const _) fun w1 => by
                  rw [chordDist_sq_eq_interaction]; linarith only [neg_le_of_abs_le (interaction_abs_le_repDim M (u i) (w1 i))]
            _ = 4 * (M.repDim : ℝ) := by simp
        have hi_uterm : ∀ i : Fin k, Integrable (fun u : Fin k → M.G =>
            (∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1) + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) μX := fun i =>
          ((hi_u i).add (integrable_const _)).add (integrable_const _)
        have hi_sum0 : Integrable (fun u : Fin k → M.G =>
            2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              ∑ i : Fin k, ((∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1) +
                stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω)) μX :=
          (integrable_finsetSum Finset.univ fun i _ => hi_uterm i).const_mul _
        rw [integral_add (integrable_const _) hi_sum0,
            integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi_uterm i]
        simp only [integral_const, probReal_univ, one_smul]
        congr 2; refine Finset.sum_congr rfl fun i _ => ?_
        have hi_ab0 : Integrable (fun u : Fin k → M.G =>
            (∫ w1, M.chordDist (u i) (w1 i) ^ 2 ∂μW1) + stepTerm oxW1 oxW2 i ω) μX :=
          (hi_u i).add (integrable_const _)
        rw [integral_add hi_ab0 (integrable_const _),
            integral_add (hi_u i) (integrable_const _), heval_pair oxX oxW1 i]
        simp
      exact le_trans hstep_norm (le_of_eq heval_4)
    -- Integrate hpt_align over μ using translation invariance μ.transInv!
    have hstep_int : ∀ (ox₁ ox₂ : ℤ) (i : Fin k), ox₂ = ox₁ + (ℓ : ℤ) →
        Integrable (stepTerm ox₁ ox₂ i) μ.measure ∧
        ∫ ω, stepTerm ox₁ ox₂ i ω ∂μ.measure = terminalSqEdgeExpect M B μ.measure β H N .time := by
      intro ox₁ ox₂ i hox
      have hcd_meas : Measurable (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) := by
        have hfun : (fun p : M.G × M.G => M.chordDist p.1 p.2 ^ 2) =
            fun p => 2 * (M.repDim : ℝ) - 2 * M.interaction p.1 p.2 :=
          funext fun p => chordDist_sq_eq_interaction M p.1 p.2
        rw [hfun]
        exact measurable_const.sub (measurable_const.mul
          (measurable_interaction_main M measurable_fst measurable_snd))
      have hstep_meas : Measurable (stepTerm ox₁ ox₂ i) := by
        have hm1 : Measurable (fun p : M.G × (AncestralSite B.L N → M.G) =>
            ∫ b, M.chordDist p.1 b ^ 2 ∂(B.ancestralKernel β H N p.2)) := by
          have hm : Measurable (fun q : (M.G × (AncestralSite B.L N → M.G)) × M.G =>
              M.chordDist q.1.1 q.2 ^ 2) := by
            have heq : (fun q : (M.G × (AncestralSite B.L N → M.G)) × M.G => M.chordDist q.1.1 q.2 ^ 2) =
                fun q => 2 * (M.repDim : ℝ) - 2 * M.interaction q.1.1 q.2 :=
              funext fun q => chordDist_sq_eq_interaction M q.1.1 q.2
            rw [heq]
            exact measurable_const.sub (measurable_const.mul
              (measurable_interaction_main M (measurable_fst.comp measurable_fst) measurable_snd))
          set κ₁ : Kernel (M.G × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.snd : M.G × (AncestralSite B.L N → M.G) → _) measurable_snd
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₁)).measurable
        have hm2 : Measurable (fun p : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) =>
            ∫ a, (∫ b, M.chordDist a b ^ 2 ∂(B.ancestralKernel β H N p.2)) ∂(B.ancestralKernel β H N p.1)) := by
          have hm : Measurable (fun q : ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) × M.G =>
              ∫ b, M.chordDist q.2 b ^ 2 ∂(B.ancestralKernel β H N q.1.2)) :=
            hm1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
          set κ₂ : Kernel ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.fst : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) → _) measurable_fst
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₂)).measurable
        exact hm2.comp ((measurable_readAncestralBlock M B.L N ox₁ ((i.val : ℤ) * (d_sep : ℤ))).prodMk
          (measurable_readAncestralBlock M B.L N ox₂ ((i.val : ℤ) * (d_sep : ℤ))))
      have hint : Integrable (stepTerm ox₁ ox₂ i) μ.measure := by
        refine (integrable_const (4 * (M.repDim : ℝ))).mono' hstep_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)]
        calc ∫ a, ∫ b, M.chordDist a b ^ 2 ∂(Q_at ox₂ i ω) ∂(Q_at ox₁ i ω)
            ≤ ∫ _a, 4 * (M.repDim : ℝ) ∂(Q_at ox₁ i ω) := by
              refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun a => ?_)
              dsimp only
              calc ∫ b, M.chordDist a b ^ 2 ∂(Q_at ox₂ i ω) ≤ ∫ _b, 4 * (M.repDim : ℝ) ∂(Q_at ox₂ i ω) :=
                    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
                      (integrable_const _) (Filter.Eventually.of_forall fun b => by
                        dsimp only; rw [chordDist_sq_eq_interaction]
                        linarith [neg_le_of_abs_le (interaction_abs_le_repDim M a b)])
                _ = 4 * (M.repDim : ℝ) := by simp
          _ = 4 * (M.repDim : ℝ) := by simp
      refine ⟨hint, ?_⟩
      -- Translation invariance: shift by (ox₁, i * d_sep)
      unfold terminalSqEdgeExpect
      dsimp only
      have hmap := μ.transInv ox₁ ((i.val : ℤ) * (d_sep : ℤ))
      have hmeas_base : Measurable (fun ω : LatticeConfig M.G =>
          ∫ u, ∫ v, M.chordDist u v ^ 2
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N (B.L ^ N : ℤ) 0 ω))
            ∂(B.ancestralKernel β H N (readAncestralBlock B.L N 0 0 ω))) := by
        have hm1 : Measurable (fun p : M.G × (AncestralSite B.L N → M.G) =>
            ∫ b, M.chordDist p.1 b ^ 2 ∂(B.ancestralKernel β H N p.2)) := by
          have hm : Measurable (fun q : (M.G × (AncestralSite B.L N → M.G)) × M.G =>
              M.chordDist q.1.1 q.2 ^ 2) := by
            have heq : (fun q : (M.G × (AncestralSite B.L N → M.G)) × M.G => M.chordDist q.1.1 q.2 ^ 2) =
                fun q => 2 * (M.repDim : ℝ) - 2 * M.interaction q.1.1 q.2 :=
              funext fun q => chordDist_sq_eq_interaction M q.1.1 q.2
            rw [heq]
            exact measurable_const.sub (measurable_const.mul
              (measurable_interaction_main M (measurable_fst.comp measurable_fst) measurable_snd))
          set κ₁ : Kernel (M.G × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.snd : M.G × (AncestralSite B.L N → M.G) → _) measurable_snd
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₁)).measurable
        have hm2 : Measurable (fun p : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) =>
            ∫ a, (∫ b, M.chordDist a b ^ 2 ∂(B.ancestralKernel β H N p.2)) ∂(B.ancestralKernel β H N p.1)) := by
          have hm : Measurable (fun q : ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) × M.G =>
              ∫ b, M.chordDist q.2 b ^ 2 ∂(B.ancestralKernel β H N q.1.2)) :=
            hm1.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
          set κ₂ : Kernel ((AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G)) M.G :=
            (B.ancestralKernel β H N).comap (Prod.fst : (AncestralSite B.L N → M.G) × (AncestralSite B.L N → M.G) → _) measurable_fst
          exact (hm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ₂)).measurable
        exact hm2.comp ((measurable_readAncestralBlock M B.L N 0 0).prodMk
          (measurable_readAncestralBlock M B.L N (B.L ^ N : ℤ) 0))
      rw [← hmap, integral_map (measurable_shiftLattice M ox₁ ((i.val : ℤ) * (d_sep : ℤ))).aemeasurable
        hmeas_base.aestronglyMeasurable]
      congr 1; funext ω
      dsimp only [stepTerm, Q_at]
      have hr1 : readAncestralBlock B.L N ox₁ ((i.val : ℤ) * (d_sep : ℤ)) ω =
          readAncestralBlock B.L N 0 0 (shiftLattice ox₁ ((i.val : ℤ) * (d_sep : ℤ)) ω) := by
        funext p; simp only [readAncestralBlock, shiftLattice, zero_add]
        congr 1; apply Prod.ext <;> omega
      have hr2 : readAncestralBlock B.L N ox₂ ((i.val : ℤ) * (d_sep : ℤ)) ω =
          readAncestralBlock B.L N (B.L ^ N : ℤ) 0 (shiftLattice ox₁ ((i.val : ℤ) * (d_sep : ℤ)) ω) := by
        funext p; simp only [readAncestralBlock, shiftLattice, zero_add, hox, ℓ]
        congr 1; apply Prod.ext
        · push_cast; omega
        · omega
      rw [hr1, hr2]
    have hox1 : oxW1 = oxX + (ℓ : ℤ) := by dsimp only [oxW1, oxX]; omega
    have hox2 : oxW2 = oxW1 + (ℓ : ℤ) := rfl
    have hox3 : oxY = oxW2 + (ℓ : ℤ) := by dsimp only [oxY, oxW2]; omega
    have hi_term_ω : ∀ i : Fin k, Integrable (fun ω =>
        stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) μ.measure := fun i =>
      (((hstep_int oxX oxW1 i hox1).1).add ((hstep_int oxW1 oxW2 i hox2).1)).add
        ((hstep_int oxW2 oxY i hox3).1)
    have hi_rhs_sum : Integrable (fun ω => 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
        ∑ i : Fin k, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω)) μ.measure :=
      (integrable_finsetSum Finset.univ fun i _ => hi_term_ω i).const_mul _
    have hrhs_int : Integrable (fun ω => (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
        ∑ i : Fin k, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω)) μ.measure :=
      (integrable_const _).add hi_rhs_sum
    calc ‖∫ ω, (star (F_X ω) * F_Y ω - ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω) ∂μ.measure‖
        ≤ ∫ ω, ‖star (F_X ω) * F_Y ω - ancestralBlockExpect M B β H N oxX d_sep k (star (Φ₀ v₀) * (Φ₀ v₀)) ω‖ ∂μ.measure :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ω, ((1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
            ∑ i : Fin k, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω)) ∂μ.measure :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hrhs_int
            (Filter.Eventually.of_forall hpt_align)
      _ = (1 / 8 : ℝ) + 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
            (3 * (k : ℝ) * terminalSqEdgeExpect M B μ.measure β H N .time) := by
          rw [integral_add (integrable_const _) hi_rhs_sum,
              integral_const_mul, integral_finsetSum Finset.univ fun i _ => hi_term_ω i]
          simp only [integral_const, probReal_univ, one_smul]
          congr 2
          have hsum_eq : ∑ i : Fin k, ∫ ω, (stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω + stepTerm oxW2 oxY i ω) ∂μ.measure =
              ∑ _i : Fin k, (3 * terminalSqEdgeExpect M B μ.measure β H N .time) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hi_12 : Integrable (fun ω => stepTerm oxX oxW1 i ω + stepTerm oxW1 oxW2 i ω) μ.measure :=
              ((hstep_int oxX oxW1 i hox1).1).add ((hstep_int oxW1 oxW2 i hox2).1)
            rw [integral_add hi_12 ((hstep_int oxW2 oxY i hox3).1),
                integral_add ((hstep_int oxX oxW1 i hox1).1) ((hstep_int oxW1 oxW2 i hox2).1),
                (hstep_int oxX oxW1 i hox1).2, (hstep_int oxW1 oxW2 i hox2).2, (hstep_int oxW2 oxY i hox3).2]
            ring
          rw [hsum_eq]; simp; ring
      _ ≤ (1 / 8 : ℝ) + (1 / 4 : ℝ) := by
          have hcoeff_eq : 2 * R.supNorm ^ 2 * (3 * (k : ℝ) * R.lipConst ^ 2) *
              (3 * (k : ℝ) * terminalSqEdgeExpect M B μ.measure β H N .time) =
              (2 * R.supNorm ^ 2 * (9 * (k : ℝ) ^ 2 * R.lipConst ^ 2)) *
                terminalSqEdgeExpect M B μ.measure β H N .time := by ring
          rw [hcoeff_eq]
          have hnn_e : 0 ≤ Cent * Real.log H / (H * terminalCutoff B.P H) := by
            have hH_pos : 0 < H := Real.sqrt_pos.mpr hβ_pos
            have hlogH : 0 ≤ Real.log H := Real.log_nonneg (by
              have : 1 ≤ H := by
                have := B.hH0; linarith [hBlk.1]
              exact this)
            exact div_nonneg (mul_nonneg (le_of_lt hCent) hlogH) (mul_nonneg (le_of_lt hH_pos) (le_of_lt hH_ent.1))
          have h1 : (2 * R.supNorm ^ 2 * (9 * (k : ℝ) ^ 2 * R.lipConst ^ 2)) *
              terminalSqEdgeExpect M B μ.measure β H N .time ≤
              C_lip_tot * (Cent * Real.log H / (H * terminalCutoff B.P H)) := by
            have ha := mul_le_mul_of_nonneg_left hEnt_time (by positivity : 0 ≤ 2 * R.supNorm ^ 2 * (9 * (k : ℝ) ^ 2 * R.lipConst ^ 2))
            have hb : (2 * R.supNorm ^ 2 * (9 * (k : ℝ) ^ 2 * R.lipConst ^ 2)) ≤ C_lip_tot := by
              dsimp only [C_lip_tot]; linarith
            exact le_trans ha (mul_le_mul_of_nonneg_right hb hnn_e)
          have h2 : C_lip_tot * (Cent * Real.log H / (H * terminalCutoff B.P H)) ≤ 1 / 4 := by
            have := mul_le_mul_of_nonneg_left hH_ent.2.2 (le_of_lt hClip_pos)
            have hcalc : C_lip_tot * (1 / (4 * C_lip_tot)) = 1 / 4 := by field_simp [ne_of_gt hClip_pos]
            linarith
          linarith
      _ = (3 / 8 : ℝ) := by norm_num
  -- Combine Part A and Part B to get 1/2 ≤ R.supNorm ^ 2 * r ^ (2ℓ + 1)
  have hoverlap_ge : (1 / 2 : ℝ) ≤ R.supNorm ^ 2 * r ^ (2 * ℓ + 1) := by
    have hnorm_half : (1 / 2 : ℝ) ≤ ‖inner ℂ uVec (((transferOp M μ) ^ (2 * ℓ + 1)) vVec)‖ := by
      rw [hinner_XY]
      have htot : ‖(∫ ω, star (F_X ω) * F_Y ω ∂μ.measure) - 1‖ ≤ (1 / 2 : ℝ) := by
        have htri := norm_add_le ((∫ ω, star (F_X ω) * F_Y ω ∂μ.measure) - I_diag) (I_diag - 1)
        have hadd : ((∫ ω, star (F_X ω) * F_Y ω ∂μ.measure) - I_diag) + (I_diag - 1) =
            (∫ ω, star (F_X ω) * F_Y ω ∂μ.measure) - 1 := by ring
        rw [hadd] at htri
        linarith
      have hrev := norm_sub_norm_le (1 : ℂ) (∫ ω, star (F_X ω) * F_Y ω ∂μ.measure)
      rw [norm_one, norm_sub_rev] at hrev
      linarith
    have hcs := norm_inner_le_norm (𝕜 := ℂ) uVec (((transferOp M μ) ^ (2 * ℓ + 1)) vVec)
    have hpow := transferOp_pow_norm_le_H_sector M μ hInv π (2 * ℓ + 1) hv_mem
    have hmul1 : ‖uVec‖ * ‖((transferOp M μ) ^ (2 * ℓ + 1)) vVec‖ ≤
        R.supNorm * (r ^ (2 * ℓ + 1) * R.supNorm) := by
      have h2 : ‖((transferOp M μ) ^ (2 * ℓ + 1)) vVec‖ ≤ r ^ (2 * ℓ + 1) * R.supNorm :=
        le_trans hpow (mul_le_mul_of_nonneg_left hnorm_V (pow_nonneg (le_of_lt hr_pos) _))
      exact mul_le_mul hnorm_U h2 (norm_nonneg _) (le_of_lt hsup_pos)
    linarith
  -- Apply os_contraction_and_spectral_bounds.3 to get spectralGap r ≤ log(2 supNorm²) / (2ℓ + 1)
  have hspec := hOS.2.2 r R.supNorm ℓ (le_of_lt hr_pos) (le_of_lt hr_lt1) hsup1 hℓ_pos hoverlap_ge
  have hlower_lim : c_coeff - ε < -Real.log (spectralGap r) / β := by
    have hlog_m : Real.log (spectralGap r) ≤ Real.log (Real.log (2 * R.supNorm ^ 2)) - Real.log (2 * (ℓ : ℝ) + 1) := by
      have h1 := Real.log_le_log hm_pos hspec.2
      rw [Real.log_div (ne_of_gt hlog2s_pos) (by positivity)] at h1
      exact h1
    have hlog_ell : (N : ℝ) * Real.log (B.L : ℝ) ≤ Real.log (2 * (ℓ : ℝ) + 1) := by
      have hL_pos : (0 : ℝ) < (B.L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) B.hL)
      have hle : (ℓ : ℝ) ≤ 2 * (ℓ : ℝ) + 1 := by linarith
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (ℓ : ℝ)) hle
      have h2 : Real.log (ℓ : ℝ) = (N : ℝ) * Real.log (B.L : ℝ) := by
        dsimp only [ℓ]; rw [Nat.cast_pow, Real.log_pow]
      linarith
    have hN_asymp := hBlk.2.2.2.2.1
    have hN_lo : c_coeff * β - (c_coeff * Real.sqrt β + Real.log (B.L : ℝ)) ≤ (N : ℝ) * Real.log (B.L : ℝ) := by
      have := (abs_le.mp hN_asymp).1
      dsimp only [c_coeff]; linarith
    have hlog_bound : -Real.log (spectralGap r) ≥
        c_coeff * β - (c_coeff * Real.sqrt β + Real.log (B.L : ℝ) + |Real.log (Real.log (2 * R.supNorm ^ 2))|) := by
      have := le_abs_self (Real.log (Real.log (2 * R.supNorm ^ 2)))
      linarith
    have hsqrt_le : c_coeff * Real.sqrt β + Real.log (B.L : ℝ) + |Real.log (Real.log (2 * R.supNorm ^ 2))| ≤
        C_err_lo * Real.sqrt β := by
      have hsqrt1 : 1 ≤ Real.sqrt β := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt β := Real.sqrt_le_sqrt (by linarith)
      have hlogL_nn : 0 ≤ Real.log (B.L : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) B.hL))
      dsimp only [C_err_lo]
      nlinarith [abs_nonneg (Real.log (Real.log (2 * R.supNorm ^ 2)))]
    have hCerr_lt : C_err_lo * Real.sqrt β < ε * β := by
      have hβ_err : (2 * C_err_lo / ε) ^ 2 < β := by
        have h1 : (2 * C_err_lo / ε) ^ 2 + 16 ≤ β_lower :=
          le_trans (le_max_left _ _) (le_max_right _ _)
        have h2 : β_lower ≤ β := le_trans (le_max_right _ _) hβ
        linarith
      have hC_pos : 0 < C_err_lo := by
        have hlogL_nn : 0 ≤ Real.log (B.L : ℝ) := Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num) B.hL))
        dsimp only [C_err_lo]; linarith [abs_nonneg (Real.log (Real.log (2 * R.supNorm ^ 2)))]
      have hsqrt_gt : 2 * C_err_lo / ε < Real.sqrt β := by
        have h1 : 0 ≤ 2 * C_err_lo / ε := by positivity
        rw [← Real.sqrt_sq h1]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hβ_err
      have hmul : 2 * C_err_lo < ε * Real.sqrt β := by
        linarith [(div_lt_iff₀ hε).mp hsqrt_gt]
      have h2 := mul_lt_mul_of_pos_right hmul (Real.sqrt_pos.mpr hβ_pos)
      have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (le_of_lt hβ_pos)
      nlinarith
    rw [lt_div_iff₀ hβ_pos]
    linarith
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Part 6: Theorem 1.1(e) — Charged and left-invariant complement uniform log-law -/

/-- Complete proof helper for Theorem 1.1(e) (`thm_1_1_e_complement_log_law`). -/
public theorem thm_1_1_e_complement_log_law_helper (M : PCMGroupRep)
    (S : ScreeningExternalInputs M)
    (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (_DR : DriftExternalInputs M B PT) (ET : EffectiveTypesExternalInputs M)
    (hCor22 : ∃ (a : ℝ → ℝ) (Casymp β₀ : ℝ),
      0 < Casymp ∧ 2 ≤ β₀ ∧
      (∀ β > 0, 0 < a β) ∧
      (∀ β ≥ β₀, -Real.log (a β) ≤
        (8 * Real.pi / M.cG) * β + Casymp * Real.sqrt (β * Real.log β)) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A D : Finset LatticeSite) (r : ℕ)
          (F H : LocalObs M.G) (normF normH : ℝ),
          1 ≤ r → SetsSeparatedBy A D r →
          Measurable F → Measurable H →
          SupportedOn A F → SupportedOn D H →
          BoundedObs normF F → BoundedObs normH H → 0 ≤ normF → 0 ≤ normH →
          HasZeroLeftOrRightAvg M F →
          ‖∫ ω, F ω * H ω ∂μ‖ ≤
            S.Cscreen * (A.card : ℝ) * normF * normH * Real.exp (-a β * (r : ℝ))) ∧
      (∀ (β : ℝ) (hβ : 0 < β) (μ : Measure (LatticeConfig M.G)),
        IsGibbsState M (le_of_lt hβ) μ →
        ∀ (A : Finset LatticeSite) (F : LocalObs M.G) (normF : ℝ),
          Measurable F → SupportedOn A F → BoundedObs normF F → 0 ≤ normF →
          HasZeroLeftOrRightAvg M F →
          ∫ ω, F ω ∂μ = 0))
    (hLem52 : ∀ π : EffectiveIrrep M, Nonempty (TypeRealization M π))
    (hOS : (∀ (β : ℝ) (μ : RPState M β),
      (∀ x y : ReflectionHilbert M μ,
        inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) ∧
      (∀ x : ReflectionHilbert M μ, 0 ≤ (inner ℂ x (transferOp M μ x)).re) ∧
      (∀ x : ReflectionHilbert M μ, ‖transferOp M μ x‖ ≤ ‖x‖)) ∧
    (∀ (β : ℝ) (μ : RPState M β)
      (K : Submodule ℂ (ReflectionHilbert M μ)) (D_dense : Set (ReflectionHilbert M μ)) (a : ℝ),
      (∀ x y, inner ℂ (transferOp M μ x) y = inner ℂ x (transferOp M μ y)) →
      0 < a →
      D_dense ⊆ (K : Set (ReflectionHilbert M μ)) →
      (K : Set (ReflectionHilbert M μ)) ⊆ closure D_dense →
      (∀ v ∈ D_dense, ∃ Cv > 0, ∀ n : ℕ, 1 ≤ n → ‖((transferOp M μ) ^ n) v‖ ^ 2 ≤ Cv * Real.exp (-2 * (n : ℝ) * a)) →
      restrictedOpNorm (transferOp M μ) K ≤ Real.exp (-a)))
    (hThm11d : ∀ π : EffectiveIrrep M, π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (sectorGap M μ π) / β)
        (8 * Real.pi / M.cG)) :
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (chargedGap M μ) / β)
      (8 * Real.pi / M.cG) ∧
    TendstoUniformlyAtTop (State := fun β => RPState M β)
      (fun β μ => -Real.log (leftChargedGap M μ) / β)
      (8 * Real.pi / M.cG) := by
  rcases hCor22 with ⟨a, Casymp, β₀_s, hCasymp, hβ₀_s, ha_pos, ha_rate, hScreen, hZero⟩
  have hInvAll : ∀ β > 0, ∀ μ : RPState M β, IsGeffInvariant M μ.measure :=
    thm_1_1_a_invariance_helper M hZero
  rcases ET.exists_left_nontrivial with ⟨πL, hπL, hπL_right⟩
  obtain ⟨R_L⟩ := hLem52 πL
  have hLim_πL := hThm11d πL hπL
  set c_coeff : ℝ := 8 * Real.pi / M.cG
  -- Helper proving the squeeze for any intermediate subspace K with H_sector πL ≤ K ≤ H_charged
  have hsqueeze : ∀ (gapFn : ∀ β, RPState M β → ℝ),
      (∀ (β : ℝ) (hβ : 0 < β) (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure),
        gapFn β μ ≤ sectorGap M μ πL ∧ a β ≤ gapFn β μ) →
      TendstoUniformlyAtTop (State := fun β => RPState M β)
        (fun β μ => -Real.log (gapFn β μ) / β) c_coeff := by
    intro gapFn hbounds ε hε
    rcases hLim_πL ε hε with ⟨β₁, hβ₁_pos, hβ₁⟩
    set β₂ : ℝ := max (max β₁ β₀_s) ((2 * Casymp / ε) ^ 4 + 16)
    have hβ₂_pos : 0 < β₂ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    refine ⟨β₂, hβ₂_pos, fun β hβ μ => ?_⟩
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ₂_pos hβ
    have hβ_1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβ_s : β₀_s ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hInv : IsGeffInvariant M μ.measure := hInvAll β hβ_pos μ
    rcases hbounds β hβ_pos μ hInv with ⟨hle_sec, hge_a⟩
    have hgap_pos : 0 < gapFn β μ := lt_of_lt_of_le (ha_pos β hβ_pos) hge_a
    have hlo : c_coeff - ε < -Real.log (gapFn β μ) / β := by
      have hsec_lim := (abs_sub_lt_iff.mp (hβ₁ β hβ_1 μ)).2
      have hlog_le : Real.log (gapFn β μ) ≤ Real.log (sectorGap M μ πL) :=
        Real.log_le_log hgap_pos hle_sec
      have hdiv : -Real.log (sectorGap M μ πL) / β ≤ -Real.log (gapFn β μ) / β :=
        div_le_div_of_nonneg_right (by linarith) (le_of_lt hβ_pos)
      linarith
    have hhi : -Real.log (gapFn β μ) / β < c_coeff + ε := by
      have hlog_le : -Real.log (gapFn β μ) ≤ -Real.log (a β) := by
        have := Real.log_le_log (ha_pos β hβ_pos) hge_a; linarith
      have hrate := ha_rate β hβ_s
      have hlogβ_le : Real.log β ≤ 2 * β ^ (1 / 2 : ℝ) := by
        have h := Real.log_le_rpow_div (le_of_lt hβ_pos) (by norm_num : (0 : ℝ) < 1 / 2)
        have heq : β ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * β ^ (1 / 2 : ℝ) := by ring
        rwa [heq] at h
      have hβ_4 : (2 * Casymp / ε) ^ 4 < β := by
        have h1 : (2 * Casymp / ε) ^ 4 + 16 ≤ β₂ := le_max_right _ _
        linarith
      have hβ_ge16 : 16 ≤ β := by
        have h1 : (16 : ℝ) ≤ (2 * Casymp / ε) ^ 4 + 16 := by linarith [pow_nonneg (by positivity : 0 ≤ 2 * Casymp / ε) 4]
        linarith [le_max_right (max β₁ β₀_s) ((2 * Casymp / ε) ^ 4 + 16)]
      have hsqrt_lt : Casymp * Real.sqrt (β * Real.log β) < ε * β := by
        have hsq_lt : (Casymp * Real.sqrt (β * Real.log β)) ^ 2 < (ε * β) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (mul_nonneg (le_of_lt hβ_pos) (Real.log_nonneg (by linarith))), mul_pow]
          have hβ_half_sq : (β ^ (1 / 2 : ℝ)) ^ 2 = β := by
            rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (le_of_lt hβ_pos)]
          have hβ_rpow_pos : 0 < β ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hβ_pos _
          have h1' : Casymp ^ 2 * (β * Real.log β) ≤ Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogβ_le (le_of_lt hβ_pos)) (sq_nonneg _)
          have h2' : (2 * Casymp ^ 2) < ε ^ 2 * β ^ (1 / 2 : ℝ) := by
            have hpow2 : (2 * Casymp / ε) ^ 2 < β ^ (1 / 2 : ℝ) := by
              have hsq4 : ((2 * Casymp / ε) ^ 2) ^ 2 = (2 * Casymp / ε) ^ 4 := by ring
              have hlt_sq : ((2 * Casymp / ε) ^ 2) ^ 2 < (β ^ (1 / 2 : ℝ)) ^ 2 := by
                rw [hsq4, hβ_half_sq]; exact hβ_4
              nlinarith [sq_nonneg (2 * Casymp / ε)]
            have h3 : (2 * Casymp / ε) ^ 2 = 4 * Casymp ^ 2 / ε ^ 2 := by ring
            rw [h3, div_lt_iff₀ (sq_pos_of_pos hε)] at hpow2
            nlinarith [sq_pos_of_pos hCasymp]
          have h3' : Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) < ε ^ 2 * β ^ 2 := by
            have heq1 : Casymp ^ 2 * (β * (2 * β ^ (1 / 2 : ℝ))) = (2 * Casymp ^ 2) * (β * β ^ (1 / 2 : ℝ)) := by ring
            have heq2 : ε ^ 2 * β ^ 2 = (ε ^ 2 * β ^ (1 / 2 : ℝ)) * (β * β ^ (1 / 2 : ℝ)) := by
              calc ε ^ 2 * β ^ 2 = ε ^ 2 * (β * β) := by ring
                _ = ε ^ 2 * (β * (β ^ (1 / 2 : ℝ)) ^ 2) := by rw [hβ_half_sq]
                _ = (ε ^ 2 * β ^ (1 / 2 : ℝ)) * (β * β ^ (1 / 2 : ℝ)) := by ring
            rw [heq1, heq2]
            exact mul_lt_mul_of_pos_right h2' (mul_pos hβ_pos hβ_rpow_pos)
          linarith
        nlinarith [mul_nonneg (le_of_lt hCasymp) (Real.sqrt_nonneg (β * Real.log β)), mul_pos hε hβ_pos]
      rw [div_lt_iff₀ hβ_pos]
      linarith
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  -- Verify subspace inclusions H_sector πL ≤ H_left_charged ≤ H_charged
  have hsub_chain : ∀ (β : ℝ) (hβ : 0 < β) (μ : RPState M β) (hInv : IsGeffInvariant M μ.measure),
      H_sector M μ hInv πL ≤ H_left_charged M μ hInv ∧
      H_left_charged M μ hInv ≤ H_charged M μ hInv := by
    intro β hβ μ hInv
    refine ⟨H_sector_le_H_left_charged M μ hInv πL hπL hπL_right, ?_⟩
    unfold H_left_charged H_charged
    apply Submodule.orthogonal_le
    intro v hv g
    exact hv (QuotientGroup.mk (g, (1 : M.G)))
  constructor
  · refine hsqueeze (fun _ μ => chargedGap M μ) fun β hβ μ hInv => ?_
    have hch_le : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) ≤ Real.exp (-a β) :=
      charged_norm_le_exp_neg_a M hβ μ hInv (ha_pos β hβ) S.hCscreen
        (hScreen β hβ μ.measure μ.gibbs) (hOS.1 β μ).1
        (fun K D_dense h1 h2 h3 => hOS.2 β μ K D_dense (a β) (hOS.1 β μ).1 (ha_pos β hβ) h1 h2 h3)
    have hch_lt1 : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1 :=
      lt_of_le_of_lt hch_le (Real.exp_lt_one_iff.mpr (by linarith [ha_pos β hβ]))
    have hocc := thm_1_1_c_sector_occurrence_and_gap_helper M hβ μ hInv πL hπL hch_lt1 R_L
    have hr_le : restrictedOpNorm (transferOp M μ) (H_sector M μ hInv πL) ≤
        restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) :=
      restrictedOpNorm_mono (transferOp M μ)
        (le_trans (hsub_chain β hβ μ hInv).1 (hsub_chain β hβ μ hInv).2)
    have hr_ch_pos : 0 < restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) :=
      lt_of_lt_of_le hocc.2.1 hr_le
    unfold chargedGap sectorGap
    simp only [hInv, ↓reduceDIte]
    unfold spectralGap
    constructor
    · linarith [Real.log_le_log hocc.2.1 hr_le]
    · have hlog := Real.log_le_log hr_ch_pos hch_le
      rw [Real.log_exp] at hlog; linarith
  · refine hsqueeze (fun _ μ => leftChargedGap M μ) fun β hβ μ hInv => ?_
    have hch_le : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) ≤ Real.exp (-a β) :=
      charged_norm_le_exp_neg_a M hβ μ hInv (ha_pos β hβ) S.hCscreen
        (hScreen β hβ μ.measure μ.gibbs) (hOS.1 β μ).1
        (fun K D_dense h1 h2 h3 => hOS.2 β μ K D_dense (a β) (hOS.1 β μ).1 (ha_pos β hβ) h1 h2 h3)
    have hch_lt1 : restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) < 1 :=
      lt_of_le_of_lt hch_le (Real.exp_lt_one_iff.mpr (by linarith [ha_pos β hβ]))
    have hocc := thm_1_1_c_sector_occurrence_and_gap_helper M hβ μ hInv πL hπL hch_lt1 R_L
    have hr1 : restrictedOpNorm (transferOp M μ) (H_sector M μ hInv πL) ≤
        restrictedOpNorm (transferOp M μ) (H_left_charged M μ hInv) :=
      restrictedOpNorm_mono (transferOp M μ) (hsub_chain β hβ μ hInv).1
    have hr2 : restrictedOpNorm (transferOp M μ) (H_left_charged M μ hInv) ≤
        restrictedOpNorm (transferOp M μ) (H_charged M μ hInv) :=
      restrictedOpNorm_mono (transferOp M μ) (hsub_chain β hβ μ hInv).2
    have hr_l_pos : 0 < restrictedOpNorm (transferOp M μ) (H_left_charged M μ hInv) :=
      lt_of_lt_of_le hocc.2.1 hr1
    unfold leftChargedGap sectorGap
    simp only [hInv, ↓reduceDIte]
    unfold spectralGap
    constructor
    · linarith [Real.log_le_log hocc.2.1 hr1]
    · have hlog := Real.log_le_log hr_l_pos (le_trans hr2 hch_le)
      rw [Real.log_exp] at hlog; linarith

/-! ### Part 7: Abstract / Introduction `SU(N)` defining specialization -/

/-- Complete proof helper for `thm_1_1_suN_defining` from Theorem 1.1(d) & (e) + `suN_adjoint_casimir`. -/
public theorem thm_1_1_suN_defining_helper (N : ℕ) (hN : 2 ≤ N)
    (h11d : ∀ π : EffectiveIrrep (suNGroupRep N hN), π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (sectorGap (suNGroupRep N hN) μ π) / β)
        (8 * Real.pi / (suNGroupRep N hN).cG))
    (h11e : TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (chargedGap (suNGroupRep N hN) μ) / β)
        (8 * Real.pi / (suNGroupRep N hN).cG) ∧
      TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (leftChargedGap (suNGroupRep N hN) μ) / β)
        (8 * Real.pi / (suNGroupRep N hN).cG)) :
    (∀ π : EffectiveIrrep (suNGroupRep N hN), π.IsNontrivial →
      TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
        (fun β μ => -Real.log (sectorGap (suNGroupRep N hN) μ π) / β)
        (4 * Real.pi / (N : ℝ))) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (chargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) ∧
    TendstoUniformlyAtTop (State := fun β => RPState (suNGroupRep N hN) β)
      (fun β μ => -Real.log (leftChargedGap (suNGroupRep N hN) μ) / β)
      (4 * Real.pi / (N : ℝ)) := by
  have hcG : (suNGroupRep N hN).cG = 2 * (N : ℝ) := (suN_adjoint_casimir_proof N hN).2.2.1
  have hN_ne : ((N : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hN)
    exact ne_of_gt this
  have hcoef : 8 * Real.pi / (suNGroupRep N hN).cG = 4 * Real.pi / (N : ℝ) := by
    rw [hcG]; field_simp [hN_ne]; ring
  rw [← hcoef]
  exact ⟨h11d, h11e.1, h11e.2⟩

end PCMMassGap.Proofs
