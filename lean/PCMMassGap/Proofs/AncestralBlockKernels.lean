-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Deterministic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Pi
public import Mathlib.MeasureTheory.PiSystem
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels

/-!
# Concrete Torus One-Step & `N`-Step Ancestral Block Markov Kernels (§3, §5.3)

Constructs:
1. `piKernel`: general finite-product Markov kernel `α ⇝ (ι → β)` from a family of Markov kernels
   `κ : ι → Kernel α β` (proved measurable via Dynkin's π-λ theorem on measurable rectangles
   `Set.univ.pi s`).
2. `oneStepTorusObsKernel`: concrete Section 3 one-step torus block-observation Markov kernel
   `TorusConfig M (m * L) ⇝ TorusConfig M m`, acting independently on each `L × L` block via
   `singleBlockObsKernel`.
3. `ancestralBlockKernel`: concrete `N`-step composed single-block ancestral Markov kernel
   `(AncestralSite L N → M.G) ⇝ M.G` with arbitrary running coupling history `bSeq : ℕ → ℝ`,
   proved `IsMarkovKernel` and `G_eff`-equivariant (`ancestralBlockKernel_geff_equivariant`) by
   induction on `N`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Finite-Product Markov Kernel `piKernel` -/

/-- Measurability of `a ↦ Measure.pi (fun i => κ i a)` for any finite family of Markov kernels,
proved by Dynkin's π-λ induction on measurable rectangles. -/
public lemma measurable_measure_pi {α β ι : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    Measurable (fun a : α => Measure.pi (fun i : ι => κ i a)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hgen : (MeasurableSpace.pi : MeasurableSpace (ι → β)) =
      MeasurableSpace.generateFrom
        (Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {t : Set β | MeasurableSet t})) := by
    simpa [Set.mem_ofPred_eq] using
      (generateFrom_eq_pi
        (C := fun _ : ι => {t : Set β | MeasurableSet t})
        (fun _ => MeasurableSpace.generateFrom_measurableSet)
        (fun _ => ⟨fun _ : ℕ => Set.univ, fun _ => MeasurableSet.univ, Set.iUnion_const _⟩)).symm
  have hpi : IsPiSystem
      (Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {t : Set β | MeasurableSet t})) :=
    IsPiSystem.pi (fun _ => fun _ hs _ ht _ => hs.inter ht)
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ ?_ ?_ ?_ s hs
  · simp only [measure_empty]; exact measurable_const
  · rintro _ ⟨t, ht, rfl⟩
    have hrew : (fun a : α => Measure.pi (fun i : ι => κ i a) (Set.univ.pi t)) =
        (fun a : α => ∏ i : ι, κ i a (t i)) := by
      funext a; exact Measure.pi_pi _ _
    rw [hrew]
    refine Finset.measurable_prod Finset.univ fun i _ => ?_
    exact (Measure.measurable_coe (ht i (Set.mem_univ i))).comp (κ i).measurable
  · intro t ht hm
    have hrew : (fun a : α => Measure.pi (fun i : ι => κ i a) tᶜ) =
        (fun a : α => 1 - Measure.pi (fun i : ι => κ i a) t) := by
      funext a
      have : IsProbabilityMeasure (Measure.pi (fun i : ι => κ i a)) := inferInstance
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    rw [hrew]
    exact measurable_const.sub hm
  · intro f hdisj hf hmf
    have hrew : (fun a : α => Measure.pi (fun i : ι => κ i a) (⋃ n, f n)) =
        (fun a : α => ∑' n, Measure.pi (fun i : ι => κ i a) (f n)) := by
      funext a; exact measure_iUnion hdisj hf
    rw [hrew]
    exact Measurable.tsum hmf

/-- Product Markov kernel `α ⇝ (ι → β)` sampling coordinates independently from `κ i a`. -/
noncomputable def piKernel {α β ι : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    Kernel α (ι → β) where
  toFun := fun a => Measure.pi (fun i : ι => κ i a)
  measurable' := measurable_measure_pi κ

public instance piKernel_isMarkov {α β ι : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (κ : ι → Kernel α β) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) :=
  ⟨fun a => by
    change IsProbabilityMeasure (Measure.pi (fun i : ι => κ i a))
    infer_instance⟩

/-! ### 2. Concrete One-Step Torus Block-Observation Markov Kernel (§3) -/

/-- Read the `L × L` microscopic sub-block at coarse torus site `Y ∈ (ℤ / mℤ)²` from a
configuration on `(ℤ / (m L) ℤ)²`. -/
def readTorusBlock {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L]
    (Y : TorusSite m) (cfg : TorusConfig M (m * L)) : (Fin L × Fin L) → M.G :=
  fun p => cfg (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)),
                ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))

public lemma measurable_readTorusBlock {M : PCMGroupRep} (m L : ℕ) [NeZero m] [NeZero L]
    (Y : TorusSite m) :
    Measurable (readTorusBlock (M := M) m L Y) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Concrete Section 3 one-step torus block-observation Markov kernel
`TorusConfig M (m * L) ⇝ TorusConfig M m`, applying `singleBlockObsKernel` independently to
each `L × L` block `Y ∈ TorusSite m`. -/
noncomputable def oneStepTorusObsKernel (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ) :
    Kernel (TorusConfig M (m * L)) (TorusConfig M m) :=
  piKernel (fun Y : TorusSite m =>
    (singleBlockObsKernel M spec hproj_meas b).comap
      (readTorusBlock m L Y) (measurable_readTorusBlock m L Y))

public instance oneStepTorusObsKernel_isMarkov (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ) :
    IsMarkovKernel (oneStepTorusObsKernel M spec hproj_meas m b) := by
  unfold oneStepTorusObsKernel
  infer_instance

/-! ### 3. Concrete `N`-Step Single-Block Ancestral Kernel & `G_eff`-Equivariance (§5.3) -/

/-- Read the `(p.1, p.2)`-th `L^N × L^N` sub-block inside an `L^{N+1} × L^{N+1}` ancestral block. -/
def readAncestralSubBlock {G : Type} (L N : ℕ) [NeZero L]
    (p : Fin L × Fin L) (cfg : AncestralSite L (N + 1) → G) : AncestralSite L N → G :=
  fun r =>
    have h1 : p.1.val * L ^ N + r.1.val < L ^ (N + 1) := by
      rw [pow_succ']
      have hp1 : p.1.val + 1 ≤ L := p.1.isLt
      have hmul : (p.1.val + 1) * L ^ N ≤ L * L ^ N := Nat.mul_le_mul_right _ hp1
      linarith [r.1.isLt]
    have h2 : p.2.val * L ^ N + r.2.val < L ^ (N + 1) := by
      rw [pow_succ']
      have hp2 : p.2.val + 1 ≤ L := p.2.isLt
      have hmul : (p.2.val + 1) * L ^ N ≤ L * L ^ N := Nat.mul_le_mul_right _ hp2
      linarith [r.2.isLt]
    cfg (⟨p.1.val * L ^ N + r.1.val, h1⟩, ⟨p.2.val * L ^ N + r.2.val, h2⟩)

public lemma measurable_readAncestralSubBlock {G : Type} [MeasurableSpace G]
    (L N : ℕ) [NeZero L] (p : Fin L × Fin L) :
    Measurable (readAncestralSubBlock (G := G) L N p) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Dependent pair carrying the `N`-step composed single-block ancestral kernel together with
its `IsMarkovKernel` proof (allowing clean structural recursion on `N`). -/
noncomputable def ancestralBlockKernelPair (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) :
    ∀ N : ℕ, {κ : Kernel (AncestralSite L N → M.G) M.G // IsMarkovKernel κ}
  | 0 =>
    ⟨Kernel.deterministic
      (fun cfg : AncestralSite L 0 → M.G => cfg (⟨0, by simp⟩, ⟨0, by simp⟩))
      (measurable_pi_apply _),
     inferInstance⟩
  | N + 1 =>
    let prev := ancestralBlockKernelPair M spec hproj_meas bSeq N
    haveI : IsMarkovKernel prev.1 := prev.2
    ⟨(singleBlockObsKernel M spec hproj_meas (bSeq N)).comp
      (piKernel fun p : Fin L × Fin L =>
        prev.1.comap (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p)),
     Kernel.IsMarkovKernel.comp _ _⟩

/-- Concrete `N`-step composed single-block ancestral Markov kernel
`(AncestralSite L N → M.G) ⇝ M.G` with running coupling sequence `bSeq : ℕ → ℝ` (`§5.3`). -/
noncomputable def ancestralBlockKernel (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) (N : ℕ) : Kernel (AncestralSite L N → M.G) M.G :=
  (ancestralBlockKernelPair M spec hproj_meas bSeq N).1

public instance ancestralBlockKernel_isMarkov (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) (N : ℕ) :
    IsMarkovKernel (ancestralBlockKernel M spec hproj_meas bSeq N) :=
  (ancestralBlockKernelPair M spec hproj_meas bSeq N).2

/-! ### 4. Exact `G_eff`-Equivariance of the `N`-Step Ancestral Block Kernel (§5.3) -/

private lemma measurable_effectiveAct_anc (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    Measurable (effectiveAct q) := by
  refine Quotient.inductionOn' q fun p => ?_
  change Measurable (fun u : M.G => p.1 * u * p.2⁻¹)
  exact ((continuous_const.mul continuous_id).mul continuous_const).measurable

private lemma map_effectiveAct_haar (M : PCMGroupRep) (q : EffectiveGroup M.G) :
    Measure.map (effectiveAct q) M.haarProb = M.haarProb := by
  refine Quotient.inductionOn' q fun p => ?_
  change Measure.map (fun u : M.G => p.1 * u * p.2⁻¹) M.haarProb = M.haarProb
  have hright : M.haarProb.IsMulRightInvariant := by
    refine ⟨fun g => ?_⟩
    have hleft : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
      refine ⟨fun h => ?_⟩
      rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
      have heq : ((fun x : M.G => h * x) ∘ (fun x => x * g)) =
          ((fun x : M.G => x * g) ∘ (fun x => h * x)) :=
        funext fun x => (mul_assoc h x g).symm
      rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
        MeasureTheory.map_mul_left_eq_self]
    have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) :=
      Measure.isFiniteMeasure_map M.haarProb (· * g)
    have hsmul := Measure.isMulLeftInvariant_eq_smul
      (Measure.map (· * g) M.haarProb) M.haarProb
    have huniv : (Measure.map (· * g) M.haarProb) Set.univ = 1 := by
      rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have hc : Measure.haarScalarFactor (Measure.map (· * g) M.haarProb) M.haarProb = 1 := by
      have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
      simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
      exact_mod_cast h1.symm
    rw [hsmul, hc, one_smul]
  have hcomp : (fun u : M.G => p.1 * u * p.2⁻¹) = (· * p.2⁻¹) ∘ (p.1 * ·) := rfl
  rw [hcomp, ← Measure.map_map (measurable_mul_const p.2⁻¹) (measurable_const_mul p.1),
    MeasureTheory.map_mul_left_eq_self, MeasureTheory.map_mul_right_eq_self]

private lemma map_effectiveAct_obsTargetMeasure (M : PCMGroupRep) (b : ℝ)
    (q : EffectiveGroup M.G) (u : M.G) :
    Measure.map (effectiveAct q) (obsTargetMeasure M b u) =
      obsTargetMeasure M b (effectiveAct q u) := by
  refine Measure.ext fun s hs => ?_
  have hmeas_q := measurable_effectiveAct_anc M q
  have hmeas_d : ∀ w, Measurable (fun v : M.G => ENNReal.ofReal (obsDensity M b w v)) := by
    intro w
    have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
      unfold frobNormSq frobInner
      have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
        continuous_pi fun i => continuous_pi fun j =>
          continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
    have hcont_cd : Continuous (fun v : M.G => M.chordDist v w) := by
      unfold PCMGroupRep.chordDist
      exact Real.continuous_sqrt.comp (hcont_frob.comp (M.ρ_continuous.sub continuous_const))
    unfold obsDensity obsWeight
    exact ENNReal.continuous_ofReal.measurable.comp
      ((Real.continuous_exp.comp (continuous_const.mul (hcont_cd.pow 2))).div_const _).measurable
  rw [Measure.map_apply hmeas_q hs]
  unfold obsTargetMeasure
  rw [withDensity_apply _ (hmeas_q hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hmeas_q hs), ← lintegral_indicator hs]
  conv_rhs => rw [← map_effectiveAct_haar M q]
  rw [lintegral_map ((hmeas_d (effectiveAct q u)).indicator hs) hmeas_q]
  refine lintegral_congr fun v => ?_
  by_cases hv : effectiveAct q v ∈ s
  · have hv' : v ∈ effectiveAct q ⁻¹' s := hv
    simp only [Set.indicator_of_mem hv', Set.indicator_of_mem hv]
    unfold obsDensity obsWeight
    rw [chordDist_effectiveAct]
  · have hv' : v ∉ effectiveAct q ⁻¹' s := hv
    simp [Set.indicator_of_notMem hv', Set.indicator_of_notMem hv]

private lemma map_effectiveAct_singleBlockObsMeasure (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (q : EffectiveGroup M.G)
    (cfg : (Fin L × Fin L) → M.G) :
    Measure.map (effectiveAct q) (singleBlockObsMeasure M spec b cfg) =
      singleBlockObsMeasure M spec b (fun x => effectiveAct q (cfg x)) := by
  classical
  unfold singleBlockObsMeasure
  have htube := inObsTube_effectiveAct M spec q cfg
  by_cases h : inObsTube M spec cfg
  · have h' : inObsTube M spec (fun x => effectiveAct q (cfg x)) := htube.mpr h
    simp only [h, h', ↓reduceIte]
    rw [map_effectiveAct_obsTargetMeasure]
    congr 1
    refine Quotient.inductionOn' q fun ⟨u, v⟩ => ?_
    have hmean := blockMatrixMean_effectiveAct M spec (QuotientGroup.mk (u, v)) cfg (u, v) rfl
    rw [hmean]
    exact (proj_equivariant_on_tube M spec u v (blockMatrixMean M spec cfg) h).symm
  · have h' : ¬inObsTube M spec (fun x => effectiveAct q (cfg x)) := fun hc => h (htube.mp hc)
    simp only [h, h', ↓reduceIte]
    refine Measure.ext fun s hs => ?_
    have hmeas_q := measurable_effectiveAct_anc M q
    rw [Measure.map_apply hmeas_q hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [← Measure.map_apply hmeas_q hs, map_effectiveAct_obsTargetMeasure]

private lemma measure_pi_map_coord {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (f : α → β) (hf : Measurable f)
    (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    Measure.pi (fun i => Measure.map f (μ i)) =
      Measure.map (fun w : ι → α => fun i => f (w i)) (Measure.pi μ) := by
  have hprob : ∀ i, IsProbabilityMeasure (Measure.map f (μ i)) :=
    fun i => ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hmf : Measurable (fun w : ι → α => fun i => f (w i)) :=
    Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmf (MeasurableSet.univ_pi hs)]
  have hpre : (fun w : ι → α => fun i => f (w i)) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => f ⁻¹' s i) := by
    ext w; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => (Measure.map_apply hf (hs i)).symm

/-- Exact measure-level `G_eff`-equivariance of the `N`-step ancestral block kernel (`§5.3`). -/
public theorem map_effectiveAct_ancestralBlockKernel (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) (q : EffectiveGroup M.G) :
    ∀ (N : ℕ) (cfg : AncestralSite L N → M.G),
      Measure.map (effectiveAct q) (ancestralBlockKernel M spec hproj_meas bSeq N cfg) =
        ancestralBlockKernel M spec hproj_meas bSeq N (fun p => effectiveAct q (cfg p))
  | 0, cfg => by
    unfold ancestralBlockKernel ancestralBlockKernelPair
    simp only [Kernel.deterministic_apply]
    exact Measure.map_dirac' (measurable_effectiveAct_anc M q) _
  | N + 1, cfg => by
    have ih := map_effectiveAct_ancestralBlockKernel M spec hproj_meas bSeq q N
    have hmeas_q := measurable_effectiveAct_anc M q
    unfold ancestralBlockKernel ancestralBlockKernelPair
    dsimp only
    rw [Kernel.comp_apply, Kernel.comp_apply]
    have hbind_map :
        Measure.map (effectiveAct q)
          (((piKernel fun p : Fin L × Fin L =>
              (ancestralBlockKernel M spec hproj_meas bSeq N).comap
                (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p)) cfg).bind
            (singleBlockObsKernel M spec hproj_meas (bSeq N))) =
        ((piKernel fun p : Fin L × Fin L =>
              (ancestralBlockKernel M spec hproj_meas bSeq N).comap
                (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p)) cfg).bind
          (fun x => Measure.map (effectiveAct q)
            (singleBlockObsKernel M spec hproj_meas (bSeq N) x)) :=
      Measure.map_bind (singleBlockObsKernel M spec hproj_meas (bSeq N)).measurable.aemeasurable
        hmeas_q.aemeasurable
    change Measure.map (effectiveAct q)
        (((piKernel fun p : Fin L × Fin L =>
            (ancestralBlockKernel M spec hproj_meas bSeq N).comap
              (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p)) cfg).bind
          (singleBlockObsKernel M spec hproj_meas (bSeq N))) =
      ((piKernel fun p : Fin L × Fin L =>
          (ancestralBlockKernel M spec hproj_meas bSeq N).comap
            (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p))
        (fun p => effectiveAct q (cfg p))).bind
        (singleBlockObsKernel M spec hproj_meas (bSeq N))
    rw [hbind_map]
    have hstep_single :
        (fun x => Measure.map (effectiveAct q)
          (singleBlockObsKernel M spec hproj_meas (bSeq N) x)) =
        (fun x => singleBlockObsKernel M spec hproj_meas (bSeq N)
          (fun p => effectiveAct q (x p))) :=
      funext fun x => map_effectiveAct_singleBlockObsMeasure M spec (bSeq N) q x
    rw [hstep_single]
    have hpi_eq :
        (piKernel fun p : Fin L × Fin L =>
            (ancestralBlockKernel M spec hproj_meas bSeq N).comap
              (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p))
          (fun p => effectiveAct q (cfg p)) =
        Measure.map (fun w : (Fin L × Fin L) → M.G => fun p => effectiveAct q (w p))
          ((piKernel fun p : Fin L × Fin L =>
              (ancestralBlockKernel M spec hproj_meas bSeq N).comap
                (readAncestralSubBlock L N p) (measurable_readAncestralSubBlock L N p)) cfg) := by
      change Measure.pi (fun p : Fin L × Fin L =>
          ancestralBlockKernel M spec hproj_meas bSeq N
            (readAncestralSubBlock L N p (fun r => effectiveAct q (cfg r)))) =
        Measure.map (fun w : (Fin L × Fin L) → M.G => fun p => effectiveAct q (w p))
          (Measure.pi (fun p : Fin L × Fin L =>
            ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralSubBlock L N p cfg)))
      have hcomm_sub : ∀ p : Fin L × Fin L,
          ancestralBlockKernel M spec hproj_meas bSeq N
            (readAncestralSubBlock L N p (fun r => effectiveAct q (cfg r))) =
          Measure.map (effectiveAct q)
            (ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralSubBlock L N p cfg)) :=
        fun p => (ih (readAncestralSubBlock L N p cfg)).symm
      simp_rw [hcomm_sub]
      exact measure_pi_map_coord (effectiveAct q) hmeas_q _
    rw [hpi_eq]
    have hmf : Measurable (fun w : (Fin L × Fin L) → M.G => fun p => effectiveAct q (w p)) :=
      Measurable.of_eval fun p => hmeas_q.comp (measurable_pi_apply p)
    exact (Measure.bind_map hmf.aemeasurable
      (singleBlockObsKernel M spec hproj_meas (bSeq N)).measurable.aemeasurable).symm

/-- Exact integral-level `G_eff`-equivariance of the `N`-step ancestral block kernel (`§5.3`),
matching `BlockClosureExternalInputs.ancestral_geff_equivariant` verbatim! -/
public theorem ancestralBlockKernel_geff_equivariant (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (bSeq : ℕ → ℝ) (N : ℕ) (q : EffectiveGroup M.G) (g : C(M.G, ℂ))
    (cfg : AncestralSite L N → M.G) :
    ∫ v, g (effectiveAct q v) ∂(ancestralBlockKernel M spec hproj_meas bSeq N cfg) =
      ∫ v, g v ∂(ancestralBlockKernel M spec hproj_meas bSeq N (fun p => effectiveAct q (cfg p))) := by
  rw [← map_effectiveAct_ancestralBlockKernel M spec hproj_meas bSeq q N cfg]
  exact (integral_map (measurable_effectiveAct_anc M q).aemeasurable
    g.continuous.aestronglyMeasurable).symm

end PCMMassGap
