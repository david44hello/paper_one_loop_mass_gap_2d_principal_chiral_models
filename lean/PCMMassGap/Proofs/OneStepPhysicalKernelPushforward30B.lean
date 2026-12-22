-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.GeneralObsKernel
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.UnnormalizedLayerMatching30B
public import PCMMassGap.Proofs.BulkCanonicalOrbit30B
public import PCMMassGap.Proofs.CalibrationDrift30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Physical Random-Tag Kernel Pushforward Density, Unitary Adjoint Small-Ball Lower Ratio & Canonical `smoothL5` Package

Proves the exact measure-theoretic pushforward density formulas and exact inversion-paired
small-ball lower ratio for the ACTUAL two-branch random-tag group block-observation Markov
kernel `oneStepTorusObsKernel` (and its `N`-step composition `iterateBlockKernelsTraj`) with
pure standard axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Exact One-Step Torus Transition Density (`torusOneStepObsDensity`,
   `oneStepTorusObsKernel_eq_withDensity`):**
   - Proves that `oneStepTorusObsKernel M spec hproj_meas m b U` equals
     `(M.productHaar (TorusSite m)).withDensity (fun V => ENNReal.ofReal (torusOneStepObsDensity M spec m b U V))`.
2. **Exact Weighted-Tag Expansion (`torusOneStepObsDensity_eq_tag_sum`):**
   - Proves identically for EVERY `U, V, b` that the random-tag torus transition density equals the
     `b_wt`-weighted sum over all deterministic fallback tag arrays `tag : TorusSite m → Fin L × Fin L`
     of `((obsZ M b) ^ (m^2))⁻¹ * Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V)`.
3. **Exact One-Step & `N`-Step Radon–Nikodym Pushforward Density (`oneStepTorusObsKernel_bind_withDensity`,
   `iterated_oneStepTorusObsKernel_bind_withDensity`):**
   - For ANY nonnegative integrable weight `W_in` on `TorusConfig M (m * L)` with `0 < Z_in`,
     proves that binding `(productHaar.withDensity (W_in / Z_in))` with `oneStepTorusObsKernel`
     produces `(productHaar.withDensity (W_push / Z_in))` where
     `W_push V = ∫ U, W_in U * torusOneStepObsDensity M spec m b U V ∂productHaar`,
     with exact mass preservation `∫ V, W_push V = Z_in` and exact `G_eff` invariance!
   - Iterates this inductively for ALL `N : ℕ` along ANY coupling trajectory `bRev : ℕ → ℝ`
     under `iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m bRev N`.
4. **Exact Unitary Adjoint Identity & Inversion-Paired Small-Ball Lower Ratio
   (`unitary_chord_adjoint_identity`, `oneStepPushforwardWeight_small_ball_lower_ratio`):**
   - Proves the exact unitary matrix trace identity
     `‖V - U‖² + ‖V - U*‖² + ‖(V - I)(U - I)‖² = 2 ‖U - I‖² + 2 ‖V - I‖²`,
     so pairing every fine configuration `U` with its simultaneous inverse `U⁻¹` (which preserves
     `torusBoltzmannWeight`, `inObsTube`, and sends `spec.proj` to `(spec.proj)⁻¹`) and applying
     AM–GM per fixed tag array proves unconditionally (with ZERO target-independence assumption!):
     `Real.exp (-(b / 2) * ∑ Y, M.chordDist (V Y) 1 ^ 2) * W_push (fun _ => 1) ≤ W_push V`
     for every inversion-invariant nonnegative integrable `W_in`, `b ≥ 0`, and `V`!
   - On the small ball `torusMaxDistId M V ≤ H ^ (-(1/2))` with `0 ≤ b ≤ 2 H`, this gives
     `Real.exp (-(m : ℝ) ^ 2) * W_push (fun _ => 1) ≤ W_push V` at EVERY depth `N`!
5. **Canonical `smoothL5` Physical Kernel & `SharpO4` Operator Package (`smoothL5PhysicalKernelForL`):**
   - Instantiates `smoothL5GroupObsSpec` at `δ_obs = generalTubeMaxRadius M hM / 2`, matching
     `blockAvgWeight smoothL5Profile1D L = smoothL5BumpWeight L`, `generalOneStepTorusObsKernelOfWeights`,
     `generalAncestralBlockKernelOfWeights`, `G_eff`-equivariance, and two-site edge-marginal
     factorization on ONE common dyadic `L = 2^q ≥ 16`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 0. Elementary Density Bounds & Product `withDensity` Helper -/

private lemma chordDist_sq_le_four_repDim_pk (M : PCMGroupRep) (u v : M.G) :
    M.chordDist u v ^ 2 ≤ 4 * (M.repDim : ℝ) := by
  have htr_id : ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re = (M.repDim : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  have hf_u : frobNormSq (M.ρ u) = (M.repDim : ℝ) := by
    unfold frobNormSq frobInner; rw [M.ρ_unitary u, htr_id]
  have hf_v : frobNormSq (M.ρ v) = (M.repDim : ℝ) := by
    unfold frobNormSq frobInner; rw [M.ρ_unitary v, htr_id]
  have hf_nn : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq A := by
    intro A; unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
  have hpara : frobNormSq (M.ρ u - M.ρ v) + frobNormSq (M.ρ u + M.ρ v) =
      2 * frobNormSq (M.ρ u) + 2 * frobNormSq (M.ρ v) := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.sub_re, Complex.sub_re, Complex.sub_re,
      Complex.add_re, Complex.add_re, Complex.add_re]
    ring
  unfold PCMGroupRep.chordDist
  rw [Real.sq_sqrt (hf_nn _)]
  linarith [hf_nn (M.ρ u + M.ρ v)]

private lemma continuous_frobNormSq_pk {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma measurable_obsDensity_comp_pk (M : PCMGroupRep) (b : ℝ)
    {α : Type*} [MeasurableSpace α] {f g : α → M.G}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a : α => obsDensity M b (f a) (g a)) := by
  have hf_mat : Measurable (fun a : α => M.ρ (f a)) := M.ρ_continuous.measurable.comp hf
  have hg_mat : Measurable (fun a : α => M.ρ (g a)) := M.ρ_continuous.measurable.comp hg
  have hdiff : Measurable (fun a : α => M.ρ (g a) - M.ρ (f a)) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j =>
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hg_mat)).sub
        ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hf_mat))
  have hfrob : Measurable (fun a : α => frobNormSq (M.ρ (g a) - M.ρ (f a))) :=
    continuous_frobNormSq_pk.measurable.comp hdiff
  unfold obsDensity obsWeight PCMGroupRep.chordDist
  exact (Real.continuous_exp.measurable.comp
    (measurable_const.mul ((Real.continuous_sqrt.measurable.comp hfrob).pow_const 2))).div_const _

private lemma obsDensity_le_const_pk (M : PCMGroupRep) (b : ℝ) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ u v : M.G, obsDensity M b u v ≤ C_d := by
  refine ⟨Real.exp ((|b| / 2) * (4 * (M.repDim : ℝ))) / obsZ M b,
    div_pos (Real.exp_pos _) (obsZ_pos M b), fun u v => ?_⟩
  unfold obsDensity obsWeight
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (obsZ_pos M b).le
  have hcd := chordDist_sq_le_four_repDim_pk M v u
  have hnb : -(b / 2) ≤ |b| / 2 := by linarith only [neg_le_abs b]
  have h1 := mul_le_mul_of_nonneg_right hnb (sq_nonneg (M.chordDist v u))
  have h2 := mul_le_mul_of_nonneg_left hcd (div_nonneg (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 2))
  linarith only [h1, h2]

/-- Product of `withDensity` measures on a finite product of probability spaces. -/
private lemma pi_withDensity_prob_pk {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : ι → α → ℝ≥0∞) (hf_meas : ∀ i, Measurable (f i))
    [hf_prob : ∀ i, IsProbabilityMeasure (μ.withDensity (f i))] :
    Measure.pi (fun i : ι => μ.withDensity (f i)) =
      (Measure.pi fun _ : ι => μ).withDensity (fun x : ι → α => ∏ i : ι, f i (x i)) := by
  refine Measure.pi_eq fun S hS => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS)]
  have hind : ∀ x : ι → α,
      (Set.univ.pi S).indicator (fun x => ∏ i : ι, f i (x i)) x =
        ∏ i : ι, (S i).indicator (f i) (x i) := by
    intro x
    by_cases hx : x ∈ Set.univ.pi S
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      have hex : ∃ i : ι, x i ∉ S i := by
        by_contra h; push Not at h; exact hx fun i _ => h i
      rcases hex with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ (f i₀))
  have hlint_prod : ∀ (g : ι → α → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : ι → α, (∏ i : ι, g i (x i)) ∂(Measure.pi fun _ : ι => μ) =
        ∏ i : ι, ∫⁻ y : α, g i y ∂μ := by
    intro g hg
    let eqv := Fintype.equivFin ι
    let e : (Fin (Fintype.card ι) → α) ≃ᵐ (ι → α) :=
      { toFun := fun W i => W (eqv i)
        invFun := fun V k => V (eqv.symm k)
        left_inv := fun W => by funext k; simp
        right_inv := fun V => by funext i; simp
        measurable_toFun := Measurable.of_eval fun i => measurable_pi_apply (eqv i)
        measurable_invFun := Measurable.of_eval fun k => measurable_pi_apply (eqv.symm k) }
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (Fintype.card ι) => μ)
        (Measure.pi fun _ : ι => μ) := by
      refine ⟨e.measurable, ?_⟩
      symm; refine Measure.pi_eq fun T hT => ?_
      rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hT)]
      have hpre : e ⁻¹' Set.univ.pi T = Set.univ.pi (fun k => T (eqv.symm k)) := by
        ext W; simp only [Set.mem_preimage, Set.mem_univ_pi, e]
        exact ⟨fun h k => by simpa using h (eqv.symm k), fun h i => by simpa using h (eqv i)⟩
      rw [hpre, Measure.pi_pi]
      exact Equiv.prod_comp eqv.symm (fun i => μ (T i))
    have hfin : ∀ (n : ℕ) (h : Fin n → α → ℝ≥0∞), (∀ k, Measurable (h k)) →
        ∫⁻ W : Fin n → α, (∏ k : Fin n, h k (W k)) ∂(Measure.pi fun _ : Fin n => μ) =
          ∏ k : Fin n, ∫⁻ y : α, h k y ∂μ := by
      intro n
      induction n with
      | zero => intro h _; simp
      | succ n ih =>
        intro h hh
        let e0 : (Fin (n + 1) → α) ≃ᵐ (α × (Fin n → α)) :=
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
        have hmp0 : MeasurePreserving e0 (Measure.pi fun _ : Fin (n + 1) => μ)
            (μ.prod (Measure.pi fun _ : Fin n => μ)) :=
          measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
        rw [← hmp0.symm.lintegral_comp_emb e0.symm.measurableEmbedding]
        have hmeas_p : Measurable (fun p : α × (Fin n → α) =>
            ∏ k : Fin (n + 1), h k (e0.symm p k)) :=
          Finset.measurable_prod _ fun k _ => (hh k).comp ((measurable_pi_apply k).comp e0.symm.measurable)
        rw [MeasureTheory.lintegral_prod _ hmeas_p.aemeasurable, Fin.prod_univ_succ]
        have hpt : ∀ (y : α) (W : Fin n → α),
            (∏ k : Fin (n + 1), h k (e0.symm (y, W) k)) = h 0 y * ∏ j : Fin n, h j.succ (W j) := by
          intro y W; rw [Fin.prod_univ_succ]; simp [e0]
        simp_rw [hpt]
        have hinner : ∀ y : α,
            ∫⁻ W : Fin n → α, h 0 y * ∏ j : Fin n, h j.succ (W j) ∂(Measure.pi fun _ : Fin n => μ) =
              h 0 y * ∏ j : Fin n, ∫⁻ z : α, h j.succ z ∂μ := fun y => by
          rw [lintegral_const_mul _ (Finset.measurable_prod _ fun j _ =>
            (hh j.succ).comp (measurable_pi_apply j)), ih (fun j => h j.succ) (fun j => hh j.succ)]
        simp_rw [hinner]
        rw [lintegral_mul_const _ (hh 0)]
    rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
    have hrew : ∀ W : Fin (Fintype.card ι) → α,
        (∏ i : ι, g i (e W i)) = ∏ k : Fin (Fintype.card ι), g (eqv.symm k) (W k) := fun W =>
      (Equiv.prod_comp eqv.symm (fun i => g i (e W i))).symm.trans
        (Finset.prod_congr rfl fun k _ => by simp [e])
    simp_rw [hrew]
    rw [hfin (Fintype.card ι) (fun k => g (eqv.symm k)) (fun k => hg _)]
    exact Equiv.prod_comp eqv.symm (fun i => ∫⁻ y : α, g i y ∂μ)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hS)]
  simp_rw [hind]
  rw [hlint_prod (fun i => (S i).indicator (f i)) (fun i => (hf_meas i).indicator (hS i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hS i), lintegral_indicator (hS i)]

/-! ### 1. Exact One-Step Torus Transition Density & Measurability -/

public lemma singleBlockObsDensity_meas_pk (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (b : ℝ) :
    Measurable (Function.uncurry (singleBlockObsDensity M spec b)) := by
  classical
  have hfun : Function.uncurry (singleBlockObsDensity M spec b) =
      fun p : ((Fin L × Fin L) → M.G) × M.G =>
        if inObsTube M spec p.1 then obsDensity M b (spec.proj (blockMatrixMean M spec p.1)) p.2
        else ∑ r : Fin L × Fin L, spec.b_wt r * obsDensity M b (p.1 r) p.2 := by
    funext ⟨blk, v⟩; unfold Function.uncurry singleBlockObsDensity; congr 1
  rw [hfun]
  refine Measurable.ite (measurable_fst (measurableSet_inObsTube M spec)) ?_ ?_
  · exact measurable_obsDensity_comp_pk M b (hproj_meas.comp measurable_fst) measurable_snd
  · refine Finset.measurable_sum _ fun r _ => measurable_const.mul ?_
    exact measurable_obsDensity_comp_pk M b ((measurable_pi_apply r).comp measurable_fst) measurable_snd

public lemma singleBlockObsDensity_le_const_pk (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (b : ℝ) :
    ∃ C_d : ℝ, 0 < C_d ∧ ∀ (blk : (Fin L × Fin L) → M.G) (v : M.G),
      singleBlockObsDensity M spec b blk v ≤ C_d := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := obsDensity_le_const_pk M b
  refine ⟨C_d, hCd_pos, fun blk v => ?_⟩
  unfold singleBlockObsDensity
  split_ifs
  · exact hCd _ v
  · calc ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (blk p) v
        ≤ ∑ p : Fin L × Fin L, spec.b_wt p * C_d :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hCd _ v) (spec.hb_nonneg p)
      _ = C_d := by rw [← Finset.sum_mul, spec.hb_sum, one_mul]

/-- Exact one-step torus transition density with respect to `M.productHaar (TorusSite m)`. -/
public noncomputable def torusOneStepObsDensity (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (U : TorusConfig M (m * L)) (V : TorusConfig M m) : ℝ :=
  ∏ Y : TorusSite m, singleBlockObsDensity M spec b (readTorusBlock m L Y U) (V Y)

public lemma torusOneStepObsDensity_pos (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (U : TorusConfig M (m * L)) (V : TorusConfig M m) :
    0 < torusOneStepObsDensity M spec m b U V :=
  Finset.prod_pos fun _Y _ => singleBlockObsDensity_pos M spec b _ _

public lemma torusOneStepObsDensity_meas (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ) :
    Measurable (Function.uncurry (torusOneStepObsDensity M spec m b)) := by
  have h1 := singleBlockObsDensity_meas_pk M spec hproj_meas b
  have hfun : Function.uncurry (torusOneStepObsDensity M spec m b) =
      fun p => ∏ Y : TorusSite m,
        Function.uncurry (singleBlockObsDensity M spec b) (readTorusBlock m L Y p.1, p.2 Y) := rfl
  rw [hfun]
  refine Finset.measurable_prod _ fun Y _ =>
    h1.comp (((measurable_readTorusBlock (M := M) m L Y).comp measurable_fst).prodMk
      ((measurable_pi_apply Y).comp measurable_snd))

public lemma torusOneStepObsDensity_le_const (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ) :
    ∃ C_K : ℝ, 0 < C_K ∧ ∀ (U : TorusConfig M (m * L)) (V : TorusConfig M m),
      torusOneStepObsDensity M spec m b U V ≤ C_K := by
  obtain ⟨C_d, hCd_pos, hCd⟩ := singleBlockObsDensity_le_const_pk M spec b
  refine ⟨C_d ^ (m ^ 2), pow_pos hCd_pos _, fun U V => ?_⟩
  unfold torusOneStepObsDensity
  have hle : ∀ S : Finset (TorusSite m),
      (∏ Y ∈ S, singleBlockObsDensity M spec b (readTorusBlock m L Y U) (V Y)) ≤ C_d ^ S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hCd _ _) ih
        (Finset.prod_nonneg fun Y _ => (singleBlockObsDensity_pos M spec b _ _).le) hCd_pos.le
  have h1 := hle Finset.univ
  simpa [TorusSite, Fintype.card_prod, ZMod.card, sq] using h1

/-- Exact Radon–Nikodym representation of `oneStepTorusObsKernel M spec hproj_meas m b U`
with respect to `M.productHaar (TorusSite m)`. -/
public theorem oneStepTorusObsKernel_eq_withDensity (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ) (U : TorusConfig M (m * L)) :
    oneStepTorusObsKernel M spec hproj_meas m b U =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (torusOneStepObsDensity M spec m b U V)) := by
  change Measure.pi (fun Y : TorusSite m =>
    ((singleBlockObsKernel M spec hproj_meas b).comap
      (readTorusBlock m L Y) (measurable_readTorusBlock m L Y)) U) = _
  have hker : ∀ Y : TorusSite m,
      ((singleBlockObsKernel M spec hproj_meas b).comap
        (readTorusBlock m L Y) (measurable_readTorusBlock m L Y)) U =
        M.haarProb.withDensity
          (fun v => ENNReal.ofReal (singleBlockObsDensity M spec b (readTorusBlock m L Y U) v)) := by
    intro Y
    rw [Kernel.comap_apply]
    exact singleBlockObsMeasure_eq_withDensity M spec b (readTorusBlock m L Y U)
  simp_rw [hker]
  have hmeas_Y : ∀ Y : TorusSite m,
      Measurable (fun v : M.G =>
        ENNReal.ofReal (singleBlockObsDensity M spec b (readTorusBlock m L Y U) v)) := fun Y =>
    ENNReal.continuous_ofReal.measurable.comp
      (continuous_singleBlockObsDensity_snd M spec b (readTorusBlock m L Y U)).measurable
  have hprob_Y : ∀ Y : TorusSite m,
      IsProbabilityMeasure (M.haarProb.withDensity
        (fun v => ENNReal.ofReal (singleBlockObsDensity M spec b (readTorusBlock m L Y U) v))) := by
    intro Y
    rw [← singleBlockObsMeasure_eq_withDensity]
    infer_instance
  rw [@pi_withDensity_prob_pk _ _ _ _ M.haarProb _ _ hmeas_Y hprob_Y]
  unfold PCMGroupRep.productHaar torusOneStepObsDensity
  congr 1; funext V
  rw [ENNReal.ofReal_prod_of_nonneg fun Y _ => (singleBlockObsDensity_pos M spec b _ _).le]

/-! ### 2. Exact Weighted-Tag Expansion of the Random-Tag Transition Density -/

/-- Exact identity equating the two-branch random-tag torus transition density with the
`b_wt`-weighted sum over all deterministic fallback tag arrays `tag : TorusSite m → Fin L × Fin L`
of `((obsZ M b) ^ (m^2))⁻¹ * exp(-(b/2) * oneLayerTrueObsAction M spec m (m * L) tag U V)`! -/
public theorem torusOneStepObsDensity_eq_tag_sum (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (U : TorusConfig M (m * L)) (V : TorusConfig M m) :
    torusOneStepObsDensity M spec m b U V =
      ((obsZ M b) ^ (m ^ 2))⁻¹ *
        ∑ tag : (TorusSite m → Fin L × Fin L),
          (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
            Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V) := by
  classical
  have hsingle : ∀ Y : TorusSite m,
      singleBlockObsDensity M spec b (readTorusBlock m L Y U) (V Y) =
        (obsZ M b)⁻¹ * ∑ p : Fin L × Fin L,
          spec.b_wt p *
            Real.exp (-(b / 2) *
              (let blk := readTorusBlockGen m L (m * L) Y U
               let target := if inObsTube M spec blk then spec.proj (blockMatrixMean M spec blk)
                             else blk p
               M.chordDist (V Y) target ^ 2)) := by
    intro Y
    have hblk_eq : readTorusBlock m L Y U = readTorusBlockGen m L (m * L) Y U := rfl
    unfold singleBlockObsDensity
    rw [hblk_eq]
    by_cases ht : inObsTube M spec (readTorusBlockGen m L (m * L) Y U)
    · simp only [ht, ↓reduceIte, obsDensity, obsWeight]
      rw [← Finset.sum_mul, spec.hb_sum, one_mul, div_eq_inv_mul]
    · simp only [ht, ↓reduceIte, obsDensity, obsWeight]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by rw [div_eq_inv_mul]; ring
  unfold torusOneStepObsDensity
  simp_rw [hsingle]
  rw [Finset.prod_mul_distrib, Finset.prod_const, show Finset.univ.card = m ^ 2 by
    simp [TorusSite, Fintype.card_prod, ZMod.card, sq], inv_pow]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun tag _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold oneLayerTrueObsAction
  rw [Finset.mul_sum, Real.exp_sum]

/-! ### 3. Exact One-Step & `N`-Step Physical Radon–Nikodym Pushforward Density -/

/-- Exact one-step pushed-forward weight on `TorusConfig M m` under `oneStepTorusObsKernel`. -/
public noncomputable def oneStepPushforwardWeight (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ) (V : TorusConfig M m) : ℝ :=
  ∫ U : TorusConfig M (m * L),
    W_in U * torusOneStepObsDensity M spec m b U V ∂(M.productHaar (TorusSite (m * L)))

/-- **Exact One-Step Physical Kernel Radon–Nikodym Pushforward (`§3`):**
binding `(M.productHaar (TorusSite (m * L))).withDensity (ENNReal.ofReal ∘ (W_in / Z_in))`
with the ACTUAL two-branch random-tag Markov kernel `oneStepTorusObsKernel M spec hproj_meas m b`
produces `(M.productHaar (TorusSite m)).withDensity (ENNReal.ofReal ∘ (W_push / Z_in))` with
exact mass preservation `∫ V, W_push V = Z_in`! -/
public theorem oneStepTorusObsKernel_bind_withDensity (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_meas : Measurable W_in) (hW_nn : ∀ U, 0 ≤ W_in U)
    (hW_int : Integrable W_in (M.productHaar (TorusSite (m * L))))
    (hZ_pos : 0 < ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L)))) :
    let Z_in := ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L)))
    let W_push := oneStepPushforwardWeight M spec m b W_in
    Measurable W_push ∧
    (∀ V, 0 ≤ W_push V) ∧
    Integrable W_push (M.productHaar (TorusSite m)) ∧
    (∫ V, W_push V ∂(M.productHaar (TorusSite m)) = Z_in) ∧
    ((M.productHaar (TorusSite (m * L))).withDensity
        (fun U => ENNReal.ofReal (W_in U / Z_in))).bind
      (oneStepTorusObsKernel M spec hproj_meas m b) =
    (M.productHaar (TorusSite m)).withDensity
      (fun V => ENNReal.ofReal (W_push V / Z_in)) := by
  intro Z_in W_push
  let μ_fine := M.productHaar (TorusSite (m * L))
  let μ_coarse := M.productHaar (TorusSite m)
  obtain ⟨C_K, hCK_pos, hCK⟩ := torusOneStepObsDensity_le_const M spec m b
  have hK_meas : Measurable (Function.uncurry (torusOneStepObsDensity M spec m b)) :=
    torusOneStepObsDensity_meas M spec hproj_meas m b
  have hprod_meas : Measurable (Function.uncurry fun U V =>
      W_in U * torusOneStepObsDensity M spec m b U V) :=
    (hW_meas.comp measurable_fst).mul hK_meas
  have hprod_nn : ∀ p : TorusConfig M (m * L) × TorusConfig M m,
      0 ≤ W_in p.1 * torusOneStepObsDensity M spec m b p.1 p.2 := fun p =>
    mul_nonneg (hW_nn p.1) (torusOneStepObsDensity_pos M spec m b p.1 p.2).le
  have hprod_int : Integrable (fun p : TorusConfig M (m * L) × TorusConfig M m =>
      W_in p.1 * torusOneStepObsDensity M spec m b p.1 p.2) (μ_fine.prod μ_coarse) := by
    have hdom : Integrable (fun p : TorusConfig M (m * L) × TorusConfig M m =>
        (C_K * W_in p.1) * (1 : ℝ)) (μ_fine.prod μ_coarse) :=
      (hW_int.const_mul C_K).mul_prod (integrable_const (1 : ℝ))
    refine hdom.mono' hprod_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nn p), mul_one, mul_comm C_K]
    exact mul_le_mul_of_nonneg_left (hCK p.1 p.2) (hW_nn p.1)
  have hW_push_meas : Measurable W_push :=
    hprod_meas.stronglyMeasurable.integral_prod_left.measurable
  have hW_push_nn : ∀ V, 0 ≤ W_push V := fun V =>
    integral_nonneg fun U => hprod_nn (U, V)
  have hW_push_int : Integrable W_push μ_coarse :=
    hprod_int.integral_prod_right
  have hK_int1 : ∀ U : TorusConfig M (m * L),
      ∫ V, torusOneStepObsDensity M spec m b U V ∂μ_coarse = 1 := by
    intro U
    have h1 : (oneStepTorusObsKernel M spec hproj_meas m b U) Set.univ = 1 := measure_univ
    rw [oneStepTorusObsKernel_eq_withDensity M spec hproj_meas m b U,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
    have hint_U : Integrable (fun V => torusOneStepObsDensity M spec m b U V) μ_coarse :=
      (integrable_const C_K).mono' (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun V => by
          rw [Real.norm_eq_abs, abs_of_nonneg (torusOneStepObsDensity_pos M spec m b U V).le]
          exact hCK U V)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_U
      (Filter.Eventually.of_forall fun V => (torusOneStepObsDensity_pos M spec m b U V).le)] at h1
    exact ENNReal.ofReal_eq_one.mp h1
  have hmass : ∫ V, W_push V ∂μ_coarse = Z_in := by
    change ∫ V, (∫ U, W_in U * torusOneStepObsDensity M spec m b U V ∂μ_fine) ∂μ_coarse = Z_in
    rw [← MeasureTheory.integral_prod_symm _ hprod_int, MeasureTheory.integral_prod _ hprod_int]
    simp_rw [integral_const_mul, hK_int1, mul_one]; rfl
  refine ⟨hW_push_meas, hW_push_nn, hW_push_int, hmass, ?_⟩
  refine Measure.ext fun S hS => ?_
  rw [Measure.bind_apply hS (oneStepTorusObsKernel M spec hproj_meas m b).aemeasurable,
    withDensity_apply _ hS]
  have hwd_meas : Measurable (fun U => ENNReal.ofReal (W_in U / Z_in)) :=
    ENNReal.continuous_ofReal.measurable.comp (hW_meas.div_const Z_in)
  rw [lintegral_withDensity_eq_lintegral_mul _ hwd_meas
    ((oneStepTorusObsKernel M spec hproj_meas m b).measurable_coe hS)]
  have hker_S : ∀ U : TorusConfig M (m * L),
      oneStepTorusObsKernel M spec hproj_meas m b U S =
        ∫⁻ V in S, ENNReal.ofReal (torusOneStepObsDensity M spec m b U V) ∂μ_coarse := fun U => by
    rw [oneStepTorusObsKernel_eq_withDensity M spec hproj_meas m b U, withDensity_apply _ hS]
  simp_rw [hker_S]
  have hmul_in : ∀ U : TorusConfig M (m * L),
      ENNReal.ofReal (W_in U / Z_in) *
          (∫⁻ V in S, ENNReal.ofReal (torusOneStepObsDensity M spec m b U V) ∂μ_coarse) =
        ∫⁻ V in S, ENNReal.ofReal ((W_in U * torusOneStepObsDensity M spec m b U V) / Z_in) ∂μ_coarse := by
    intro U
    have hmeas_V : Measurable (fun V : TorusConfig M m =>
        ENNReal.ofReal (torusOneStepObsDensity M spec m b U V)) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Finset.measurable_prod _ fun Y _ =>
          (continuous_singleBlockObsDensity_snd M spec b (readTorusBlock m L Y U)).measurable.comp
            (measurable_pi_apply Y))
    rw [← lintegral_const_mul _ hmeas_V]
    refine lintegral_congr fun V => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (hW_nn U) hZ_pos.le), div_mul_eq_mul_div]
  have hstep_l :
      (∫⁻ U, ENNReal.ofReal (W_in U / Z_in) *
          (∫⁻ V in S, ENNReal.ofReal (torusOneStepObsDensity M spec m b U V) ∂μ_coarse) ∂μ_fine) =
      ∫⁻ U, ∫⁻ V in S, ENNReal.ofReal ((W_in U * torusOneStepObsDensity M spec m b U V) / Z_in) ∂μ_coarse ∂μ_fine :=
    lintegral_congr hmul_in
  change (∫⁻ U, ENNReal.ofReal (W_in U / Z_in) *
      (∫⁻ V in S, ENNReal.ofReal (torusOneStepObsDensity M spec m b U V) ∂μ_coarse) ∂μ_fine) = _
  rw [hstep_l]
  have hf_meas_e : Measurable (fun p : TorusConfig M (m * L) × TorusConfig M m =>
      ENNReal.ofReal ((W_in p.1 * torusOneStepObsDensity M spec m b p.1 p.2) / Z_in)) :=
    ENNReal.continuous_ofReal.measurable.comp (hprod_meas.div_const Z_in)
  rw [MeasureTheory.lintegral_lintegral_swap (μ := μ_fine) (ν := μ_coarse.restrict S)
    (f := fun U V => ENNReal.ofReal ((W_in U * torusOneStepObsDensity M spec m b U V) / Z_in))
    hf_meas_e.aemeasurable]
  refine setLIntegral_congr_fun hS fun V _ => ?_
  have hint_V : Integrable (fun U => (W_in U * torusOneStepObsDensity M spec m b U V) / Z_in) μ_fine := by
    have h1 : Integrable (fun U => W_in U * torusOneStepObsDensity M spec m b U V) μ_fine :=
      (hW_int.const_mul C_K).mono'
        (hW_meas.mul (hK_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun U => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hprod_nn (U, V)), mul_comm C_K]
          exact mul_le_mul_of_nonneg_left (hCK U V) (hW_nn U))
    exact h1.div_const Z_in
  rw [← ofReal_integral_eq_lintegral_ofReal hint_V
    (Filter.Eventually.of_forall fun U => div_nonneg (hprod_nn (U, V)) hZ_pos.le),
    integral_div]; rfl

private lemma haarProb_isMulRightInvariant_pk (M : PCMGroupRep) :
    M.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hleft : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have heq : ((fun x : M.G => h * x) ∘ (fun x => x * g)) =
        ((fun x : M.G => x * g) ∘ (fun x => h * x)) := funext fun x => (mul_assoc h x g).symm
    rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) := Measure.isFiniteMeasure_map _ _
  have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map (· * g) M.haarProb) M.haarProb
  have huniv : (Measure.map (· * g) M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map (· * g) M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hsmul, hc, one_smul]

/-- Exact `G_eff` invariance of `oneStepPushforwardWeight`:
whenever `W_in` is `G_eff`-invariant, `oneStepPushforwardWeight M spec m b W_in` is `G_eff`-invariant! -/
public theorem oneStepPushforwardWeight_geff_invariant (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_inv : ∀ (q : EffectiveGroup M.G) (U : TorusConfig M (m * L)),
      W_in (fun x => effectiveAct q (U x)) = W_in U)
    (q : EffectiveGroup M.G) (V : TorusConfig M m) :
    oneStepPushforwardWeight M spec m b W_in (fun Y => effectiveAct q (V Y)) =
      oneStepPushforwardWeight M spec m b W_in V := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_pk M
  have hsingle_inv : ∀ (blk : (Fin L × Fin L) → M.G) (v : M.G),
      singleBlockObsDensity M spec b (fun p => effectiveAct q (blk p)) (effectiveAct q v) =
        singleBlockObsDensity M spec b blk v := by
    intro blk v
    classical
    unfold singleBlockObsDensity
    have htube := inObsTube_effectiveAct M spec q blk
    have hobs_inv : ∀ u : M.G, obsDensity M b (effectiveAct q u) (effectiveAct q v) = obsDensity M b u v := by
      intro u
      refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
      unfold obsDensity obsWeight
      change Real.exp (-(b / 2) * M.chordDist (g₁ * v * g₂⁻¹) (g₁ * u * g₂⁻¹) ^ 2) / obsZ M b = _
      rw [chordDist_mul_right, chordDist_mul_left]
    by_cases ht : inObsTube M spec blk
    · have ht' : inObsTube M spec (fun p => effectiveAct q (blk p)) := htube.mpr ht
      simp only [ht, ht', ↓reduceIte]
      have hproj : spec.proj (blockMatrixMean M spec (fun p => effectiveAct q (blk p))) =
          effectiveAct q (spec.proj (blockMatrixMean M spec blk)) := by
        refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
        have hmean := blockMatrixMean_effectiveAct M spec (QuotientGroup.mk (g₁, g₂)) blk (g₁, g₂) rfl
        rw [hmean]
        exact proj_equivariant_on_tube M spec g₁ g₂ (blockMatrixMean M spec blk) ht
      rw [hproj, hobs_inv]
    · have ht' : ¬ inObsTube M spec (fun p => effectiveAct q (blk p)) := fun h => ht (htube.mp h)
      simp only [ht, ht', ↓reduceIte]
      refine Finset.sum_congr rfl fun p _ => by rw [hobs_inv]
  have hact_meas : Measurable (effectiveAct q) := by
    refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
    change Measurable (fun x : M.G => g₁ * x * g₂⁻¹)
    exact ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hact_inv_meas : Measurable (effectiveAct q⁻¹) := by
    refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
    change Measurable (fun x : M.G => g₁⁻¹ * x * (g₂⁻¹)⁻¹)
    exact ((continuous_const.mul continuous_id).mul continuous_const).measurable
  have hact_mp_single : Measure.map (effectiveAct q) M.haarProb = M.haarProb := by
    refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
    change Measure.map (fun x : M.G => g₁ * x * g₂⁻¹) M.haarProb = M.haarProb
    have hcomp : (fun x : M.G => g₁ * x * g₂⁻¹) = (· * g₂⁻¹) ∘ (g₁ * ·) := rfl
    rw [hcomp, ← Measure.map_map (measurable_mul_const g₂⁻¹) (measurable_const_mul g₁),
      MeasureTheory.map_mul_left_eq_self, MeasureTheory.map_mul_right_eq_self]
  let eAct : TorusConfig M (m * L) ≃ᵐ TorusConfig M (m * L) :=
    { toFun := fun U x => effectiveAct q (U x)
      invFun := fun U x => effectiveAct q⁻¹ (U x)
      left_inv := fun U => funext fun x => by
        refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
        change g₁⁻¹ * (g₁ * U x * g₂⁻¹) * (g₂⁻¹)⁻¹ = U x; group
      right_inv := fun U => funext fun x => by
        refine Quotient.inductionOn' q fun ⟨g₁, g₂⟩ => ?_
        change g₁ * (g₁⁻¹ * U x * (g₂⁻¹)⁻¹) * g₂⁻¹ = U x; group
      measurable_toFun := Measurable.of_eval fun x => hact_meas.comp (measurable_pi_apply x)
      measurable_invFun := Measurable.of_eval fun x => hact_inv_meas.comp (measurable_pi_apply x) }
  have hmp_act : MeasurePreserving eAct (M.productHaar (TorusSite (m * L))) (M.productHaar (TorusSite (m * L))) := by
    refine ⟨eAct.measurable, ?_⟩
    symm; unfold PCMGroupRep.productHaar
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply eAct.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eAct ⁻¹' Set.univ.pi S = Set.univ.pi (fun x => effectiveAct q ⁻¹' S x) := by ext U; simp [eAct]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 := congrArg (fun ν => ν (S x)) hact_mp_single
    rwa [Measure.map_apply hact_meas (hS x)] at h1
  unfold oneStepPushforwardWeight
  rw [← hmp_act.integral_comp' (g := fun U => W_in U * torusOneStepObsDensity M spec m b U (fun Y => effectiveAct q (V Y)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [eAct, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [hW_inv q U]
  congr 1
  unfold torusOneStepObsDensity
  refine Finset.prod_congr rfl fun Y _ => ?_
  exact hsingle_inv (readTorusBlock m L Y U) (V Y)

/-- Recursive `N`-step pushed-forward weight along a coupling trajectory `bRev : ℕ → ℝ`
matching `iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m bRev N`. -/
public noncomputable def iteratedPushforwardWeight (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) :
    ∀ N : ℕ, (TorusConfig M (torusDim m L N) → ℝ) → (TorusConfig M m → ℝ)
  | 0, W_init => W_init
  | r + 1, W_init =>
      iteratedPushforwardWeight M spec m bRev r
        (oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init)

/-- **Exact `N`-Step Physical Kernel Pushforward Density Formula (`§3`–`§4`):**
binding ANY nonnegative integrable initial density `W_init / Z_init` on `TorusConfig M (torusDim m L N)`
with `iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m bRev N` yields
`(M.productHaar (TorusSite m)).withDensity (ENNReal.ofReal ∘ (W_N / Z_init))` with exact mass
preservation `∫ V, W_N V = Z_init`! -/
public theorem iterated_oneStepTorusObsKernel_bind_withDensity (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (bRev : ℕ → ℝ) :
    ∀ (N : ℕ) (W_init : TorusConfig M (torusDim m L N) → ℝ),
      Measurable W_init → (∀ U, 0 ≤ W_init U) →
      Integrable W_init (M.productHaar (TorusSite (torusDim m L N))) →
      0 < ∫ U, W_init U ∂(M.productHaar (TorusSite (torusDim m L N))) →
      let Z_init := ∫ U, W_init U ∂(M.productHaar (TorusSite (torusDim m L N)))
      let W_N := iteratedPushforwardWeight M spec m bRev N W_init
      Measurable W_N ∧
      (∀ V, 0 ≤ W_N V) ∧
      Integrable W_N (M.productHaar (TorusSite m)) ∧
      (∫ V, W_N V ∂(M.productHaar (TorusSite m)) = Z_init) ∧
      ((M.productHaar (TorusSite (torusDim m L N))).withDensity
          (fun U => ENNReal.ofReal (W_init U / Z_init))).bind
        (iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m bRev N) =
      (M.productHaar (TorusSite m)).withDensity
        (fun V => ENNReal.ofReal (W_N V / Z_init)) := by
  intro N
  induction N with
  | zero =>
    intro W_init hmeas hnn hint hZ
    refine ⟨hmeas, hnn, hint, rfl, ?_⟩
    change ((M.productHaar (TorusSite m)).withDensity _).bind Kernel.id = _
    refine Measure.ext fun S hS => ?_
    rw [Measure.bind_apply hS Kernel.id.aemeasurable]
    simp only [Kernel.id_apply, Measure.dirac_apply' _ hS]
    exact lintegral_indicator_one hS
  | succ r ih =>
    intro W_init hmeas hnn hint hZ
    let Z_init := ∫ U, W_init U ∂(M.productHaar (TorusSite (torusDim m L (r + 1))))
    have hstep := oneStepTorusObsKernel_bind_withDensity M spec hproj_meas (torusDim m L r)
      (bRev r) W_init hmeas hnn hint hZ
    rcases hstep with ⟨hW1_meas, hW1_nn, hW1_int, hW1_mass, hW1_bind⟩
    have hZ1_pos : 0 < ∫ U, oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init U
        ∂(M.productHaar (TorusSite (torusDim m L r))) := by
      rw [hW1_mass]; exact hZ
    have hrec := ih (oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init)
      hW1_meas hW1_nn hW1_int hZ1_pos
    rcases hrec with ⟨hWN_meas, hWN_nn, hWN_int, hWN_mass, hWN_bind⟩
    have hmass_tot : ∫ V, iteratedPushforwardWeight M spec m bRev (r + 1) W_init V
        ∂(M.productHaar (TorusSite m)) = Z_init := by
      change ∫ V, iteratedPushforwardWeight M spec m bRev r
        (oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init) V
        ∂(M.productHaar (TorusSite m)) = Z_init
      rw [hWN_mass, hW1_mass]; rfl
    refine ⟨hWN_meas, hWN_nn, hWN_int, hmass_tot, ?_⟩
    let μ₀ := (M.productHaar (TorusSite (torusDim m L r * L))).withDensity
      (fun U => ENNReal.ofReal (W_init U / Z_init))
    let κ₁ := oneStepTorusObsKernel M spec hproj_meas (torusDim m L r) (bRev r)
    let κ₂ := iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m bRev r
    have hbind_comp : μ₀.bind (κ₂ ∘ₖ κ₁) = (μ₀.bind κ₁).bind κ₂ := by
      refine Measure.ext fun S hS => ?_
      rw [Measure.bind_apply hS (κ₂ ∘ₖ κ₁).aemeasurable, Measure.bind_apply hS κ₂.aemeasurable,
        Measure.lintegral_bind κ₁.aemeasurable (κ₂.measurable_coe hS).aemeasurable]
      refine lintegral_congr fun U => ?_
      rw [Kernel.comp_apply' _ _ _ hS]
    change μ₀.bind (κ₂ ∘ₖ κ₁) = _
    rw [hbind_comp]
    have hW1_b' : μ₀.bind κ₁ = (M.productHaar (TorusSite (torusDim m L r))).withDensity
        (fun V => ENNReal.ofReal (oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init V / Z_init)) :=
      hW1_bind
    rw [hW1_b']
    have hZeq : ∫ U, oneStepPushforwardWeight M spec (torusDim m L r) (bRev r) W_init U
        ∂(M.productHaar (TorusSite (torusDim m L r))) = Z_init := hW1_mass
    rw [hZeq] at hWN_bind
    exact hWN_bind

/-! ### 4. Exact Unitary Adjoint Identity & Inversion-Paired Small-Ball Lower Ratio -/

private lemma rho_inv_eq_conjTranspose_pk (M : PCMGroupRep) (u : M.G) :
    M.ρ u⁻¹ = (M.ρ u)ᴴ := by
  have h1 : (M.ρ u)ᴴ * M.ρ u = 1 := M.ρ_unitary u
  have h2 : M.ρ u * M.ρ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M.ρ u⁻¹ = 1 * M.ρ u⁻¹ := (Matrix.one_mul _).symm
    _ = ((M.ρ u)ᴴ * M.ρ u) * M.ρ u⁻¹ := by rw [h1]
    _ = (M.ρ u)ᴴ * (M.ρ u * M.ρ u⁻¹) := Matrix.mul_assoc _ _ _
    _ = (M.ρ u)ᴴ := by rw [h2, Matrix.mul_one]

private lemma rho_mul_conjTranspose_pk (M : PCMGroupRep) (u : M.G) :
    M.ρ u * (M.ρ u)ᴴ = 1 := by
  rw [← rho_inv_eq_conjTranspose_pk M u, ← map_mul, mul_inv_cancel, map_one]

private lemma frobNormSq_conjTranspose_pk {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq Aᴴ = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- **Exact Unitary Chord Adjoint Identity:**
for any `u, v : M.G`,
`M.chordDist v u ^ 2 + M.chordDist v u⁻¹ ^ 2 + frobNormSq ((M.ρ v - 1) * (M.ρ u - 1)) = 2 * M.chordDist u 1 ^ 2 + 2 * M.chordDist v 1 ^ 2`! -/
public theorem unitary_chord_adjoint_identity (M : PCMGroupRep) (u v : M.G) :
    M.chordDist v u ^ 2 + M.chordDist v u⁻¹ ^ 2 +
      frobNormSq ((M.ρ v - 1) * (M.ρ u - 1)) =
      2 * M.chordDist u 1 ^ 2 + 2 * M.chordDist v 1 ^ 2 := by
  have hf_nn : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq A := by
    intro A; unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
  have hsq : ∀ a b : M.G, M.chordDist a b ^ 2 = frobNormSq (M.ρ a - M.ρ b) := fun a b => by
    unfold PCMGroupRep.chordDist; exact Real.sq_sqrt (hf_nn _)
  rw [hsq, hsq, hsq, hsq, map_one, rho_inv_eq_conjTranspose_pk M u]
  let U := M.ρ u
  let V := M.ρ v
  have hU1 : Uᴴ * U = 1 := M.ρ_unitary u
  have hU2 : U * Uᴴ = 1 := rho_mul_conjTranspose_pk M u
  have hV1 : Vᴴ * V = 1 := M.ρ_unitary v
  have hV2 : V * Vᴴ = 1 := rho_mul_conjTranspose_pk M v
  have hre_ct : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, (Aᴴ.trace).re = (A.trace).re := fun A => by
    rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  have hUV : ((V - 1)ᴴ * (V - 1)) = (2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - V - Vᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hV1, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      show (2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 1 + 1 by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
    abel
  have hUU : ((U - 1) * (U - 1)ᴴ) = (2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - U - Uᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hU2, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
      show (2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 1 + 1 by
        rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]]
    abel
  have hprod_tr : frobNormSq ((V - 1) * (U - 1)) =
      ((((2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - V - Vᴴ) *
        ((2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - U - Uᴴ)).trace).re := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (V - 1)ᴴ,
      Matrix.trace_mul_comm (U - 1)ᴴ, Matrix.mul_assoc, hUV, hUU]
  -- Expand all 5 traces linearly into `Re Tr(1), Re Tr(U), Re Tr(V), Re Tr(Vᴴ U), Re Tr(Vᴴ Uᴴ)`!
  have hf_diff : ∀ A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Aᴴ * A = 1 → Bᴴ * B = 1 →
      frobNormSq (A - B) = 2 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
        2 * ((Aᴴ * B).trace).re := by
    intro A B hA hB
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hA, hB, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Complex.sub_re, Complex.sub_re, Complex.sub_re]
    have hct : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
      have h : (Aᴴ * B)ᴴ = Bᴴ * A := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← h, hre_ct]
    linarith
  have h1 : frobNormSq (V - U) = 2 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
      2 * ((Vᴴ * U).trace).re := hf_diff V U hV1 hU1
  have h2 : frobNormSq (V - Uᴴ) = 2 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
      2 * ((Vᴴ * Uᴴ).trace).re :=
    hf_diff V Uᴴ hV1 (by rw [Matrix.conjTranspose_conjTranspose]; exact hU2)
  have h3 : frobNormSq (U - 1) = 2 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
      2 * ((U.trace).re) := by
    have h := hf_diff U 1 hU1 (by simp)
    rw [Matrix.mul_one, hre_ct] at h; exact h
  have h4 : frobNormSq (V - 1) = 2 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
      2 * ((V.trace).re) := by
    have h := hf_diff V 1 hV1 (by simp)
    rw [Matrix.mul_one, hre_ct] at h; exact h
  have h5 : frobNormSq ((V - 1) * (U - 1)) =
      4 * ((1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ).trace).re -
      4 * (U.trace).re - 4 * (V.trace).re +
      2 * ((Vᴴ * U).trace).re + 2 * ((Vᴴ * Uᴴ).trace).re := by
    rw [hprod_tr]
    have h2s : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, (2 : ℂ) • A = A + A := fun A => by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    have h4s : (4 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) = 1 + 1 + 1 + 1 := by
      rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num]; simp [add_smul]
    have hexp :
        ((2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - V - Vᴴ) *
          ((2 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - U - Uᴴ) =
        (4 : ℂ) • (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) - (2 : ℂ) • U - (2 : ℂ) • Uᴴ -
        (2 : ℂ) • V + V * U + V * Uᴴ - (2 : ℂ) • Vᴴ + Vᴴ * U + Vᴴ * Uᴴ := by
      rw [h4s, h2s, h2s, h2s, h2s, h2s]; noncomm_ring
    rw [hexp]
    have hre_c : ∀ (c : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (((c : ℂ) • A).trace).re = c * (A.trace).re := fun c A => by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re]
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      hre_c 4, hre_c 2 U, hre_c 2 Uᴴ, hre_c 2 V, hre_c 2 Vᴴ]
    have hVU : ((V * U).trace).re = ((Vᴴ * Uᴴ).trace).re := by
      have h : (Vᴴ * Uᴴ)ᴴ = U * V := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [← hre_ct (Vᴴ * Uᴴ), h, Matrix.trace_mul_comm]
    have hVUh : ((V * Uᴴ).trace).re = ((Vᴴ * U).trace).re := by
      have h : (Vᴴ * U)ᴴ = Uᴴ * V := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      rw [← hre_ct (Vᴴ * U), h, Matrix.trace_mul_comm]
    rw [hre_ct U, hre_ct V, hVU, hVUh]; ring
  linarith

/-- Pointwise chord-average inequality: `(1/2) (δ(v, u)² + δ(v, u⁻¹)²) ≤ δ(u, 1)² + δ(v, 1)²`. -/
public lemma unitary_chord_avg_le (M : PCMGroupRep) (u v : M.G) :
    (1 / 2 : ℝ) * (M.chordDist v u ^ 2 + M.chordDist v u⁻¹ ^ 2) ≤
      M.chordDist u 1 ^ 2 + M.chordDist v 1 ^ 2 := by
  have hid := unitary_chord_adjoint_identity M u v
  have hnn : 0 ≤ frobNormSq ((M.ρ v - 1) * (M.ρ u - 1)) := by
    unfold frobNormSq frobInner
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (((M.ρ v - 1) * (M.ρ u - 1)) j i).re,
      sq_nonneg (((M.ρ v - 1) * (M.ρ u - 1)) j i).im]
  linarith

private lemma inObsTube_inv_pk (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (blk : (Fin L × Fin L) → M.G) :
    inObsTube M spec (fun p => (blk p)⁻¹) ↔ inObsTube M spec blk := by
  have hmean : blockMatrixMean M spec (fun p => (blk p)⁻¹) = (blockMatrixMean M spec blk)ᴴ := by
    unfold blockMatrixMean
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, rho_inv_eq_conjTranspose_pk]
  unfold inObsTube
  rw [hmean]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    have h : blockMatrixMean M spec blk - M.ρ g⁻¹ = ((blockMatrixMean M spec blk)ᴴ - M.ρ g)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, rho_inv_eq_conjTranspose_pk]
    rw [h, frobNormSq_conjTranspose_pk]; exact hg
  · rintro ⟨g, hg⟩
    refine ⟨g⁻¹, ?_⟩
    have h : (blockMatrixMean M spec blk)ᴴ - M.ρ g⁻¹ = (blockMatrixMean M spec blk - M.ρ g)ᴴ := by
      rw [Matrix.conjTranspose_sub, rho_inv_eq_conjTranspose_pk]
    rw [h, frobNormSq_conjTranspose_pk]; exact hg

private lemma proj_inv_on_tube_pk (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (blk : (Fin L × Fin L) → M.G) (ht : inObsTube M spec blk) :
    spec.proj (blockMatrixMean M spec (fun p => (blk p)⁻¹)) =
      (spec.proj (blockMatrixMean M spec blk))⁻¹ := by
  have hmean : blockMatrixMean M spec (fun p => (blk p)⁻¹) = (blockMatrixMean M spec blk)ᴴ := by
    unfold blockMatrixMean
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, rho_inv_eq_conjTranspose_pk]
  have ht' : inObsTube M spec (fun p => (blk p)⁻¹) := (inObsTube_inv_pk M spec blk).mpr ht
  refine spec.proj_unique _ ht' _ _ (spec.proj_nearest _ ht') fun g => ?_
  rw [hmean]
  have h1 : (blockMatrixMean M spec blk)ᴴ - M.ρ (spec.proj (blockMatrixMean M spec blk))⁻¹ =
      (blockMatrixMean M spec blk - M.ρ (spec.proj (blockMatrixMean M spec blk)))ᴴ := by
    rw [Matrix.conjTranspose_sub, rho_inv_eq_conjTranspose_pk]
  have h2 : (blockMatrixMean M spec blk)ᴴ - M.ρ g = (blockMatrixMean M spec blk - M.ρ g⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_sub, rho_inv_eq_conjTranspose_pk, Matrix.conjTranspose_conjTranspose]
  rw [h1, h2, frobNormSq_conjTranspose_pk, frobNormSq_conjTranspose_pk]
  exact spec.proj_nearest _ ht g⁻¹

private lemma haarProb_map_inv_pk (M : PCMGroupRep) :
    Measure.map (fun g : M.G => g⁻¹) M.haarProb = M.haarProb := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_pk M
  have hleft : (Measure.map (fun g : M.G => g⁻¹) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) measurable_inv]
    have heq : ((fun x : M.G => h * x) ∘ (fun g : M.G => g⁻¹)) =
        ((fun g : M.G => g⁻¹) ∘ (fun x : M.G => x * h⁻¹)) := funext fun x => by simp [mul_inv_rev]
    rw [heq, ← Measure.map_map measurable_inv (measurable_mul_const h⁻¹),
      MeasureTheory.map_mul_right_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (fun g : M.G => g⁻¹) M.haarProb) := Measure.isFiniteMeasure_map _ _
  have hsmul := Measure.isMulLeftInvariant_eq_smul (Measure.map (fun g : M.G => g⁻¹) M.haarProb) M.haarProb
  have huniv : (Measure.map (fun g : M.G => g⁻¹) M.haarProb) Set.univ = 1 := by
    rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hc : Measure.haarScalarFactor (Measure.map (fun g : M.G => g⁻¹) M.haarProb) M.haarProb = 1 := by
    have h1 := congrArg (fun ν : Measure M.G => ν Set.univ) hsmul
    simp only [Measure.smul_apply, measure_univ, huniv, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
    exact_mod_cast h1.symm
  rw [hsmul, hc, one_smul]

/-- Simultaneous inversion `V ↦ (fun Y => (V Y)⁻¹)` preserves `oneStepPushforwardWeight` whenever
`W_in` is inversion-invariant! -/
public theorem oneStepPushforwardWeight_inv_invariant (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_inv : ∀ U : TorusConfig M (m * L), W_in (fun x => (U x)⁻¹) = W_in U)
    (V : TorusConfig M m) :
    oneStepPushforwardWeight M spec m b W_in (fun Y => (V Y)⁻¹) =
      oneStepPushforwardWeight M spec m b W_in V := by
  let eInv : TorusConfig M (m * L) ≃ᵐ TorusConfig M (m * L) :=
    { toFun := fun U x => (U x)⁻¹
      invFun := fun U x => (U x)⁻¹
      left_inv := fun U => funext fun x => inv_inv _
      right_inv := fun U => funext fun x => inv_inv _
      measurable_toFun := Measurable.of_eval fun x => measurable_inv.comp (measurable_pi_apply x)
      measurable_invFun := Measurable.of_eval fun x => measurable_inv.comp (measurable_pi_apply x) }
  have hmp_inv : MeasurePreserving eInv (M.productHaar (TorusSite (m * L))) (M.productHaar (TorusSite (m * L))) := by
    refine ⟨eInv.measurable, ?_⟩
    symm; unfold PCMGroupRep.productHaar
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply eInv.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eInv ⁻¹' Set.univ.pi S = Set.univ.pi (fun x => (fun g : M.G => g⁻¹) ⁻¹' S x) := by ext U; simp [eInv]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 := congrArg (fun ν => ν (S x)) (haarProb_map_inv_pk M)
    rwa [Measure.map_apply measurable_inv (hS x)] at h1
  have hcd_inv : ∀ u v : M.G, M.chordDist v⁻¹ u⁻¹ = M.chordDist v u := fun u v => by
    unfold PCMGroupRep.chordDist
    rw [rho_inv_eq_conjTranspose_pk, rho_inv_eq_conjTranspose_pk, ← Matrix.conjTranspose_sub,
      frobNormSq_conjTranspose_pk]
  unfold oneStepPushforwardWeight
  rw [← hmp_inv.integral_comp' (g := fun U => W_in U * torusOneStepObsDensity M spec m b U (fun Y => (V Y)⁻¹))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only [eInv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [hW_inv U]; congr 1
  unfold torusOneStepObsDensity
  refine Finset.prod_congr rfl fun Y _ => ?_
  classical
  unfold singleBlockObsDensity
  have hblk : readTorusBlock m L Y (fun x => (U x)⁻¹) = fun p => (readTorusBlock m L Y U p)⁻¹ := rfl
  rw [hblk]
  by_cases ht : inObsTube M spec (readTorusBlock m L Y U)
  · have ht' := (inObsTube_inv_pk M spec _).mpr ht
    simp only [ht, ht', ↓reduceIte]
    rw [proj_inv_on_tube_pk M spec _ ht]
    unfold obsDensity obsWeight; rw [hcd_inv]
  · have ht' : ¬ inObsTube M spec (fun p => (readTorusBlock m L Y U p)⁻¹) :=
      fun h => ht ((inObsTube_inv_pk M spec _).mp h)
    simp only [ht, ht', ↓reduceIte]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold obsDensity obsWeight; rw [hcd_inv]

/-- **Exact Inversion-Paired Small-Ball Lower Ratio (with ZERO target-independence assumption!):**
for ANY inversion-invariant nonnegative integrable `W_in` on `TorusConfig M (m * L)` (including
`torusBoltzmannWeight` and every iterate `W_N`), ANY `b ≥ 0`, and ANY output `V : TorusConfig M m`:
`Real.exp (-(b / 2) * ∑ Y, M.chordDist (V Y) 1 ^ 2) * W_push (fun _ => 1) ≤ W_push V`!
In particular, on the output small ball `torusMaxDistId M V ≤ H ^ (-(1 / 2))` with `b ≤ 2 H`:
`Real.exp (-(m : ℝ) ^ 2) * W_push (fun _ => 1) ≤ W_push V`! -/
public theorem oneStepPushforwardWeight_small_ball_lower_ratio (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] {b : ℝ} (hb_nn : 0 ≤ b)
    (W_in : TorusConfig M (m * L) → ℝ)
    (hW_meas : Measurable W_in) (hW_nn : ∀ U, 0 ≤ W_in U)
    (hW_int : Integrable W_in (M.productHaar (TorusSite (m * L))))
    (hW_inv : ∀ U : TorusConfig M (m * L), W_in (fun x => (U x)⁻¹) = W_in U)
    (V : TorusConfig M m) :
    Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
      oneStepPushforwardWeight M spec m b W_in (fun _ => 1) ≤
      oneStepPushforwardWeight M spec m b W_in V := by
  let μ_fine := M.productHaar (TorusSite (m * L))
  obtain ⟨C_K, _, hCK⟩ := torusOneStepObsDensity_le_const M spec m b
  have hK_meas := torusOneStepObsDensity_meas M spec hproj_meas m b
  have hint_V : ∀ V' : TorusConfig M m,
      Integrable (fun U => W_in U * torusOneStepObsDensity M spec m b U V') μ_fine := fun V' =>
    (hW_int.const_mul C_K).mono'
      (hW_meas.mul (hK_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW_nn U) (torusOneStepObsDensity_pos M spec m b U V').le),
          mul_comm C_K]
        exact mul_le_mul_of_nonneg_left (hCK U V') (hW_nn U))
  -- Pair `U` with `U⁻¹` via inversion measure preservation!
  let eInv : TorusConfig M (m * L) ≃ᵐ TorusConfig M (m * L) :=
    { toFun := fun U x => (U x)⁻¹
      invFun := fun U x => (U x)⁻¹
      left_inv := fun U => funext fun x => inv_inv _
      right_inv := fun U => funext fun x => inv_inv _
      measurable_toFun := Measurable.of_eval fun x => measurable_inv.comp (measurable_pi_apply x)
      measurable_invFun := Measurable.of_eval fun x => measurable_inv.comp (measurable_pi_apply x) }
  have hmp_inv : MeasurePreserving eInv μ_fine μ_fine := by
    refine ⟨eInv.measurable, ?_⟩
    symm; unfold μ_fine PCMGroupRep.productHaar
    refine Measure.pi_eq fun S hS => ?_
    rw [Measure.map_apply eInv.measurable (MeasurableSet.univ_pi hS)]
    have hpre : eInv ⁻¹' Set.univ.pi S = Set.univ.pi (fun x => (fun g : M.G => g⁻¹) ⁻¹' S x) := by ext U; simp [eInv]
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun x _ => ?_
    have h1 := congrArg (fun ν => ν (S x)) (haarProb_map_inv_pk M)
    rwa [Measure.map_apply measurable_inv (hS x)] at h1
  have hint_invV : Integrable (fun U => W_in U * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V) μ_fine := by
    have h := hmp_inv.integrable_comp_of_integrable (hint_V V)
    refine h.congr (Filter.Eventually.of_forall fun U => ?_)
    change W_in (fun x => (U x)⁻¹) * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V = _
    rw [hW_inv U]
  have hpair_eq : oneStepPushforwardWeight M spec m b W_in V =
      ∫ U, W_in U * ((1 / 2 : ℝ) * (torusOneStepObsDensity M spec m b U V +
        torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V)) ∂μ_fine := by
    have hinv_int : ∫ U, W_in U * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V ∂μ_fine =
        oneStepPushforwardWeight M spec m b W_in V := by
      unfold oneStepPushforwardWeight
      rw [← hmp_inv.integral_comp' (g := fun U => W_in U * torusOneStepObsDensity M spec m b U V)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change W_in U * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V =
        W_in (fun x => (U x)⁻¹) * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V
      rw [hW_inv U]
    have hsum := integral_add (hint_V V) hint_invV
    have hhalf := congrArg (fun x => (1 / 2 : ℝ) * x) hsum
    rw [← integral_const_mul] at hhalf
    have hrew : (fun U : TorusConfig M (m * L) =>
        (1 / 2 : ℝ) * (W_in U * torusOneStepObsDensity M spec m b U V +
          W_in U * torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V)) =
        fun U => W_in U * ((1 / 2 : ℝ) * (torusOneStepObsDensity M spec m b U V +
          torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V)) := by
      funext U; ring
    rw [hrew] at hhalf
    change _ = ∫ U, W_in U * torusOneStepObsDensity M spec m b U V ∂μ_fine at hinv_int
    unfold oneStepPushforwardWeight
    linarith
  -- Pointwise lower bound via `torusOneStepObsDensity_eq_tag_sum` + AM–GM per fixed `tag`!
  have hpt_lower : ∀ U : TorusConfig M (m * L),
      Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
        torusOneStepObsDensity M spec m b U (fun _ => 1) ≤
      (1 / 2 : ℝ) * (torusOneStepObsDensity M spec m b U V +
        torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V) := by
    intro U
    rw [torusOneStepObsDensity_eq_tag_sum, torusOneStepObsDensity_eq_tag_sum,
      torusOneStepObsDensity_eq_tag_sum]
    have hZ_nn : 0 ≤ ((obsZ M b) ^ (m ^ 2))⁻¹ := inv_nonneg.mpr (pow_nonneg (obsZ_pos M b).le _)
    have hrew_l : Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
          (((obsZ M b) ^ (m ^ 2))⁻¹ * ∑ tag : (TorusSite m → Fin L × Fin L),
            (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
              Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U (fun _ => 1))) =
        ((obsZ M b) ^ (m ^ 2))⁻¹ * ∑ tag : (TorusSite m → Fin L × Fin L),
          (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
            (Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
              Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U (fun _ => 1))) := by
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun tag _ => by ring
    have hrew_r : (1 / 2 : ℝ) *
          (((obsZ M b) ^ (m ^ 2))⁻¹ * ∑ tag : (TorusSite m → Fin L × Fin L),
              (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
                Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V) +
           ((obsZ M b) ^ (m ^ 2))⁻¹ * ∑ tag : (TorusSite m → Fin L × Fin L),
              (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
                Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag (fun x => (U x)⁻¹) V)) =
        ((obsZ M b) ^ (m ^ 2))⁻¹ * ∑ tag : (TorusSite m → Fin L × Fin L),
          (∏ Y : TorusSite m, spec.b_wt (tag Y)) *
            ((1 / 2 : ℝ) * (Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V) +
              Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag (fun x => (U x)⁻¹) V))) := by
      rw [← mul_add, ← Finset.sum_add_distrib, ← mul_assoc, mul_comm (1 / 2 : ℝ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun tag _ => by ring
    rw [hrew_l, hrew_r]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun tag _ => ?_) hZ_nn
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun Y _ => spec.hb_nonneg (tag Y))
    -- AM–GM: `exp(-(b/2) * ((A_1 + A_2) / 2)) ≤ (1/2) (exp(-(b/2) A_1) + exp(-(b/2) A_2))`!
    have hamgm : ∀ x y : ℝ, Real.exp ((x + y) / 2) ≤ (1 / 2 : ℝ) * (Real.exp x + Real.exp y) := by
      intro x y
      have hsq : 0 ≤ (Real.exp (x / 2) - Real.exp (y / 2)) ^ 2 := sq_nonneg _
      have hx : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
      have hy : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
      have hxy : Real.exp (x / 2) * Real.exp (y / 2) = Real.exp ((x + y) / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      nlinarith only [hsq, hx, hy, hxy]
    have hact_avg : (1 / 2 : ℝ) *
          (oneLayerTrueObsAction M spec m (m * L) tag U V +
           oneLayerTrueObsAction M spec m (m * L) tag (fun x => (U x)⁻¹) V) ≤
        oneLayerTrueObsAction M spec m (m * L) tag U (fun _ => 1) +
        ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2 := by
      classical
      unfold oneLayerTrueObsAction
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun Y _ => ?_
      have hblk_inv : readTorusBlockGen m L (m * L) Y (fun x => (U x)⁻¹) =
          fun p => (readTorusBlockGen m L (m * L) Y U p)⁻¹ := rfl
      rw [hblk_inv]
      by_cases ht : inObsTube M spec (readTorusBlockGen m L (m * L) Y U)
      · have ht' := (inObsTube_inv_pk M spec _).mpr ht
        simp only [ht, ht', ↓reduceIte]
        rw [proj_inv_on_tube_pk M spec _ ht]
        have hsym : M.chordDist 1 (spec.proj (blockMatrixMean M spec (readTorusBlockGen m L (m * L) Y U))) =
            M.chordDist (spec.proj (blockMatrixMean M spec (readTorusBlockGen m L (m * L) Y U))) 1 := by
          unfold PCMGroupRep.chordDist
          have : M.ρ 1 - M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlockGen m L (m * L) Y U))) =
              -(M.ρ (spec.proj (blockMatrixMean M spec (readTorusBlockGen m L (m * L) Y U))) - M.ρ 1) := by abel
          rw [this]; unfold frobNormSq frobInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [hsym]
        exact unitary_chord_avg_le M _ (V Y)
      · have ht' : ¬ inObsTube M spec (fun p => (readTorusBlockGen m L (m * L) Y U p)⁻¹) :=
          fun h => ht ((inObsTube_inv_pk M spec _).mp h)
        simp only [ht, ht', ↓reduceIte]
        have hsym : M.chordDist 1 (readTorusBlockGen m L (m * L) Y U (tag Y)) =
            M.chordDist (readTorusBlockGen m L (m * L) Y U (tag Y)) 1 := by
          unfold PCMGroupRep.chordDist
          have : M.ρ 1 - M.ρ (readTorusBlockGen m L (m * L) Y U (tag Y)) =
              -(M.ρ (readTorusBlockGen m L (m * L) Y U (tag Y)) - M.ρ 1) := by abel
          rw [this]; unfold frobNormSq frobInner; rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
        rw [hsym]
        exact unitary_chord_avg_le M _ (V Y)
    calc Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
            Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U (fun _ => 1))
        = Real.exp (-(b / 2) * (oneLayerTrueObsAction M spec m (m * L) tag U (fun _ => 1) +
            ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp ((-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V +
            -(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag (fun x => (U x)⁻¹) V) / 2) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith only [hact_avg, hb_nn]
      _ ≤ (1 / 2 : ℝ) * (Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag U V) +
            Real.exp (-(b / 2) * oneLayerTrueObsAction M spec m (m * L) tag (fun x => (U x)⁻¹) V)) :=
          hamgm _ _
  rw [hpair_eq]
  unfold oneStepPushforwardWeight
  rw [← integral_const_mul]
  have hint_l : Integrable (fun U =>
      Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
        (W_in U * torusOneStepObsDensity M spec m b U (fun _ => 1))) μ_fine :=
    (hint_V (fun _ => 1)).const_mul _
  have hint_r : Integrable (fun U =>
      W_in U * ((1 / 2 : ℝ) * (torusOneStepObsDensity M spec m b U V +
        torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V))) μ_fine := by
    have hsum := ((hint_V V).add hint_invV).const_mul (1 / 2 : ℝ)
    refine hsum.congr (Filter.Eventually.of_forall fun U => ?_)
    dsimp only [Pi.add_apply]; ring
  refine integral_mono hint_l hint_r fun U => ?_
  calc Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
          (W_in U * torusOneStepObsDensity M spec m b U (fun _ => 1))
      = W_in U * (Real.exp (-(b / 2) * ∑ Y : TorusSite m, M.chordDist (V Y) 1 ^ 2) *
          torusOneStepObsDensity M spec m b U (fun _ => 1)) := by ring
    _ ≤ W_in U * ((1 / 2 : ℝ) * (torusOneStepObsDensity M spec m b U V +
          torusOneStepObsDensity M spec m b (fun x => (U x)⁻¹) V)) :=
        mul_le_mul_of_nonneg_left (hpt_lower U) (hW_nn U)

/-! ### 5. Universal `smoothL5` Physical Kernel Attachment for Any `L ≥ 6` and Any Valid Tube Radius -/

/-- Universal `smoothL5` physical kernel attachment for ANY eligible `M`, ANY `L ≥ 6` (`[NeZero L]`),
and ANY valid tube radius `0 < δ_obs ≤ generalTubeMaxRadius M hM`:
attaches `spec := smoothL5GroupObsSpec M hM L hL δ_obs hδ_pos hδ_le` (preserving ALL contraction
estimates on the caller's chosen `L` and `ScalarBlockOperatorFamily smoothL5Profile1D L`!) together
with Borel measurability `hproj_meas`, exact weight equality `spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1 p.2`,
`G_eff`-equivariance of `ancestralBlockKernel`, and exact two-site edge-marginal factorization of
`iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas)`! -/
public theorem smoothL5PhysicalKernelForL
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L : ℕ) [NeZero L] (hL : 6 ≤ L)
    (δ_obs : ℝ) (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) :
    let spec : GroupObsSpec M L := smoothL5GroupObsSpec M hM L hL δ_obs hδ_pos hδ_le
    ∃ (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
        spec.proj (blockMatrixMean M spec cfg))),
      (∀ p : Fin L × Fin L, spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1.val p.2.val) ∧
      (∀ (bSeq : ℕ → ℝ) (N : ℕ) (qG : EffectiveGroup M.G) (g : C(M.G, ℂ))
        (cfg : AncestralSite L N → M.G),
        ∫ v, g (effectiveAct qG v) ∂(ancestralBlockKernel M spec hproj_meas bSeq N cfg) =
          ∫ v, g v ∂(ancestralBlockKernel M spec hproj_meas bSeq N (fun p => effectiveAct qG (cfg p)))) ∧
      (∀ (m : ℕ) [NeZero m] (bSeq : ℕ → ℝ) (N : ℕ)
        (μ : Measure (LatticeConfig M.G)) [IsProbabilityMeasure μ]
        (dir : CoordDir) (_htrans : IsTranslationInvariant M μ)
        (x : TorusSite m)
        (_hnowrap : match dir with | .time => x.1.val + 1 < m | .space => x.2.val + 1 < m)
        (φ : M.G → M.G → ℝ) (_hφ_meas : Measurable (Function.uncurry φ))
        (_hφ_bdd : ∃ C, ∀ u v, |φ u v| ≤ C),
        let step := match dir with | .time => stepX m | .space => stepY m
        let ox : ℤ := match dir with | .time => (L ^ N : ℤ) | .space => 0
        let oy : ℤ := match dir with | .time => 0 | .space => (L ^ N : ℤ)
        (∫ V, φ (V x) (V (x + step)) ∂(
            (squareMarginal M (torusDim m L N) μ).bind
              (iterateBlockKernelsTraj L (oneStepTorusObsKernel M spec hproj_meas) m
                (fun r => bSeq (N - 1 - r)) N))) =
        ∫ ω, (∫ u, ∫ v, φ u v
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N ox oy ω))
          ∂(ancestralBlockKernel M spec hproj_meas bSeq N (readAncestralBlock L N 0 0 ω))) ∂μ) := by
  intro spec
  have hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)) :=
    generalGroupObsSpecOfWeightsAndRadius_proj_meas M hM L δ_obs hδ_pos hδ_le
      (smoothL5BumpWeight L) (smoothL5BumpWeight_nonneg L hL) (smoothL5BumpWeight_sum L hL)
      225 (by norm_num) (smoothL5BumpWeight_le L hL)
  refine ⟨hproj_meas,
    fun p => (blockAvgWeight_smoothL5Profile1D_eq hL p).symm,
    fun bSeq N qG g cfg =>
      ancestralBlockKernel_geff_equivariant M spec hproj_meas bSeq N qG g cfg,
    fun m _ bSeq N μ _ dir htrans x hnowrap φ hφ_meas hφ_bdd =>
      iterated_block_edge_marginal_concrete M spec hproj_meas m bSeq N μ dir htrans x hnowrap
        φ hφ_meas hφ_bdd⟩

end PCMMassGap
