-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs

/-!
# Concrete Two-Branch Group Observation Kernel & `G_eff`-Equivariance (§3, §5.3)

Constructs the actual normalized two-branch group-target observation kernel of Section 3
("Observation") on any `PCMGroupRep`:
- `obsZ M b`: exact Haar normalization `∫_G exp(-(b/2) δ(v, 1)²) dv > 0`,
- `obsTargetMeasure M b u`: normalized observation probability measure centered at `u ∈ G`,
  proved to satisfy exact `G_eff`-equivariance (`obsTargetMeasure_geff_equivariant`) and
  normalization `= 1` for every `u ∈ G` via left Haar invariance + unitary chord invariance,
- `singleBlockObsKernel`: the concrete two-branch kernel (equivariant nearest-point tube
  projection `proj(m_Y)` when `dist(m_Y, G) < δ`, independent tagged fallback `q_x` with
  probability `b_x` otherwise), proved to be a `G_eff`-equivariant Markov kernel (`IsMarkovKernel`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Unitary invariance of `chordDist` under left/right multiplication -/

private lemma frobNormSq_mul_left_unitary_obs {N : ℕ}
    (U A : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq (U * A) = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A, hU, Matrix.one_mul]

private lemma frobNormSq_mul_right_unitary_obs {N : ℕ}
    (A U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  have hUmem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  unfold frobNormSq frobInner
  calc ((A * U)ᴴ * (A * U)).trace.re
      = (Uᴴ * (Aᴴ * A * U)).trace.re := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = ((Aᴴ * A * U) * Uᴴ).trace.re := by rw [Matrix.trace_mul_comm]
    _ = (Aᴴ * A * (U * Uᴴ)).trace.re := by rw [Matrix.mul_assoc]
    _ = (Aᴴ * A).trace.re := by rw [hUU, Matrix.mul_one]

/-- Left-multiplication invariance of ambient chord distance `δ(g u, g v) = δ(u, v)`. -/
public lemma chordDist_mul_left (M : PCMGroupRep) (g u v : M.G) :
    M.chordDist (g * u) (g * v) = M.chordDist u v := by
  unfold PCMGroupRep.chordDist
  congr 1
  rw [map_mul, map_mul, ← Matrix.mul_sub]
  exact frobNormSq_mul_left_unitary_obs (M.ρ g) (M.ρ u - M.ρ v) (M.ρ_unitary g)

/-- Right-multiplication invariance of ambient chord distance `δ(u g, v g) = δ(u, v)`. -/
public lemma chordDist_mul_right (M : PCMGroupRep) (u v g : M.G) :
    M.chordDist (u * g) (v * g) = M.chordDist u v := by
  unfold PCMGroupRep.chordDist
  congr 1
  rw [map_mul, map_mul, ← Matrix.sub_mul]
  exact frobNormSq_mul_right_unitary_obs (M.ρ u - M.ρ v) (M.ρ g) (M.ρ_unitary g)

/-- `G_eff`-invariance of ambient chord distance `δ(q · u, q · v) = δ(u, v)`. -/
public lemma chordDist_effectiveAct (M : PCMGroupRep) (q : EffectiveGroup M.G) (u v : M.G) :
    M.chordDist (effectiveAct q u) (effectiveAct q v) = M.chordDist u v := by
  refine Quotient.inductionOn' q fun p => ?_
  change M.chordDist (p.1 * u * p.2⁻¹) (p.1 * v * p.2⁻¹) = M.chordDist u v
  rw [chordDist_mul_right, chordDist_mul_left]

/-! ### 2. Normalized Single-Target Observation Density & Probability Measure (§3) -/

/-- Unnormalized single-target observation weight `exp(-(b / 2) δ(v, u)²)` (`§3`). -/
noncomputable def obsWeight (M : PCMGroupRep) (b : ℝ) (u v : M.G) : ℝ :=
  Real.exp (-(b / 2) * M.chordDist v u ^ 2)

/-- Exact Haar normalization constant `z(b) = ∫_G exp(-(b / 2) δ(v, 1)²) dV` (`§3`). -/
noncomputable def obsZ (M : PCMGroupRep) (b : ℝ) : ℝ :=
  ∫ v : M.G, obsWeight M b 1 v ∂M.haarProb

private lemma continuous_frobNormSq_obs {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => frobNormSq A) := by
  unfold frobNormSq frobInner
  have hct : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))

private lemma continuous_chordDist_uncurry (M : PCMGroupRep) :
    Continuous (fun p : M.G × M.G => M.chordDist p.1 p.2) := by
  unfold PCMGroupRep.chordDist
  exact Real.continuous_sqrt.comp
    (continuous_frobNormSq_obs.comp
      ((M.ρ_continuous.comp continuous_fst).sub (M.ρ_continuous.comp continuous_snd)))

private lemma continuous_obsWeight_uncurry (M : PCMGroupRep) (b : ℝ) :
    Continuous (fun p : M.G × M.G => obsWeight M b p.1 p.2) := by
  unfold obsWeight
  exact Real.continuous_exp.comp
    (continuous_const.mul ((continuous_chordDist_uncurry M).comp
      (continuous_snd.prodMk continuous_fst) |>.pow 2))

private lemma continuous_snd_of_uncurry {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X × Y → Z} (hf : Continuous f) (x : X) :
    Continuous (fun y => f (x, y)) :=
  hf.comp (continuous_const.prodMk continuous_id)

private lemma continuous_obsWeight_snd (M : PCMGroupRep) (b : ℝ) (u : M.G) :
    Continuous (obsWeight M b u) :=
  continuous_snd_of_uncurry (continuous_obsWeight_uncurry M b) u

/-- Strict positivity `0 < obsZ M b` for every inverse coupling `b : ℝ`. -/
public lemma obsZ_pos (M : PCMGroupRep) (b : ℝ) : 0 < obsZ M b := by
  unfold obsZ
  have hcont := continuous_obsWeight_snd M b 1
  obtain ⟨v₀, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  have hpos : 0 < obsWeight M b 1 v₀ := Real.exp_pos _
  have hint : Integrable (obsWeight M b 1) M.haarProb :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle : obsWeight M b 1 v₀ ≤ ∫ v : M.G, obsWeight M b 1 v ∂M.haarProb := by
    calc obsWeight M b 1 v₀
        = ∫ _v : M.G, obsWeight M b 1 v₀ ∂M.haarProb := by simp
      _ ≤ ∫ v : M.G, obsWeight M b 1 v ∂M.haarProb :=
          integral_mono (integrable_const _) hint (fun v => hmin (Set.mem_univ v))
  linarith

/-- Haar invariance: the normalization integral `∫ exp(-(b/2) δ(v, u)²) dv = obsZ M b`
is independent of the target spin `u ∈ G` (`§3`). -/
public lemma integral_obsWeight_eq_obsZ (M : PCMGroupRep) (b : ℝ) (u : M.G) :
    ∫ v : M.G, obsWeight M b u v ∂M.haarProb = obsZ M b := by
  have hrew : ∀ v : M.G, obsWeight M b u v = obsWeight M b 1 (u⁻¹ * v) := by
    intro v
    unfold obsWeight
    have hcd : M.chordDist v u = M.chordDist (u⁻¹ * v) 1 := by
      calc M.chordDist v u
          = M.chordDist (u⁻¹ * v) (u⁻¹ * u) := (chordDist_mul_left M u⁻¹ v u).symm
        _ = M.chordDist (u⁻¹ * v) 1 := by simp
    rw [hcd]
  simp_rw [hrew]
  exact MeasureTheory.integral_mul_left_eq_self (obsWeight M b 1) u⁻¹

/-- Normalized single-target observation density `exp(-(b/2) δ(v, u)²) / z(b)`. -/
noncomputable def obsDensity (M : PCMGroupRep) (b : ℝ) (u v : M.G) : ℝ :=
  obsWeight M b u v / obsZ M b

/-- Normalized single-target observation probability measure centered at `u ∈ G`. -/
noncomputable def obsTargetMeasure (M : PCMGroupRep) (b : ℝ) (u : M.G) : Measure M.G :=
  M.haarProb.withDensity (fun v => ENNReal.ofReal (obsDensity M b u v))

/-- `obsTargetMeasure M b u` is a probability measure for every `b : ℝ` and `u ∈ G`. -/
public instance obsTargetMeasure_isProb (M : PCMGroupRep) (b : ℝ) (u : M.G) :
    IsProbabilityMeasure (obsTargetMeasure M b u) := by
  constructor
  unfold obsTargetMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hcont : Continuous (obsDensity M b u) :=
    (continuous_obsWeight_snd M b u).div_const _
  have hnn : ∀ v, 0 ≤ obsDensity M b u v := fun v =>
    div_nonneg (Real.exp_pos _).le (obsZ_pos M b).le
  have hint : Integrable (obsDensity M b u) M.haarProb :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hnn)]
  have hval : ∫ v : M.G, obsDensity M b u v ∂M.haarProb = 1 := by
    unfold obsDensity
    rw [integral_div, integral_obsWeight_eq_obsZ, div_self (obsZ_pos M b).ne']
  rw [hval, ENNReal.ofReal_one]

private lemma haarProb_isMulRightInvariant_obs (M : PCMGroupRep) :
    M.haarProb.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hleft : (Measure.map (· * g) M.haarProb).IsMulLeftInvariant := by
    refine ⟨fun h => ?_⟩
    rw [Measure.map_map (measurable_const_mul h) (measurable_mul_const g)]
    have heq : ((fun x : M.G => h * x) ∘ (fun x : M.G => x * g)) =
        ((fun x : M.G => x * g) ∘ (fun x : M.G => h * x)) :=
      funext fun x => (mul_assoc h x g).symm
    rw [heq, ← Measure.map_map (measurable_mul_const g) (measurable_const_mul h),
      MeasureTheory.map_mul_left_eq_self]
  have hfin : IsFiniteMeasure (Measure.map (· * g) M.haarProb) := by
    exact Measure.isFiniteMeasure_map M.haarProb (· * g)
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

/-- Exact `G_eff`-equivariance of `obsTargetMeasure M b u` on continuous complex observables
(`§3`, `§5.3`). -/
public lemma obsTargetMeasure_geff_equivariant (M : PCMGroupRep) (b : ℝ)
    (q : EffectiveGroup M.G) (u : M.G) (g : C(M.G, ℂ)) :
    ∫ v, g (effectiveAct q v) ∂(obsTargetMeasure M b u) =
      ∫ v, g v ∂(obsTargetMeasure M b (effectiveAct q u)) := by
  have : M.haarProb.IsMulRightInvariant := haarProb_isMulRightInvariant_obs M
  unfold obsTargetMeasure
  have hmeas_d : ∀ w : M.G, Measurable (fun v : M.G => ENNReal.ofReal (obsDensity M b w v)) :=
    fun w => ENNReal.continuous_ofReal.measurable.comp
      ((continuous_obsWeight_snd M b w).div_const _).measurable
  have hlt_top : ∀ w : M.G, ∀ᵐ v ∂M.haarProb,
      ENNReal.ofReal (obsDensity M b w v) < ⊤ :=
    fun _ => Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul (hmeas_d u) (hlt_top u),
    integral_withDensity_eq_integral_toReal_smul (hmeas_d (effectiveAct q u))
      (hlt_top (effectiveAct q u))]
  have hnn : ∀ w v, 0 ≤ obsDensity M b w v := fun w v =>
    div_nonneg (Real.exp_pos _).le (obsZ_pos M b).le
  simp_rw [ENNReal.toReal_ofReal (hnn _ _)]
  refine Quotient.inductionOn' q fun p => ?_
  change ∫ v, obsDensity M b u v • g (p.1 * v * p.2⁻¹) ∂M.haarProb =
    ∫ v, obsDensity M b (p.1 * u * p.2⁻¹) v • g v ∂M.haarProb
  have hstep1 :
      ∫ v, obsDensity M b (p.1 * u * p.2⁻¹) v • g v ∂M.haarProb =
      ∫ v, obsDensity M b (p.1 * u * p.2⁻¹) (p.1 * v) • g (p.1 * v) ∂M.haarProb :=
    (MeasureTheory.integral_mul_left_eq_self
      (fun v => obsDensity M b (p.1 * u * p.2⁻¹) v • g v) p.1).symm
  have hstep2 :
      ∫ v, obsDensity M b (p.1 * u * p.2⁻¹) (p.1 * v) • g (p.1 * v) ∂M.haarProb =
      ∫ v, obsDensity M b (p.1 * u * p.2⁻¹) (p.1 * (v * p.2⁻¹)) •
        g (p.1 * (v * p.2⁻¹)) ∂M.haarProb :=
    (MeasureTheory.integral_mul_right_eq_self
      (fun v => obsDensity M b (p.1 * u * p.2⁻¹) (p.1 * v) • g (p.1 * v)) p.2⁻¹).symm
  rw [hstep1, hstep2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  have hassoc : p.1 * (v * p.2⁻¹) = p.1 * v * p.2⁻¹ := (mul_assoc _ _ _).symm
  rw [hassoc]
  congr 1
  unfold obsDensity obsWeight
  congr 2
  have hcd : M.chordDist (p.1 * v * p.2⁻¹) (p.1 * u * p.2⁻¹) = M.chordDist v u := by
    rw [chordDist_mul_right, chordDist_mul_left]
  rw [hcd]

/-! ### 3. Concrete Two-Branch Single-Block Observation Kernel (§3 "Observation") -/

/-- Parameters for the Section 3 two-branch group observation on an `L × L` block:
block weights `b_wt ≥ 0`, `∑ b_wt = 1`, `max b_wt ≤ C_wt / L²` (`§3`), tube radius `δ > 0`,
and a nearest-point projection `proj` whose nearest-point and uniqueness properties hold ONLY
inside the `G × G`-invariant `δ`-tube `{A | ∃ g, ‖A - ρ(g)‖_HS² < δ²}` (with arbitrary fallback
value outside the tube, where the kernel uses the tagged branch). -/
structure GroupObsSpec (M : PCMGroupRep) (L : ℕ) where
  b_wt : (Fin L × Fin L) → ℝ
  hb_nonneg : ∀ p, 0 ≤ b_wt p
  hb_sum : ∑ p : Fin L × Fin L, b_wt p = 1
  C_wt : ℝ
  hC_wt_pos : 0 < C_wt
  hb_upper : ∀ p, b_wt p ≤ C_wt / (L : ℝ) ^ 2
  δ : ℝ
  hδ_pos : 0 < δ
  proj : Matrix (Fin M.repDim) (Fin M.repDim) ℂ → M.G
  proj_nearest : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
    (∃ g : M.G, frobNormSq (A - M.ρ g) < δ ^ 2) →
    ∀ g : M.G, frobNormSq (A - M.ρ (proj A)) ≤ frobNormSq (A - M.ρ g)
  proj_unique : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
    (∃ g : M.G, frobNormSq (A - M.ρ g) < δ ^ 2) →
    ∀ g₁ g₂ : M.G,
      (∀ g : M.G, frobNormSq (A - M.ρ g₁) ≤ frobNormSq (A - M.ρ g)) →
      (∀ g : M.G, frobNormSq (A - M.ρ g₂) ≤ frobNormSq (A - M.ρ g)) →
      g₁ = g₂

/-- Block matrix mean `m_Y(q) = ∑_{p ∈ L × L} b_p ρ(q_p)` (`§3`). -/
noncomputable def blockMatrixMean (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (cfg : (Fin L × Fin L) → M.G) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  ∑ p : Fin L × Fin L, (spec.b_wt p : ℂ) • M.ρ (cfg p)

/-- Tube membership predicate defined INDEPENDENTLY of `proj` (`§3` "Observation"):
`dist(m_Y, ρ(G)) < δ`, i.e., `∃ g ∈ G, ‖m_Y - ρ(g)‖_HS² < δ²`. -/
def inObsTube (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (cfg : (Fin L × Fin L) → M.G) : Prop :=
  ∃ g : M.G, frobNormSq (blockMatrixMean M spec cfg - M.ρ g) < spec.δ ^ 2

private lemma rho_inv_eq_conjTranspose (M : PCMGroupRep) (v : M.G) :
    M.ρ v⁻¹ = (M.ρ v)ᴴ := by
  have hmul : (M.ρ v)ᴴ * M.ρ v = 1 := M.ρ_unitary v
  have hmul2 : M.ρ v * M.ρ v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M.ρ v⁻¹ = 1 * M.ρ v⁻¹ := (Matrix.one_mul _).symm
    _ = ((M.ρ v)ᴴ * M.ρ v) * M.ρ v⁻¹ := by rw [hmul]
    _ = (M.ρ v)ᴴ * (M.ρ v * M.ρ v⁻¹) := Matrix.mul_assoc _ _ _
    _ = (M.ρ v)ᴴ := by rw [hmul2, Matrix.mul_one]

private lemma frobNormSq_conj_unitary_diff (M : PCMGroupRep)
    (u v g : M.G) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    frobNormSq (M.ρ u * A * (M.ρ v)ᴴ - M.ρ (u * g * v⁻¹)) = frobNormSq (A - M.ρ g) := by
  rw [map_mul, map_mul, rho_inv_eq_conjTranspose M v]
  have hfact : M.ρ u * A * (M.ρ v)ᴴ - M.ρ u * M.ρ g * (M.ρ v)ᴴ =
      M.ρ u * (A - M.ρ g) * (M.ρ v)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hfact]
  have hvh : ((M.ρ v)ᴴ)ᴴ * (M.ρ v)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    have hUmem : M.ρ v ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr (M.ρ_unitary v)
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
  rw [frobNormSq_mul_right_unitary_obs _ (M.ρ v)ᴴ hvh,
    frobNormSq_mul_left_unitary_obs (M.ρ u) _ (M.ρ_unitary u)]

/-- `G × G`-equivariance of `spec.proj` PROVED inside the `δ`-tube from uniqueness of the
nearest point and bi-invariant chord isometry (`§3` "Observation"). -/
public lemma proj_equivariant_on_tube (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (u v : M.G) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2) :
    spec.proj (M.ρ u * A * (M.ρ v)ᴴ) = u * spec.proj A * v⁻¹ := by
  have hA' : ∃ g' : M.G, frobNormSq (M.ρ u * A * (M.ρ v)ᴴ - M.ρ g') < spec.δ ^ 2 := by
    rcases hA with ⟨g, hg⟩
    refine ⟨u * g * v⁻¹, ?_⟩
    rwa [frobNormSq_conj_unitary_diff]
  refine spec.proj_unique (M.ρ u * A * (M.ρ v)ᴴ) hA' _ _ (spec.proj_nearest _ hA') ?_
  intro g'
  have hg'_eq : g' = u * (u⁻¹ * g' * v) * v⁻¹ := by group
  calc frobNormSq (M.ρ u * A * (M.ρ v)ᴴ - M.ρ (u * spec.proj A * v⁻¹))
      = frobNormSq (A - M.ρ (spec.proj A)) := frobNormSq_conj_unitary_diff M u v _ A
    _ ≤ frobNormSq (A - M.ρ (u⁻¹ * g' * v)) := spec.proj_nearest A hA (u⁻¹ * g' * v)
    _ = frobNormSq (M.ρ u * A * (M.ρ v)ᴴ - M.ρ (u * (u⁻¹ * g' * v) * v⁻¹)) :=
        (frobNormSq_conj_unitary_diff M u v _ A).symm
    _ = frobNormSq (M.ρ u * A * (M.ρ v)ᴴ - M.ρ g') := by rw [← hg'_eq]

/-- Equivariance of `blockMatrixMean` under simultaneous `G_eff` action. -/
public lemma blockMatrixMean_effectiveAct (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (q : EffectiveGroup M.G) (cfg : (Fin L × Fin L) → M.G) :
    ∀ p : M.G × M.G, q = QuotientGroup.mk p →
      blockMatrixMean M spec (fun x => effectiveAct q (cfg x)) =
        M.ρ p.1 * blockMatrixMean M spec cfg * (M.ρ p.2)ᴴ := by
  rintro ⟨u, v⟩ rfl
  unfold blockMatrixMean
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  have hact : effectiveAct (QuotientGroup.mk (u, v)) (cfg x) = u * cfg x * v⁻¹ := rfl
  rw [hact, map_mul, map_mul, rho_inv_eq_conjTranspose M v, Matrix.mul_smul, Matrix.smul_mul]

/-- `G_eff`-invariance of tube membership `inObsTube`, proved directly from the independent
distance definition (without invoking `spec.proj`). -/
public lemma inObsTube_effectiveAct (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (q : EffectiveGroup M.G) (cfg : (Fin L × Fin L) → M.G) :
    inObsTube M spec (fun x => effectiveAct q (cfg x)) ↔ inObsTube M spec cfg := by
  refine Quotient.inductionOn' q fun ⟨u, v⟩ => ?_
  have hmean := blockMatrixMean_effectiveAct M spec (QuotientGroup.mk (u, v)) cfg (u, v) rfl
  unfold inObsTube
  constructor
  · rintro ⟨g', hg'⟩
    rw [hmean] at hg'
    refine ⟨u⁻¹ * g' * v, ?_⟩
    have hg'_eq : g' = u * (u⁻¹ * g' * v) * v⁻¹ := by group
    have hnorm := frobNormSq_conj_unitary_diff M u v (u⁻¹ * g' * v) (blockMatrixMean M spec cfg)
    rw [← hg'_eq] at hnorm
    linarith
  · rintro ⟨g, hg⟩
    rw [hmean]
    refine ⟨u * g * v⁻¹, ?_⟩
    have hnorm := frobNormSq_conj_unitary_diff M u v g (blockMatrixMean M spec cfg)
    linarith

/-- Concrete two-branch single-block observation probability measure (`§3` "Observation"):
tube nearest-point projection branch when `inObsTube`, convex tagged fallback `∑ b_x δ_{q_x}`
outside the tube. -/
noncomputable def singleBlockObsMeasure (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (b : ℝ) (cfg : (Fin L × Fin L) → M.G) : Measure M.G := by
  classical
  exact if inObsTube M spec cfg then
    obsTargetMeasure M b (spec.proj (blockMatrixMean M spec cfg))
  else
    ∑ p : Fin L × Fin L,
      ENNReal.ofReal (spec.b_wt p) • obsTargetMeasure M b (cfg p)

/-- `singleBlockObsMeasure` is a probability measure on BOTH branches. -/
public instance singleBlockObsMeasure_isProb (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (b : ℝ) (cfg : (Fin L × Fin L) → M.G) :
    IsProbabilityMeasure (singleBlockObsMeasure M spec b cfg) := by
  classical
  unfold singleBlockObsMeasure
  split_ifs
  · infer_instance
  · constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ => spec.hb_nonneg p), spec.hb_sum,
      ENNReal.ofReal_one]

/-- Exact `G_eff`-equivariance of the two-branch single-block observation measure (`§3`, `§5.3`). -/
public lemma singleBlockObsMeasure_geff_equivariant (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (q : EffectiveGroup M.G)
    (g : C(M.G, ℂ)) (cfg : (Fin L × Fin L) → M.G) :
    ∫ v, g (effectiveAct q v) ∂(singleBlockObsMeasure M spec b cfg) =
      ∫ v, g v ∂(singleBlockObsMeasure M spec b (fun x => effectiveAct q (cfg x))) := by
  classical
  unfold singleBlockObsMeasure
  have htube := inObsTube_effectiveAct M spec q cfg
  by_cases h : inObsTube M spec cfg
  · have h' : inObsTube M spec (fun x => effectiveAct q (cfg x)) := htube.mpr h
    simp only [h, h', ↓reduceIte]
    rw [obsTargetMeasure_geff_equivariant]
    refine Quotient.inductionOn' q fun ⟨u, v⟩ => ?_
    have hmean := blockMatrixMean_effectiveAct M spec (QuotientGroup.mk (u, v)) cfg (u, v) rfl
    congr 2
    rw [hmean]
    exact (proj_equivariant_on_tube M spec u v (blockMatrixMean M spec cfg) h).symm
  · have h' : ¬inObsTube M spec (fun x => effectiveAct q (cfg x)) := fun hc => h (htube.mp hc)
    simp only [h, h', ↓reduceIte]
    have hg_cont : Continuous (fun v => g (effectiveAct q v)) := by
      refine Quotient.inductionOn' q fun ⟨u, v⟩ => ?_
      change Continuous (fun x => g (u * x * v⁻¹))
      exact g.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)
    have hint1 : ∀ p ∈ (Finset.univ : Finset (Fin L × Fin L)),
        Integrable (fun v => g (effectiveAct q v))
          (ENNReal.ofReal (spec.b_wt p) • obsTargetMeasure M b (cfg p)) := by
      intro p _
      have : IsFiniteMeasure (ENNReal.ofReal (spec.b_wt p) • obsTargetMeasure M b (cfg p)) :=
        ⟨by simp [Measure.smul_apply, measure_univ]⟩
      exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : ∀ p ∈ (Finset.univ : Finset (Fin L × Fin L)),
        Integrable (fun v => g v)
          (ENNReal.ofReal (spec.b_wt p) • obsTargetMeasure M b (effectiveAct q (cfg p))) := by
      intro p _
      have : IsFiniteMeasure
          (ENNReal.ofReal (spec.b_wt p) • obsTargetMeasure M b (effectiveAct q (cfg p))) :=
        ⟨by simp [Measure.smul_apply, measure_univ]⟩
      exact g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum_measure hint1, integral_finsetSum_measure hint2]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_smul_measure, integral_smul_measure, obsTargetMeasure_geff_equivariant]

end PCMMassGap
