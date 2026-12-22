-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.AncestralBlockKernels
public import PCMMassGap.Proofs.GroupBlockGeometry30B
public import PCMMassGap.Proofs.OneStepPhysicalKernelPushforward30B
public import PCMMassGap.Proofs.PrintedMandatoryCover30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.CalibrationDrift30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block-Closure Packaging: Pointwise-to-Measure Renewal Bridge, Automatic Partition Positivity & Complete `BlockClosureExternalInputs` Constructor

Pure-Lean packaging module (standard axioms `propext`, `Classical.choice`, `Quot.sound`) reducing
the full 30+ field `BlockClosureExternalInputs M` + `PinnedTorusSystem M` + `DriftExternalInputs M B PT`
construction (`model_block_pinned_and_drift_application`) directly to the analytical `h ≥ 1`
pointwise pushforward factorization of Section 3 (`[SharpO4 §5.2–5.8]`):

1. **Automatic Partition Positivity & Integrability for Retained Density Weights
   (`retainedDensityWeight_integrable_and_pos_Z`):**
   - For ANY measurable `(E, R, Xi)` on `TorusConfig M m` meeting the uniform band bounds
     (`0 ≤ E`, `|R| ≤ C_R m²`, `0 ≤ Xi ≤ exp(C_Xi m²)`, and `Xi = 1, E ≤ C_E m² / H` on the
     small ball `torusMaxDistId M V ≤ H^{-1/2}`) and ANY compact Lie small-ball Haar bound
     `c_haar * r^d ≤ λ({g | δ(g, 1) ≤ r})`:
     automatically proves `0 ≤ W V`, `Integrable W (M.productHaar (TorusSite m))`, AND strict
     positivity `0 < ∫ V, W V ∂(M.productHaar (TorusSite m))` (via the positive Haar product
     volume of the small ball `{V | ∀ x, δ(V x, 1) ≤ H^{-1/2}}`)!
2. **Pointwise-to-Measure One-Step Renewal Bridge
   (`one_step_density_renewal_of_pointwise_factorization`):**
   - Reduces the measure-level Radon–Nikodym pushforward equality in
     `BlockClosureExternalInputs.one_step_density_renewal` directly to a **pointwise real
     factorization** `∀ V, oneStepPushforwardWeight M spec m b W_in V = c_norm * W_out V`
     for ANY positive bulk constant `c_norm > 0`, using `oneStepTorusObsKernel_bind_withDensity`!
3. **Complete `BlockClosureExternalInputs` Assembly (`RenewedStepCoreData`,
   `mkBlockClosureExternalInputs_smoothL5`) & Joint Packaging
   (`exists_block_pinned_and_drift_of_core`):**
   - Automatically wires `h = 0` (`printedH0EnergyExt`, `0`, `printedH0CoverExt` from
     `FullCoeffSpace30B.printedH0Ext_all_initial_fields`), the concrete `smoothL5` physical
     observation kernel (`OneStepPhysicalKernelPushforward30B.smoothL5PhysicalKernelForL`),
     `G_eff`-equivariant ancestral kernels, two-site edge-marginal factorization, compact Lie
     small-ball Haar volume (`G_blk.compact_lie_small_ball_vol`), and Section 4 joint
     `PinnedTorusSystem` + `DriftExternalInputs` (`CalibrationDrift30B.exists_pinnedTorus_and_drift_of_per_eps_layers`)!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Automatic Partition Positivity & Integrability of Retained Density Weights -/

private lemma measurable_chordDist_id_pkg (M : PCMGroupRep) :
    Measurable (fun g : M.G => M.chordDist g 1) := by
  have hfrob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  exact (Real.continuous_sqrt.comp (hfrob.comp (M.ρ_continuous.sub continuous_const))).measurable

/-- **Automatic Integrability & Strict Partition Positivity (`0 < Z`) for Retained Density Weights:**
any measurable retained density weight `W = retainedDensityWeight b E R Xi` on `TorusConfig M m`
meeting the standard band & small-ball bounds (`H ≥ 8`, `0 ≤ b ≤ 2 H`, `0 ≤ E`, `|R| ≤ C_R m²`,
`0 ≤ Xi ≤ exp(C_Xi m²)`, and `Xi = 1, E ≤ C_E m² / H` on `torusMaxDistId M V ≤ H^{-1/2}`) is
automatically nonnegative, bounded above by `exp((C_R + C_Xi) m²)`, integrable under
`M.productHaar (TorusSite m)`, and has strictly positive partition function `0 < ∫ V, W V`! -/
public theorem retainedDensityWeight_integrable_and_pos_Z
    (M : PCMGroupRep) (m : ℕ) [NeZero m]
    {c_haar H b CR CXi CE : ℝ}
    (hc_haar : 0 < c_haar)
    (hball_vol : ∀ r : ℝ, 0 < r → r ≤ 1 →
      c_haar * r ^ M.dim ≤ (M.haarProb {g : M.G | M.chordDist g 1 ≤ r}).toReal)
    (hH : 8 ≤ H) (hb_nn : 0 ≤ b) (hb_hi : b ≤ 2 * H)
    (_hCR : 0 ≤ CR) (_hCXi : 0 ≤ CXi) (_hCE : 0 ≤ CE)
    (E R Xi : TorusConfig M m → ℝ)
    (hE_meas : Measurable E) (hR_meas : Measurable R) (hXi_meas : Measurable Xi)
    (hE_nn : ∀ V, 0 ≤ E V)
    (hR_bd : ∀ V, |R V| ≤ CR * (m : ℝ) ^ 2)
    (hXi_nn : ∀ V, 0 ≤ Xi V)
    (hXi_ub : ∀ V, Xi V ≤ Real.exp (CXi * (m : ℝ) ^ 2))
    (hsmall : ∀ V, torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      Xi V = 1 ∧ E V ≤ CE * (m : ℝ) ^ 2 / H) :
    let W := retainedDensityWeight b E R Xi
    Measurable W ∧
    (∀ V, 0 ≤ W V) ∧
    (∀ V, W V ≤ Real.exp ((CR + CXi) * (m : ℝ) ^ 2)) ∧
    Integrable W (M.productHaar (TorusSite m)) ∧
    0 < ∫ V, W V ∂(M.productHaar (TorusSite m)) := by
  intro W
  have hH_pos : 0 < H := by linarith only [hH]
  have hW_meas : Measurable W := by
    unfold W retainedDensityWeight
    exact (Real.continuous_exp.measurable.comp
      (((hE_meas.const_mul (-b)).sub hR_meas))).mul hXi_meas
  have hW_nn : ∀ V, 0 ≤ W V := fun V => by
    unfold W retainedDensityWeight
    exact mul_nonneg (Real.exp_pos _).le (hXi_nn V)
  have hW_ub : ∀ V, W V ≤ Real.exp ((CR + CXi) * (m : ℝ) ^ 2) := fun V => by
    unfold W retainedDensityWeight
    have h1 : -b * E V - R V ≤ CR * (m : ℝ) ^ 2 := by
      have hEb : 0 ≤ b * E V := mul_nonneg hb_nn (hE_nn V)
      have hRlo : -(CR * (m : ℝ) ^ 2) ≤ R V := (abs_le.mp (hR_bd V)).1
      linarith only [hEb, hRlo]
    calc Real.exp (-b * E V - R V) * Xi V
        ≤ Real.exp (CR * (m : ℝ) ^ 2) * Real.exp (CXi * (m : ℝ) ^ 2) :=
          mul_le_mul (Real.exp_le_exp.mpr h1) (hXi_ub V) (hXi_nn V) (Real.exp_pos _).le
      _ = Real.exp ((CR + CXi) * (m : ℝ) ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  have hW_int : Integrable W (M.productHaar (TorusSite m)) := by
    refine (integrable_const (Real.exp ((CR + CXi) * (m : ℝ) ^ 2))).mono'
      hW_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun V => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hW_nn V)]
    exact hW_ub V
  -- Lower bound `∫ V, W V` on the small-ball product rectangle `S_ball`
  let r : ℝ := H ^ (-(1 / 2 : ℝ))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hH_pos _
  have hr_le1 : r ≤ 1 := by
    dsimp only [r]
    rw [Real.rpow_neg hH_pos.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith only [hH]) (by norm_num))
  let B1 : Set M.G := {g : M.G | M.chordDist g 1 ≤ r}
  have hB1_meas : MeasurableSet B1 :=
    measurableSet_le (measurable_chordDist_id_pkg M) measurable_const
  let S_ball : Set (TorusConfig M m) := Set.univ.pi (fun _ : TorusSite m => B1)
  have hS_meas : MeasurableSet S_ball := MeasurableSet.univ_pi fun _ => hB1_meas
  have hB1_pos : (0 : ℝ≥0∞) < M.haarProb B1 := by
    have hvol := hball_vol r hr_pos hr_le1
    have hpos_r : 0 < (M.haarProb B1).toReal := lt_of_lt_of_le (by positivity) hvol
    exact pos_iff_ne_zero.mpr fun h0 => by rw [h0, ENNReal.toReal_zero] at hpos_r; linarith only [hpos_r]
  have hS_vol_pos : (0 : ℝ) < ((M.productHaar (TorusSite m)) S_ball).toReal := by
    have hprod : (M.productHaar (TorusSite m)) S_ball = ∏ _x : TorusSite m, M.haarProb B1 := by
      unfold PCMGroupRep.productHaar S_ball
      exact Measure.pi_pi _ _
    have hne0 : (M.productHaar (TorusSite m)) S_ball ≠ 0 := by
      rw [hprod]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => hB1_pos.ne'
    exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
  let c_low : ℝ := Real.exp (-((2 * CE + CR) * (m : ℝ) ^ 2))
  have hc_low_pos : 0 < c_low := Real.exp_pos _
  have hW_on_S : ∀ V ∈ S_ball, c_low ≤ W V := by
    intro V hV
    have hmax : torusMaxDistId M V ≤ r := by
      unfold torusMaxDistId
      refine Finset.sup'_le _ _ fun x _ => ?_
      exact hV x (Set.mem_univ x)
    obtain ⟨hXi1, hEle⟩ := hsmall V hmax
    unfold W retainedDensityWeight
    rw [hXi1, mul_one]
    refine Real.exp_le_exp.mpr ?_
    have hRhi : R V ≤ CR * (m : ℝ) ^ 2 := (abs_le.mp (hR_bd V)).2
    have hbE : b * E V ≤ 2 * CE * (m : ℝ) ^ 2 := by
      have h1 : b * E V ≤ (2 * H) * (CE * (m : ℝ) ^ 2 / H) :=
        mul_le_mul hb_hi hEle (hE_nn V) (by linarith only [hH_pos])
      have h2 : (2 * H) * (CE * (m : ℝ) ^ 2 / H) = 2 * CE * (m : ℝ) ^ 2 := by
        field_simp [hH_pos.ne']
      linarith only [h1, h2]
    linarith only [hRhi, hbE]
  have hZ_pos : 0 < ∫ V, W V ∂(M.productHaar (TorusSite m)) := by
    have h1 : c_low * ((M.productHaar (TorusSite m)) S_ball).toReal ≤
        ∫ V in S_ball, W V ∂(M.productHaar (TorusSite m)) := by
      have hconst : ∫ _V in S_ball, c_low ∂(M.productHaar (TorusSite m)) =
          c_low * ((M.productHaar (TorusSite m)) S_ball).toReal := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      rw [← hconst]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hW_int.integrableOn
        hS_meas hW_on_S
    have h2 : ∫ V in S_ball, W V ∂(M.productHaar (TorusSite m)) ≤
        ∫ V, W V ∂(M.productHaar (TorusSite m)) :=
      setIntegral_le_integral hW_int (Filter.Eventually.of_forall hW_nn)
    linarith only [h1, h2, mul_pos hc_low_pos hS_vol_pos]
  exact ⟨hW_meas, hW_nn, hW_ub, hW_int, hZ_pos⟩

/-! ### 2. Pointwise-to-Measure One-Step Renewal Bridge -/

/-- **Pointwise-to-Measure One-Step Density Renewal Bridge:**
given ANY nonnegative measurable integrable input weight `W_in` with `0 < Z_in`, ANY nonnegative
output weight `W_out`, and ANY positive bulk normalization constant `c_norm > 0` satisfying the
**pointwise real identity** `∀ V, oneStepPushforwardWeight M spec m b W_in V = c_norm * W_out V`,
AUTOMATICALLY proves `0 < Z_out` and the exact Radon–Nikodym `Measure.bind` equality required by
`BlockClosureExternalInputs.one_step_density_renewal`! -/
public theorem one_step_density_renewal_of_pointwise_factorization
    (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L)
    (hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)))
    (m : ℕ) [NeZero m] (b : ℝ)
    (W_in : TorusConfig M (m * L) → ℝ)
    (W_out : TorusConfig M m → ℝ)
    (hW_meas : Measurable W_in) (hW_nn : ∀ U, 0 ≤ W_in U)
    (hW_int : Integrable W_in (M.productHaar (TorusSite (m * L))))
    (hZ_in_pos : 0 < ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L))))
    {c_norm : ℝ} (hc_pos : 0 < c_norm)
    (hfac : ∀ V : TorusConfig M m,
      oneStepPushforwardWeight M spec m b W_in V = c_norm * W_out V) :
    let Z_in := ∫ U, W_in U ∂(M.productHaar (TorusSite (m * L)))
    let Z_out := ∫ V, W_out V ∂(M.productHaar (TorusSite m))
    0 < Z_in ∧ 0 < Z_out ∧
    ((M.productHaar (TorusSite (m * L))).withDensity
        (fun U => ENNReal.ofReal (W_in U / Z_in))).bind
      (oneStepTorusObsKernel M spec hproj_meas m b) =
    (M.productHaar (TorusSite m)).withDensity
      (fun V => ENNReal.ofReal (W_out V / Z_out)) := by
  intro Z_in Z_out
  have hbind := oneStepTorusObsKernel_bind_withDensity M spec hproj_meas m b W_in
    hW_meas hW_nn hW_int hZ_in_pos
  have hZ_rel : c_norm * Z_out = Z_in := by
    have h1 : ∫ V, oneStepPushforwardWeight M spec m b W_in V ∂(M.productHaar (TorusSite m)) = Z_in :=
      hbind.2.2.2.1
    simp_rw [hfac, integral_const_mul] at h1
    exact h1
  have hZ_out_pos : 0 < Z_out := by
    have : Z_out = Z_in / c_norm := by
      field_simp [hc_pos.ne']; linarith only [hZ_rel]
    rw [this]; exact div_pos hZ_in_pos hc_pos
  refine ⟨hZ_in_pos, hZ_out_pos, ?_⟩
  rw [hbind.2.2.2.2]
  congr 1
  ext V
  congr 1
  rw [hfac V]
  change c_norm * W_out V / Z_in = W_out V / Z_out
  rw [← hZ_rel]
  field_simp [hc_pos.ne', hZ_out_pos.ne']

/-! ### 3. Complete `BlockClosureExternalInputs` Constructor & Joint Packaging -/

/-- Minimal analytical core required from Section 3 (`[SharpO4 §5.2–5.8]`) to construct a complete
`BlockClosureExternalInputs M` (with `h = 0`, `oneStepBlockKernel`, `ancestralKernel`,
`G_eff`-equivariance, edge-marginal factorization, small-ball Haar volume, partition positivity,
and `Measure.bind` renewal ALL discharged automatically by Lean!). -/
structure RenewedStepCoreData (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) where
  L : ℕ
  hL6 : 6 ≤ L
  hL_dyadic : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q
  [L_neZero : NeZero L]
  δ_obs : ℝ
  hδ_pos : 0 < δ_obs
  hδ_le : δ_obs ≤ generalTubeMaxRadius M hM
  -- Initial `h = 0` printed cover parameters
  c0 : ℝ
  hc0 : 0 < c0
  hc0_le : c0 ≤ 1
  d0 : ℝ
  hd0 : 0 < d0
  hd0_half : d0 ≤ c0 / 2
  R_star : ℝ
  hR_star : 0 < R_star
  R_pad_of_t : ℝ → ℕ
  hRpad : ∀ t > 0, maskReadingRadius M t R_star ≤ R_pad_of_t t
  -- Admissibility, scale cutoff, and uniform band constants
  C_adm : ℝ
  hC_adm : 0 < C_adm
  P : ℝ
  hP : 2 ≤ P
  H0 : ℝ
  hH0 : 8 ≤ H0
  CL : ℝ
  hCL : 0 < CL
  CR : ℝ
  hCR : 0 ≤ CR
  CXi : ℝ
  hCXi : 0 ≤ CXi
  CE : ℝ
  hCE : 4 ≤ CE
  -- Bulk canonical orbit (`α_h, κ_h`)
  alpha : ℕ → ℝ
  kappa_seq : ℕ → ℝ
  alpha_kappa_bound : ∀ h, |alpha h| + |kappa_seq h| ≤ CL
  alpha_lim : ℝ
  kappa_lim : ℝ
  Cconv : ℝ
  hCconv : 0 ≤ Cconv
  rho_conv : ℝ
  hrho_nonneg : 0 ≤ rho_conv
  hrho_lt_one : rho_conv < 1
  alpha_exp_conv : ∀ h : ℕ, |alpha h - alpha_lim| ≤ Cconv * rho_conv ^ h
  kappa_exp_conv : ∀ h : ℕ, |kappa_seq h - kappa_lim| ≤ Cconv * rho_conv ^ h
  -- Bulk extracted remainder `Δ(h, H_j, b)`
  delta_rem : ℕ → ℝ → ℝ → ℝ
  delta_bound : ∀ h Hj b, H0 ≤ Hj → Hj / 2 ≤ b → b ≤ 2 * Hj →
    |delta_rem h Hj b| ≤ CL * Hj ^ (-(1.05 : ℝ))
  -- Renewed `h ≥ 1` layer weights (`h' = h - 1`)
  energyPos : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → TorusConfig M m → ℝ
  errorPos : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  coverPos : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ
  energyPos_meas : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (t : ℝ), Measurable (energyPos m h' t)
  errorPos_meas : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (t b : ℝ), Measurable (errorPos m h' t b)
  coverPos_meas : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (t b : ℝ), Measurable (coverPos m h' t b)
  energyPos_lower : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (t : ℝ) (V : TorusConfig M m),
    0 < t → d0 * torusCappedChordSum M t V ≤ energyPos m h' t V
  errorPos_bound : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    |errorPos m h' (terminalCutoff P H) b V| ≤ CR * (m : ℝ) ^ 2
  coverPos_nonneg : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (t b : ℝ) (V : TorusConfig M m),
    0 ≤ coverPos m h' t b V
  coverPos_upper : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    coverPos m h' (terminalCutoff P H) b V ≤ Real.exp (CXi * (m : ℝ) ^ 2)
  small_ball_pos : ∀ (m : ℕ) [NeZero m] (h' : ℕ) (H b : ℝ) (V : TorusConfig M m),
    H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
    torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
    coverPos m h' (terminalCutoff P H) b V = 1 ∧
    energyPos m h' (terminalCutoff P H) V ≤ CE * (m : ℝ) ^ 2 / H
  -- Pointwise one-step pushforward factorization (`W_push = c_norm * W_out`)
  one_step_pointwise_factorization :
    let spec := smoothL5GroupObsSpec M hM L hL6 δ_obs hδ_pos hδ_le
    ∀ (m : ℕ) [NeZero m] (h j : ℕ) (H b : ℝ),
      IsAdmittedPeriodAt C_adm (blockHj M L H j) m → 1 ≤ j → H0 ≤ H →
      blockHj M L H j / 2 ≤ b → b ≤ 2 * blockHj M L H j →
      let Hj := blockHj M L H j
      let Hprev := blockHj M L H (j - 1)
      let t_in := terminalCutoff P Hj
      let t_out := terminalCutoff P Hprev
      let b' := b + alpha h + kappa_seq h / b + delta_rem h Hj b
      let E_in := match h with
        | 0 => printedH0EnergyExt M (m * L) c0 d0 t_in R_star
        | h' + 1 => energyPos (m * L) h' t_in
      let R_in := match h with
        | 0 => fun _ => (0 : ℝ)
        | h' + 1 => errorPos (m * L) h' t_in b
      let Xi_in := match h with
        | 0 => printedH0CoverExt M (m * L) c0 d0 t_in R_star b R_pad_of_t
        | h' + 1 => coverPos (m * L) h' t_in b
      let W_in := retainedDensityWeight b E_in R_in Xi_in
      let W_out := retainedDensityWeight b' (energyPos m h t_out)
        (errorPos m h t_out b') (coverPos m h t_out b')
      ∃ c_norm : ℝ, 0 < c_norm ∧
        ∀ V : TorusConfig M m,
          oneStepPushforwardWeight M spec m b W_in V = c_norm * W_out V

attribute [instance] RenewedStepCoreData.L_neZero

/-- **Complete `BlockClosureExternalInputs` Constructor (`mkBlockClosureExternalInputs_smoothL5`):**
assembles all 30+ fields of `BlockClosureExternalInputs M` directly from `RenewedStepCoreData`
and `GeneralClusterBlockFacts`, with ZERO extra axioms! -/
public noncomputable def mkBlockClosureExternalInputs_smoothL5
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_blk : GeneralClusterBlockFacts)
    (D : RenewedStepCoreData M hM) : BlockClosureExternalInputs M := by
  let spec : GroupObsSpec M D.L := smoothL5GroupObsSpec M hM D.L D.hL6 D.δ_obs D.hδ_pos D.hδ_le
  have hker_pkg := smoothL5PhysicalKernelForL M hM D.L D.hL6 D.δ_obs D.hδ_pos D.hδ_le
  let hproj_meas : Measurable (fun cfg : (Fin D.L × Fin D.L) → M.G =>
      spec.proj (blockMatrixMean M spec cfg)) := Classical.choose hker_pkg
  have hker_props := Classical.choose_spec hker_pkg
  have hvol_ex := G_blk.compact_lie_small_ball_vol M hM
  let c_haar : ℝ := Classical.choose hvol_ex
  have hc_haar_props := Classical.choose_spec hvol_ex
  let retE : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → TorusConfig M m → ℝ :=
    fun m _ h t => match h with
      | 0 => printedH0EnergyExt M m D.c0 D.d0 t D.R_star
      | h' + 1 => D.energyPos m h' t
  let retR : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ :=
    fun m _ h t b => match h with
      | 0 => fun _ => 0
      | h' + 1 => D.errorPos m h' t b
  let retXi : ∀ (m : ℕ) [NeZero m], ℕ → ℝ → ℝ → TorusConfig M m → ℝ :=
    fun m _ h t b => match h with
      | 0 => printedH0CoverExt M m D.c0 D.d0 t D.R_star b D.R_pad_of_t
      | h' + 1 => D.coverPos m h' t b
  let bSeqOf : ℝ → ℝ → ℕ → ℕ → ℝ := fun β H N =>
    Nat.rec β (fun k bk =>
      let Hj := blockHj M D.L H (N - k)
      bk + D.alpha k + D.kappa_seq k / bk + D.delta_rem k Hj bk)
  have hE_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t : ℝ), Measurable (retE m h t) := fun m _ h t => by
    cases h with
    | zero => exact (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
        D.R_pad_of_t D.hRpad).2.1 t
    | succ h' => exact D.energyPos_meas m h' t
  have hR_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ), Measurable (retR m h t b) := fun m _ h t b => by
    cases h with
    | zero => exact measurable_const
    | succ h' => exact D.errorPos_meas m h' t b
  have hXi_meas : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ), Measurable (retXi m h t b) := fun m _ h t b => by
    cases h with
    | zero => exact (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
        D.R_pad_of_t D.hRpad).2.2.1 t b
    | succ h' => exact D.coverPos_meas m h' t b
  have hE_lo : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t : ℝ) (V : TorusConfig M m),
      0 < t → D.d0 * torusCappedChordSum M t V ≤ retE m h t V := fun m _ h t V ht => by
    cases h with
    | zero => exact (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
        D.R_pad_of_t D.hRpad).2.2.2.2.2.1 t ht V
    | succ h' => exact D.energyPos_lower m h' t V ht
  have hR_bd : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      D.H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      |retR m h (terminalCutoff D.P H) b V| ≤ D.CR * (m : ℝ) ^ 2 := fun m _ h H b V hH hb1 hb2 => by
    cases h with
    | zero =>
      change |(0 : ℝ)| ≤ D.CR * (m : ℝ) ^ 2
      rw [abs_zero]; exact mul_nonneg D.hCR (sq_nonneg _)
    | succ h' => exact D.errorPos_bound m h' H b V hH hb1 hb2
  have hXi_nn : ∀ (m : ℕ) [NeZero m] (h : ℕ) (t b : ℝ) (V : TorusConfig M m),
      0 ≤ retXi m h t b V := fun m _ h t b V => by
    cases h with
    | zero => exact (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
        D.R_pad_of_t D.hRpad).2.2.2.1 t b V
    | succ h' => exact D.coverPos_nonneg m h' t b V
  have hXi_ub : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      D.H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      retXi m h (terminalCutoff D.P H) b V ≤ Real.exp (D.CXi * (m : ℝ) ^ 2) :=
    fun m _ h H b V hH hb1 hb2 => by
      cases h with
      | zero =>
        have h1 := (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
          D.R_pad_of_t D.hRpad).2.2.2.2.2.2.1 D.P H b D.hP (le_trans D.hH0 hH)
          (by linarith only [D.hH0, hH, hb1]) V
        exact h1.trans (Real.one_le_exp (mul_nonneg D.hCXi (sq_nonneg _)))
      | succ h' => exact D.coverPos_upper m h' H b V hH hb1 hb2
  have hsmall_all : ∀ (m : ℕ) [NeZero m] (h : ℕ) (H b : ℝ) (V : TorusConfig M m),
      D.H0 ≤ H → H / 2 ≤ b → b ≤ 2 * H →
      torusMaxDistId M V ≤ H ^ (-(1 / 2 : ℝ)) →
      retXi m h (terminalCutoff D.P H) b V = 1 ∧
      retE m h (terminalCutoff D.P H) V ≤ D.CE * (m : ℝ) ^ 2 / H :=
    fun m _ h H b V hH hb1 hb2 hV => by
      cases h with
      | zero =>
        have hs := (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
          D.R_pad_of_t D.hRpad).2.2.2.2.2.2.2 D.P H b D.hP (le_trans D.hH0 hH) V hV
        refine ⟨hs.1, hs.2.trans ?_⟩
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right D.hCE (sq_nonneg _)) (by linarith only [D.hH0, hH])
      | succ h' => exact D.small_ball_pos m h' H b V hH hb1 hb2 hV
  exact
    { L := D.L
      hL := by have := D.hL6; omega
      hL_dyadic := D.hL_dyadic
      L_neZero := D.L_neZero
      C_adm := D.C_adm
      hC_adm := D.hC_adm
      P := D.P
      hP := D.hP
      H0 := D.H0
      hH0 := D.hH0
      CL := D.CL
      hCL := D.hCL
      alpha := D.alpha
      kappa_seq := D.kappa_seq
      alpha_kappa_bound := D.alpha_kappa_bound
      alpha_lim := D.alpha_lim
      kappa_lim := D.kappa_lim
      Cconv := D.Cconv
      hCconv := D.hCconv
      rho_conv := D.rho_conv
      hrho_nonneg := D.hrho_nonneg
      hrho_lt_one := D.hrho_lt_one
      alpha_exp_conv := D.alpha_exp_conv
      kappa_exp_conv := D.kappa_exp_conv
      delta_rem := D.delta_rem
      delta_bound := D.delta_bound
      oneStepBlockKernel := fun m _ b => oneStepTorusObsKernel M spec hproj_meas m b
      oneStep_isMarkov := fun m _ b => inferInstance
      retainedEnergy := retE
      retainedError := retR
      retainedCover := retXi
      retainedEnergy_meas := hE_meas
      retainedError_meas := hR_meas
      retainedCover_meas := hXi_meas
      initial_error_zero := fun _ _ _ _ _ => rfl
      initial_weight_eq := fun m _ t β V =>
        (printedH0Ext_all_initial_fields M m D.hc0 D.hc0_le D.hd0 D.hd0_half D.hR_star
          D.R_pad_of_t D.hRpad).1 t β V
      one_step_density_renewal := fun _ _ _ _ m _ h j H b hadm hj hH hb1 hb2 => by
        let Hj := blockHj M D.L H j
        have hγ_pos : 0 < blockGamma M D.L := by
          unfold blockGamma
          have hL_gt1 : (1 : ℝ) < (D.L : ℝ) := by exact_mod_cast (by have := D.hL6; omega : 1 < D.L)
          have hlog : 0 < Real.log (D.L : ℝ) := Real.log_pos hL_gt1
          have hcG : 0 < M.cG := M.cG_pos
          have hpi : 0 < Real.pi := Real.pi_pos
          positivity
        have hHj_ge_H0 : D.H0 ≤ Hj := by
          have : 0 ≤ blockGamma M D.L * (j : ℝ) := mul_nonneg hγ_pos.le (Nat.cast_nonneg j)
          dsimp only [Hj, blockHj]; linarith only [hH, this]
        have hHj_ge8 : 8 ≤ Hj := le_trans D.hH0 hHj_ge_H0
        have ht_in_pos : 0 < terminalCutoff D.P Hj := by
          unfold terminalCutoff
          have hHj_pos : 0 < Hj := by linarith only [hHj_ge8]
          have hlog : 0 < Real.log Hj := Real.log_pos (by linarith only [hHj_ge8])
          positivity
        have hE_in_nn : ∀ U, 0 ≤ retE (m * D.L) h (terminalCutoff D.P Hj) U := fun U => by
          have hlo := hE_lo (m * D.L) h (terminalCutoff D.P Hj) U ht_in_pos
          have hcc_nn : 0 ≤ torusCappedChordSum M (terminalCutoff D.P Hj) U := by
            unfold torusCappedChordSum
            refine Finset.sum_nonneg fun x _ => add_nonneg ?_ ?_
            · exact le_min (sq_nonneg _) (mul_nonneg ht_in_pos.le (Real.sqrt_nonneg _))
            · exact le_min (sq_nonneg _) (mul_nonneg ht_in_pos.le (Real.sqrt_nonneg _))
          exact (mul_nonneg D.hd0.le hcc_nn).trans hlo
        have hWin_props := retainedDensityWeight_integrable_and_pos_Z M (m * D.L)
          hc_haar_props.1 hc_haar_props.2 hHj_ge8 (by linarith only [hHj_ge8, hb1]) hb2
          D.hCR D.hCXi (by linarith only [D.hCE])
          (retE (m * D.L) h (terminalCutoff D.P Hj))
          (retR (m * D.L) h (terminalCutoff D.P Hj) b)
          (retXi (m * D.L) h (terminalCutoff D.P Hj) b)
          (hE_meas (m * D.L) h _) (hR_meas (m * D.L) h _ b) (hXi_meas (m * D.L) h _ b)
          hE_in_nn (fun U => hR_bd (m * D.L) h Hj b U hHj_ge_H0 hb1 hb2)
          (hXi_nn (m * D.L) h _ b) (fun U => hXi_ub (m * D.L) h Hj b U hHj_ge_H0 hb1 hb2)
          (fun U => hsmall_all (m * D.L) h Hj b U hHj_ge_H0 hb1 hb2)
        obtain ⟨c_norm, hc_pos, hfac⟩ :=
          D.one_step_pointwise_factorization m h j H b hadm hj hH hb1 hb2
        exact one_step_density_renewal_of_pointwise_factorization M spec hproj_meas m b _ _
          hWin_props.1 hWin_props.2.1 hWin_props.2.2.2.1 hWin_props.2.2.2.2 hc_pos hfac
      d0 := D.d0
      hd0 := D.hd0
      CR := D.CR
      hCR := D.hCR
      CXi := D.CXi
      hCXi := D.hCXi
      CE := D.CE
      hCE := by linarith only [D.hCE]
      energy_lower := hE_lo
      error_bound := hR_bd
      cover_nonneg := hXi_nn
      cover_upper := hXi_ub
      small_ball_cover_one := hsmall_all
      c_haar := c_haar
      hc_haar := hc_haar_props.1
      small_ball_haar_vol := hc_haar_props.2
      ancestralKernel := fun β H N =>
        ancestralBlockKernel M spec hproj_meas (bSeqOf β H N) N
      ancestral_isMarkov := fun β H N =>
        ancestralBlockKernel_isMarkov M spec hproj_meas (bSeqOf β H N) N
      ancestral_geff_equivariant := fun β H N qG g cfg =>
        hker_props.2.1 (bSeqOf β H N) N qG g cfg
      iterated_block_edge_marginal := fun m _ β H N μ _ dir _ htrans x hnowrap φ hφ_meas hφ_bdd => by
        cases dir
        · exact hker_props.2.2 m (bSeqOf β H N) N μ .time htrans x hnowrap φ hφ_meas hφ_bdd
        · exact hker_props.2.2 m (bSeqOf β H N) N μ .space htrans x hnowrap φ hφ_meas hφ_bdd }

/-- **End-to-End Joint Packaging Theorem (`model_block_pinned_and_drift_application`):**
given ANY `RenewedStepCoreData M hM` whose packaged `BlockClosureExternalInputs M` admits a
Section 4 `PerEpsDoubledLayerExpansion`, constructs the complete triple
`∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M), Nonempty (DriftExternalInputs M B PT)`! -/
public theorem exists_block_pinned_and_drift_of_core
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (G_blk : GeneralClusterBlockFacts)
    (G_lap : GeneralLaplaceWickGreenFacts)
    (D : RenewedStepCoreData M hM)
    (W : PerEpsDoubledLayerExpansion M (mkBlockClosureExternalInputs_smoothL5 M hM G_blk D)) :
    ∃ (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M),
      Nonempty (DriftExternalInputs M B PT) := by
  let B := mkBlockClosureExternalInputs_smoothL5 M hM G_blk D
  obtain ⟨PT, hDR⟩ := exists_pinnedTorus_and_drift_of_per_eps_layers M hM G_lap B W
  exact ⟨B, PT, hDR⟩

end PCMMassGap
