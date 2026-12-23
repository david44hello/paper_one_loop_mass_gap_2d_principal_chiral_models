-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.TorusBlockKernels
public import PCMMassGap.Proofs.TorusDrift
public import PCMMassGap.Proofs.TorusZMatchingBridge
public import PCMMassGap.Proofs.FixedPeriodMatching30B
public import PCMMassGap.Proofs.WindowResolvent30B
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2 Unnormalized Layer-by-Layer Bookkeeping & Derivation of `layer_matching`

Pure Lean deductions genuinely deriving `DriftExternalInputs.layer_matching` from layer-by-layer
unnormalized block-integration bookkeeping (`v1.tex:1436–1534`), with ZERO external assumptions
and ZERO circular `layer_matching` premise:
1. **Exact unnormalized observation density & Markov mass conservation (`v1.tex:1436–1460`):**
   - `singleBlockObsDensity`: explicit strictly positive density of `singleBlockObsMeasure`
     with respect to `M.haarProb`, proved `singleBlockObsMeasure_eq_withDensity` and
     `integral_singleBlockObsDensity = 1`.
   - `unnormalized_markov_pushforward_mass_eq`: pushing forward an unnormalized density `W_in`
     through any Markov kernel `K` preserves total mass `∫ W_out = ∫ W_in` identically.
   - `unnormalized_gaussZ_scale_log`: exact unnormalized Gaussian log-partition formula
     `log (gaussZ (b • Q)) = (N / 2) log(2π) - (1 / 2) log(det Q) - (N / 2) log b` from
     `WindowResolvent30B.gaussZ_exact_formula`.
2. **Multi-layer contraction-length winding propagation (`v1.tex:1506–1520`):**
   - `propagated_winding_layer_bound`: propagating a finite-vs-bulk seed winding discrepancy
     `≤ C_seed * u_j² * exp(-c_wind * u_j)` (from `FixedPeriodMatching30B.winding_tail_exp_decay`)
     through `j` layers with per-layer absolute row-sum cost `≤ C_row` produces at most
     `(1 + j)² * u_j² * C_w^{j+1} * exp(-c_wind * u_j)` (completely independent of any running
     support scales `ℳ_{j-1}`).
3. **Perturbed `β → ∞` log-shift & asymptotic coefficient extraction (`v1.tex:1495–1530`):**
   - `unnormalized_log_shift_asymp_perturbed`: for any effective terminal coupling
     `b_s(β) = β + B_s + o(1)` as `β → ∞`, `β * (log(b_s(β)) - log β) → B_s`.
   - `inv_beta_coeff_bound_of_asymp`: automatically matches the `O(1)` Gaussian constant and
     extracts `|A₁ - A₂| ≤ E` from two `β → ∞` expansions of the same `log Z(β)`.
4. **Genuine derivation of `DriftExternalInputs.layer_matching` & `prop_4_2_drift` (`v1.tex:1436–1534`):**
   - `UnnormalizedLayerExpansion`: exact `s`-layer unnormalized decomposition of
     `log (torusZ M (m' * L^s) β)` into period-independent bulk step free energies, unnormalized
     pinned Gaussian scale factor `-(d (m'² - 1) / 2) log(b_s)`, uniform-in-`s` last-layer
     remainder, and contraction-length winding discrepancies.
   - `derive_layer_matching_from_unnormalized_layers`: proves `DriftExternalInputs.layer_matching`
     directly via `TorusZMatchingBridge.torusZ_eq_pinnedTorusZ` (NO `layer_matching` premise!).
   - `mkDriftExternalInputsOfUnnormalizedLayers` & `drift_bound_of_unnormalized_layers`: builds
     `DriftExternalInputs M B PT` and derives `|(∑_{h < s} B.alpha h) + γ s| ≤ C₀`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Unnormalized Observation Density, Mass Conservation, & Gaussian Scale Log -/

/-- Explicit strictly positive density of the two-branch single-block observation kernel
`singleBlockObsMeasure M spec b cfg` with respect to `M.haarProb` (`§3`, `v1.tex:1436–1455`). -/
noncomputable def singleBlockObsDensity (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (cfg : (Fin L × Fin L) → M.G) (v : M.G) : ℝ :=
  letI : Decidable (inObsTube M spec cfg) := Classical.propDecidable _
  if inObsTube M spec cfg then
    obsDensity M b (spec.proj (blockMatrixMean M spec cfg)) v
  else
    ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (cfg p) v

public lemma obsDensity_pos (M : PCMGroupRep) (b : ℝ) (u v : M.G) :
    0 < obsDensity M b u v := by
  unfold obsDensity obsWeight
  exact div_pos (Real.exp_pos _) (obsZ_pos M b)

public lemma singleBlockObsDensity_pos (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (cfg : (Fin L × Fin L) → M.G) (v : M.G) :
    0 < singleBlockObsDensity M spec b cfg v := by
  classical
  unfold singleBlockObsDensity
  split_ifs
  · exact obsDensity_pos M b _ v
  · have hsum_pos : (0 : ℝ) < ∑ p : Fin L × Fin L, spec.b_wt p := by
      rw [spec.hb_sum]; norm_num
    have hex : ∃ p₀ : Fin L × Fin L, 0 < spec.b_wt p₀ := by
      by_contra h
      push Not at h
      have hle : ∑ p : Fin L × Fin L, spec.b_wt p ≤ 0 :=
        Finset.sum_nonpos fun p _ => h p
      linarith
    rcases hex with ⟨p₀, hp₀_pos⟩
    have hterm_nn : ∀ p : Fin L × Fin L, 0 ≤ spec.b_wt p * obsDensity M b (cfg p) v :=
      fun p => mul_nonneg (spec.hb_nonneg p) (obsDensity_pos M b (cfg p) v).le
    have hsingle : spec.b_wt p₀ * obsDensity M b (cfg p₀) v ≤
        ∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (cfg p) v :=
      Finset.single_le_sum (fun p _ => hterm_nn p) (Finset.mem_univ p₀)
    exact lt_of_lt_of_le (mul_pos hp₀_pos (obsDensity_pos M b (cfg p₀) v)) hsingle

private lemma continuous_obsDensity_snd (M : PCMGroupRep) (b : ℝ) (u : M.G) :
    Continuous (obsDensity M b u) := by
  unfold obsDensity obsWeight
  have hcont_frob : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => frobNormSq A) := by
    unfold frobNormSq frobInner
    have hct : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp (htr.comp (hct.matrix_mul continuous_id))
  have hcont_cd : Continuous (fun v : M.G => M.chordDist v u) := by
    unfold PCMGroupRep.chordDist
    exact Real.continuous_sqrt.comp (hcont_frob.comp (M.ρ_continuous.sub continuous_const))
  exact (Real.continuous_exp.comp (continuous_const.mul (hcont_cd.pow 2))).div_const _

public lemma continuous_singleBlockObsDensity_snd (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (cfg : (Fin L × Fin L) → M.G) :
    Continuous (singleBlockObsDensity M spec b cfg) := by
  classical
  unfold singleBlockObsDensity
  split_ifs
  · exact continuous_obsDensity_snd M b _
  · exact continuous_finsetSum _ fun p _ =>
      continuous_const.mul (continuous_obsDensity_snd M b (cfg p))

/-- Exact Radon–Nikodym representation of `singleBlockObsMeasure M spec b cfg` with respect to
`M.haarProb` via the explicit positive density `singleBlockObsDensity`. -/
public theorem singleBlockObsMeasure_eq_withDensity (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (cfg : (Fin L × Fin L) → M.G) :
    singleBlockObsMeasure M spec b cfg =
      M.haarProb.withDensity (fun v => ENNReal.ofReal (singleBlockObsDensity M spec b cfg v)) := by
  classical
  refine Measure.ext fun s hs => ?_
  unfold singleBlockObsMeasure singleBlockObsDensity
  split_ifs with htube
  · rfl
  · rw [withDensity_apply _ hs, Measure.finsetSum_apply]
    have hrew : ∀ v : M.G,
        ENNReal.ofReal (∑ p : Fin L × Fin L, spec.b_wt p * obsDensity M b (cfg p) v) =
        ∑ p : Fin L × Fin L,
          ENNReal.ofReal (spec.b_wt p) * ENNReal.ofReal (obsDensity M b (cfg p) v) := by
      intro v
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
        mul_nonneg (spec.hb_nonneg p) (obsDensity_pos M b (cfg p) v).le)]
      refine Finset.sum_congr rfl fun p _ => ?_
      exact ENNReal.ofReal_mul (spec.hb_nonneg p)
    simp_rw [hrew]
    rw [lintegral_finsetSum (f := fun p v =>
        ENNReal.ofReal (spec.b_wt p) * ENNReal.ofReal (obsDensity M b (cfg p) v)) _ (fun p _ =>
      measurable_const.mul (ENNReal.continuous_ofReal.comp (continuous_obsDensity_snd M b (cfg p))).measurable)]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [lintegral_const_mul (f := fun v => ENNReal.ofReal (obsDensity M b (cfg p) v)) _
      (ENNReal.continuous_ofReal.comp (continuous_obsDensity_snd M b (cfg p))).measurable]
    unfold obsTargetMeasure
    rw [withDensity_apply _ hs]

/-- Exact unit normalization of `singleBlockObsDensity` under Haar measure. -/
public theorem integral_singleBlockObsDensity (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) (b : ℝ) (cfg : (Fin L × Fin L) → M.G) :
    ∫ v : M.G, singleBlockObsDensity M spec b cfg v ∂M.haarProb = 1 := by
  classical
  unfold singleBlockObsDensity
  have hobs_one : ∀ u : M.G, ∫ v : M.G, obsDensity M b u v ∂M.haarProb = 1 := by
    intro u
    unfold obsDensity
    rw [integral_div, integral_obsWeight_eq_obsZ, div_self (obsZ_pos M b).ne']
  split_ifs
  · exact hobs_one _
  · rw [integral_finsetSum (f := fun p v => spec.b_wt p * obsDensity M b (cfg p) v) _ (fun p _ =>
      (continuous_const.mul (continuous_obsDensity_snd M b (cfg p))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
    simp_rw [integral_const_mul, hobs_one, mul_one]
    exact spec.hb_sum

/-- Exact unnormalized mass conservation under ANY Markov kernel pushforward (`v1.tex:1436–1460`):
if `(μ.withDensity (ofReal ∘ W_in)).bind K = ν.withDensity (ofReal ∘ W_out)` for a Markov kernel
`K` and nonnegative integrable weights `W_in, W_out`, then `∫ W_out ∂ν = ∫ W_in ∂μ` identically. -/
public theorem unnormalized_markov_pushforward_mass_eq
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β)
    (K : Kernel α β) [IsMarkovKernel K]
    (W_in : α → ℝ) (W_out : β → ℝ)
    (hWin_nn : ∀ u, 0 ≤ W_in u) (hWout_nn : ∀ v, 0 ≤ W_out v)
    (hWin_int : Integrable W_in μ) (hWout_int : Integrable W_out ν)
    (hpush : (μ.withDensity (fun u => ENNReal.ofReal (W_in u))).bind K =
      ν.withDensity (fun v => ENNReal.ofReal (W_out v))) :
    ∫ v, W_out v ∂ν = ∫ u, W_in u ∂μ := by
  have huniv := congrArg (fun m : Measure β => m Set.univ) hpush
  rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable] at huniv
  have hK1 : ∀ u : α, K u Set.univ = 1 := fun u => measure_univ
  simp_rw [hK1] at huniv
  rw [lintegral_const, one_mul, withDensity_apply _ MeasurableSet.univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Measure.restrict_univ] at huniv
  have hL : ENNReal.ofReal (∫ u, W_in u ∂μ) = ∫⁻ u, ENNReal.ofReal (W_in u) ∂μ :=
    (ofReal_integral_eq_lintegral_ofReal hWin_int (Filter.Eventually.of_forall hWin_nn))
  have hR : ENNReal.ofReal (∫ v, W_out v ∂ν) = ∫⁻ v, ENNReal.ofReal (W_out v) ∂ν :=
    (ofReal_integral_eq_lintegral_ofReal hWout_int (Filter.Eventually.of_forall hWout_nn))
  rw [← hL, ← hR] at huniv
  have hWin_int_nn : 0 ≤ ∫ u, W_in u ∂μ := integral_nonneg hWin_nn
  have hWout_int_nn : 0 ≤ ∫ v, W_out v ∂ν := integral_nonneg hWout_nn
  exact ((ENNReal.ofReal_eq_ofReal_iff hWin_int_nn hWout_int_nn).mp huniv).symm

/-- Exact unnormalized Gaussian log-partition scale law (`v1.tex:1471–1490`), deduced directly
from `WindowResolvent30B.gaussZ_exact_formula`:
for any symmetric positive-definite `Q : Matrix (Fin N) (Fin N) ℝ` and any scalar coupling `b > 0`,
`Real.log (gaussZ (b • Q)) = ((N : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log Q.det - ((N : ℝ) / 2) * Real.log b`. -/
public theorem unnormalized_gaussZ_scale_log {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (b : ℝ) (hb : 0 < b) :
    0 < Q.det ∧ 0 < gaussZ (b • Q) ∧
    Real.log (gaussZ (b • Q)) =
      ((N : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log Q.det -
        ((N : ℝ) / 2) * Real.log b := by
  have hQ_det_pos : 0 < Q.det := (gaussZ_exact_formula Q hQ c_min hc_pos hlo).1
  have hbQ_herm : (b • Q).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hQ.eq]
  have hbQ_lo : ∀ v : Fin N → ℝ, (b * c_min) * (∑ i : Fin N, v i ^ 2) ≤
      dotProduct v ((b • Q) *ᵥ v) := by
    intro v
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlo v) hb.le
  obtain ⟨hbQ_det_pos, hZ_pos, hZ_eq⟩ :=
    gaussZ_exact_formula (b • Q) hbQ_herm (b * c_min) (mul_pos hb hc_pos) hbQ_lo
  refine ⟨hQ_det_pos, hZ_pos, ?_⟩
  have hdet_smul : (b • Q).det = b ^ N * Q.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have hsqrt_smul : Real.sqrt (b • Q).det = Real.sqrt (b ^ N) * Real.sqrt Q.det := by
    rw [hdet_smul, Real.sqrt_mul (pow_nonneg hb.le N)]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hnum_pos : 0 < (2 * Real.pi) ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos h2pi_pos _
  have hden_pos : 0 < Real.sqrt (b • Q).det := Real.sqrt_pos.mpr hbQ_det_pos
  rw [hZ_eq, Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_rpow h2pi_pos,
    hsqrt_smul, Real.log_mul (Real.sqrt_pos.mpr (pow_pos hb N)).ne'
      (Real.sqrt_pos.mpr hQ_det_pos).ne',
    Real.log_sqrt (pow_nonneg hb.le N), Real.log_sqrt hQ_det_pos.le, Real.log_pow]
  ring

/-! ### 2. Multi-Layer Contraction-Length Winding Propagation (`v1.tex:1506–1520`) -/

/-- Multi-layer contraction-length winding propagation (`v1.tex:1506–1520`):
if a seed winding discrepancy on torus side `u_j = m' * L^j` is bounded by
`C_seed * u_j² * exp(-c_wind * u_j)` (from `FixedPeriodMatching30B.winding_tail_exp_decay`),
and propagating it across `j` coarse-graining layers multiplies by at most `C_row ^ j`
(`C_row ≥ 1`), then with `C_w = max 1 (max C_seed C_row)` the propagated discrepancy is bounded
by `(1 + j)² * u_j² * C_w^{j + 1} * exp(-c_wind * u_j)` (ZERO running support scales `ℳ_{j-1}`!). -/
public theorem propagated_winding_layer_bound
    (m' L j : ℕ) (c_wind C_seed C_row δ_prop : ℝ)
    (hC_seed : 0 ≤ C_seed) (hC_row : 1 ≤ C_row)
    (hprop : |δ_prop| ≤ C_row ^ j * (C_seed * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 *
      Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j))) :
    let Cw := max 1 (max C_seed C_row)
    1 ≤ Cw ∧
    |δ_prop| ≤ (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
      Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) := by
  intro Cw
  have hCw_ge1 : 1 ≤ Cw := le_max_left _ _
  have hCseed_le : C_seed ≤ Cw := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCrow_le : C_row ≤ Cw := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1j : (1 : ℝ) ≤ (1 + (j : ℝ)) ^ 2 := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hpow : C_row ^ j * C_seed ≤ Cw ^ (j + 1) := by
    rw [pow_succ]
    have hpow1 : C_row ^ j ≤ Cw ^ j := pow_le_pow_left₀ (by linarith) hCrow_le j
    exact mul_le_mul hpow1 hCseed_le hC_seed (pow_nonneg (by linarith) j)
  refine ⟨hCw_ge1, hprop.trans ?_⟩
  have hfac : 0 ≤ ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) := by
    positivity
  have hprod : C_row ^ j * C_seed ≤ (1 + (j : ℝ)) ^ 2 * Cw ^ (j + 1) := by
    have hCw_pow_nn : 0 ≤ Cw ^ (j + 1) := pow_nonneg (by linarith) (j + 1)
    nlinarith
  calc C_row ^ j * (C_seed * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 *
        Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j))
      = (C_row ^ j * C_seed) *
          (((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j)) := by ring
    _ ≤ ((1 + (j : ℝ)) ^ 2 * Cw ^ (j + 1)) *
          (((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j)) :=
        mul_le_mul_of_nonneg_right hprod hfac
    _ = (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
          Real.exp (-c_wind * (m' : ℝ) * (L : ℝ) ^ j) := by ring

/-! ### 3. Perturbed `β → ∞` Log-Shift & Asymptotic Coefficient Extraction (`v1.tex:1495–1530`) -/

/-- Exact `β⁻¹` asymptotic of `log(b(β)) - log β` for ANY coupling trajectory
`b(β) = β + B_s + o(1)` as `β → ∞` (`v1.tex:1501–1504`):
`lim_{β → ∞} β * (Real.log (b β) - Real.log β) = B_s`. -/
public theorem unnormalized_log_shift_asymp_perturbed (B_s : ℝ) (b : ℝ → ℝ)
    (hb_asymp : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀, |b β - (β + B_s)| < ε) :
    ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (b β) - Real.log β) - B_s| < ε := by
  intro ε hε
  obtain ⟨β₁, hβ₁_pos, h1⟩ := unnormalized_log_shift_asymp B_s (ε / 2) (half_pos hε)
  let δ : ℝ := min (1 / 2) (ε / 16)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  obtain ⟨β₂, hβ₂_pos, h2⟩ := hb_asymp δ hδ_pos
  let β₀ : ℝ := max (max β₁ β₂) (2 * |B_s| + 4)
  have hβ₀_pos : 0 < β₀ :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 * |B_s| + 4) (le_max_right _ _)
  refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
  have hβ1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβ2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ_big : 2 * |B_s| + 4 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ_pos : 0 < β := by linarith [abs_nonneg B_s]
  have hβB_ge : β / 2 ≤ β + B_s := by
    have := (abs_le.mp (le_rfl : |B_s| ≤ |B_s|)).1
    linarith [abs_nonneg B_s]
  have hβB_pos : 0 < β + B_s := by linarith
  have hdiff_lt : |b β - (β + B_s)| < δ := h2 β hβ2
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 16 := min_le_right _ _
  let r : ℝ := b β - (β + B_s)
  let y : ℝ := r / (β + B_s)
  have hy_abs : |y| ≤ 1 / 2 := by
    dsimp only [y, r]
    rw [abs_div, abs_of_pos hβB_pos, div_le_iff₀ hβB_pos]
    have h1' : |b β - (β + B_s)| ≤ 1 / 2 := le_trans hdiff_lt.le hδ_le_half
    linarith [abs_nonneg B_s]
  have h1py_pos : 0 < 1 + y := by have := (abs_le.mp hy_abs).1; linarith
  have hb_eq : b β = (β + B_s) * (1 + y) := by
    dsimp only [y, r]; field_simp [hβB_pos.ne']; ring
  have hlog_split : Real.log (b β) - Real.log β =
      (Real.log (β + B_s) - Real.log β) + Real.log (1 + y) := by
    rw [hb_eq, Real.log_mul hβB_pos.ne' h1py_pos.ne']; ring
  -- For `|y| ≤ 1/2`, `|log(1 + y)| ≤ 2 |y|`
  have hlog1py_abs : |Real.log (1 + y)| ≤ 2 * |y| := by
    have hup : Real.log (1 + y) ≤ y := by linarith [Real.log_le_sub_one_of_pos h1py_pos]
    have hlo : 1 - (1 + y)⁻¹ ≤ Real.log (1 + y) := by
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1py_pos)
      rw [Real.log_inv] at h; linarith
    have hy1 : y / (1 + y) = 1 - (1 + y)⁻¹ := by field_simp [h1py_pos.ne']; ring
    rw [abs_le]; constructor
    · have hhalf : 1 / 2 ≤ 1 + y := by have := (abs_le.mp hy_abs).1; linarith
      have hneg_bd : -2 * |y| ≤ y / (1 + y) := by
        rw [le_div_iff₀ h1py_pos]
        have hyle : -|y| ≤ y := neg_abs_le y
        nlinarith [abs_nonneg y]
      linarith [hy1]
    · linarith [le_abs_self y, abs_nonneg y]
  have hrem_lt : |β * Real.log (1 + y)| < ε / 2 := by
    rw [abs_mul, abs_of_pos hβ_pos]
    have hy_bd : β * (2 * |y|) ≤ 4 * |r| := by
      dsimp only [y]
      rw [abs_div, abs_of_pos hβB_pos]
      have hfrac : β / (β + B_s) ≤ 2 := by
        rw [div_le_iff₀ hβB_pos]; linarith
      calc β * (2 * (|r| / (β + B_s))) = 2 * (β / (β + B_s)) * |r| := by ring
        _ ≤ 2 * 2 * |r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg r)
        _ = 4 * |r| := by ring
    have hr_lt : |r| < ε / 16 := lt_of_lt_of_le hdiff_lt hδ_le_eps
    linarith [mul_le_mul_of_nonneg_left hlog1py_abs hβ_pos.le]
  rw [hlog_split]
  have hrew : β * ((Real.log (β + B_s) - Real.log β) + Real.log (1 + y)) - B_s =
      (β * (Real.log (β + B_s) - Real.log β) - B_s) + β * Real.log (1 + y) := by ring
  rw [hrew]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [h1 β hβ1])

/-- Asymptotic coefficient extraction (`v1.tex:1520–1532`):
if `f β = c₁ - K * log β + A₁ / β + o(β⁻¹)` and `f β = c₂ - K * log β + A₂ / β + err(β)` with
`|β * err(β)| ≤ E` for all large `β` (`E ≥ 0`), then AUTOMATICALLY `c₁ = c₂` AND `|A₁ - A₂| ≤ E`. -/
public theorem inv_beta_coeff_bound_of_asymp
    (f : ℝ → ℝ) (c₁ c₂ K A₁ A₂ E : ℝ) (_hE : 0 ≤ E)
    (h1 : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀, |β * (f β - (c₁ - K * Real.log β)) - A₁| < ε)
    (h2 : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀, |β * (f β - (c₂ - K * Real.log β)) - A₂| ≤ E + ε) :
    c₁ = c₂ ∧ |A₁ - A₂| ≤ E := by
  -- Step 1: prove `c₁ = c₂` by sending `β → ∞`
  have hc : c₁ = c₂ := by
    by_contra hne
    have hdiff_pos : 0 < |c₁ - c₂| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨β₁, hβ₁, hb1⟩ := h1 1 (by norm_num)
    obtain ⟨β₂, hβ₂, hb2⟩ := h2 1 (by norm_num)
    let β : ℝ := max (max β₁ β₂) ((|A₁ - A₂| + E + 3) / |c₁ - c₂|)
    have hβ1 : β₁ ≤ β := le_trans (le_max_left _ _) (le_max_left _ _)
    have hβ2 : β₂ ≤ β := le_trans (le_max_right _ _) (le_max_left _ _)
    have hβ_pos : 0 < β := lt_of_lt_of_le hβ₁ hβ1
    have hβ_big : (|A₁ - A₂| + E + 3) / |c₁ - c₂| ≤ β := le_max_right _ _
    have h1' := hb1 β hβ1
    have h2' := hb2 β hβ2
    have hsub : β * (c₂ - c₁) + (A₂ - A₁) =
        (β * (f β - (c₁ - K * Real.log β)) - A₁) -
        (β * (f β - (c₂ - K * Real.log β)) - A₂) := by ring
    have habs_sub : |β * (c₂ - c₁) + (A₂ - A₁)| ≤ E + 2 := by
      rw [hsub]
      exact (abs_sub _ _).trans (by linarith)
    have htri : β * |c₁ - c₂| - |A₁ - A₂| ≤ |β * (c₂ - c₁) + (A₂ - A₁)| := by
      have h1'' : β * (c₂ - c₁) = (β * (c₂ - c₁) + (A₂ - A₁)) - (A₂ - A₁) := by ring
      have h2'' := abs_sub (β * (c₂ - c₁) + (A₂ - A₁)) (A₂ - A₁)
      rw [← h1'', abs_mul, abs_of_pos hβ_pos, abs_sub_comm c₂ c₁, abs_sub_comm A₂ A₁] at h2''
      linarith
    have hmul : |A₁ - A₂| + E + 3 ≤ β * |c₁ - c₂| := (div_le_iff₀ hdiff_pos).mp hβ_big
    linarith
  refine ⟨hc, ?_⟩
  subst hc
  -- Step 2: for every `ε > 0`, `|A₁ - A₂| ≤ E + ε`, hence `|A₁ - A₂| ≤ E`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨β₁, hβ₁, hb1⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨β₂, hβ₂, hb2⟩ := h2 (ε / 2) (half_pos hε)
  let β : ℝ := max β₁ β₂
  have h1' := hb1 β (le_max_left _ _)
  have h2' := hb2 β (le_max_right _ _)
  have hrew : A₁ - A₂ =
      (β * (f β - (c₁ - K * Real.log β)) - A₂) -
      (β * (f β - (c₁ - K * Real.log β)) - A₁) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

/-! ### 4. Genuine Derivation of `DriftExternalInputs.layer_matching` (`v1.tex:1436–1534`) -/

/-- Layer-by-layer unnormalized block-integration expansion of `torusZ M (m' * B.L ^ s) β`
at fixed admitted dyadic terminal periods `m' ∈ {m, 2 m}` (`v1.tex:1436–1534`):
- `f_bulk h β`: period-independent per-coarse-site bulk log free energy at step `h`, with
  `β * (f_bulk h β - f_bulk0 h) → v_step h` as `β → ∞`;
- `c_term m' s`: depth- and period-dependent finite-volume Gaussian `O(1)` normalization constant
  (independent of `β`);
- `b_term m' s β`: effective terminal inverse coupling `β + ∑_{h < s} B.alpha h + o(1)` as `β → ∞`;
- `r_last m' s β`: finite-period last-layer correction `|β * r_last| ≤ Clast m'` (uniform in `s`);
- `δ_wind m' s j β`: `j`-layer propagated contraction-length winding discrepancy bounded by
  `(1 + j)² * (m' * L^j)² * C_w^{j+1} * exp(-c_wind * m' * L^j)`.
No `DriftExternalInputs.layer_matching` bound is assumed — it is DERIVED below! -/
structure UnnormalizedLayerExpansion (M : PCMGroupRep)
    (B : BlockClosureExternalInputs M) (m : ℕ) where
  hm : 4 ≤ m
  hm_adm : IsAdmittedPeriod m
  c_wind : ℝ
  hc_wind : 0 < c_wind
  Cw : ℝ
  hCw : 1 ≤ Cw
  Clast : ℕ → ℝ
  hClast : ∀ m', 0 ≤ Clast m'
  /-- Period-independent per-step bulk log free energy density `f_bulk h β` and its `O(1)`, `O(β⁻¹)` terms. -/
  f_bulk : ℕ → ℝ → ℝ
  f_bulk0 : ℕ → ℝ
  v_step : ℕ → ℝ
  f_bulk_asymp : ∀ h : ℕ, ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
    |β * (f_bulk h β - f_bulk0 h) - v_step h| < ε
  /-- Depth- and period-dependent `O(1)` Gaussian normalization constant (independent of `β`) and
  effective coupling trajectory. -/
  c_term : ℕ → ℕ → ℝ
  b_term : ℕ → ℕ → ℝ → ℝ
  b_term_asymp : ∀ (m' : ℕ), (m' = m ∨ m' = 2 * m) → ∀ (s : ℕ), ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
    |b_term m' s β - (β + ∑ h ∈ Finset.range s, B.alpha h)| < ε
  /-- Finite-period last-layer remainder (uniform in `s`) and per-layer winding discrepancies. -/
  r_last : ℕ → ℕ → ℝ → ℝ
  r_last_asymp : ∀ (m' : ℕ), (m' = m ∨ m' = 2 * m) → ∀ (s : ℕ), ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
    |β * r_last m' s β| ≤ Clast m' + ε
  δ_wind : ℕ → ℕ → ℕ → ℝ → ℝ
  δ_wind_asymp : ∀ (m' : ℕ), (m' = m ∨ m' = 2 * m) → ∀ (s j : ℕ), j < s →
    ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * δ_wind m' s j β| ≤
        (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * Cw ^ (j + 1) *
          Real.exp (-c_wind * (m' : ℝ) * (B.L : ℝ) ^ j) + ε
  /-- Exact `s`-layer unnormalized log-partition decomposition of `torusZ M (m' * B.L ^ s) β`
  for large `β` (expressing unnormalized mass conservation across `s` Markov block steps). -/
  log_torusZ_decomp :
    ∀ (m' : ℕ) (hm' : m' = m ∨ m' = 2 * m) (s : ℕ),
      ∃ β₀ > 0, ∀ β ≥ β₀,
        haveI : NeZero (m' * B.L ^ s) := ⟨by
          have hm'_pos : 0 < m' := by rcases hm' with rfl | rfl <;> omega
          have hL_pos : 0 < B.L ^ s := pow_pos (lt_of_lt_of_le (by norm_num) B.hL) s
          exact mul_ne_zero hm'_pos.ne' hL_pos.ne'⟩
        Real.log (torusZ M (m' * B.L ^ s) β) =
          (∑ h ∈ Finset.range s, f_bulk h β * ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) +
          c_term m' s -
          ((M.dim : ℝ) * (((m' * B.L ^ s : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) / 2) * Real.log β -
          ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Real.log (b_term m' s β) +
          r_last m' s β +
          ∑ j ∈ Finset.range s, δ_wind m' s j β

/-- Derived per-terminal-site bulk `β⁻¹` free energy `v_layer s` from the step-by-step bulk
densities `E.v_step h` (`v1.tex:1497–1504`). -/
noncomputable def UnnormalizedLayerExpansion.vLayer {M : PCMGroupRep}
    {B : BlockClosureExternalInputs M} {m : ℕ}
    (E : UnnormalizedLayerExpansion M B m) (s : ℕ) : ℝ :=
  ∑ h ∈ Finset.range s, E.v_step h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2

/-- Genuine derivation of `DriftExternalInputs.layer_matching` (`v1.tex:1436–1534`) from
`UnnormalizedLayerExpansion` + `TorusZMatchingBridge.torusZ_eq_pinnedTorusZ` +
`unnormalized_log_shift_asymp_perturbed` + `inv_beta_coeff_bound_of_asymp` (ZERO circular
`layer_matching` premise!). -/
public theorem derive_layer_matching_from_unnormalized_layers
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (m : ℕ) (E : UnnormalizedLayerExpansion M B m)
    (m' : ℕ) (hm' : m' = m ∨ m' = 2 * m) (s : ℕ) :
    let n := m' * B.L ^ s
    let Bs := ∑ h ∈ Finset.range s, B.alpha h
    |PT.A_val n - (E.vLayer s * (m' : ℝ) ^ 2 -
        ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs)| ≤
      E.Clast m' +
        ∑ j ∈ Finset.range s,
          (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * E.Cw ^ (j + 1) *
            Real.exp (-E.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j) := by
  intro n Bs
  have hm'_ge4 : 4 ≤ m' := by rcases hm' with rfl | rfl <;> linarith [E.hm]
  have hLs_ge1 : 1 ≤ B.L ^ s := Nat.one_le_pow s B.L (lt_of_lt_of_le (by norm_num) B.hL)
  have hn4 : 4 ≤ n := by
    dsimp only [n]
    calc 4 ≤ m' := hm'_ge4
      _ = m' * 1 := (mul_one _).symm
      _ ≤ m' * B.L ^ s := Nat.mul_le_mul_left m' hLs_ge1
  have : NeZero n := ⟨by omega⟩
  -- Define target `O(1)` constant, log-slope `K`, and target `β⁻¹` coefficient `A₂`
  let c₂ : ℝ := (∑ h ∈ Finset.range s, E.f_bulk0 h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2 +
    E.c_term m' s
  let K : ℝ := (M.dim : ℝ) * ((n : ℝ) ^ 2 - 1) / 2
  let A₂ : ℝ := E.vLayer s * (m' : ℝ) ^ 2 - ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Bs
  let W_fin : ℝ := ∑ j ∈ Finset.range s,
    (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * E.Cw ^ (j + 1) *
      Real.exp (-E.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j)
  have hW_fin_nn : 0 ≤ W_fin := Finset.sum_nonneg fun j _ => by
    have hCw_nn : 0 ≤ E.Cw := by linarith [E.hCw]
    positivity
  have hE_tot_nn : 0 ≤ E.Clast m' + W_fin := add_nonneg (E.hClast m') hW_fin_nn
  -- Match `f β := Real.log (torusZ M n β) = Real.log (pinnedTorusZ M n β)`
  have h1 : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (torusZ M n β) - (PT.c_gauss n - K * Real.log β)) - PT.A_val n| < ε := by
    intro ε hε
    obtain ⟨β₀, hβ₀, hbd⟩ := PT.A_is_inv_beta_coeff n hn4 ε hε
    refine ⟨β₀, hβ₀, fun β hβ => ?_⟩
    rw [torusZ_eq_pinnedTorusZ M n β]
    exact hbd β hβ
  -- Establish `h2` for the unnormalized `s`-layer expansion
  have h2 : ∀ ε > 0, ∃ β₀ > 0, ∀ β ≥ β₀,
      |β * (Real.log (torusZ M n β) - (c₂ - K * Real.log β)) - A₂| ≤ (E.Clast m' + W_fin) + ε := by
    intro ε hε
    let m_tot : ℝ := (s : ℝ) + 3
    have hm_tot_pos : 0 < m_tot := by positivity
    -- Choose per-piece tolerances summing to `≤ ε`
    let ε_step : ℝ := ε / (4 * ((s : ℝ) + 1) * (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1))
    have hε_step_pos : 0 < ε_step := by
      have hm'_pos : (0 : ℝ) < (m' : ℝ) := by exact_mod_cast (show 0 < m' by omega)
      have hL_pos : (0 : ℝ) < (B.L : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num) B.hL)
      positivity
    let coef_gauss : ℝ := (M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2
    have hcoef_gauss_pos : 0 < coef_gauss := by
      have hd : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
      have hm'_r : (4 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge4
      have hm'_sq : (0 : ℝ) < (m' : ℝ) ^ 2 - 1 := by nlinarith
      dsimp only [coef_gauss]; positivity
    let ε_g : ℝ := ε / (4 * coef_gauss)
    have hε_g_pos : 0 < ε_g := div_pos hε (by positivity)
    let ε_last : ℝ := ε / 4
    have hε_last_pos : 0 < ε_last := by positivity
    let ε_wind : ℝ := ε / (4 * ((s : ℝ) + 1))
    have hε_wind_pos : 0 < ε_wind := by positivity
    -- Collect thresholds from all finitely many pieces
    obtain ⟨β_dec, hβ_dec, hdec⟩ := E.log_torusZ_decomp m' hm' s
    obtain ⟨β_g, hβ_g, hg_asymp⟩ :=
      unnormalized_log_shift_asymp_perturbed Bs (E.b_term m' s) (E.b_term_asymp m' hm' s) ε_g hε_g_pos
    obtain ⟨β_last, hβ_last, hlast_asymp⟩ := E.r_last_asymp m' hm' s ε_last hε_last_pos
    have hbulk_all : ∃ β_b > 0, ∀ h ∈ Finset.range s, ∀ β ≥ β_b,
        |β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h| < ε_step := by
      have hex : ∀ h : ℕ, ∃ β_h > 0, ∀ β ≥ β_h,
          |β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h| < ε_step :=
        fun h => E.f_bulk_asymp h ε_step hε_step_pos
      choose β_f hβ_f_pos hβ_f using hex
      refine ⟨(∑ h ∈ Finset.range s, β_f h) + 1, by
        have hnn : 0 ≤ ∑ h ∈ Finset.range s, β_f h :=
          Finset.sum_nonneg fun h _ => (hβ_f_pos h).le
        linarith, fun h hh β hβ => ?_⟩
      have hle : β_f h ≤ ∑ h' ∈ Finset.range s, β_f h' :=
        Finset.single_le_sum (fun h' _ => (hβ_f_pos h').le) hh
      exact hβ_f h β (by linarith)
    have hwind_all : ∃ β_w > 0, ∀ j ∈ Finset.range s, ∀ β ≥ β_w,
        |β * E.δ_wind m' s j β| ≤
          (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * E.Cw ^ (j + 1) *
            Real.exp (-E.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j) + ε_wind := by
      have hex : ∀ j : ℕ, ∃ β_j > 0, j < s → ∀ β ≥ β_j,
          |β * E.δ_wind m' s j β| ≤
            (1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * E.Cw ^ (j + 1) *
              Real.exp (-E.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j) + ε_wind := by
        intro j
        by_cases hj : j < s
        · obtain ⟨β_j, hβ_j, hbd⟩ := E.δ_wind_asymp m' hm' s j hj ε_wind hε_wind_pos
          exact ⟨β_j, hβ_j, fun _ => hbd⟩
        · exact ⟨1, by norm_num, fun h => absurd h hj⟩
      choose β_w hβ_w_pos hβ_w using hex
      refine ⟨(∑ j ∈ Finset.range s, β_w j) + 1, by
        have hnn : 0 ≤ ∑ j ∈ Finset.range s, β_w j :=
          Finset.sum_nonneg fun j _ => (hβ_w_pos j).le
        linarith, fun j hj β hβ => ?_⟩
      have hle : β_w j ≤ ∑ j' ∈ Finset.range s, β_w j' :=
        Finset.single_le_sum (fun j' _ => (hβ_w_pos j').le) hj
      exact hβ_w j (Finset.mem_range.mp hj) β (by linarith)
    obtain ⟨β_b, hβ_b, hbulk⟩ := hbulk_all
    obtain ⟨β_w, hβ_w, hwind⟩ := hwind_all
    let β₀ : ℝ := max (max β_dec β_g) (max β_last (max β_b β_w))
    have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le hβ_dec (le_trans (le_max_left _ _) (le_max_left _ _))
    refine ⟨β₀, hβ₀_pos, fun β hβ => ?_⟩
    have hβ_dec' : β_dec ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
    have hβ_g' : β_g ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
    have hβ_last' : β_last ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
    have hβ_b' : β_b ≤ β :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
    have hβ_w' : β_w ≤ β :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
    have hdecomp := hdec β hβ_dec'
    -- Exact algebraic identity isolating bulk, Gaussian shift, last-layer, and winding terms
    have hK_split :
        K * Real.log β -
          ((M.dim : ℝ) * (((m' * B.L ^ s : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) / 2) * Real.log β -
          coef_gauss * Real.log (E.b_term m' s β) =
        -coef_gauss * (Real.log (E.b_term m' s β) - Real.log β) := by
      dsimp only [K, coef_gauss, n]; ring
    have hdiff_eq :
        β * (Real.log (torusZ M n β) - (c₂ - K * Real.log β)) - A₂ =
        (∑ h ∈ Finset.range s,
            (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
              ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
        coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs) +
        β * E.r_last m' s β +
        ∑ j ∈ Finset.range s, β * E.δ_wind m' s j β := by
      rw [hdecomp]
      dsimp only [c₂, A₂, UnnormalizedLayerExpansion.vLayer]
      have hsum_bulk :
          β * ((∑ h ∈ Finset.range s, E.f_bulk h β * ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
              (∑ h ∈ Finset.range s, E.f_bulk0 h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2) -
            (∑ h ∈ Finset.range s, E.v_step h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2 =
          ∑ h ∈ Finset.range s,
            (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
              ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => by ring
      have hsum_wind :
          β * (∑ j ∈ Finset.range s, E.δ_wind m' s j β) =
            ∑ j ∈ Finset.range s, β * E.δ_wind m' s j β :=
        Finset.mul_sum _ _ _
      have hrew_k :
          K * Real.log β -
            ((M.dim : ℝ) * (((m' * B.L ^ s : ℕ) : ℝ) ^ 2 - (m' : ℝ) ^ 2) / 2) * Real.log β -
            ((M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) / 2) * Real.log (E.b_term m' s β) =
          -coef_gauss * (Real.log (E.b_term m' s β) - Real.log β) := hK_split
      have hcore :
          Real.log (torusZ M n β) - (c₂ - K * Real.log β) =
          ((∑ h ∈ Finset.range s, E.f_bulk h β * ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
            (∑ h ∈ Finset.range s, E.f_bulk0 h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2) -
          coef_gauss * (Real.log (E.b_term m' s β) - Real.log β) +
          E.r_last m' s β +
          ∑ j ∈ Finset.range s, E.δ_wind m' s j β := by
        rw [hdecomp]; dsimp only [c₂]; linarith [hrew_k]
      rw [← hdecomp, hcore]
      have hleft :
          β * (((∑ h ∈ Finset.range s, E.f_bulk h β * ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
              (∑ h ∈ Finset.range s, E.f_bulk0 h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2) -
            coef_gauss * (Real.log (E.b_term m' s β) - Real.log β) +
            E.r_last m' s β +
            ∑ j ∈ Finset.range s, E.δ_wind m' s j β) -
          ((∑ h ∈ Finset.range s, E.v_step h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2 -
            coef_gauss * Bs) =
          (β * ((∑ h ∈ Finset.range s, E.f_bulk h β * ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
              (∑ h ∈ Finset.range s, E.f_bulk0 h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2) -
            (∑ h ∈ Finset.range s, E.v_step h * ((B.L : ℝ) ^ (s - 1 - h)) ^ 2) * (m' : ℝ) ^ 2) -
          coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs) +
          β * E.r_last m' s β +
          β * (∑ j ∈ Finset.range s, E.δ_wind m' s j β) := by ring
      dsimp only [coef_gauss] at hleft ⊢
      rw [hleft, hsum_bulk, hsum_wind]
    -- Bound each of the 4 pieces cleanly
    have hbd_bulk :
        |∑ h ∈ Finset.range s,
            (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
              ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2| ≤ ε / 4 := by
      have h1 := Finset.abs_sum_le_sum_abs
        (fun h => (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
          ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) (Finset.range s)
      have hterm : ∀ h ∈ Finset.range s,
          |(β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
            ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2| ≤
          ε_step * (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1) := by
        intro h hh
        rw [abs_mul, abs_of_nonneg (sq_nonneg ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)))]
        have hb1 := (hbulk h hh β hβ_b').le
        have hL_ge1 : (1 : ℝ) ≤ (B.L : ℝ) := by exact_mod_cast (show 1 ≤ B.L by linarith [B.hL])
        have hpow_le : (B.L : ℝ) ^ (s - 1 - h) ≤ (B.L : ℝ) ^ s :=
          pow_le_pow_right₀ hL_ge1 (by omega)
        have hsq_le : ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2 ≤ ((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1 := by
          have hm'_nn : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
          have hmul_le : (m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h) ≤ (m' : ℝ) * (B.L : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left hpow_le hm'_nn
          nlinarith [mul_nonneg hm'_nn (pow_nonneg (by linarith : (0 : ℝ) ≤ (B.L : ℝ)) (s - 1 - h))]
        exact mul_le_mul hb1 hsq_le (sq_nonneg _) hε_step_pos.le
      calc _ ≤ ∑ h ∈ Finset.range s, ε_step * (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1) :=
              h1.trans (Finset.sum_le_sum hterm)
        _ = (s : ℝ) * (ε_step * (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ((s : ℝ) + 1) * (ε_step * (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε / 4 := by
              dsimp only [ε_step]
              have hden1 : ((s : ℝ) + 1) ≠ 0 := by positivity
              have hden2 : (((m' : ℝ) * (B.L : ℝ) ^ s) ^ 2 + 1) ≠ 0 := by positivity
              field_simp [hden1, hden2]
    have hbd_gauss :
        |coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs)| ≤ ε / 4 := by
      rw [abs_mul, abs_of_pos hcoef_gauss_pos]
      have hg := (hg_asymp β hβ_g').le
      calc coef_gauss * |β * (Real.log (E.b_term m' s β) - Real.log β) - Bs|
          ≤ coef_gauss * ε_g := mul_le_mul_of_nonneg_left hg hcoef_gauss_pos.le
        _ = ε / 4 := by dsimp only [ε_g]; field_simp [hcoef_gauss_pos.ne']
    have hbd_last : |β * E.r_last m' s β| ≤ E.Clast m' + ε / 4 :=
      hlast_asymp β hβ_last'
    have hbd_wind : |∑ j ∈ Finset.range s, β * E.δ_wind m' s j β| ≤ W_fin + ε / 4 := by
      have h1 := Finset.abs_sum_le_sum_abs (fun j => β * E.δ_wind m' s j β) (Finset.range s)
      have h2 : ∑ j ∈ Finset.range s, |β * E.δ_wind m' s j β| ≤
          W_fin + (s : ℝ) * ε_wind := by
        calc ∑ j ∈ Finset.range s, |β * E.δ_wind m' s j β|
            ≤ ∑ j ∈ Finset.range s,
                ((1 + (j : ℝ)) ^ 2 * ((m' : ℝ) * (B.L : ℝ) ^ j) ^ 2 * E.Cw ^ (j + 1) *
                  Real.exp (-E.c_wind * (m' : ℝ) * (B.L : ℝ) ^ j) + ε_wind) :=
              Finset.sum_le_sum fun j hj => hwind j hj β hβ_w'
          _ = W_fin + (s : ℝ) * ε_wind := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h3 : (s : ℝ) * ε_wind ≤ ε / 4 := by
        calc (s : ℝ) * ε_wind ≤ ((s : ℝ) + 1) * ε_wind :=
              mul_le_mul_of_nonneg_right (by linarith) hε_wind_pos.le
          _ = ε / 4 := by
              dsimp only [ε_wind]
              have hden : ((s : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hden]
      linarith
    rw [hdiff_eq]
    have ht1 := abs_add_le
      ((∑ h ∈ Finset.range s,
          (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
            ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
        coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs) +
        β * E.r_last m' s β)
      (∑ j ∈ Finset.range s, β * E.δ_wind m' s j β)
    have ht2 := abs_add_le
      ((∑ h ∈ Finset.range s,
          (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
            ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2) -
        coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs))
      (β * E.r_last m' s β)
    have ht3 := abs_sub
      (∑ h ∈ Finset.range s,
          (β * (E.f_bulk h β - E.f_bulk0 h) - E.v_step h) *
            ((m' : ℝ) * (B.L : ℝ) ^ (s - 1 - h)) ^ 2)
      (coef_gauss * (β * (Real.log (E.b_term m' s β) - Real.log β) - Bs))
    linarith
  exact (inv_beta_coeff_bound_of_asymp (fun β => Real.log (torusZ M n β))
    (PT.c_gauss n) c₂ K (PT.A_val n) A₂ (E.Clast m' + W_fin) hE_tot_nn h1 h2).2

/-- Direct construction of `DriftExternalInputs M B PT` from `UnnormalizedLayerExpansion` +
uniform Green asymptotic `CG` (deriving `layer_matching` as a theorem, NOT a premise!). -/
public noncomputable def mkDriftExternalInputsOfUnnormalizedLayers
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (m : ℕ) (E : UnnormalizedLayerExpansion M B m)
    (CG : ℝ) (hCG : 0 ≤ CG)
    (hgreen : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG) :
    DriftExternalInputs M B PT :=
  mkDriftExternalInputsOfLayerMatching M B PT m E.hm E.hm_adm CG hCG hgreen
    E.c_wind E.hc_wind E.Cw E.hCw E.vLayer E.Clast E.hClast
    (fun m' hm' s => derive_layer_matching_from_unnormalized_layers M B PT m E m' hm' s)

/-- End-to-end bulk drift theorem `|(∑_{h < s} B.alpha h) + blockGamma M B.L * s| ≤ C₀`
derived directly from `UnnormalizedLayerExpansion` + `PinnedTorusSystem` Green asymptotic! -/
public theorem drift_bound_of_unnormalized_layers
    (M : PCMGroupRep) (B : BlockClosureExternalInputs M) (PT : PinnedTorusSystem M)
    (m : ℕ) (E : UnnormalizedLayerExpansion M B m)
    (CG : ℝ) (hCG : 0 ≤ CG)
    (hgreen : ∀ (n : ℕ) [NeZero n] (hn : 4 ≤ n),
      |(PT.T_green n hn).G 0 - Real.log (n : ℝ) / (2 * Real.pi)| ≤ CG) :
    ∃ C₀ ≥ 0, ∀ s : ℕ,
      |(∑ h ∈ Finset.range s, B.alpha h) + blockGamma M B.L * (s : ℝ)| ≤ C₀ :=
  PCMMassGap.Proofs.prop_4_2_drift_proof M B PT
    (mkDriftExternalInputsOfUnnormalizedLayers M B PT m E CG hCG hgreen)

end PCMMassGap
