-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.ScreeningAnalysisV8

/-!
# Section 2.1 Concrete Joint Ring-Plus-Gaussian Measure, Measurable Matrix Square Root & `[Liu, (6.6)]`

Proves directly in Lean, with ZERO external assumptions, the exact concrete construction of the
joint ring-plus-Gaussian probability space (`v1.tex §2.1`, `[Liu, (6.5)–(6.6)]`):
1. **`ringProbMeasure M C`**: exact concrete probability measure on coarse-ring spins
   `{x // x ∈ ringSites R L} → M.G` with density `(pinnedCellZ M C)⁻¹ * ringWeight M C`, satisfying
   `IsProbabilityMeasure (ringProbMeasure M C)` and `∫ g ∂(ringProbMeasure M C) = ringExpect M C g`.
2. **`cellGaussianMeasure M L`**: concrete product of `L² · 2 · M.dim` independent standard
   real Gaussians `gaussianReal 0 1`, with exact mean `0`, variance `1`, orthogonality, and
   linear Parseval identity `∫ (∑ i, a i * n i)² = ∑ i, (a i)²`.
3. **`jointCellMeasure M C := (ringProbMeasure M C).prod (cellGaussianMeasure M L)`**:
   concrete joint probability measure (`IsProbabilityMeasure`).
4. **`symmPosDefSqrt`**: canonical **continuous, measurable, orthogonally equivariant** positive
   symmetric square root `C ≥ I` of any symmetric matrix `M` with `I ≤ M ≤ M_hi • I`, constructed
   as the explicit uniform limit of the monotone polynomial sequence
   `P₀ = 0`, `P_{k+1}(X) = (1/2) (X + P_k(X)²)` (no non-measurable choice!).
5. **`cellHessianMat_quad_eq` (`ConcreteJointScore.lean`) & `pinnedCellHessian_eq_v_sub_var_joint` (`[Liu, (6.6)]` / `eq:totalvar`)**:
   proves that on the concrete joint measure `jointCellMeasure M C`,
   `pinnedCellHessian M C (A₁·T) (A₂·T) = (h + 1) * ‖A‖² - Var_{joint}(J(A))`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Concrete Coarse-Ring Probability Measure `ringProbMeasure` -/

/-- Positivity of `ringWeight M C ω_ring = ∏_c Z_c(ω_ring)`. -/
public lemma ringWeight_pos (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    0 < ringWeight M C ω_ring := by
  unfold ringWeight
  exact Finset.prod_pos fun c _ => pinnedCellZ_pos M (restrictSubcell C ω_ring c)

/-- Normalized Radon–Nikodym density `(Z_{RL})⁻¹ * ringWeight` for the coarse-ring marginal. -/
noncomputable def ringDensity (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) : ℝ≥0∞ :=
  ENNReal.ofReal ((pinnedCellZ M C)⁻¹ * ringWeight M C ω_ring)

/-- Concrete coarse-ring probability measure `P_ring` on `{x // x ∈ ringSites R L} → M.G`. -/
noncomputable def ringProbMeasure (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) :
    Measure ({x // x ∈ ringSites R L} → M.G) :=
  (M.productHaar {x // x ∈ ringSites R L}).withDensity (ringDensity M C)

/-- `ringProbMeasure M C` is a probability measure whenever `1 ≤ R` and `1 ≤ L`. -/
public theorem ringProbMeasure_isProb (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L) (C : PinnedCellData M β (R * L)) :
    IsProbabilityMeasure (ringProbMeasure M C) := by
  constructor
  unfold ringProbMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hbm := ringWeight_bm M C
  obtain ⟨C_W, hC_W⟩ := hbm.2
  have hZpos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  have hint : Integrable (fun ω_ring => (pinnedCellZ M C)⁻¹ * ringWeight M C ω_ring)
      (M.productHaar {x // x ∈ ringSites R L}) := by
    refine Integrable.of_bound (hbm.1.const_mul _) ((pinnedCellZ M C)⁻¹ * max 0 C_W)
      (Filter.Eventually.of_forall fun ω_ring => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hZpos)]
    exact mul_le_mul_of_nonneg_left (le_trans (hC_W ω_ring) (le_max_right _ _)) (by positivity)
  have hnonneg : 0 ≤ᵐ[M.productHaar {x // x ∈ ringSites R L}]
      (fun ω_ring => (pinnedCellZ M C)⁻¹ * ringWeight M C ω_ring) :=
    Filter.Eventually.of_forall fun ω_ring => mul_nonneg (inv_nonneg.mpr hZpos.le) (ringWeight_pos M C ω_ring).le
  unfold ringDensity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul,
    ← pinnedCellZ_eq_integral_ringWeight M hR hL C, inv_mul_cancel₀ hZpos.ne', ENNReal.ofReal_one]

/-- Integration against `ringProbMeasure M C` equals `ringExpect M C` for every bounded
`AEStronglyMeasurable` observable `g`. -/
public theorem integral_ringProbMeasure_eq_ringExpect (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (g : ({x // x ∈ ringSites R L} → M.G) → ℝ) :
    (∫ ω_ring, g ω_ring ∂(ringProbMeasure M C)) = ringExpect M C g := by
  have hbm := ringWeight_bm M C
  have hZpos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  have hmeas_d : AEMeasurable (ringDensity M C) (M.productHaar {x // x ∈ ringSites R L}) :=
    (hbm.1.const_mul (pinnedCellZ M C)⁻¹).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ ω_ring ∂(M.productHaar {x // x ∈ ringSites R L}), ringDensity M C ω_ring < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  unfold ringProbMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_d hlt]
  unfold ringExpect
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω_ring => ?_)
  dsimp only
  unfold ringDensity
  rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hZpos.le) (ringWeight_pos M C ω_ring).le)]
  ring

/-! ### 2. Concrete Independent Standard Gaussian Noise `cellGaussianMeasure` -/

/-- Index type for the `L² · 2 · M.dim` independent standard Gaussian coordinates `(c, (μ, a))`. -/
abbrev CellNoiseIdx (M : PCMGroupRep) (L : ℕ) := (Fin L × Fin L) × (Fin 2 × Fin M.dim)

/-- Concrete product of independent `N(0, 1)` standard real Gaussians across all cells and
`2 · M.dim` tangent-spatial coordinates. -/
noncomputable def cellGaussianMeasure (M : PCMGroupRep) (L : ℕ) :
    Measure (CellNoiseIdx M L → ℝ) :=
  Measure.pi (fun _ : CellNoiseIdx M L => gaussianReal 0 1)

instance cellGaussianMeasure_isProb (M : PCMGroupRep) (L : ℕ) :
    IsProbabilityMeasure (cellGaussianMeasure M L) := by
  unfold cellGaussianMeasure
  infer_instance

private lemma stdGauss_integrable_id : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

private lemma stdGauss_integrable_sq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
  have h2 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  simpa using h2

private lemma stdGauss_integral_id : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by
  simp [integral_id_gaussianReal]

private lemma stdGauss_integral_sq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_sub (memLp_id_gaussianReal (μ := 0) (v := 1) 2)] at hvar
  simp only [Pi.pow_apply, id_eq, stdGauss_integral_id, zero_pow (by norm_num : 2 ≠ 0), sub_zero,
    NNReal.coe_one] at hvar
  exact hvar

/-- Coordinate `n i` is integrable under `cellGaussianMeasure M L`. -/
public lemma cellGaussian_integrable_coord (M : PCMGroupRep) (L : ℕ) (i : CellNoiseIdx M L) :
    Integrable (fun n : CellNoiseIdx M L → ℝ => n i) (cellGaussianMeasure M L) := by
  have hmp : MeasurePreserving (Function.eval i) (cellGaussianMeasure M L) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) i
  exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).comp_measurePreserving hmp).integrable le_rfl

/-- Coordinate square `(n i)²` is integrable under `cellGaussianMeasure M L`. -/
public lemma cellGaussian_integrable_coord_sq (M : PCMGroupRep) (L : ℕ) (i : CellNoiseIdx M L) :
    Integrable (fun n : CellNoiseIdx M L → ℝ => (n i) ^ 2) (cellGaussianMeasure M L) := by
  have hmp : MeasurePreserving (Function.eval i) (cellGaussianMeasure M L) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) i
  exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).integrable_sq

/-- Coordinate product `n i * n j` is integrable under `cellGaussianMeasure M L`. -/
public lemma cellGaussian_integrable_coord_mul (M : PCMGroupRep) (L : ℕ)
    (i j : CellNoiseIdx M L) :
    Integrable (fun n : CellNoiseIdx M L → ℝ => n i * n j) (cellGaussianMeasure M L) := by
  have hmi : MemLp (fun n : CellNoiseIdx M L → ℝ => n i) 2 (cellGaussianMeasure M L) := by
    have hmp := measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) i
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp
  have hmj : MemLp (fun n : CellNoiseIdx M L → ℝ => n j) 2 (cellGaussianMeasure M L) := by
    have hmp := measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) j
    exact (memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp
  exact hmi.integrable_mul hmj

/-- Exact mean `E[n i] = 0` under `cellGaussianMeasure M L`. -/
public lemma integral_cellGaussian_coord (M : PCMGroupRep) (L : ℕ) (i : CellNoiseIdx M L) :
    ∫ n : CellNoiseIdx M L → ℝ, n i ∂(cellGaussianMeasure M L) = 0 := by
  have hmp : MeasurePreserving (Function.eval i) (cellGaussianMeasure M L) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) i
  have hmap := integral_map (μ := cellGaussianMeasure M L) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (f := fun x : ℝ => x)
    (by rw [hmp.map_eq]; exact measurable_id.aestronglyMeasurable)
  rw [hmp.map_eq, stdGauss_integral_id] at hmap
  exact hmap.symm

/-- Exact second moment `E[(n i)²] = 1` under `cellGaussianMeasure M L`. -/
public lemma integral_cellGaussian_coord_sq (M : PCMGroupRep) (L : ℕ) (i : CellNoiseIdx M L) :
    ∫ n : CellNoiseIdx M L → ℝ, (n i) ^ 2 ∂(cellGaussianMeasure M L) = 1 := by
  have hmp : MeasurePreserving (Function.eval i) (cellGaussianMeasure M L) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) i
  have hmap := integral_map (μ := cellGaussianMeasure M L) (φ := Function.eval i)
    (measurable_pi_apply i).aemeasurable (f := fun x : ℝ => x ^ 2)
    (by rw [hmp.map_eq]; exact (measurable_id.pow_const 2).aestronglyMeasurable)
  rw [hmp.map_eq, stdGauss_integral_sq] at hmap
  exact hmap.symm

/-- Exact orthogonality `E[n i * n j] = 0` for `i ≠ j` under `cellGaussianMeasure M L`. -/
public lemma integral_cellGaussian_coord_mul_ne (M : PCMGroupRep) (L : ℕ)
    {i j : CellNoiseIdx M L} (hne : i ≠ j) :
    ∫ n : CellNoiseIdx M L → ℝ, n i * n j ∂(cellGaussianMeasure M L) = 0 := by
  have hprod : (fun n : CellNoiseIdx M L → ℝ => n i * n j) =
      fun n => ∏ k : CellNoiseIdx M L, if k = i then n k else if k = j then n k else 1 := by
    funext n
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj : j ∈ (Finset.univ : Finset (CellNoiseIdx M L)).erase i :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase _ _ hj]
    simp only [↓reduceIte, hne.symm]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
          if k = i then n k else if k = j then n k else (1 : ℝ)) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest, mul_one]
  rw [hprod]
  unfold cellGaussianMeasure
  rw [integral_fintype_prod_eq_prod
    (f := fun k x => if k = i then x else if k = j then x else (1 : ℝ))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, stdGauss_integral_id, zero_mul]

/-- Exact mean `E[∑ i, a i * n i] = 0` for any deterministic linear form on `cellGaussianMeasure`. -/
public lemma integral_cellGaussian_linear (M : PCMGroupRep) (L : ℕ)
    (a : CellNoiseIdx M L → ℝ) :
    ∫ n : CellNoiseIdx M L → ℝ, (∑ i : CellNoiseIdx M L, a i * n i) ∂(cellGaussianMeasure M L) = 0 := by
  rw [integral_finsetSum Finset.univ (fun i _ => (cellGaussian_integrable_coord M L i).const_mul (a i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_cellGaussian_coord, mul_zero]

/-- Exact Gaussian Parseval identity `E[(∑ i, a i * n i)²] = ∑ i, (a i)²`! -/
public theorem integral_cellGaussian_linear_sq (M : PCMGroupRep) (L : ℕ)
    (a : CellNoiseIdx M L → ℝ) :
    ∫ n : CellNoiseIdx M L → ℝ, (∑ i : CellNoiseIdx M L, a i * n i) ^ 2 ∂(cellGaussianMeasure M L) =
      ∑ i : CellNoiseIdx M L, (a i) ^ 2 := by
  have hexp : (fun n : CellNoiseIdx M L → ℝ => (∑ i : CellNoiseIdx M L, a i * n i) ^ 2) =
      fun n => ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L, (a i * a j) * (n i * n j) := by
    funext n
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      (cellGaussian_integrable_coord_mul M L i j).const_mul (a i * a j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (cellGaussian_integrable_coord_mul M L i j).const_mul (a i * a j))]
  have hterm : ∀ j : CellNoiseIdx M L,
      (∫ n, (a i * a j) * (n i * n j) ∂(cellGaussianMeasure M L)) =
        if j = i then (a i) ^ 2 else 0 := by
    intro j
    rw [integral_const_mul]
    by_cases h : j = i
    · subst h
      have hsq : (fun n : CellNoiseIdx M L → ℝ => n j * n j) = fun n => (n j) ^ 2 := by
        funext n; ring
      rw [hsq, integral_cellGaussian_coord_sq]
      simp [sq]
    · rw [integral_cellGaussian_coord_mul_ne M L (Ne.symm h)]
      simp [h]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
  simp

/-! ### 3. Concrete Joint Probability Measure `jointCellMeasure` -/

/-- Concrete joint ring-plus-Gaussian probability measure `P_ring ⊗ γ_noise` (`v1.tex §2.1`). -/
noncomputable def jointCellMeasure (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) :
    Measure (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :=
  (ringProbMeasure M C).prod (cellGaussianMeasure M L)

/-- `jointCellMeasure M C` is a probability measure whenever `1 ≤ R` and `1 ≤ L`. -/
public theorem jointCellMeasure_isProb (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L) (C : PinnedCellData M β (R * L)) :
    IsProbabilityMeasure (jointCellMeasure M C) := by
  have := ringProbMeasure_isProb M hR hL C
  unfold jointCellMeasure
  infer_instance

/-! ### 4. Continuous, Measurable, Orthogonally Equivariant Symmetric Square Root (`C ≥ I`) -/

/-- Monotone polynomial recursion `p 0 t = 0`, `p (k+1) t = (t + (p k t)²) / 2`
converging uniformly on `[0, 1]` to `1 - √(1 - t)`! -/
noncomputable def sqrtPolyScalar : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, t => (t + (sqrtPolyScalar k t) ^ 2) / 2

private lemma sqrtPolyScalar_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∀ k : ℕ, 0 ≤ sqrtPolyScalar k t ∧ sqrtPolyScalar k t ≤ 1 - Real.sqrt (1 - t) := by
  intro k
  induction k with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    dsimp only [sqrtPolyScalar]
    have hsq : Real.sqrt (1 - t) ≤ 1 := by
      calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    linarith
  | succ k ih =>
    rcases ih with ⟨h0, hle⟩
    set s := 1 - Real.sqrt (1 - t)
    have hs_eq : t = 2 * s - s ^ 2 := by
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
      dsimp only [s]; nlinarith
    have hs_nonneg : 0 ≤ s := by
      have : Real.sqrt (1 - t) ≤ 1 := by
        calc Real.sqrt (1 - t) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      linarith
    refine ⟨by dsimp only [sqrtPolyScalar]; nlinarith [sq_nonneg (sqrtPolyScalar k t)], ?_⟩
    dsimp only [sqrtPolyScalar]
    have hgap : s - (t + (sqrtPolyScalar k t) ^ 2) / 2 =
        (s - sqrtPolyScalar k t) * (s + sqrtPolyScalar k t) / 2 := by
      rw [hs_eq]; ring
    have hprod : 0 ≤ (s - sqrtPolyScalar k t) * (s + sqrtPolyScalar k t) / 2 := by
      have : 0 ≤ (s - sqrtPolyScalar k t) * (s + sqrtPolyScalar k t) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith

/-- Explicit geometric rate on `[0, 1 - δ]` (`δ > 0`):
`0 ≤ (1 - √(1 - t)) - sqrtPolyScalar k t ≤ (1 - √δ)^k`! -/
private lemma sqrtPolyScalar_rate {t δ : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (htδ : t ≤ 1 - δ) :
    ∀ k : ℕ, (1 - Real.sqrt (1 - t)) - sqrtPolyScalar k t ≤ (1 - Real.sqrt δ) ^ k := by
  have hδ1 : δ ≤ 1 := by linarith
  have hsqδ : Real.sqrt δ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hδ1
  have hbase_nonneg : 0 ≤ 1 - Real.sqrt δ := by linarith
  intro k
  induction k with
  | zero =>
    dsimp only [sqrtPolyScalar]
    rw [pow_zero, sub_zero]
    have : 0 ≤ Real.sqrt (1 - t) := Real.sqrt_nonneg _
    linarith
  | succ k ih =>
    rcases sqrtPolyScalar_bounds ht0 (by linarith) k with ⟨h0, hle⟩
    set s := 1 - Real.sqrt (1 - t)
    have hs_eq : t = 2 * s - s ^ 2 := by
      have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
      dsimp only [s]; nlinarith
    have hgap : s - sqrtPolyScalar (k + 1) t =
        (s - sqrtPolyScalar k t) * ((s + sqrtPolyScalar k t) / 2) := by
      dsimp only [sqrtPolyScalar]; rw [hs_eq]; ring
    have hsqrt_ge : Real.sqrt δ ≤ Real.sqrt (1 - t) := Real.sqrt_le_sqrt (by linarith)
    have hs_le : s ≤ 1 - Real.sqrt δ := by dsimp only [s]; linarith
    have hfac_le : (s + sqrtPolyScalar k t) / 2 ≤ 1 - Real.sqrt δ := by linarith
    rw [hgap, pow_succ]
    exact mul_le_mul ih hfac_le (by linarith) (pow_nonneg hbase_nonneg k)

/-- Matrix polynomial sequence `P_0(X) = 0`, `P_{k+1}(X) = (1/2) • (X + P_k(X)²)`!
Every iterate is a matrix polynomial in `X` (automatically continuous & measurable!). -/
noncomputable def sqrtPolyMat {n : ℕ} : ℕ → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 0
  | k + 1, X => ((1 / 2 : ℝ)) • (X + sqrtPolyMat k X * sqrtPolyMat k X)

/-- Every `sqrtPolyMat k` is continuous in `X : Matrix (Fin n) (Fin n) ℝ`! -/
public lemma continuous_sqrtPolyMat {n : ℕ} (k : ℕ) :
    Continuous (sqrtPolyMat (n := n) k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    change Continuous (fun X : Matrix (Fin n) (Fin n) ℝ =>
      ((1 / 2 : ℝ)) • (X + sqrtPolyMat k X * sqrtPolyMat k X))
    exact (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add (ih.mul ih))

/-- Orthogonal conjugation equivariance of `sqrtPolyMat k` (`Uᵀ U = 1`). -/
private lemma sqrtPolyMat_conj {n : ℕ} (U X : Matrix (Fin n) (Fin n) ℝ)
    (hU1 : Uᵀ * U = 1) (_hU2 : U * Uᵀ = 1) (k : ℕ) :
    sqrtPolyMat k (U * X * Uᵀ) = U * sqrtPolyMat k X * Uᵀ := by
  induction k with
  | zero => simp [sqrtPolyMat]
  | succ k ih =>
    unfold sqrtPolyMat
    rw [ih]
    have hsq : (U * sqrtPolyMat k X * Uᵀ) * (U * sqrtPolyMat k X * Uᵀ) =
        U * (sqrtPolyMat k X * sqrtPolyMat k X) * Uᵀ := by
      calc (U * sqrtPolyMat k X * Uᵀ) * (U * sqrtPolyMat k X * Uᵀ)
          = U * sqrtPolyMat k X * (Uᵀ * U) * sqrtPolyMat k X * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (sqrtPolyMat k X * sqrtPolyMat k X) * Uᵀ := by rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Diagonal evaluation of `sqrtPolyMat k` equals `Matrix.diagonal (sqrtPolyScalar k ∘ d)`. -/
private lemma sqrtPolyMat_diagonal {n : ℕ} (d : Fin n → ℝ) (k : ℕ) :
    sqrtPolyMat k (Matrix.diagonal d) = Matrix.diagonal (fun i => sqrtPolyScalar k (d i)) := by
  induction k with
  | zero =>
    ext i j; by_cases h : i = j <;> simp [sqrtPolyMat, sqrtPolyScalar, h]
  | succ k ih =>
    unfold sqrtPolyMat
    rw [ih, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h; simp [sqrtPolyScalar, sq]; ring
    · simp [h]

/-- Scaled matrix square-root approximant `C_k(M_hi, M) = √M_hi • (1 - P_k(1 - M_hi⁻¹ • M))`!
Every iterate is a **continuous** matrix polynomial in `M`! -/
noncomputable def symmSqrtApprox {n : ℕ} (M_hi : ℝ) (k : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Real.sqrt M_hi • ((1 : Matrix (Fin n) (Fin n) ℝ) - sqrtPolyMat k ((1 : Matrix (Fin n) (Fin n) ℝ) - M_hi⁻¹ • M))

public lemma continuous_symmSqrtApprox {n : ℕ} (M_hi : ℝ) (k : ℕ) :
    Continuous (symmSqrtApprox (n := n) M_hi k) := by
  unfold symmSqrtApprox
  exact (continuous_const (y := Real.sqrt M_hi)).smul
    ((continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℝ))).sub ((continuous_sqrtPolyMat k).comp
      ((continuous_const (y := (1 : Matrix (Fin n) (Fin n) ℝ))).sub
        ((continuous_const (y := M_hi⁻¹)).smul continuous_id))))

/-- Canonical measurable, continuous, orthogonally equivariant matrix square root `lim_{k→∞} symmSqrtApprox M_hi k M`! -/
noncomputable def symmPosDefSqrt {n : ℕ} (M_hi : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Filter.limUnder Filter.atTop (fun k => symmSqrtApprox M_hi k M i j)

/-- Entrywise convergence of `symmSqrtApprox M_hi k M` to the exact spectral square root
`U * diagonal (√λ_i) * Uᵀ` whenever `M` is symmetric with `I ≤ M ≤ M_hi • I` (`1 ≤ M_hi`)! -/
public theorem tendsto_symmSqrtApprox_and_spec {n : ℕ} (M_hi : ℝ) (hMhi : 1 ≤ M_hi)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (hMsym : M.IsHermitian)
    (hMlo : ∀ x : Fin n → ℝ, dotProduct x x ≤ dotProduct x (M.mulVec x))
    (hMhi_le : ∀ x : Fin n → ℝ, dotProduct x (M.mulVec x) ≤ M_hi * dotProduct x x) :
    (∀ i j : Fin n, Filter.Tendsto (fun k => symmSqrtApprox M_hi k M i j)
      Filter.atTop (nhds (symmPosDefSqrt M_hi M i j))) ∧
    (symmPosDefSqrt M_hi M).IsHermitian ∧
    (symmPosDefSqrt M_hi M) * (symmPosDefSqrt M_hi M) = M ∧
    (∀ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n, x i * ((symmPosDefSqrt M_hi M).mulVec x i)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hMsym.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hMsym.eigenvectorUnitary.2
  have hU1 : Uᵀ * U = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hU2 : U * Uᵀ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hMeq : M = U * Matrix.diagonal hMsym.eigenvalues * Uᵀ := by
    have hspec := hMsym.spectral_theorem
    have h1 : M = U * Matrix.diagonal (RCLike.ofReal ∘ hMsym.eigenvalues) * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    simpa [Function.comp] using h1
  have hMdiag : Uᵀ * M * U = Matrix.diagonal hMsym.eigenvalues := by
    calc Uᵀ * M * U
        = Uᵀ * (U * Matrix.diagonal hMsym.eigenvalues * Uᵀ) * U :=
          congrArg (fun A => Uᵀ * A * U) hMeq
      _ = (Uᵀ * U) * Matrix.diagonal hMsym.eigenvalues * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hMsym.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  -- Eigenvalue bounds `1 ≤ λ_i ≤ M_hi`
  have heig_bounds : ∀ i : Fin n, 1 ≤ hMsym.eigenvalues i ∧ hMsym.eigenvalues i ≤ M_hi := by
    intro i
    let x : Fin n → ℝ := fun k => U k i
    have hx_norm : dotProduct x x = 1 := by
      have h1 := congrFun (congrFun hU1 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      simpa [dotProduct, x] using h1
    have hx_M : dotProduct x (M.mulVec x) = hMsym.eigenvalues i := by
      have h1 := congrFun (congrFun hMdiag i) i
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [x]; ring
    have hlo := hMlo x
    have hhi := hMhi_le x
    rw [hx_norm, hx_M] at hlo hhi
    exact ⟨hlo, by linarith⟩
  -- Spectral target `C_spec = U * diagonal (√λ_i) * Uᵀ`
  let C_spec : Matrix (Fin n) (Fin n) ℝ :=
    U * Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) * Uᵀ
  have hMhi_pos : 0 < M_hi := by linarith
  have hXeq : (1 : Matrix (Fin n) (Fin n) ℝ) - M_hi⁻¹ • M =
      U * Matrix.diagonal (fun i => 1 - M_hi⁻¹ * hMsym.eigenvalues i) * Uᵀ := by
    have h1eq : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU2]
    conv_lhs => rw [h1eq, hMeq]
    have hsmul : M_hi⁻¹ • (U * Matrix.diagonal hMsym.eigenvalues * Uᵀ) =
        U * Matrix.diagonal (fun i => M_hi⁻¹ * hMsym.eigenvalues i) * Uᵀ := by
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 1; congr 1
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hsmul, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 1; congr 1
    ext i j; by_cases h : i = j <;> simp [h]
  have happrox_eq : ∀ k : ℕ, symmSqrtApprox M_hi k M =
      U * Matrix.diagonal (fun i =>
        Real.sqrt M_hi * (1 - sqrtPolyScalar k (1 - M_hi⁻¹ * hMsym.eigenvalues i))) * Uᵀ := by
    intro k
    unfold symmSqrtApprox
    rw [hXeq, sqrtPolyMat_conj U _ hU1 hU2 k, sqrtPolyMat_diagonal]
    have h1eq : (1 : Matrix (Fin n) (Fin n) ℝ) = U * Matrix.diagonal (fun _ : Fin n => (1 : ℝ)) * Uᵀ := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hU2]
    conv_lhs => rw [h1eq]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 1; congr 1
    ext i j; by_cases h : i = j <;> simp [h]
  have htend_diag : ∀ m : Fin n,
      Filter.Tendsto (fun k =>
        Real.sqrt M_hi * (1 - sqrtPolyScalar k (1 - M_hi⁻¹ * hMsym.eigenvalues m)))
        Filter.atTop (nhds (Real.sqrt (hMsym.eigenvalues m))) := by
    intro m
    set t := 1 - M_hi⁻¹ * hMsym.eigenvalues m
    have ht0 : 0 ≤ t := by
      have hhi := (heig_bounds m).2
      have h1 : M_hi⁻¹ * hMsym.eigenvalues m ≤ 1 := by
        rw [inv_mul_le_iff₀ hMhi_pos]; linarith
      dsimp only [t]; linarith
    have htδ : t ≤ 1 - M_hi⁻¹ := by
      have hlo := (heig_bounds m).1
      have h1 : M_hi⁻¹ ≤ M_hi⁻¹ * hMsym.eigenvalues m := by
        calc M_hi⁻¹ = M_hi⁻¹ * 1 := by ring
          _ ≤ M_hi⁻¹ * hMsym.eigenvalues m := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hMhi_pos.le)
      dsimp only [t]; linarith
    have hδ_pos : 0 < M_hi⁻¹ := inv_pos.mpr hMhi_pos
    have hsq_lim : Real.sqrt M_hi * Real.sqrt (1 - t) = Real.sqrt (hMsym.eigenvalues m) := by
      have h1t : 1 - t = M_hi⁻¹ * hMsym.eigenvalues m := by dsimp only [t]; ring
      rw [h1t, ← Real.sqrt_mul hMhi_pos.le, ← mul_assoc, mul_inv_cancel₀ hMhi_pos.ne', one_mul]
    have hp_tend : Filter.Tendsto (fun k => sqrtPolyScalar k t) Filter.atTop
        (nhds (1 - Real.sqrt (1 - t))) := by
      have hr_lt : 1 - Real.sqrt M_hi⁻¹ < 1 := by
        have : 0 < Real.sqrt M_hi⁻¹ := Real.sqrt_pos.mpr hδ_pos
        linarith
      have hr_nonneg : 0 ≤ 1 - Real.sqrt M_hi⁻¹ := by
        have : Real.sqrt M_hi⁻¹ ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (inv_le_one_of_one_le₀ hMhi)
        linarith
      have hpow0 : Filter.Tendsto (fun k => (1 - Real.sqrt M_hi⁻¹) ^ k) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
      have hdiff0 : Filter.Tendsto (fun k => (1 - Real.sqrt (1 - t)) - sqrtPolyScalar k t)
          Filter.atTop (nhds 0) :=
        squeeze_zero
          (fun k => by linarith [(sqrtPolyScalar_bounds ht0 (by linarith) k).2])
          (fun k => sqrtPolyScalar_rate hδ_pos ht0 htδ k)
          hpow0
      have hsub := tendsto_const_nhds (x := 1 - Real.sqrt (1 - t)) |>.sub hdiff0
      simpa using hsub
    have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub hp_tend).const_mul (Real.sqrt M_hi)
    simpa [hsq_lim] using h1
  have htend_entry : ∀ i j : Fin n,
      Filter.Tendsto (fun k => symmSqrtApprox M_hi k M i j) Filter.atTop (nhds (C_spec i j)) := by
    intro i j
    have hrew : ∀ k : ℕ, symmSqrtApprox M_hi k M i j =
        ∑ m : Fin n, U i m *
          (Real.sqrt M_hi * (1 - sqrtPolyScalar k (1 - M_hi⁻¹ * hMsym.eigenvalues m))) * U j m := by
      intro k
      rw [happrox_eq k]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    have hspec_entry : C_spec i j =
        ∑ m : Fin n, U i m * Real.sqrt (hMsym.eigenvalues m) * U j m := by
      dsimp only [C_spec]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
    simp_rw [hrew]
    rw [hspec_entry]
    exact tendsto_finsetSum Finset.univ fun m _ =>
      ((htend_diag m).const_mul (U i m)).mul_const (U j m)
  have hEq : symmPosDefSqrt M_hi M = C_spec := by
    ext i j
    exact (htend_entry i j).limUnder_eq
  rw [hEq]
  refine ⟨htend_entry, ?_, ?_, ?_⟩
  · -- Symmetry
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C_spec]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · -- `C_spec * C_spec = M`
    dsimp only [C_spec]
    have hdiag_sq : Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) *
        Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) =
        Matrix.diagonal hMsym.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      exact Real.mul_self_sqrt (by linarith [(heig_bounds i).1])
    calc (U * Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) * Uᵀ) *
            (U * Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) * Uᵀ)
        = U * Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) * (Uᵀ * U) *
            Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i)) *
            Matrix.diagonal (fun i => Real.sqrt (hMsym.eigenvalues i))) * Uᵀ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hMsym.eigenvalues * Uᵀ := by rw [hdiag_sq]
      _ = M := hMeq.symm
  · -- `C_spec ≥ I`
    intro x
    let y : Fin n → ℝ := Uᵀ.mulVec x
    have hy_sq : ∑ i : Fin n, y i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      have hdot : dotProduct y y = dotProduct x x := by
        dsimp only [y]
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hU2, Matrix.one_mulVec]
      simpa [dotProduct, sq] using hdot
    have hquad : ∑ i : Fin n, x i * (C_spec.mulVec x i) =
        ∑ m : Fin n, Real.sqrt (hMsym.eigenvalues m) * y m ^ 2 := by
      have hdot : dotProduct x (C_spec.mulVec x) =
          dotProduct y ((Matrix.diagonal (fun m => Real.sqrt (hMsym.eigenvalues m))).mulVec y) := by
        dsimp only [C_spec, y]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose]
      have h1 : dotProduct y ((Matrix.diagonal (fun m => Real.sqrt (hMsym.eigenvalues m))).mulVec y) =
          ∑ m : Fin n, Real.sqrt (hMsym.eigenvalues m) * y m ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        refine Finset.sum_congr rfl fun m _ => by ring
      simpa [dotProduct] using hdot.trans h1
    rw [hquad, ← hy_sq]
    refine Finset.sum_le_sum fun m _ => ?_
    have hsq1 : 1 ≤ Real.sqrt (hMsym.eigenvalues m) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (heig_bounds m).1
    nlinarith [sq_nonneg (y m)]

/-- Entrywise `AEStronglyMeasurable` of `symmPosDefSqrt M_hi ∘ M_of` directly from
`AEStronglyMeasurable` of `M_of` (pointwise limit of continuous polynomials!). -/
public lemma aestronglyMeasurable_symmPosDefSqrt {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {n : ℕ} (M_hi : ℝ) (hMhi : 1 ≤ M_hi)
    (M_of : X → Matrix (Fin n) (Fin n) ℝ)
    (hM_meas : ∀ i j, AEStronglyMeasurable (fun x => M_of x i j) μ)
    (hMsym : ∀ x, (M_of x).IsHermitian)
    (hMlo : ∀ x v, dotProduct v v ≤ dotProduct v ((M_of x).mulVec v))
    (hMhi_le : ∀ x v, dotProduct v ((M_of x).mulVec v) ≤ M_hi * dotProduct v v)
    (i j : Fin n) :
    AEStronglyMeasurable (fun x => symmPosDefSqrt M_hi (M_of x) i j) μ := by
  have hM_full : AEStronglyMeasurable M_of μ :=
    (aemeasurable_pi_iff.mpr fun a => aemeasurable_pi_iff.mpr fun b => (hM_meas a b).aemeasurable).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae (Filter.atTop : Filter ℕ)
    (f := fun k x => symmSqrtApprox M_hi k (M_of x) i j) (fun k => ?_) ?_
  · exact ((continuous_apply j).comp ((continuous_apply i).comp (continuous_symmSqrtApprox M_hi k))).comp_aestronglyMeasurable hM_full
  · exact Filter.Eventually.of_forall fun x =>
      (tendsto_symmSqrtApprox_and_spec M_hi hMhi (M_of x) (hMsym x) (hMlo x) (hMhi_le x)).1 i j

/-! ### 5. Exact `[Liu, (6.6)]` (`eq:totalvar`) on `jointCellMeasure M C` -/

/-- Exact `[Liu, (6.6)]` (`eq:totalvar`) on the concrete joint probability measure
`jointCellMeasure M C = (ringProbMeasure M C).prod (cellGaussianMeasure M L)`:
for ANY constant real field `A = (A₁, A₂)` and ANY measurable bounded matrix family
`C_c(ω_ring)` satisfying `C_c(ω_ring)ᵀ C_c(ω_ring) = v I - H_c(ω_ring)` on the `A`-direction
(i.e. `‖C_c(ω_ring) a‖² = v * ‖a‖² - H_c(A, A)`), the concrete joint current
`J_A(ω_ring, n) = j_A(ω_ring) + L⁻¹ ∑_c ⟨C_c(ω_ring) a, n_c⟩` satisfies
`pinnedCellHessian M C A₁ A₂ = v * ‖a‖² - Var_{jointCellMeasure M C}(J_A)`! -/
public theorem pinnedCellHessian_eq_v_sub_var_joint
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v_norm : ℝ)
    (coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ)
    (hcoeff_meas : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
      (M.productHaar {x // x ∈ ringSites R L}))
    (hcoeff_bdd : ∃ K : ℝ, ∀ ω_ring idx, ‖coeff ω_ring idx‖ ≤ K)
    (hcov_match : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G, ∀ c : Fin L × Fin L,
      (∑ i : Fin 2 × Fin M.dim, (coeff ω_ring (c, i)) ^ 2) =
        v_norm - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) :
    let j_A : ({x // x ∈ ringSites R L} → M.G) → ℝ := fun ω_ring =>
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrent M (restrictSubcell C ω_ring c) A₁ A₂)
    let J_A : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) → ℝ :=
      fun p => j_A p.1 + (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx
    let mJ : ℝ := ∫ p, J_A p ∂(jointCellMeasure M C)
    pinnedCellHessian M C A₁ A₂ =
      v_norm - ∫ p, (J_A p - mJ) ^ 2 ∂(jointCellMeasure M C) := by
  intro j_A J_A mJ
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  -- `L²` bound & measurability for `j_A` on `M.productHaar (ringSites R L)`
  have hbm_W := ringWeight_bm M C
  have hZpos : 0 < pinnedCellZ M C := pinnedCellZ_pos M C
  -- `j_A` is bounded & `AEStronglyMeasurable` w.r.t. `ringProbMeasure M C`
  have hjA_haar : AEStronglyMeasurable j_A (M.productHaar {x // x ∈ ringSites R L}) ∧
      ∃ Cj : ℝ, ∀ ω_ring, ‖j_A ω_ring‖ ≤ Cj := by
    have hmc := subcell_current_expect_bm M C A₁ A₂
    choose Cm hCm using fun c => (hmc c).2
    refine ⟨(Finset.aestronglyMeasurable_fun_sum _ fun c _ => (hmc c).1).const_mul _,
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, max 0 (Cm c), fun ω_ring => ?_⟩
    dsimp only [j_A]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hCm c ω_ring) (le_max_right _ _))
  -- Transfer `AEStronglyMeasurable` from `M.productHaar` to `ringProbMeasure M C` (`≪`)
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} := withDensity_absolutelyContinuous _ _
  have hjA_ring : AEStronglyMeasurable j_A (ringProbMeasure M C) := hjA_haar.1.mono_ac hac
  have hcoeff_ring : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx) (ringProbMeasure M C) :=
    fun idx => (hcoeff_meas idx).mono_ac hac
  obtain ⟨Cj, hCj⟩ := hjA_haar.2
  obtain ⟨K, hK⟩ := hcoeff_bdd
  -- Integrability of `J_A` and `(J_A - mJ)²` on `jointCellMeasure M C`
  have hJ_int : Integrable J_A (jointCellMeasure M C) := by
    unfold jointCellMeasure
    have h1 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) => j_A p.1)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) :=
      (Integrable.of_bound hjA_ring (max 0 Cj)
        (Filter.Eventually.of_forall fun ω => le_trans (hCj ω) (le_max_right _ _))).comp_fst (cellGaussianMeasure M L)
    have h2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
      have hc_int : Integrable (fun ω_ring => coeff ω_ring idx) (ringProbMeasure M C) :=
        Integrable.of_bound (hcoeff_ring idx) (max 0 K)
          (Filter.Eventually.of_forall fun ω => le_trans (hK ω idx) (le_max_right _ _))
      exact hc_int.mul_prod (cellGaussian_integrable_coord M L idx)
    exact h1.add h2
  -- Step 1: `mJ = ringExpect M C j_A`
  have hmJ_eq : mJ = ringExpect M C j_A := by
    dsimp only [mJ]
    unfold jointCellMeasure
    rw [integral_prod J_A hJ_int]
    have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
        (∫ n : CellNoiseIdx M L → ℝ, J_A (ω_ring, n) ∂(cellGaussianMeasure M L)) = j_A ω_ring := by
      intro ω_ring
      dsimp only [J_A]
      have hlin_int : Integrable (fun n : CellNoiseIdx M L → ℝ =>
          (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx) (cellGaussianMeasure M L) :=
        (integrable_finsetSum Finset.univ fun idx _ =>
          (cellGaussian_integrable_coord M L idx).const_mul (coeff ω_ring idx)).const_mul _
      rw [integral_add (integrable_const (j_A ω_ring)) hlin_int, integral_const,
        probReal_univ, one_smul, integral_const_mul,
        integral_cellGaussian_linear M L (coeff ω_ring), mul_zero, add_zero]
    simp_rw [hinner]
    exact integral_ringProbMeasure_eq_ringExpect M C j_A
  -- Step 2: `Var_{joint}(J_A) = ringVar M C j_A + ringExpect M C (L⁻² ∑_c (v_norm - H_c))`
  have hJsq_int : Integrable (fun p => (J_A p - mJ) ^ 2) (jointCellMeasure M C) := by
    unfold jointCellMeasure
    have hexp_sq : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) => (J_A p - mJ) ^ 2) =
        fun p => (j_A p.1 - mJ) ^ 2 +
          (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L, ((j_A p.1 - mJ) * coeff p.1 idx) * p.2 idx +
          ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
      funext p
      dsimp only [J_A]
      have hlin_sq : (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2 =
          ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcross : (j_A p.1 - mJ) * (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) =
          ∑ idx : CellNoiseIdx M L, ((j_A p.1 - mJ) * coeff p.1 idx) * p.2 idx := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      calc (j_A p.1 + (L : ℝ)⁻¹ * ∑ idx, coeff p.1 idx * p.2 idx - mJ) ^ 2
          = (j_A p.1 - mJ) ^ 2 +
            (2 * (L : ℝ)⁻¹) * ((j_A p.1 - mJ) * ∑ idx, coeff p.1 idx * p.2 idx) +
            ((L : ℝ) ^ 2)⁻¹ * (∑ idx, coeff p.1 idx * p.2 idx) ^ 2 := by ring
        _ = _ := by rw [hcross, hlin_sq]
    rw [hexp_sq]
    have hT1 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) => (j_A p.1 - mJ) ^ 2)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) :=
      (Integrable.of_bound ((hjA_ring.sub aestronglyMeasurable_const).pow 2) ((max 0 Cj + |mJ|) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          dsimp only [Pi.pow_apply, Pi.sub_apply]
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (le_trans (norm_sub_le _ _) (add_le_add (le_trans (hCj ω) (le_max_right _ _))
              (by rw [Real.norm_eq_abs]))) 2)).comp_fst (cellGaussianMeasure M L)
    have hT2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L, ((j_A p.1 - mJ) * coeff p.1 idx) * p.2 idx)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
      have hc : Integrable (fun ω_ring => (j_A ω_ring - mJ) * coeff ω_ring idx) (ringProbMeasure M C) :=
        Integrable.of_bound ((hjA_ring.sub aestronglyMeasurable_const).mul (hcoeff_ring idx))
          ((max 0 Cj + |mJ|) * max 0 K)
          (Filter.Eventually.of_forall fun ω => by
            rw [norm_mul]
            exact mul_le_mul
              (le_trans (norm_sub_le _ _) (add_le_add (le_trans (hCj ω) (le_max_right _ _))
                (by rw [Real.norm_eq_abs])))
              (le_trans (hK ω idx) (le_max_right _ _)) (norm_nonneg _) (by positivity))
      exact hc.mul_prod (cellGaussian_integrable_coord M L idx)
    have hT3 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
          (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j))
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => ?_).const_mul _
      have hc : Integrable (fun ω_ring => coeff ω_ring i * coeff ω_ring j) (ringProbMeasure M C) :=
        Integrable.of_bound ((hcoeff_ring i).mul (hcoeff_ring j)) (max 0 K * max 0 K)
          (Filter.Eventually.of_forall fun ω => by
            rw [norm_mul]
            exact mul_le_mul (le_trans (hK ω i) (le_max_right _ _))
              (le_trans (hK ω j) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
      exact hc.mul_prod (cellGaussian_integrable_coord_mul M L i j)
    exact (hT1.add hT2).add hT3
  have hVar_joint : (∫ p, (J_A p - mJ) ^ 2 ∂(jointCellMeasure M C)) =
      ringVar M C j_A +
      (v_norm - ringExpect M C (fun ω_ring =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂)) := by
    unfold jointCellMeasure
    rw [integral_prod _ hJsq_int]
    have hinner2 : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
        (∫ n : CellNoiseIdx M L → ℝ, (J_A (ω_ring, n) - mJ) ^ 2 ∂(cellGaussianMeasure M L)) =
          (j_A ω_ring - mJ) ^ 2 +
            (v_norm - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
              pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
      intro ω_ring
      set d := j_A ω_ring - mJ
      set g : (CellNoiseIdx M L → ℝ) → ℝ := fun n => ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx
      have hexp : (fun n : CellNoiseIdx M L → ℝ => (J_A (ω_ring, n) - mJ) ^ 2) =
          fun n => d ^ 2 + (2 * d * (L : ℝ)⁻¹) * g n + ((L : ℝ) ^ 2)⁻¹ * (g n) ^ 2 := by
        funext n; dsimp only [J_A, d, g]; ring
      have hg_int : Integrable g (cellGaussianMeasure M L) :=
        integrable_finsetSum Finset.univ fun idx _ =>
          (cellGaussian_integrable_coord M L idx).const_mul (coeff ω_ring idx)
      have hg2_int : Integrable (fun n => (g n) ^ 2) (cellGaussianMeasure M L) := by
        have hmem : MemLp g 2 (cellGaussianMeasure M L) :=
          memLp_finsetSum Finset.univ fun idx _ => by
            have hmp := measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) idx
            exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).const_mul (coeff ω_ring idx)
        exact hmem.integrable_sq
      have h12 : Integrable (fun n => d ^ 2 + (2 * d * (L : ℝ)⁻¹) * g n) (cellGaussianMeasure M L) :=
        (integrable_const _).add (hg_int.const_mul _)
      rw [hexp, integral_add h12 (hg2_int.const_mul _),
        integral_add (integrable_const _) (hg_int.const_mul _),
        integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul,
        integral_cellGaussian_linear M L (coeff ω_ring), mul_zero, add_zero,
        integral_cellGaussian_linear_sq M L (coeff ω_ring)]
      have hsum_split : (∑ idx : CellNoiseIdx M L, (coeff ω_ring idx) ^ 2) =
          ∑ c : Fin L × Fin L, (v_norm - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => hcov_match ω_ring c
      rw [hsum_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hL_ne]
    simp_rw [hinner2]
    have hA_int : Integrable (fun ω_ring => (j_A ω_ring - mJ) ^ 2) (ringProbMeasure M C) :=
      Integrable.of_bound ((hjA_ring.sub aestronglyMeasurable_const).pow 2) ((max 0 Cj + |mJ|) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (le_trans (norm_sub_le _ _) (add_le_add (le_trans (hCj ω) (le_max_right _ _))
              (by rw [Real.norm_eq_abs]))) 2)
    have hB_eq : (fun ω_ring => v_norm - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) =
        fun ω_ring => ((L : ℝ) ^ 2)⁻¹ * ∑ idx : CellNoiseIdx M L, (coeff ω_ring idx) ^ 2 := by
      funext ω_ring
      have hsum_split : (∑ idx : CellNoiseIdx M L, (coeff ω_ring idx) ^ 2) =
          ∑ c : Fin L × Fin L, (v_norm - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun c _ => hcov_match ω_ring c
      rw [hsum_split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hL_ne]
    have hB_int : Integrable (fun ω_ring => v_norm - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) (ringProbMeasure M C) := by
      rw [hB_eq]
      refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
      exact Integrable.of_bound ((hcoeff_ring idx).pow 2) ((max 0 K) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (le_trans (hK ω idx) (le_max_right _ _)) 2)
    rw [integral_add hA_int hB_int,
      integral_ringProbMeasure_eq_ringExpect M C (fun ω_ring => (j_A ω_ring - mJ) ^ 2)]
    have hringVar : ringExpect M C (fun ω_ring => (j_A ω_ring - mJ) ^ 2) = ringVar M C j_A := by
      unfold ringVar; dsimp only; rw [hmJ_eq]
    rw [hringVar]
    congr 1
    have hH_int : Integrable (fun ω_ring => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) (ringProbMeasure M C) := by
      have hrew : (fun ω_ring => ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) =
          fun ω_ring => v_norm - (v_norm - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
        funext ω_ring; ring
      rw [hrew]; exact (integrable_const v_norm).sub hB_int
    rw [integral_sub (integrable_const v_norm) hH_int, integral_const, probReal_univ,
      one_smul, integral_ringProbMeasure_eq_ringExpect]
  -- Step 3: Combine with `[Liu, (6.3)]` (`pinnedCellHessian_eq_subcell_avg_sub_var_j`)!
  have h63 := pinnedCellHessian_eq_subcell_avg_sub_var_j M hR hL C A₁ A₂
  dsimp only at h63
  linarith

end PCMMassGap
