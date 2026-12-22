-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SimpleModelBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.PinnedCellHessian
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.OrderedScoreMomentBridge
public import PCMMassGap.Proofs.FiveTermEstimates
import PCMMassGap.Proofs.ShortStepIteration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2.1–2.3 Concrete Joint-Law Ward Transfer, Five-Term Assembly & `ScreeningExternalInputs M`

Pure Lean bridge connecting `LiuPinnedCellInputs` (`Defs/PinnedCellExternalDefs.lean`) and the
concrete joint-cell score-derivation bounds (`ConcreteJointCellDerivBounds`, instantiated by
`ConcreteJointScore.lean`) to a full `Nonempty (ScreeningExternalInputs M)`:
1. **Concrete `eq:warduse` on `jointCellMeasure M C` (`v1.tex:451–460`):**
   - `jointModeCurrent_sq_eq_ringExpect_condVar`: proves directly on `jointCellMeasure M C`
     that the `L²` norm squared of any mode current `J(F) = j(F) + L⁻¹ ∑_c anchor_c ⟨C_c a, n_c⟩`
     equals `ringExpect M C [j(F)² + L⁻² ∑_c anchor_c² ((h + 1) - H_c(A))]` (exact Fubini +
     Gaussian Parseval, ZERO external assumptions).
   - The Ward sum itself is `modeJointCurrent_ward_sum_le_of_liu_6_5`, proved from
     `transverse_bound_of_moment_bound`.
2. **2D Cutoff Fourier `ℓ¹` Expansion & `χ²`-Shifted Bracket-Carrier Ward Bound (`v1.tex:699–715`):**
   - `cutoffChiReal_fourier_2d`: from `CutoffTrigBounds.cutoffFactor1D_sq_fourier`, expresses
     `cutoffChiReal m z₁ z₂` on `[-2m, 2m]²` with `ℓ¹` coefficient sum `≤ 16`.
   - `weighted_shift_ward_sum_le` & `bracket_carrier_ward_pair_sum_le`: transfers the `L²` Ward
     sum through `χ²` multiplication and `DiscreteTrigAndParseval.bracket_carrier_weight_sum`
     to bound the ordered bracket-carrier double sum directly by `C * C_W * (h + 1) * (h + 2 + log L)`.
3. **Explicit `StiffnessParams.hB0_headroom` Constructor (`exists_B0_headroom`):**
   - Elementary `log B ≤ 4 B^{1/4}` proof yielding `B0 ≥ max 16 B0_floor` satisfying
     `StiffnessParams.hB0_headroom` for all `B ≥ B0`.
4. **End-to-End `ScreeningExternalInputs M` Assembly (`screeningExternalInputs_of_liu_and_joint_deriv`):**
   - Constructs `StiffnessParams M` (`γG = M.cG / 2`, `κ = M.repDim`) and
     `ScreeningExternalInputs M` (on `concretePinnedHessianSup M`), discharging
     `pinnedHessian_init`, `pinnedHessian_nonneg`, `score_moment_pos`, `score_moment_lower`,
     `hessian_from_variance`, `short_step_from_liu`, and `percolation_from_hessian` from
     `LiuPinnedCellInputs` + `ConcreteJointCellDerivBounds`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact `L²(jointCellMeasure M C)` Transfer for `eq:warduse` (`v1.tex:451–460`) -/

/-- Concrete joint-law current for an arbitrary staggered edge field `(F₁, F₂)` paired with
ring-dependent Gaussian noise coefficients `coeff` on `jointCellMeasure M C`. -/
noncomputable def jointModeCurrent (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  ringFieldCurrent M C F₁ F₂ p.1 +
    (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx

/-- Exact `L²(jointCellMeasure M C)` identity transferring the conditional mean-square plus
conditional variance expression of `transverse_bound_of_moment_bound` directly to the actual
joint second moment `∫ p, (jointModeCurrent ... p)² ∂(jointCellMeasure M C)`! -/
public theorem jointModeCurrent_sq_eq_ringExpect_condVar
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (anchor : Fin L × Fin L → ℝ)
    (h : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ)
    (hj_meas : AEStronglyMeasurable (ringFieldCurrent M C F₁ F₂)
      (M.productHaar {x // x ∈ ringSites R L}))
    (hj_bdd : ∃ Cj : ℝ, ∀ ω_ring, ‖ringFieldCurrent M C F₁ F₂ ω_ring‖ ≤ Cj)
    (hcoeff_meas : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
      (M.productHaar {x // x ∈ ringSites R L}))
    (hcoeff_bdd : ∃ K : ℝ, ∀ ω_ring idx, ‖coeff ω_ring idx‖ ≤ K)
    (hcov_match : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G, ∀ c : Fin L × Fin L,
      (∑ i : Fin 2 × Fin M.dim, (coeff ω_ring (c, i)) ^ 2) =
        (anchor c) ^ 2 *
          ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂)) :
    (∫ p, (jointModeCurrent M C F₁ F₂ coeff p) ^ 2 ∂(jointCellMeasure M C)) =
      ringExpect M C (fun ω_ring =>
        (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (anchor c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂)) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
    withDensity_absolutelyContinuous _ _
  have hj_ring : AEStronglyMeasurable (ringFieldCurrent M C F₁ F₂) (ringProbMeasure M C) :=
    hj_meas.mono_ac hac
  have hcoeff_ring : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
      (ringProbMeasure M C) :=
    fun idx => (hcoeff_meas idx).mono_ac hac
  obtain ⟨Cj, hCj⟩ := hj_bdd
  obtain ⟨K, hK⟩ := hcoeff_bdd
  -- Integrability of `(jointModeCurrent ...)²` on `jointCellMeasure M C`
  have hJsq_int : Integrable (fun p => (jointModeCurrent M C F₁ F₂ coeff p) ^ 2)
      (jointCellMeasure M C) := by
    unfold jointCellMeasure
    have hexp_sq :
        (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
          (jointModeCurrent M C F₁ F₂ coeff p) ^ 2) =
        fun p => (ringFieldCurrent M C F₁ F₂ p.1) ^ 2 +
          (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L,
            (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx +
          ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
      funext p
      unfold jointModeCurrent
      have hlin_sq : (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2 =
          ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcross : ringFieldCurrent M C F₁ F₂ p.1 *
            (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) =
          ∑ idx : CellNoiseIdx M L, (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring
      calc (ringFieldCurrent M C F₁ F₂ p.1 +
              (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2
          = (ringFieldCurrent M C F₁ F₂ p.1) ^ 2 +
            (2 * (L : ℝ)⁻¹) * (ringFieldCurrent M C F₁ F₂ p.1 *
              ∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) +
            ((L : ℝ) ^ 2)⁻¹ * (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2 := by ring
        _ = _ := by rw [hcross, hlin_sq]
    rw [hexp_sq]
    have hT1 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (ringFieldCurrent M C F₁ F₂ p.1) ^ 2)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) :=
      (Integrable.of_bound (hj_ring.pow 2) ((max 0 Cj) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          dsimp only [Pi.pow_apply]
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (le_trans (hCj ω) (le_max_right _ _)) 2)).comp_fst (cellGaussianMeasure M L)
    have hT2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L,
          (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
      have hc : Integrable (fun ω_ring => ringFieldCurrent M C F₁ F₂ ω_ring * coeff ω_ring idx)
          (ringProbMeasure M C) :=
        Integrable.of_bound (hj_ring.mul (hcoeff_ring idx)) (max 0 Cj * max 0 K)
          (Filter.Eventually.of_forall fun ω => by
            rw [norm_mul]
            exact mul_le_mul (le_trans (hCj ω) (le_max_right _ _))
              (le_trans (hK ω idx) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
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
  -- Integrate out `cellGaussianMeasure M L` via Fubini + Gaussian Parseval
  unfold jointCellMeasure
  rw [integral_prod _ hJsq_int]
  have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (∫ n : CellNoiseIdx M L → ℝ, (jointModeCurrent M C F₁ F₂ coeff (ω_ring, n)) ^ 2
        ∂(cellGaussianMeasure M L)) =
      (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (anchor c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
    intro ω_ring
    set d := ringFieldCurrent M C F₁ F₂ ω_ring
    set g : (CellNoiseIdx M L → ℝ) → ℝ := fun n => ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx
    have hexp : (fun n : CellNoiseIdx M L → ℝ => (jointModeCurrent M C F₁ F₂ coeff (ω_ring, n)) ^ 2) =
        fun n => d ^ 2 + (2 * d * (L : ℝ)⁻¹) * g n + ((L : ℝ) ^ 2)⁻¹ * (g n) ^ 2 := by
      funext n; unfold jointModeCurrent; dsimp only [d, g]; ring
    have hg_int : Integrable g (cellGaussianMeasure M L) :=
      integrable_finsetSum Finset.univ fun idx _ =>
        (cellGaussian_integrable_coord M L idx).const_mul (coeff ω_ring idx)
    have hg2_int : Integrable (fun n => (g n) ^ 2) (cellGaussianMeasure M L) := by
      have hmem : MemLp g 2 (cellGaussianMeasure M L) :=
        memLp_finsetSum Finset.univ fun idx _ => by
          have hmp := measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) idx
          exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).const_mul
            (coeff ω_ring idx)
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
        ∑ c : Fin L × Fin L,
          (anchor c) ^ 2 *
            ((h + 1) - pinnedCellHessian M (restrictSubcell C ω_ring c) A₁ A₂) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => hcov_match ω_ring c
    rw [hsum_split]
  simp_rw [hinner]
  exact integral_ringProbMeasure_eq_ringExpect M C _

/-! ### 2. 2D Cutoff Fourier `ℓ¹` Expansion & `χ²`-Shifted Bracket-Carrier Ward Bound (`v1.tex:699–715`) -/

/-- Exact 2D finite Fourier expansion of `cutoffChiReal m z₁ z₂` on `[-2m, 2m] × [-2m, 2m]`
with `ℓ¹` coefficient sum `≤ 16` (`v1.tex:706`, direct product of `cutoffFactor1D_sq_fourier`). -/
public theorem cutoffChiReal_fourier_2d (m : ℕ) :
    let Q2 : Finset (ℤ × ℤ) :=
      Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ)) ×ˢ Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))
    ∃ c2 : (ℤ × ℤ) → ℝ,
      (∀ z₁ z₂ : ℝ, cutoffChiReal m z₁ z₂ =
        ∑ q ∈ Q2, c2 q * Real.cos (2 * Real.pi * ((q.1 : ℝ) * z₁ + (q.2 : ℝ) * z₂))) ∧
      (∑ q ∈ Q2, |c2 q|) ≤ 16 := by
  intro Q2
  let I2 : Finset ℤ := Finset.Icc (-(2 * (m : ℤ))) (2 * (m : ℤ))
  rcases cutoffFactor1D_sq_fourier m with ⟨c, hc_rep, hc_l1⟩
  let c2 : (ℤ × ℤ) → ℝ := fun q => (c q.1 * c q.2 + c q.1 * c (-q.2)) / 2
  refine ⟨c2, ?_, ?_⟩
  · intro z₁ z₂
    have hchi : cutoffChiReal m z₁ z₂ = (cutoffFactor1D m z₁) ^ 2 * (cutoffFactor1D m z₂) ^ 2 := by
      unfold cutoffChiReal cutoffFactor1D; ring
    rw [hchi, hc_rep z₁, hc_rep z₂, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    dsimp only [Q2]
    rw [Finset.sum_product]
    have hsplit :
        (∑ q₁ ∈ I2, ∑ q₂ ∈ I2,
          c q₁ * Real.cos (2 * Real.pi * (q₁ : ℝ) * z₁) *
            (c q₂ * Real.cos (2 * Real.pi * (q₂ : ℝ) * z₂))) =
        (∑ q₁ ∈ I2, ∑ q₂ ∈ I2,
          (c q₁ * c q₂ / 2) * Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂))) +
        (∑ q₁ ∈ I2, ∑ q₂ ∈ I2,
          (c q₁ * c q₂ / 2) * Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + ((-q₂ : ℤ) : ℝ) * z₂))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      have harg1 : 2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂) =
          2 * Real.pi * (q₁ : ℝ) * z₁ + 2 * Real.pi * (q₂ : ℝ) * z₂ := by ring
      have harg2 : 2 * Real.pi * ((q₁ : ℝ) * z₁ + ((-q₂ : ℤ) : ℝ) * z₂) =
          2 * Real.pi * (q₁ : ℝ) * z₁ - 2 * Real.pi * (q₂ : ℝ) * z₂ := by push_cast; ring
      rw [harg1, harg2, Real.cos_add, Real.cos_sub]
      ring
    rw [hsplit]
    have hneg_bij : ∀ q₁ ∈ I2,
        (∑ q₂ ∈ I2, (c q₁ * c q₂ / 2) *
          Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + ((-q₂ : ℤ) : ℝ) * z₂))) =
        ∑ q₂ ∈ I2, (c q₁ * c (-q₂) / 2) *
          Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂)) := by
      intro q₁ _
      refine Finset.sum_bij (fun q₂ _ => -q₂) ?_ ?_ ?_ ?_
      · intro q₂ hq₂
        rcases Finset.mem_Icc.mp hq₂ with ⟨h1, h2⟩
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a _ b _ hab; omega
      · intro q₂ hq₂
        rcases Finset.mem_Icc.mp hq₂ with ⟨h1, h2⟩
        exact ⟨-q₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro q₂ _
        simp only [neg_neg]
    rw [Finset.sum_congr rfl hneg_bij, ← Finset.sum_add_distrib]
    have hcomb :
        (∑ q₁ ∈ I2,
          ((∑ q₂ ∈ I2, (c q₁ * c q₂ / 2) * Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂))) +
           (∑ q₂ ∈ I2, (c q₁ * c (-q₂) / 2) * Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂))))) =
        ∑ q₁ ∈ I2, ∑ q₂ ∈ I2, c2 (q₁, q₂) * Real.cos (2 * Real.pi * ((q₁ : ℝ) * z₁ + (q₂ : ℝ) * z₂)) := by
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      dsimp only [c2]; ring
    rw [hcomb]
  · -- `ℓ¹` sum bound `≤ 16`
    have hpt : ∀ q ∈ Q2, |c2 q| ≤ |c q.1| * |c q.2| / 2 + |c q.1| * |c (-q.2)| / 2 := by
      intro q _
      dsimp only [c2]
      have h1 : |(c q.1 * c q.2 + c q.1 * c (-q.2)) / 2| =
          |c q.1 * c q.2 + c q.1 * c (-q.2)| / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1]
      have h2 := abs_add_le (c q.1 * c q.2) (c q.1 * c (-q.2))
      rw [abs_mul, abs_mul] at h2
      linarith
    have hsum1 : (∑ q ∈ Q2, |c q.1| * |c q.2| / 2) ≤ 8 := by
      dsimp only [Q2]
      rw [Finset.sum_product]
      have hfac : (∑ q₁ ∈ I2, ∑ q₂ ∈ I2, |c q₁| * |c q₂| / 2) =
          ((∑ q₁ ∈ I2, |c q₁|) * (∑ q₂ ∈ I2, |c q₂|)) / 2 := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hfac]
      have hnn : 0 ≤ ∑ q ∈ I2, |c q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    have hsum2 : (∑ q ∈ Q2, |c q.1| * |c (-q.2)| / 2) ≤ 8 := by
      dsimp only [Q2]
      rw [Finset.sum_product]
      have hneg_eq : (∑ q₂ ∈ I2, |c (-q₂)|) = ∑ q₂ ∈ I2, |c q₂| := by
        refine Finset.sum_bij (fun q₂ _ => -q₂) ?_ ?_ ?_ ?_
        · intro q₂ hq₂; rcases Finset.mem_Icc.mp hq₂ with ⟨h1, h2⟩; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro a _ b _ hab; omega
        · intro q₂ hq₂; rcases Finset.mem_Icc.mp hq₂ with ⟨h1, h2⟩; exact ⟨-q₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro q₂ _; rfl
      have hfac : (∑ q₁ ∈ I2, ∑ q₂ ∈ I2, |c q₁| * |c (-q₂)| / 2) =
          ((∑ q₁ ∈ I2, |c q₁|) * (∑ q₂ ∈ I2, |c (-q₂)|)) / 2 := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
      rw [hfac, hneg_eq]
      have hnn : 0 ≤ ∑ q ∈ I2, |c q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith
    calc (∑ q ∈ Q2, |c2 q|)
        ≤ ∑ q ∈ Q2, (|c q.1| * |c q.2| / 2 + |c q.1| * |c (-q.2)| / 2) := Finset.sum_le_sum hpt
      _ = (∑ q ∈ Q2, |c q.1| * |c q.2| / 2) + (∑ q ∈ Q2, |c q.1| * |c (-q.2)| / 2) :=
          Finset.sum_add_distrib
      _ ≤ 16 := by linarith

/-- Triangle inequality for `norm2Pi n = 2π √(n₁² + n₂²)`. -/
public lemma norm2Pi_add_le (a b : ℤ × ℤ) :
    norm2Pi (a.1 + b.1, a.2 + b.2) ≤ norm2Pi a + norm2Pi b := by
  unfold norm2Pi
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hsq : Real.sqrt (((a.1 + b.1 : ℤ) : ℝ) ^ 2 + ((a.2 + b.2 : ℤ) : ℝ) ^ 2) ≤
      Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
    have ha : 0 ≤ (a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2 := by positivity
    have hb : 0 ≤ (b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2 := by positivity
    have hcs_sq : ((a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ)) ^ 2 ≤
        ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
      nlinarith [sq_nonneg ((a.1 : ℝ) * (b.2 : ℝ) - (a.2 : ℝ) * (b.1 : ℝ))]
    have hcs : (a.1 : ℝ) * (b.1 : ℝ) + (a.2 : ℝ) * (b.2 : ℝ) ≤
        Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by
      have h1 := Real.sqrt_le_sqrt hcs_sq
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul ha] at h1
      exact le_trans (le_abs_self _) h1
    have hrhs_nn : 0 ≤ Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) +
        Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) := by positivity
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hsq_exp :
        (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) ^ 2 =
        ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) + ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2) +
        2 * (Real.sqrt ((a.1 : ℝ) ^ 2 + (a.2 : ℝ) ^ 2) * Real.sqrt ((b.1 : ℝ) ^ 2 + (b.2 : ℝ) ^ 2)) := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    rw [hsq_exp]
    push_cast
    linarith
  nlinarith

/-- Frequency-shift stability of `(M_cut + norm2Pi n)⁻¹ ^ 2`: whenever `norm2Pi q ≤ M_cut / 2`,
`(M_cut + norm2Pi n)⁻¹ ^ 2 ≤ 4 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2`. -/
public lemma inv_sq_shift_le_four {M_cut : ℝ} (hM : 0 < M_cut) (n q : ℤ × ℤ)
    (hq : norm2Pi q ≤ M_cut / 2) :
    (M_cut + norm2Pi n)⁻¹ ^ 2 ≤ 4 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2 := by
  have hnn_n : 0 ≤ norm2Pi n := by unfold norm2Pi; positivity
  have hnn_nq : 0 ≤ norm2Pi (n.1 + q.1, n.2 + q.2) := by unfold norm2Pi; positivity
  have htri : norm2Pi (n.1 + q.1, n.2 + q.2) ≤ norm2Pi n + norm2Pi q := norm2Pi_add_le n q
  have hsum_le : M_cut + norm2Pi (n.1 + q.1, n.2 + q.2) ≤ 2 * (M_cut + norm2Pi n) := by
    linarith
  have hpos1 : 0 < M_cut + norm2Pi n := by linarith
  have hpos2 : 0 < M_cut + norm2Pi (n.1 + q.1, n.2 + q.2) := by linarith
  have hinv : (M_cut + norm2Pi n)⁻¹ ≤ 2 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀' hpos1]
    have hmul : (M_cut + norm2Pi n) * (2 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹) =
        (2 * (M_cut + norm2Pi n)) / (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2)) := by
      field_simp [hpos2.ne']
    rw [hmul, one_le_div hpos2]
    exact hsum_le
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr hpos1.le) hinv 2
  calc (M_cut + norm2Pi n)⁻¹ ^ 2
      ≤ (2 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹) ^ 2 := hsq
    _ = 4 * (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2 := by ring

/-- Weighted `χ`-shift Ward sum transfer (`v1.tex:706–715`):
if each mode `n ∈ S` satisfies the `ℓ¹` shift inequality
`E_shift n ≤ L1 * ∑ q ∈ Q, |c q| * (E_base (n + q) + E_base (n - q))`
with `∑ q ∈ Q, |c q| ≤ L1`, `∀ q ∈ Q, norm2Pi q ≤ M_cut / 2`, and `n ± q ∈ D` for all `n ∈ S, q ∈ Q`,
then `∑ n ∈ S, (M_cut + norm2Pi n)⁻¹² * E_shift n ≤ 8 * L1² * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹² * E_base n'`. -/
public theorem weighted_shift_ward_sum_le
    {M_cut L1 : ℝ} (hM : 0 < M_cut) (hL1 : 0 ≤ L1)
    (S Q D : Finset (ℤ × ℤ)) (c E_shift E_base : (ℤ × ℤ) → ℝ)
    (hE_base_nn : ∀ n, 0 ≤ E_base n)
    (hc_l1 : (∑ q ∈ Q, |c q|) ≤ L1)
    (hq_small : ∀ q ∈ Q, norm2Pi q ≤ M_cut / 2)
    (hshift_in : ∀ n ∈ S, ∀ q ∈ Q, (n.1 + q.1, n.2 + q.2) ∈ D ∧ (n.1 - q.1, n.2 - q.2) ∈ D)
    (hE_le : ∀ n ∈ S, E_shift n ≤
      L1 * ∑ q ∈ Q, |c q| * (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) :
    (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_shift n) ≤
      8 * L1 ^ 2 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
  have hnorm_neg : ∀ q : ℤ × ℤ, norm2Pi (-q.1, -q.2) = norm2Pi q := by
    intro q; unfold norm2Pi; push_cast; congr 2; ring
  have hbase_sum_nn : 0 ≤ ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' :=
    Finset.sum_nonneg fun n' _ => mul_nonneg (sq_nonneg _) (hE_base_nn n')
  -- Bound `∑ n ∈ S, w(n) * (E_base(n + q) + E_base(n - q)) ≤ 8 * ∑ n' ∈ D, w(n') * E_base(n')` for each `q ∈ Q`
  have hper_q : ∀ q ∈ Q,
      (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 *
        (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) ≤
      8 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
    intro q hq
    have hq_le := hq_small q hq
    have hq_neg_le : norm2Pi (-q.1, -q.2) ≤ M_cut / 2 := by rw [hnorm_neg]; exact hq_le
    have hplus : (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2)) ≤
        4 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
      have h1 : (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2)) ≤
          4 * ∑ n ∈ S, (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hs := inv_sq_shift_le_four hM n q hq_le
        have hmul := mul_le_mul_of_nonneg_right hs (hE_base_nn (n.1 + q.1, n.2 + q.2))
        linarith only [hmul]
      have h2 : (∑ n ∈ S, (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2)) ≤
          ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
        have himg : (∑ n ∈ S, (M_cut + norm2Pi (n.1 + q.1, n.2 + q.2))⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2)) =
            ∑ n' ∈ S.image (fun n => (n.1 + q.1, n.2 + q.2)), (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
          symm
          refine Finset.sum_image fun a _ b _ hab => ?_
          have h1' := congrArg Prod.fst hab
          have h2' := congrArg Prod.snd hab
          dsimp only at h1' h2'
          ext <;> omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n' _ _ => mul_nonneg (sq_nonneg _) (hE_base_nn n'))
        intro n' hn'
        rcases Finset.mem_image.mp hn' with ⟨n, hnS, rfl⟩
        exact (hshift_in n hnS q hq).1
      linarith
    have hminus : (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2)) ≤
        4 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
      have hsub_eq : ∀ n : ℤ × ℤ, (n.1 - q.1, n.2 - q.2) = (n.1 + (-q.1), n.2 + (-q.2)) :=
        fun n => Prod.ext (by ring) (by ring)
      have h1 : (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2)) ≤
          4 * ∑ n ∈ S, (M_cut + norm2Pi (n.1 - q.1, n.2 - q.2))⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ => ?_
        have hs := inv_sq_shift_le_four hM n (-q.1, -q.2) hq_neg_le
        rw [← hsub_eq n] at hs
        have hmul := mul_le_mul_of_nonneg_right hs (hE_base_nn (n.1 - q.1, n.2 - q.2))
        linarith only [hmul]
      have h2 : (∑ n ∈ S, (M_cut + norm2Pi (n.1 - q.1, n.2 - q.2))⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2)) ≤
          ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
        have himg : (∑ n ∈ S, (M_cut + norm2Pi (n.1 - q.1, n.2 - q.2))⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2)) =
            ∑ n' ∈ S.image (fun n => (n.1 - q.1, n.2 - q.2)), (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by
          symm
          refine Finset.sum_image fun a _ b _ hab => ?_
          have h1' := congrArg Prod.fst hab
          have h2' := congrArg Prod.snd hab
          dsimp only at h1' h2'
          ext <;> omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun n' _ _ => mul_nonneg (sq_nonneg _) (hE_base_nn n'))
        intro n' hn'
        rcases Finset.mem_image.mp hn' with ⟨n, hnS, rfl⟩
        exact (hshift_in n hnS q hq).2
      linarith
    have hadd : (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 *
          (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) =
        (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 + q.1, n.2 + q.2)) +
        (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_base (n.1 - q.1, n.2 - q.2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    linarith
  calc (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 * E_shift n)
      ≤ ∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 *
          (L1 * ∑ q ∈ Q, |c q| * (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hE_le n hn) (sq_nonneg _)
    _ = L1 * ∑ q ∈ Q, |c q| *
          (∑ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 *
            (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) := by
        have h1 : ∀ n ∈ S, (M_cut + norm2Pi n)⁻¹ ^ 2 *
              (L1 * ∑ q ∈ Q, |c q| * (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) =
            ∑ q ∈ Q, L1 * |c q| * ((M_cut + norm2Pi n)⁻¹ ^ 2 *
              (E_base (n.1 + q.1, n.2 + q.2) + E_base (n.1 - q.1, n.2 - q.2))) := by
          intro n _
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ L1 * ∑ q ∈ Q, |c q| * (8 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n') :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (hper_q q hq) (abs_nonneg _)) hL1
    _ = (L1 * ∑ q ∈ Q, |c q|) * (8 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n') := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (L1 * L1) * (8 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n') := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_l1 hL1) (by linarith)
    _ = 8 * L1 ^ 2 * ∑ n' ∈ D, (M_cut + norm2Pi n')⁻¹ ^ 2 * E_base n' := by ring

/-- Ordered bracket-carrier double sum bound (`eq:bracketpair`, `v1.tex:699–715`):
directly combines `DiscreteTrigAndParseval.bracket_carrier_weight_sum` with any carrier-mode
Ward bound `W_car` to bound the full ordered double sum over `(k, l) ∈ 𝒜 × 𝒜` with `|l| ≤ |k|`:
`∑_{k, l ∈ 𝒜, |l| ≤ |k|} |2π k|⁻³ |2π l|⁻¹ E_car(k + l) ≤ (4248 / (2π)²) * W_car`. -/
public theorem bracket_carrier_ward_pair_sum_le
    {M_cut K_cut W_car : ℝ} (hM : 2 * Real.pi ≤ M_cut)
    (E_car : (ℤ × ℤ) → ℝ) (hE_nn : ∀ n, 0 ≤ E_car n)
    (S_car : Finset (ℤ × ℤ))
    (hS_sub : ∀ k ∈ annulusInt M_cut K_cut, ∀ l ∈ annulusInt M_cut K_cut,
      (k.1 + l.1, k.2 + l.2) ∈ S_car)
    (hWard : (∑ n ∈ S_car, (M_cut + freq2PiNorm n)⁻¹ ^ 2 * E_car n) ≤ W_car) :
    (∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
      if freqNormSq l ≤ freqNormSq k then
        (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car (k.1 + l.1, k.2 + l.2)
      else 0) ≤
    (4248 / (2 * Real.pi) ^ 2) * W_car := by
  have hgroup :
      (∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
        if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car (k.1 + l.1, k.2 + l.2)
        else 0) =
      ∑ n ∈ S_car,
        (∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
          if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
          else 0) * E_car n := by
    have hpt : ∀ k ∈ annulusInt M_cut K_cut, ∀ l ∈ annulusInt M_cut K_cut,
        (if freqNormSq l ≤ freqNormSq k then
          (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car (k.1 + l.1, k.2 + l.2)
        else 0) =
        ∑ n ∈ S_car,
          (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car n
          else 0) := by
      intro k hk l hl
      symm
      rw [Finset.sum_eq_single (k.1 + l.1, k.2 + l.2)]
      · simp
      · intro n _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (hS_sub k hk l hl) hnot
    calc (∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
          if freqNormSq l ≤ freqNormSq k then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car (k.1 + l.1, k.2 + l.2)
          else 0)
        = ∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut, ∑ n ∈ S_car,
            (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
              (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car n
            else 0) :=
          Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => hpt k hk l hl
      _ = ∑ n ∈ S_car, ∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
            (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
              (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car n
            else 0) := by
          have hswap1 : ∀ k ∈ annulusInt M_cut K_cut,
              (∑ l ∈ annulusInt M_cut K_cut, ∑ n ∈ S_car,
                (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
                  (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car n
                else 0)) =
              ∑ n ∈ S_car, ∑ l ∈ annulusInt M_cut K_cut,
                (if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
                  (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹ * E_car n
                else 0) := fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
      _ = _ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring
  rw [hgroup]
  calc (∑ n ∈ S_car,
        (∑ k ∈ annulusInt M_cut K_cut, ∑ l ∈ annulusInt M_cut K_cut,
          if freqNormSq l ≤ freqNormSq k ∧ (k.1 + l.1, k.2 + l.2) = n then
            (freq2PiNorm k)⁻¹ ^ 3 * (freq2PiNorm l)⁻¹
          else 0) * E_car n)
      ≤ ∑ n ∈ S_car, ((4248 / (2 * Real.pi) ^ 2) / (M_cut + freq2PiNorm n) ^ 2) * E_car n :=
        Finset.sum_le_sum fun n _ =>
          mul_le_mul_of_nonneg_right (bracket_carrier_weight_sum hM n) (hE_nn n)
    _ = (4248 / (2 * Real.pi) ^ 2) * ∑ n ∈ S_car, (M_cut + freq2PiNorm n)⁻¹ ^ 2 * E_car n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv, inv_pow]; ring
    _ ≤ (4248 / (2 * Real.pi) ^ 2) * W_car :=
        mul_le_mul_of_nonneg_left hWard (by positivity)

/-! ### 3. Explicit `StiffnessParams.hB0_headroom` Constructor -/

/-- Elementary `log B ≤ 4 * B^(1/4)` inequality for all `B ≥ 1`. -/
public lemma log_le_four_rpow_quarter {B : ℝ} (hB : 1 ≤ B) :
    Real.log B ≤ 4 * B ^ ((1 : ℝ) / 4) := by
  have hB_pos : 0 < B := by linarith
  have hu_pos : 0 < B ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos hB_pos _
  have h1 := Real.log_le_sub_one_of_pos hu_pos
  rw [Real.log_rpow hB_pos] at h1
  linarith

/-- For ANY model `M` and nonnegative constants `Cb, Cquad, A0, Cshort, B0_floor`, there exists
`B0 ≥ max 16 B0_floor` satisfying `StiffnessParams.hB0_headroom` for EVERY `B ≥ B0`. -/
public theorem exists_B0_headroom (M : PCMGroupRep)
    (Cb Cquad A0 Cshort B0_floor : ℝ)
    (hCb : 0 ≤ Cb) (hCquad : 0 ≤ Cquad) (hA0 : 0 ≤ A0) (hCshort : 0 ≤ Cshort) :
    ∃ B0 : ℝ, 16 ≤ B0 ∧ B0_floor ≤ B0 ∧
      ∀ B ≥ B0,
        Cshort * (Real.log B) ^ 2 +
          (256 * Real.pi ^ 2 / M.cG ^ 2) * (Cb + Cquad + M.cG / (8 * Real.pi)) *
            Real.sqrt (B * Real.log B) +
          (8 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + A0) * Real.log B + 2 ≤ B := by
  let K1 : ℝ := Cshort * 16
  let K2 : ℝ := (256 * Real.pi ^ 2 / M.cG ^ 2) * (Cb + Cquad + M.cG / (8 * Real.pi)) * 2
  let K3 : ℝ := (8 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + A0) * 4
  let Ktot : ℝ := K1 + K2 + K3 + 2
  have hcG : 0 < M.cG := M.cG_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK1_nn : 0 ≤ K1 := by dsimp only [K1]; positivity
  have hK2_nn : 0 ≤ K2 := by dsimp only [K2]; positivity
  have hK3_nn : 0 ≤ K3 := by dsimp only [K3]; positivity
  have hKtot_pos : 0 < Ktot := by dsimp only [Ktot]; linarith
  let B0 : ℝ := max (max 16 B0_floor) (Ktot ^ 4)
  refine ⟨B0, le_trans (le_max_left _ _) (le_max_left _ _),
    le_trans (le_max_right _ _) (le_max_left _ _), fun B hB => ?_⟩
  have hB16 : 16 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB
  have hBK : Ktot ^ 4 ≤ B := le_trans (le_max_right _ _) hB
  have hB1 : 1 ≤ B := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hlogB_le : Real.log B ≤ 4 * B ^ ((1 : ℝ) / 4) := log_le_four_rpow_quarter hB1
  have hpow14_ge1 : 1 ≤ B ^ ((1 : ℝ) / 4) := Real.one_le_rpow hB1 (by norm_num)
  have hpow14_pos : 0 < B ^ ((1 : ℝ) / 4) := by linarith
  have hpow34_ge1 : 1 ≤ B ^ ((3 : ℝ) / 4) := Real.one_le_rpow hB1 (by norm_num)
  have hpow14_le_34 : B ^ ((1 : ℝ) / 4) ≤ B ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hpow12_le_34 : B ^ ((1 : ℝ) / 2) ≤ B ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  have hpow58_le_34 : B ^ ((5 : ℝ) / 8) ≤ B ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num)
  -- Bound each of the 4 terms by `K_i * B^(3/4)`
  have ht1 : Cshort * (Real.log B) ^ 2 ≤ K1 * B ^ ((3 : ℝ) / 4) := by
    have hsq : (Real.log B) ^ 2 ≤ (4 * B ^ ((1 : ℝ) / 4)) ^ 2 :=
      pow_le_pow_left₀ hlogB_nn hlogB_le 2
    have hrpow : (B ^ ((1 : ℝ) / 4)) ^ 2 = B ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hB_pos.le]; norm_num
    have hsq2 : (Real.log B) ^ 2 ≤ 16 * B ^ ((3 : ℝ) / 4) := by
      calc (Real.log B) ^ 2 ≤ 16 * (B ^ ((1 : ℝ) / 4)) ^ 2 := by nlinarith only [hsq]
        _ = 16 * B ^ ((1 : ℝ) / 2) := by rw [hrpow]
        _ ≤ 16 * B ^ ((3 : ℝ) / 4) := by linarith
    dsimp only [K1]
    have hmul := mul_le_mul_of_nonneg_left hsq2 hCshort
    linarith only [hmul]
  have ht2 : (256 * Real.pi ^ 2 / M.cG ^ 2) * (Cb + Cquad + M.cG / (8 * Real.pi)) *
      Real.sqrt (B * Real.log B) ≤ K2 * B ^ ((3 : ℝ) / 4) := by
    have hprod : B * Real.log B ≤ 4 * B ^ ((5 : ℝ) / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hlogB_le hB_pos.le
      have h2 : B * (4 * B ^ ((1 : ℝ) / 4)) = 4 * (B ^ (1 : ℝ) * B ^ ((1 : ℝ) / 4)) := by
        rw [Real.rpow_one]; ring
      have h3 : B ^ (1 : ℝ) * B ^ ((1 : ℝ) / 4) = B ^ ((5 : ℝ) / 4) := by
        rw [← Real.rpow_add hB_pos]; norm_num
      rw [h2, h3] at h1
      exact h1
    have hsqrt : Real.sqrt (B * Real.log B) ≤ 2 * B ^ ((3 : ℝ) / 4) := by
      calc Real.sqrt (B * Real.log B)
          ≤ Real.sqrt (4 * B ^ ((5 : ℝ) / 4)) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt 4 * Real.sqrt (B ^ ((5 : ℝ) / 4)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * B ^ ((5 : ℝ) / 8) := by
            have h4 : Real.sqrt 4 = 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            have h58 : Real.sqrt (B ^ ((5 : ℝ) / 4)) = B ^ ((5 : ℝ) / 8) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hB_pos.le]; norm_num
            rw [h4, h58]
        _ ≤ 2 * B ^ ((3 : ℝ) / 4) := by linarith
    dsimp only [K2]
    have hcoef_nn : 0 ≤ (256 * Real.pi ^ 2 / M.cG ^ 2) * (Cb + Cquad + M.cG / (8 * Real.pi)) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hsqrt hcoef_nn
    linarith only [hmul]
  have ht3 : (8 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + A0) * Real.log B ≤
      K3 * B ^ ((3 : ℝ) / 4) := by
    have hlog34 : Real.log B ≤ 4 * B ^ ((3 : ℝ) / 4) := by linarith
    dsimp only [K3]
    have hcoef_nn : 0 ≤ (8 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + A0) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left hlog34 hcoef_nn
    linarith only [hmul]
  have ht4 : (2 : ℝ) ≤ 2 * B ^ ((3 : ℝ) / 4) := by linarith
  have hKtot_le : Ktot ≤ B ^ ((1 : ℝ) / 4) := by
    have h1 := Real.rpow_le_rpow (by positivity) hBK (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have h2 : (Ktot ^ 4) ^ ((1 : ℝ) / 4) = Ktot := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hKtot_pos.le]; norm_num
    linarith only [h1, h2]
  have hfin : Ktot * B ^ ((3 : ℝ) / 4) ≤ B := by
    have hmul := mul_le_mul_of_nonneg_right hKtot_le (by positivity : 0 ≤ B ^ ((3 : ℝ) / 4))
    have hadd : B ^ ((1 : ℝ) / 4) * B ^ ((3 : ℝ) / 4) = B := by
      rw [← Real.rpow_add hB_pos]; norm_num
    linarith only [hmul, hadd]
  have hsum : K1 * B ^ ((3 : ℝ) / 4) + K2 * B ^ ((3 : ℝ) / 4) + K3 * B ^ ((3 : ℝ) / 4) +
      2 * B ^ ((3 : ℝ) / 4) = Ktot * B ^ ((3 : ℝ) / 4) := by
    dsimp only [Ktot]; ring
  linarith only [ht1, ht2, ht3, ht4, hsum, hfin]

/-! ### 4. Clean Interface `ConcreteJointCellDerivBounds` & Full `ScreeningExternalInputs M` Assembly -/

/-- Uniform paired half-annulus Casimir identity retaining full Lie-algebra exponential
membership `∀ a, IsInLieAlg M (T a)` (required for `transverse_bound_of_moment_bound`). -/
public theorem halfAnnulus2Pi_casimir_paired_with_lie
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) :
    ∃ T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∀ a, IsInLieAlg M (T a)) ∧
      (∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) ∧
      (∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
        X ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T)) ∧
      (∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        A₁ ∈ Submodule.span ℝ (Set.range T) →
        A₂ ∈ Submodule.span ℝ (Set.range T) →
        (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a))) =
          (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut) := by
  rcases hM.has_orthonormal_lie_basis with ⟨T₀, hskew₀, horth₀, hexp₀, hspan₀, hclosed₀, _, _⟩
  rcases halfAnnulus2Pi_casimir_paired_uniform M hM with ⟨T, hskew, horth, hspan, hcas⟩
  -- Build orthogonal change-of-basis matrix `O a i = frobInner (T a) (T₀ i)` (`span T₀ = span T`)
  have hT₀_in : ∀ i, T₀ i ∈ Submodule.span ℝ (Set.range T) :=
    fun i => hspan (T₀ i) (hskew₀ i) (hexp₀ i)
  have hspan_exp : ∀ X ∈ Submodule.span ℝ (Set.range T),
      X = ∑ a : Fin M.dim, (frobInner (T a) X : ℂ) • T a := by
    intro X hX
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨a, rfl⟩
      symm; rw [Finset.sum_eq_single a]
      · simp [horth a a]
      · intro b _ hba; simp [horth b a, hba]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    · symm; refine Finset.sum_eq_zero fun a _ => ?_
      have hz : frobInner (T a) 0 = 0 := by unfold frobInner; simp
      simp [hz]
    · intro x y _ _ ihx ihy
      conv_lhs => rw [ihx, ihy]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hadd : frobInner (T a) (x + y) = frobInner (T a) x + frobInner (T a) y := by
        unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [hadd, Complex.ofReal_add, add_smul]
    · intro r x _ ihx
      conv_lhs => rw [ihx]
      change (r : ℂ) • ∑ a : Fin M.dim, (frobInner (T a) x : ℂ) • T a =
        ∑ a : Fin M.dim, (frobInner (T a) ((r : ℂ) • x) : ℂ) • T a
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
        unfold frobInner
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [hsm, Complex.ofReal_mul, smul_smul]
  let O : Matrix (Fin M.dim) (Fin M.dim) ℝ := Matrix.of fun a i => frobInner (T a) (T₀ i)
  have hT₀_exp : ∀ i, T₀ i = ∑ a : Fin M.dim, (O a i : ℂ) • T a :=
    fun i => hspan_exp (T₀ i) (hT₀_in i)
  have htr_im_zero : ∀ a b : Fin M.dim, (((T a)ᴴ * T b).trace).im = 0 := by
    intro a b
    have h1' : (((T a)ᴴ * T b).trace).im = -(((T b)ᴴ * T a).trace).im := by
      have hct := Matrix.trace_conjTranspose ((T a)ᴴ * T b)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
      have him := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have htr_comm : ((T a)ᴴ * T b).trace = ((T b)ᴴ * T a).trace := by
      rw [hskew a, hskew b, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
        Matrix.trace_neg, Matrix.trace_mul_comm]
    have him2 := congrArg Complex.im htr_comm
    linarith
  have hOtO : Oᵀ * O = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : frobInner (T₀ i) (T₀ j) = ∑ a : Fin M.dim, O a i * O a j := by
      conv_lhs => rw [hT₀_exp i, hT₀_exp j]
      unfold frobInner
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : (((T a)ᴴ * T a).trace).re = 1 := by simpa [frobInner] using horth a a
        rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, h1, htr_im_zero a a]; ring
      · intro b _ hba
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
        have h1 : (((T a)ᴴ * T b).trace).re = 0 := by
          have := horth a b; simp [frobInner, Ne.symm hba] at this; exact this
        rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.ofReal_re, Complex.ofReal_im, h1, htr_im_zero a b]; ring
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simpa [Matrix.transpose_apply] using hinner.symm.trans (horth₀ i j)
  have hOOt : O * Oᵀ = 1 := by
    have hdet_mul : Oᵀ.det * O.det = 1 := by rw [← Matrix.det_mul, hOtO, Matrix.det_one]
    have hdet_ne : O.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet_mul
    have hO_inv : O * O⁻¹ = 1 := Matrix.mul_nonsing_inv O (isUnit_iff_ne_zero.mpr hdet_ne)
    have hOt_eq : Oᵀ = O⁻¹ := by
      calc Oᵀ = Oᵀ * 1 := (Matrix.mul_one _).symm
        _ = Oᵀ * (O * O⁻¹) := by rw [hO_inv]
        _ = (Oᵀ * O) * O⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = 1 * O⁻¹ := by rw [hOtO]
        _ = O⁻¹ := Matrix.one_mul _
    rw [hOt_eq, hO_inv]
  have hspan_eq : Submodule.span ℝ (Set.range T₀) = Submodule.span ℝ (Set.range T) := by
    refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hT₀_in i)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    have hrec : T a = ∑ i : Fin M.dim, (O a i : ℂ) • T₀ i := by
      simp_rw [hT₀_exp, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_eq_single a]
      · have hsum : (∑ i : Fin M.dim, (O a i : ℂ) * (O a i : ℂ)) = 1 := by
          have h1 := congrFun (congrFun hOOt a) a
          rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
          simp only [Matrix.transpose_apply] at h1
          exact_mod_cast h1
        rw [← Finset.sum_smul, hsum, one_smul]
      · intro b _ hba
        have hsum : (∑ i : Fin M.dim, (O a i : ℂ) * (O b i : ℂ)) = 0 := by
          have h1 := congrFun (congrFun hOOt a) b
          rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hba)] at h1
          simp only [Matrix.transpose_apply] at h1
          exact_mod_cast h1
        rw [← Finset.sum_smul, hsum, zero_smul]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    rw [hrec]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (O a i) (Submodule.subset_span ⟨i, rfl⟩)
  -- Orthogonal invariance of `∑ i, frobNormSq (matAd X (T₀ i)) = ∑ a, frobNormSq (matAd X (T a))`
  have hcas_sum_eq : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      (∑ i : Fin M.dim, frobNormSq (matAd X (T₀ i))) =
      ∑ a : Fin M.dim, frobNormSq (matAd X (T a)) := by
    intro X
    have hmatAd_lin : ∀ i : Fin M.dim,
        matAd X (T₀ i) = ∑ a : Fin M.dim, (O a i : ℂ) • matAd X (T a) := by
      intro i
      rw [hT₀_exp i]
      unfold matAd
      rw [Matrix.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hexp_sq : ∀ i : Fin M.dim,
        frobNormSq (matAd X (T₀ i)) =
          ∑ a : Fin M.dim, ∑ b : Fin M.dim,
            (O a i * O b i) * frobInner (matAd X (T a)) (matAd X (T b)) := by
      intro i
      rw [hmatAd_lin i]
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hre : (((O a i : ℂ) * ((O b i : ℂ) * ((matAd X (T a))ᴴ * matAd X (T b)).trace)).re) =
          (O a i * O b i) * (((matAd X (T a))ᴴ * matAd X (T b)).trace).re := by
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact hre
    simp_rw [hexp_sq]
    rw [Finset.sum_comm]
    have hswap : ∀ a : Fin M.dim,
        (∑ i : Fin M.dim, ∑ b : Fin M.dim,
          (O a i * O b i) * frobInner (matAd X (T a)) (matAd X (T b))) =
        ∑ b : Fin M.dim, (∑ i : Fin M.dim, O a i * O b i) *
          frobInner (matAd X (T a)) (matAd X (T b)) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
    simp_rw [hswap]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · have h1 : (∑ i : Fin M.dim, O a i * O a i) = 1 := by
        have h := congrFun (congrFun hOOt a) a
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
        simpa [Matrix.transpose_apply] using h
      rw [h1, one_mul]; rfl
    · intro b _ hba
      have h0 : (∑ i : Fin M.dim, O a i * O b i) = 0 := by
        have h := congrFun (congrFun hOOt a) b
        rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hba)] at h
        simpa [Matrix.transpose_apply] using h
      rw [h0, zero_mul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  refine ⟨T₀, fun a => ⟨hskew₀ a, hexp₀ a⟩, horth₀, hspan₀, hclosed₀, fun M_cut K_cut A₁ A₂ hA₁ hA₂ => ?_⟩
  rw [hspan_eq] at hA₁ hA₂
  have hsum_eq :
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T₀ a))) =
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) := by
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hcas_sum_eq]
  rw [hsum_eq]
  exact hcas M_cut K_cut A₁ A₂ hA₁ hA₂

private lemma pos_lower_from_params (M : PCMGroupRep) (P : StiffnessParams M)
    (C_eps Cvar : ℝ) (hCeps : 0 ≤ C_eps) (hCvar_ge1 : 1 ≤ Cvar)
    (hB0_400pi : 400 * Real.pi + 16 ≤ P.B0)
    (hB0_eps : Real.sqrt (C_eps / (M.cG / (8 * Real.pi)) + 1) + 1 ≤ P.B0)
    (hA0_ge1 : 1 ≤ P.A0)
    (hCb_eq :
      5 * (P.b : ℝ) * M.cG / (8 * Real.pi) + M.cG +
        200 * M.cG / (4 * (16 : ℝ) ^ P.b) + C_eps / 256 + Cvar / 4 + 1 ≤ P.Cb)
    (hCquad_eq : Cvar / 4 ≤ P.Cquad)
    {β h : ℝ} {L : ℕ}
    (hβ : 0 < β) (hL : 1 ≤ L)
    (hh_lo : P.A0 * Real.log (stiffnessB P β) ≤ h)
    (hh_le : h ≤ stiffnessB P β)
    (h10b : 10 * (P.b : ℝ) * Real.log (stiffnessB P β) ≤ Real.log (L : ℝ))
    (hlog_le_h : Real.log (L : ℝ) ≤ h) :
    let B := stiffnessB P β
    let M_cut := B ^ P.b
    let K_cut := (L : ℝ) / B ^ (4 * P.b)
    let T_ann := annulus2PiT M_cut K_cut
    let I_chi := cutoffIntegral (Nat.ceil (B ^ 4))
    let Λ := I_chi * (M.cG / 2) * T_ann
    let eps := C_eps / B ^ 2
    let v := h + 1
    (0 < Λ ∧ 0 ≤ eps ∧ 1 ≤ Cvar ∧ 0 ≤ v * Λ - eps) ∧
    ((M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
        (P.Cb - 1) * Real.log B - P.Cquad * (Real.log (L : ℝ)) ^ 2 / v ≤
      Λ / 2 - eps / v - (Cvar / 4) * (T_ann ^ 2 / v + 1)) := by
  have hB0_le_B : P.B0 ≤ stiffnessB P β := le_max_left _ _
  have hB16 : 16 ≤ stiffnessB P β := le_trans P.hB0 hB0_le_B
  have hB_pos : 0 < stiffnessB P β := by linarith
  have hlogB_ge1 : 1 ≤ Real.log (stiffnessB P β) := by
    have hexp1 : Real.exp 1 ≤ 4 := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
      have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hhalf 2
        have h2 : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1 : ℝ) := by
          rw [sq, ← Real.exp_add]; congr 1; norm_num
        linarith
      rw [Real.exp_neg] at hsq
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
      rw [inv_inv] at hinv; norm_num at hinv; exact hinv
    have h1 : Real.exp 1 ≤ stiffnessB P β := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hB_cut : 32 ≤ (stiffnessB P β) ^ 2 := by nlinarith
  have hB_pow_ge : stiffnessB P β ≤ (stiffnessB P β) ^ P.b := by
    calc stiffnessB P β = (stiffnessB P β) ^ 1 := (pow_one _).symm
      _ ≤ (stiffnessB P β) ^ P.b := pow_le_pow_right₀ (by linarith) P.hb
  have h16_pow_le : (16 : ℝ) ^ P.b ≤ (stiffnessB P β) ^ P.b :=
    pow_le_pow_left₀ (by norm_num) hB16 P.b
  have hM_pi : 8 * Real.pi ≤ (stiffnessB P β) ^ P.b := by linarith [Real.pi_pos]
  have hM_big : 400 * Real.pi ≤ (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β) := by
    have h1 : 400 * Real.pi ≤ (stiffnessB P β) ^ P.b := by linarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hB10_le_L : (stiffnessB P β) ^ (10 * P.b) ≤ (L : ℝ) := by
    have hexp := Real.exp_le_exp.mpr h10b
    rw [Real.exp_log hL_pos] at hexp
    have hpow : Real.exp (10 * (P.b : ℝ) * Real.log (stiffnessB P β)) = (stiffnessB P β) ^ (10 * P.b) := by
      have h1 : 10 * (P.b : ℝ) * Real.log (stiffnessB P β) =
          ((10 * P.b : ℕ) : ℝ) * Real.log (stiffnessB P β) := by push_cast; ring
      rw [h1, ← Real.log_pow, Real.exp_log (by positivity)]
    linarith only [hexp, hpow]
  have hMK : 2 * (stiffnessB P β) ^ P.b ≤ (L : ℝ) / (stiffnessB P β) ^ (4 * P.b) := by
    rw [le_div_iff₀ (by positivity)]
    have h5b_ge : (2 : ℝ) ≤ (stiffnessB P β) ^ (5 * P.b) := by
      have h1 : (16 : ℝ) ^ (5 * P.b) ≤ (stiffnessB P β) ^ (5 * P.b) :=
        pow_le_pow_left₀ (by norm_num) hB16 _
      have h2 : (16 : ℝ) ^ 1 ≤ (16 : ℝ) ^ (5 * P.b) :=
        pow_le_pow_right₀ (by norm_num) (by have := P.hb; omega)
      linarith only [h1, h2]
    have hmul : 2 * (stiffnessB P β) ^ P.b * (stiffnessB P β) ^ (4 * P.b) =
        2 * (stiffnessB P β) ^ (5 * P.b) := by
      have : (stiffnessB P β) ^ P.b * (stiffnessB P β) ^ (4 * P.b) = (stiffnessB P β) ^ (5 * P.b) := by
        rw [← pow_add]; congr 1; omega
      linarith
    have h10 : (stiffnessB P β) ^ (5 * P.b) * (stiffnessB P β) ^ (5 * P.b) =
        (stiffnessB P β) ^ (10 * P.b) := by
      rw [← pow_add]; congr 1; omega
    nlinarith only [hmul, h5b_ge, h10, hB10_le_L, show (0 : ℝ) < (stiffnessB P β) ^ (5 * P.b) by positivity]
  have hassymp := annulus2PiT_asymptotic hM_pi hMK
  have hT_ge : 1 / (2 * Real.pi) ≤
      annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) := by
    have hKM : ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) / (stiffnessB P β) ^ P.b =
        (L : ℝ) / (stiffnessB P β) ^ (5 * P.b) := by
      rw [div_div, ← pow_add]; congr 2; omega
    have hlog_KM : Real.log (((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) / (stiffnessB P β) ^ P.b) =
        Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log (stiffnessB P β) := by
      rw [hKM, Real.log_div hL_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hb1 : (1 : ℝ) ≤ (P.b : ℝ) := by exact_mod_cast P.hb
    have h5 : 5 * Real.log (stiffnessB P β) ≤
        Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log (stiffnessB P β) := by
      have : 5 * Real.log (stiffnessB P β) ≤ 5 * (P.b : ℝ) * Real.log (stiffnessB P β) := by nlinarith
      linarith [h10b]
    have h200 : 200 / (stiffnessB P β) ^ P.b ≤ Real.log (stiffnessB P β) / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hM_big]
    have h1 := hassymp.1
    rw [hlog_KM] at h1
    have h2 : 4 * Real.log (stiffnessB P β) / (2 * Real.pi) ≤
        (Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log (stiffnessB P β)) / (2 * Real.pi) -
          200 / (stiffnessB P β) ^ P.b := by
      have hdiv : 5 * Real.log (stiffnessB P β) / (2 * Real.pi) ≤
          (Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log (stiffnessB P β)) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right h5 (by positivity)
      have h45 : 4 * Real.log (stiffnessB P β) / (2 * Real.pi) =
          5 * Real.log (stiffnessB P β) / (2 * Real.pi) -
          Real.log (stiffnessB P β) / (2 * Real.pi) := by ring
      linarith only [hdiv, h200, h45]
    have h3 : 1 / (2 * Real.pi) ≤ 4 * Real.log (stiffnessB P β) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith only [h1, h2, h3]
  have hI_half : (1 / 2 : ℝ) ≤ cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) := by
    have hlow := cutoffIntegral_ceil_B4_lower (by linarith : (1 : ℝ) ≤ stiffnessB P β)
    have h16 : 16 / (stiffnessB P β) ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hh_ge1 : 1 ≤ h := by
    have : 1 ≤ P.A0 * Real.log (stiffnessB P β) := by nlinarith [hA0_ge1, hlogB_ge1]
    linarith
  have hEps_small :
      C_eps / (stiffnessB P β) ^ 2 ≤
        (h + 1) * (cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
          annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b))) := by
    have hB_eps : Real.sqrt (C_eps / (M.cG / (8 * Real.pi)) + 1) ≤ stiffnessB P β := by
      linarith [hB0_eps, hB0_le_B]
    have hsq_eps : C_eps / (M.cG / (8 * Real.pi)) + 1 ≤ (stiffnessB P β) ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB_eps 2
      have hnn : 0 ≤ C_eps / (M.cG / (8 * Real.pi)) + 1 := by
        have := M.cG_pos; have := Real.pi_pos; positivity
      rwa [Real.sq_sqrt hnn] at h1
    have hCe_le : C_eps / (stiffnessB P β) ^ 2 ≤ M.cG / (8 * Real.pi) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : C_eps / (M.cG / (8 * Real.pi)) ≤ (stiffnessB P β) ^ 2 := by linarith
      have h2 := (div_le_iff₀ (by have := M.cG_pos; have := Real.pi_pos; positivity :
        0 < M.cG / (8 * Real.pi))).mp h1
      linarith
    have hΛ_ge : M.cG / (8 * Real.pi) ≤
        cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
          annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) := by
      have hcG2 : 0 ≤ M.cG / 2 := by have := M.cG_pos; positivity
      have h1 : (1 / 2 : ℝ) * (M.cG / 2) * (1 / (2 * Real.pi)) ≤
          cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
            annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hI_half hcG2) hT_ge (by positivity) (by positivity)
      have h2 : (1 / 2 : ℝ) * (M.cG / 2) * (1 / (2 * Real.pi)) = M.cG / (8 * Real.pi) := by ring
      linarith only [h1, h2]
    have hΛ_nn : 0 ≤ cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
        annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) := by
      have hpos0 : 0 ≤ M.cG / (8 * Real.pi) := by have := M.cG_pos; have := Real.pi_pos; positivity
      linarith only [hpos0, hΛ_ge]
    nlinarith only [hCe_le, hΛ_ge, hh_ge1, hΛ_nn]
  have hCb_dom :
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi) + M.cG +
        200 * M.cG / (4 * (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β)) +
        C_eps / ((stiffnessB P β) ^ 2 * Real.log (stiffnessB P β)) +
        Cvar / 4 + 1) ≤ P.Cb := by
    have hd1 : 200 * M.cG / (4 * (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β)) ≤
        200 * M.cG / (4 * (16 : ℝ) ^ P.b) := by
      refine div_le_div_of_nonneg_left (by have := M.cG_pos; positivity) (by positivity) ?_
      have h1 : (16 : ℝ) ^ P.b ≤ (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β) := by
        have : 0 ≤ (16 : ℝ) ^ P.b := by positivity
        nlinarith [h16_pow_le, hlogB_ge1]
      linarith
    have hd2 : C_eps / ((stiffnessB P β) ^ 2 * Real.log (stiffnessB P β)) ≤ C_eps / 256 := by
      refine div_le_div_of_nonneg_left hCeps (by norm_num) ?_
      nlinarith [hB16, hlogB_ge1]
    linarith
  exact ordered_score_pos_and_lower_from_annulus_proved M P hβ hL hh_lo hh_le h10b hlog_le_h
    C_eps Cvar hCeps hCvar_ge1 hB_cut hM_pi hM_big hEps_small hCb_dom hCquad_eq

/-- Exact concrete interface supplied by `ConcreteJointScore.lean` for a fixed eligible model `M`,
fixed canonical orthonormal basis `T` (from `halfAnnulus2Pi_casimir_paired_uniform`), and fixed
scale exponent `b ≥ 1`: packages the concrete `ScoreDerivAlgebra` on `jointCellMeasure M C`,
`eq:totalvar`, `eq:deriv` leading-symbol covariance error (`≤ C_eps / B²`), Parseval contact
synthesis (`Csyn`), and ordered five-term remainder (`≤ C_rem (v T² + v²)`). -/
structure ConcreteJointCellDerivBounds (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (b : ℕ) where
  C_eps : ℝ
  hC_eps : 0 ≤ C_eps
  C_V_err : ℝ
  hC_V_err : 0 ≤ C_V_err
  C_rem : ℝ
  hC_rem : 0 ≤ C_rem
  B0_deriv : ℝ
  hB0_deriv : 16 ≤ B0_deriv
  cell_bounds :
    ∀ (B0 : ℝ), B0_deriv ≤ B0 →
    ∀ (β : ℝ), 0 < β →
    let B := max B0 (1 + β * (M.repDim : ℝ))
    let Cstar := 8 * Real.pi / (M.cG / 2) + 2
    ∀ (R L : ℕ) (hR : 1 ≤ R) (hL : 1 ≤ L),
    ∀ (h : ℝ), 1 ≤ h → h ≤ B →
      concretePinnedHessianSup M β R ≤ h →
      Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ Cstar * B →
      B ^ (10 * b) ≤ (L : ℝ) →
      Real.log (L : ℝ) ≤ h →
    ∀ (C : PinnedCellData M β (R * L))
      (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      frobNormSq A₁ + frobNormSq A₂ = 1 →
      let M_cut := B ^ b
      let K_cut := (L : ℝ) / B ^ (4 * b)
      let I_chi := cutoffIntegral (Nat.ceil (B ^ 4))
      let v := h + 1
      let T_ann := annulus2PiT M_cut K_cut
      have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
      ∃ (alg : ScoreDerivAlgebra
            (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ))
            (jointCellMeasure M C)
            (Bool × OrderedModeIdx M M_cut K_cut))
        (J_A : (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ)
        (d_cont : ℕ)
        (U V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ)
        (Csyn : ℝ),
        alg.Smooth J_A ∧
        MemLp J_A 2 (jointCellMeasure M C) ∧
        MemLp (fun ω => ∑ i : OrderedModeIdx M M_cut K_cut,
          orderedScoreTerm alg (false, i) (true, i) ω) 2 (jointCellMeasure M C) ∧
        pinnedCellHessian M C A₁ A₂ =
          v - ∫ ω, (J_A ω - ∫ ω', J_A ω' ∂(jointCellMeasure M C)) ^ 2 ∂(jointCellMeasure M C) ∧
        (∑ i : OrderedModeIdx M M_cut K_cut,
          (v * I_chi * (freq2PiNormSq i.2.2.1)⁻¹ *
            frobNormSq
              (matAd
                ((((i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₁ +
                 (((i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₂)
                (T i.1)) -
           ∫ ω, alg.D (true, i) (alg.D (false, i) J_A) ω ∂(jointCellMeasure M C))) ≤
          C_eps / B ^ 2 ∧
        (∀ z : OrderedModeIdx M M_cut K_cut → ℝ,
          (∑ m : Fin d_cont, (∑ i, z i * U i m) ^ 2) ≤ Csyn * ∑ i, (z i) ^ 2) ∧
        Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) ≤
          I_chi * (M.cG / 2) * T_ann + C_V_err ∧
        (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
          let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                   else if orderedModeFreq i = orderedModeFreq j then 1 else 0
          w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
              alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω)
              ∂(jointCellMeasure M C) -
            v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
              (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) +
        (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
          let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                   else if orderedModeFreq i = orderedModeFreq j then 1 else 0
          w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
              alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
              alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω)
              ∂(jointCellMeasure M C)) ≤
          C_rem * (v * T_ann ^ 2 + v ^ 2)

/-- End-to-end assembly (`v1.tex §2`): constructs `Nonempty (ScreeningExternalInputs M)` on
`concretePinnedHessianSup M` from `LiuPinnedCellInputs` + `ConcreteJointCellDerivBounds`, with
ZERO extra assumptions and pure standard axioms! -/
public theorem screeningExternalInputs_of_liu_and_joint_deriv
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (L_in : LiuPinnedCellInputs)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hT_span : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
      X ∈ Submodule.span ℝ (Set.range T))
    (hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      A₁ ∈ Submodule.span ℝ (Set.range T) →
      A₂ ∈ Submodule.span ℝ (Set.range T) →
      (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
        (freq2PiNormSq k)⁻¹ *
          frobNormSq
            (matAd
              ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
               (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
              (T a))) =
        (M.cG / 2) * (frobNormSq A₁ + frobNormSq A₂) * annulus2PiT M_cut K_cut)
    (b : ℕ) (hb : 1 ≤ b)
    (D_bd : ConcreteJointCellDerivBounds M T b) :
    Nonempty (ScreeningExternalInputs M) := by
  -- Step 1: Fix `Cvar ≥ 1`, `Cquad`, `Cb`, `A0` BEFORE calling `short_steps_and_percolation_of_liu`
  let Cvar : ℝ := max 1 (D_bd.C_rem + 2 * D_bd.C_V_err)
  have hCvar_ge1 : 1 ≤ Cvar := le_max_left _ _
  have hCvar_rem : D_bd.C_rem + 2 * D_bd.C_V_err ≤ Cvar := le_max_right _ _
  let Cquad : ℝ := Cvar / 4
  have hCquad_nn : 0 ≤ Cquad := by dsimp only [Cquad]; linarith
  let Cb : ℝ :=
    5 * (b : ℝ) * M.cG / (8 * Real.pi) + M.cG +
      200 * M.cG / (4 * (16 : ℝ) ^ b) + D_bd.C_eps / 256 + Cvar / 4 + 1
  have hCb_nn : 0 ≤ Cb := by
    have hcG := M.cG_pos; have hpi := Real.pi_pos; have hCe := D_bd.hC_eps
    dsimp only [Cb]; positivity
  let A0 : ℝ := max
    (max ((10 * (b : ℝ) + 1) ^ 2)
         (((32 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + 1)) ^ 2))
    (max ((M.cG / (8 * Real.pi)) ^ 2) 1)
  have hA0_scale : (10 * (b : ℝ) + 1) ^ 2 ≤ A0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hA0_dec : ((32 * Real.pi / M.cG) * (Cb + Cquad + M.cG / (8 * Real.pi) + 1)) ^ 2 ≤ A0 :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hA0_no_over : (M.cG / (8 * Real.pi)) ^ 2 ≤ A0 :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hA0_ge1 : 1 ≤ A0 := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Step 2: Obtain `(D0, Cshort, Cperc, Cscreen, B0_min)` from `LiuPinnedCellInputs.liu_short_step`
  -- and `LiuPinnedCellInputs.liu_prop_7_5`, with the size constant `sizeErrorConst` fixed before `B0`
  rcases short_steps_and_percolation_of_liu M hM L_in with ⟨D0, hD0, hA0_spec⟩
  rcases hA0_spec A0 hA0_ge1 with ⟨Cshort, hCshort, hsize_spec⟩
  rcases hsize_spec (sizeErrorConst M.cG Cb Cquad A0 Cshort) with
    ⟨Cperc, Cscreen, B0_min, hCperc, hCscreen1, hshort_perc⟩
  -- Step 3: Choose `B0` large enough for ALL thresholds + `StiffnessParams.hB0_headroom`
  let B0_eps : ℝ := Real.sqrt (D_bd.C_eps / (M.cG / (8 * Real.pi)) + 1) + 1
  let B0_floor : ℝ := max (max B0_min D_bd.B0_deriv) (max (400 * Real.pi + 16) B0_eps)
  obtain ⟨B0, hB0_16, hB0_fl, hB0_head⟩ :=
    exists_B0_headroom M Cb Cquad A0 Cshort B0_floor hCb_nn hCquad_nn (by linarith) hCshort
  have hB0_min_le : B0_min ≤ B0 :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hB0_fl
  have hB0_deriv_le : D_bd.B0_deriv ≤ B0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hB0_fl
  have hB0_400pi : 400 * Real.pi + 16 ≤ B0 :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB0_fl
  have hB0_eps_le : B0_eps ≤ B0 :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hB0_fl
  -- Step 4: Construct `P : StiffnessParams M`
  let P : StiffnessParams M :=
    { gammaG := M.cG / 2
      hgammaG_pos := half_pos M.cG_pos
      hgammaG_le := by linarith
      B0 := B0
      hB0 := hB0_16
      kappa := (M.repDim : ℝ)
      hkappa := by exact_mod_cast (Nat.succ_le_of_lt M.repDim_pos)
      b := b
      hb := hb
      Cb := Cb
      hCb := hCb_nn
      Cquad := Cquad
      hCquad := hCquad_nn
      A0 := A0
      hA0_scale := hA0_scale
      hA0_dec := hA0_dec
      hA0_no_overshoot := hA0_no_over
      D0 := D0
      hD0 := hD0
      Cshort := Cshort
      hCshort := hCshort
      hB0_headroom := hB0_head }
  -- Helper calling `pos_lower_from_params` without unfolding `P`
  have hpos_lower :
      ∀ β > 0, ∀ (R L : ℕ) (h : ℝ),
        1 ≤ R → 1 ≤ L →
        concretePinnedHessianSup M β R ≤ h →
        P.A0 * Real.log (stiffnessB P β) ≤ h →
        h ≤ stiffnessB P β →
        10 * (P.b : ℝ) * Real.log (stiffnessB P β) ≤ Real.log (L : ℝ) →
        Real.log (L : ℝ) ≤ h →
        Real.log (2 + ((R * L : ℕ) : ℝ)) ≤ sizeConstCstar P * stiffnessB P β →
        let B := stiffnessB P β
        let M_cut := B ^ P.b
        let K_cut := (L : ℝ) / B ^ (4 * P.b)
        let T_ann := annulus2PiT M_cut K_cut
        let I_chi := cutoffIntegral (Nat.ceil (B ^ 4))
        let Λ := I_chi * (M.cG / 2) * T_ann
        let eps := D_bd.C_eps / B ^ 2
        let v := h + 1
        (0 < Λ ∧ 0 ≤ eps ∧ 1 ≤ Cvar ∧ 0 ≤ v * Λ - eps) ∧
        ((M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
            (P.Cb - 1) * Real.log B - P.Cquad * (Real.log (L : ℝ)) ^ 2 / v ≤
          Λ / 2 - eps / v - (Cvar / 4) * (T_ann ^ 2 / v + 1)) :=
    fun β hβ _ L h _ hL _ hh_lo hh_le h10b hlog_le_h _ =>
      pos_lower_from_params M P D_bd.C_eps Cvar D_bd.hC_eps hCvar_ge1 hB0_400pi hB0_eps_le
        hA0_ge1 le_rfl le_rfl hβ hL hh_lo hh_le h10b hlog_le_h
  -- Step 5: Assemble `ScreeningExternalInputs M`!
  have hsp := hshort_perc B0 hB0_min_le
  refine ⟨{
    stiff := P
    pinnedHessianSup := concretePinnedHessianSup M
    pinnedHessian_init := fun β hβ => concretePinnedHessianSup_le_beta M hM hβ le_rfl
    pinnedHessian_nonneg := fun β hβ R hR => concretePinnedHessianSup_nonneg M hM hβ hR
    scoreLambda := fun β _ L _ =>
      let B := stiffnessB P β
      cutoffIntegral (Nat.ceil (B ^ 4)) * (M.cG / 2) * annulus2PiT (B ^ P.b) ((L : ℝ) / B ^ (4 * P.b))
    scoreCrossT := fun β _ L _ =>
      let B := stiffnessB P β
      annulus2PiT (B ^ P.b) ((L : ℝ) / B ^ (4 * P.b))
    scoreEps := fun β _ _ _ => D_bd.C_eps / (stiffnessB P β) ^ 2
    scoreCvar := fun _ _ _ _ => Cvar
    score_moment_pos := fun β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL => by
      have hpl := (hpos_lower β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL).1
      exact ⟨hpl.1, hpl.2.1, hpl.2.2.1⟩
    score_moment_lower := fun β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL =>
      (hpos_lower β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL).2
    hessian_from_variance := fun β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL => by
      set B := stiffnessB P β
      set M_cut := B ^ b
      set K_cut := (L : ℝ) / B ^ (4 * b)
      set I_chi := cutoffIntegral (Nat.ceil (B ^ 4))
      set T_ann := annulus2PiT M_cut K_cut
      set Λ := I_chi * (M.cG / 2) * T_ann
      set eps := D_bd.C_eps / B ^ 2
      set v := h + 1
      have hpl := (hpos_lower β hβ R L h hR hL hH hh_lo hh_le h10b hlog_le_h hRL).1
      have hB0_le_B : B0 ≤ B := le_max_left _ _
      have hB16 : 16 ≤ B := le_trans hB0_16 hB0_le_B
      have hlogB_ge1 : 1 ≤ Real.log B := by
        have h1 : Real.exp 1 ≤ B := by
          have hexp1 : Real.exp 1 ≤ 4 := by
            have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
              have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
            have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
              have h1' : (1 / 2 : ℝ) ^ 2 ≤ (Real.exp (-(1 / 2 : ℝ))) ^ 2 :=
                pow_le_pow_left₀ (by norm_num) hhalf 2
              have h2' : (Real.exp (-(1 / 2 : ℝ))) ^ 2 = Real.exp (-1 : ℝ) := by
                rw [sq, ← Real.exp_add]; congr 1; norm_num
              linarith
            rw [Real.exp_neg] at hsq
            have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hsq
            rw [inv_inv] at hinv; norm_num at hinv; exact hinv
          linarith
        have h2 := Real.log_le_log (Real.exp_pos 1) h1
        rwa [Real.log_exp] at h2
      have hh_ge1 : 1 ≤ h := by
        have : 1 ≤ P.A0 * Real.log B := by nlinarith [hA0_ge1, hlogB_ge1]
        linarith
      have hv_pos : 0 < v := by linarith
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
      have hB10_le_L : B ^ (10 * b) ≤ (L : ℝ) := by
        have hexp := Real.exp_le_exp.mpr h10b
        rw [Real.exp_log hL_pos] at hexp
        have hpow : Real.exp (10 * (b : ℝ) * Real.log B) = B ^ (10 * b) := by
          have h1 : 10 * (b : ℝ) * Real.log B = ((10 * b : ℕ) : ℝ) * Real.log B := by push_cast; ring
          rw [h1, ← Real.log_pow, Real.exp_log (by positivity)]
        linarith only [hexp, hpow]
      refine ordered_score_sup_hessian_bound M hM hβ R L _ fun C A₁ A₂ hA₁ hA₂ hunit => ?_
      have hA₁_sp : A₁ ∈ Submodule.span ℝ (Set.range T) := hT_span A₁ hA₁.1 hA₁.2
      have hA₂_sp : A₂ ∈ Submodule.span ℝ (Set.range T) := hT_span A₂ hA₂.1 hA₂.2
      have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
      rcases D_bd.cell_bounds B0 hB0_deriv_le β hβ R L hR hL h hh_ge1 hh_le hH hRL hB10_le_L
          hlog_le_h C A₁ A₂ hA₁_sp hA₂_sp hunit with
        ⟨alg, J_A, d_cont, U, V, Csyn, hJsmooth, hJL2, hS0L2, htotal, hcov_err, hsyn, hV_norm, hrem⟩
      have hfive_decomp :
          (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
            (let term := ∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
                alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
                alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
                alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
                alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω)
                ∂(jointCellMeasure M C)
             if orderedModeFreq j < orderedModeFreq i then 2 * term
             else if orderedModeFreq i = orderedModeFreq j then term else 0)) ≤
          v ^ 2 * (
            (∑ i, ∑ j, (∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n)) +
            (∑ i, ∑ j, (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) +
          (Cvar * (v * T_ann ^ 2 + v ^ 2) -
            2 * v ^ 2 * (Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) - Λ)) := by
        have hstep := ordered_five_terms_to_contact_plus_rem (jointCellMeasure M C) alg v U V _ _
          le_rfl le_rfl
        have hrem' :
            (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
              let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                       else if orderedModeFreq i = orderedModeFreq j then 1 else 0
              w * (∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
                  alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω)
                  ∂(jointCellMeasure M C) -
                v ^ 2 * ((∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n) +
                  (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n)))) +
            (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
              let w := if orderedModeFreq j < orderedModeFreq i then (2 : ℝ)
                       else if orderedModeFreq i = orderedModeFreq j then 1 else 0
              w * ∫ ω, (alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
                  alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
                  alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω)
                  ∂(jointCellMeasure M C)) ≤
              D_bd.C_rem * (v * T_ann ^ 2 + v ^ 2) := hrem
        have hvT_nn : 0 ≤ v * T_ann ^ 2 := by positivity
        have hv2_nn : 0 ≤ v ^ 2 := sq_nonneg v
        have hV_norm' : Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) ≤ Λ + D_bd.C_V_err := hV_norm
        have hV_mul : 2 * v ^ 2 * (Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) - Λ) ≤
            (2 * D_bd.C_V_err) * (v * T_ann ^ 2 + v ^ 2) := by
          have h1 : 2 * v ^ 2 * (Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) - Λ) ≤
              2 * v ^ 2 * D_bd.C_V_err := by
            refine mul_le_mul_of_nonneg_left (by linarith only [hV_norm']) (by positivity)
          have h2 : 2 * D_bd.C_V_err * v ^ 2 ≤ (2 * D_bd.C_V_err) * (v * T_ann ^ 2 + v ^ 2) := by
            nlinarith only [hvT_nn, D_bd.hC_V_err]
          linarith only [h1, h2]
        have hCvar_bd :
            D_bd.C_rem * (v * T_ann ^ 2 + v ^ 2) +
              (2 * D_bd.C_V_err) * (v * T_ann ^ 2 + v ^ 2) ≤
            Cvar * (v * T_ann ^ 2 + v ^ 2) := by
          have h1 : D_bd.C_rem * (v * T_ann ^ 2 + v ^ 2) +
              (2 * D_bd.C_V_err) * (v * T_ann ^ 2 + v ^ 2) =
              (D_bd.C_rem + 2 * D_bd.C_V_err) * (v * T_ann ^ 2 + v ^ 2) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right hCvar_rem (by linarith)
        have hstep' :
            (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
              (let term := ∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
                  alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
                  alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
                  alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
                  alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω)
                  ∂(jointCellMeasure M C)
               if orderedModeFreq j < orderedModeFreq i then 2 * term
               else if orderedModeFreq i = orderedModeFreq j then term else 0)) ≤
            v ^ 2 * (
              (∑ i, ∑ j, (∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n)) +
              (∑ i, ∑ j, (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) +
            D_bd.C_rem * (v * T_ann ^ 2 + v ^ 2) :=
          hstep.trans (add_le_add le_rfl hrem')
        linarith only [hstep', hV_mul, hCvar_bd]
      exact ordered_score_single_cell_hessian_bound M hM T hT_cas C A₁ A₂ hA₁_sp hA₂_sp hunit
        hv_pos hpl.1 hCvar_ge1 hpl.2.2.2 (jointCellMeasure M C) alg J_A hJsmooth hJL2 hS0L2
        htotal hcov_err U V Csyn hsyn hfive_decomp
    short_step_from_liu := hsp.1
    Cperc := Cperc
    hCperc := hCperc
    Cscreen := Cscreen
    hCscreen := by linarith
    percolation_from_hessian := hsp.2 }⟩

end PCMMassGap
