-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.ExteriorGaussianRefFieldAndSplit30B
public import PCMMassGap.Proofs.WindowCovSymmetrizationAndC8Prep30B
public import PCMMassGap.Proofs.OneResidualWindowAndProfileBound30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Tensor Window Gaussian Law `P_s ⊗ I_d`, Locality Envelopes & Block Factorization

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) connecting the
concrete finite-torus symmetrized window precision (`OneResidualWindowAndProfileBound30B`) to the
flattened `Fin (|E_ext| * d)` Gaussian law, explicit coordinate-locality ratio envelopes, and
block-diagonal Gaussian factorization of `v1.tex §3` (`[SharpO4 §5.3–§5.7, App D]`):

1. **Coordinate-Locality Predicate & Ratio Envelopes (`DependsOnlyOn`,
   `scalar_edge_linear_and_logdet_ratio_envelopes`):**
   - Proves explicit coordinate locality (`DependsOnlyOn I`) alongside the exact Appendix D ratio
     envelopes for:
     - distinct bilinear edges `(1 / 2) * a * Z i * Z j` (`i ≠ j`, `δ = |a| / 4` on `{i, j}`),
     - diagonal quadratic edges `(1 / 2) * a * Z i ^ 2` (`δ = |a| / 2` on `{i}`),
     - linear forcing edges `-w * Z i` (`δ = |w| / 2` on `{i}`), and
     - `Z`-independent log-determinant path terms `exp c - 1` (`|c| ≤ δ ≤ 1`, `DependsOnlyOn ∅`)!
2. **Physical Finite-Torus Tensor Window Precision `P_s ⊗ I_d` (`holeWindowSymmTensorPrec`,
   `holeWindowSymmTensorPrec_props`):**
   - Lifts `physical_hole_window_symm_cov_and_precision_diff` via `extFlatIdx` to the flattened
     precision matrix `P_s_flat` on `Fin (|E_ext| * d)`, proving Hermitian symmetry, uniform spectral
     bounds `[2 * holePrecLowerConst L / 3, 2 * holePrecUpperConst fam]`, `0 < P_s_flat.det`,
     `0 < gaussZ P_s_flat`, `IsProbabilityMeasure (centeredGaussProb P_s_flat)`, exact `ℓ²` operator
     closeness `‖(P_s_flat - A_ext_flat) v‖₂ ≤ 2 * holePrecUpperConst fam * ρ_win * ‖v‖₂`, and
     exact centered Gaussian `HasLaw` for every linear functional with `(b, m, H_hole, R_win)`-
     independent covariance ceiling `c_* = 3 / (2 * holePrecLowerConst L)`!
3. **Unconditional Block-Diagonal Gaussian Factorization (`centeredGaussProb_block_factorize`):**
   - Whenever a symmetric PD precision `P_s` has zero coupling between `I ⊆ Fin D` and `Iᶜ`, ANY
     measurable `f` with `DependsOnlyOn I f` and `g` with `DependsOnlyOn Iᶜ g` factorize exactly:
     `∫ Z, f Z * g Z ∂(centeredGaussProb P_s) = (∫ Z, f Z ∂(centeredGaussProb P_s)) * (∫ Z, g Z ∂(centeredGaussProb P_s))`!
4. **Physical Finite-Torus Profile-Opening Bound (`physical_hole_window_profile_opening_bound`):**
   - Instantiates `profile_opening_overlapping_failure_bound` directly on the concrete finite-torus
     window Gaussian law `centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)` with
     disjoint site-tangent coordinates `extFlatIdx E_ext d (x, a)` and explicit universal chart
     failure rate `τ_c = (ρ / (2 * g * √d))^2 * holePrecLowerConst L / 6`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Explicit Coordinate Locality & Scalar Edge / Linear / Log-Det Ratio Envelopes -/

/-- Explicit coordinate-locality predicate: `f : (Fin D → ℝ) → ℝ` depends only on coordinates in
`I : Finset (Fin D)`. -/
public def DependsOnlyOn {D : ℕ} (I : Finset (Fin D)) (f : (Fin D → ℝ) → ℝ) : Prop :=
  ∀ x y : Fin D → ℝ, (∀ i ∈ I, x i = y i) → f x = f y

/-- **Scalar Edge, Linear Forcing & Log-Determinant Path Ratio Envelopes with Coordinate Locality
(`[SharpO4 §5.5, App D]`):**
establishes `DependsOnlyOn` alongside the exact Appendix D ratio envelope for all four elementary
factor shapes:
1. Distinct bilinear edge `i ≠ j` (`|a| ≤ 4`): `δ = |a| / 4` on `I = {i, j}`.
2. Diagonal quadratic edge `i = j` (`|a| ≤ 2`): `δ = |a| / 2` on `I = {i}`.
3. Linear forcing edge (`|w| ≤ 2`): `δ = |w| / 2` on `I = {i}`.
4. `Z`-independent scalar log-determinant path term `|c| ≤ δ ≤ 1` on `I = ∅`:
   `|exp c - 1| ≤ δ * exp δ ≤ √δ * exp (2 * √δ * (1 + ∑ k ∈ ∅, Z k ^ 2))`! -/
public theorem scalar_edge_linear_and_logdet_ratio_envelopes {D : ℕ} :
    (∀ (i j : Fin D), i ≠ j → ∀ (a : ℝ), |a| ≤ 4 →
      let I : Finset (Fin D) := {i, j}
      let f : (Fin D → ℝ) → ℝ := fun Z => Real.exp ((1 / 2 : ℝ) * (a * Z i * Z j)) - 1
      DependsOnlyOn I f ∧
      ∀ Z : Fin D → ℝ,
        |f Z| ≤ Real.sqrt (|a| / 4) *
          Real.exp (2 * Real.sqrt (|a| / 4) * (1 + ∑ k ∈ I, Z k ^ 2))) ∧
    (∀ (i : Fin D) (a : ℝ), |a| ≤ 2 →
      let I : Finset (Fin D) := {i}
      let f : (Fin D → ℝ) → ℝ := fun Z => Real.exp ((1 / 2 : ℝ) * (a * Z i ^ 2)) - 1
      DependsOnlyOn I f ∧
      ∀ Z : Fin D → ℝ,
        |f Z| ≤ Real.sqrt (|a| / 2) *
          Real.exp (2 * Real.sqrt (|a| / 2) * (1 + ∑ k ∈ I, Z k ^ 2))) ∧
    (∀ (i : Fin D) (w : ℝ), |w| ≤ 2 →
      let I : Finset (Fin D) := {i}
      let f : (Fin D → ℝ) → ℝ := fun Z => Real.exp (-(w * Z i)) - 1
      DependsOnlyOn I f ∧
      ∀ Z : Fin D → ℝ,
        |f Z| ≤ Real.sqrt (|w| / 2) *
          Real.exp (2 * Real.sqrt (|w| / 2) * (1 + ∑ k ∈ I, Z k ^ 2))) ∧
    (∀ (c δ : ℝ), 0 ≤ δ → δ ≤ 1 → |c| ≤ δ →
      let f : (Fin D → ℝ) → ℝ := fun _ => Real.exp c - 1
      DependsOnlyOn (∅ : Finset (Fin D)) f ∧
      |Real.exp c - 1| ≤ δ * Real.exp δ ∧
      ∀ Z : Fin D → ℝ,
        |f Z| ≤ Real.sqrt δ *
          Real.exp (2 * Real.sqrt δ * (1 + ∑ k ∈ (∅ : Finset (Fin D)), Z k ^ 2))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Distinct bilinear edge `i ≠ j`
    intro i j hij a ha I f
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only [f]
      have hxi : x i = y i := hxy i (by simp [I])
      have hxj : x j = y j := hxy j (by simp [I])
      rw [hxi, hxj]
    · intro Z
      have hsum : ∑ k ∈ I, Z k ^ 2 = Z i ^ 2 + Z j ^ 2 := by
        dsimp only [I]; rw [Finset.sum_pair hij]
      have hq : |a * Z i * Z j| ≤ (|a| / 2) * ∑ k ∈ I, Z k ^ 2 := by
        rw [hsum, abs_mul, abs_mul]
        have ham : |Z i| * |Z j| ≤ (Z i ^ 2 + Z j ^ 2) / 2 := by
          have hsq : 0 ≤ (|Z i| - |Z j|) ^ 2 := sq_nonneg _
          have h1 : |Z i| ^ 2 = Z i ^ 2 := sq_abs _
          have h2 : |Z j| ^ 2 = Z j ^ 2 := sq_abs _
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left ham (abs_nonneg a)
        linarith
      have hrec := (recentering_5_19_ratio_envelope I
        (by positivity : 0 ≤ |a| / 2) le_rfl (by linarith)
        (fun Z => a * Z i * Z j) (fun _ => 0)
        (fun Z => by
          have hsum' : ∑ k ∈ I, Z k ^ 2 = Z i ^ 2 + Z j ^ 2 := by
            dsimp only [I]; rw [Finset.sum_pair hij]
          rw [hsum', abs_mul, abs_mul]
          have ham : |Z i| * |Z j| ≤ (Z i ^ 2 + Z j ^ 2) / 2 := by
            have hsq : 0 ≤ (|Z i| - |Z j|) ^ 2 := sq_nonneg _
            have h1 : |Z i| ^ 2 = Z i ^ 2 := sq_abs _
            have h2 : |Z j| ^ 2 = Z j ^ 2 := sq_abs _
            nlinarith
          have hmul := mul_le_mul_of_nonneg_left ham (abs_nonneg a)
          linarith)
        (fun _ => by simp) Z).2
      have hδ : |a| / 2 / 2 + 0 / 2 = |a| / 4 := by ring
      simpa only [f, sub_zero, hδ] using hrec
  · -- 2. Diagonal quadratic edge `i = j`
    intro i a ha I f
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only [f]
      rw [hxy i (by simp [I])]
    · intro Z
      have hrec := (recentering_5_19_ratio_envelope I
        (abs_nonneg a) le_rfl (by linarith)
        (fun Z => a * Z i ^ 2) (fun _ => 0)
        (fun Z => by
          simp only [I, Finset.sum_singleton, abs_mul, abs_pow, sq_abs, le_rfl])
        (fun _ => by simp) Z).2
      have hδ : |a| / 2 + 0 / 2 = |a| / 2 := by ring
      simpa only [f, sub_zero, hδ] using hrec
  · -- 3. Linear forcing edge
    intro i w hw I f
    refine ⟨?_, ?_⟩
    · intro x y hxy
      dsimp only [f]
      rw [hxy i (by simp [I])]
    · intro Z
      have hrec := (recentering_5_19_ratio_envelope I
        le_rfl (abs_nonneg w) (by linarith)
        (fun _ => 0) (fun Z => w * Z i)
        (fun _ => by simp)
        (fun Z => by
          simp only [I, Finset.sum_singleton, abs_mul, Real.sqrt_sq_eq_abs, le_rfl]) Z).2
      have hδ : (0 : ℝ) / 2 + |w| / 2 = |w| / 2 := by ring
      simpa only [f, mul_zero, zero_sub, hδ] using hrec
  · -- 4. Scalar log-determinant path term on `∅`
    intro c δ hδ_nn hδ_le hc f
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · have habs : |Real.exp c - 1| ≤ |c| * Real.exp |c| := by
        rcases le_or_gt 0 c with hc0 | hc0
        · rw [abs_of_nonneg hc0, abs_of_nonneg (by linarith [Real.add_one_le_exp c])]
          have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
          have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
          nlinarith
        · rw [abs_of_neg hc0, abs_of_neg (by linarith [Real.exp_lt_one_iff.mpr hc0])]
          have h1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
          have h2 : 1 - Real.exp c ≤ -c := by linarith
          have h3 : (1 : ℝ) ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
          nlinarith
      exact habs.trans (mul_le_mul hc (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le hδ_nn)
    · intro Z
      simp only [f, Finset.sum_empty, add_zero, mul_one]
      have hbase : |Real.exp c - 1| ≤ δ * Real.exp δ := by
        have habs : |Real.exp c - 1| ≤ |c| * Real.exp |c| := by
          rcases le_or_gt 0 c with hc0 | hc0
          · rw [abs_of_nonneg hc0, abs_of_nonneg (by linarith [Real.add_one_le_exp c])]
            have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
            have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
            nlinarith
          · rw [abs_of_neg hc0, abs_of_neg (by linarith [Real.exp_lt_one_iff.mpr hc0])]
            have h1 : 1 + c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
            have h2 : 1 - Real.exp c ≤ -c := by linarith
            have h3 : (1 : ℝ) ≤ Real.exp (-c) := Real.one_le_exp (by linarith)
            nlinarith
        exact habs.trans (mul_le_mul hc (Real.exp_le_exp.mpr hc) (Real.exp_pos _).le hδ_nn)
      have hδ_le_sqrt : δ ≤ Real.sqrt δ := by
        have hsq : δ ^ 2 ≤ δ := by nlinarith
        calc δ = Real.sqrt (δ ^ 2) := (Real.sqrt_sq hδ_nn).symm
          _ ≤ Real.sqrt δ := Real.sqrt_le_sqrt hsq
      have hexp_le : Real.exp δ ≤ Real.exp (2 * Real.sqrt δ) :=
        Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg δ])
      exact hbase.trans (mul_le_mul hδ_le_sqrt hexp_le (Real.exp_pos _).le (Real.sqrt_nonneg _))

/-! ### 2. Physical Finite-Torus Tensor Window Precision `P_s ⊗ I_d` -/

/-- Flattened real precision matrix `P_s ⊗ I_d` on `Fin (|E_ext| * d)` obtained from the concrete
finite-torus symmetrized window covariance `C_s = (Pi_ext + Pi_extᵀ) / 2` (`P_s = C_s⁻¹`) via
`extFlatIdx`. -/
public noncomputable def holeWindowSymmTensorPrec {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (h m d : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ) :
    Matrix (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d))
           (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d)) ℝ :=
  let e := extFlatIdx {x // x ∈ holeExteriorSites m L H_hole} d
  let Pi_ext := holeWindowApproxInv fam h m H_hole R_win
  let P_s := ((1 / 2 : ℝ) • (Pi_ext + Pi_extᵀ))⁻¹
  fun i j => if (e.symm i).2 = (e.symm j).2 then P_s (e.symm i).1 (e.symm j).1 else 0

/-- **Spectral Bounds, `ℓ²` Precision Difference & Centered Gaussian `HasLaw` for
`holeWindowSymmTensorPrec` (`[SharpO4 §5.3, (5.19)]`):**
directly lifts `physical_hole_window_symm_cov_and_precision_diff` to the flattened real precision
`P_s_flat = holeWindowSymmTensorPrec fam h m d H_hole R_win` on `Fin (|E_ext| * d)`.
Whenever `ρ_win ≤ holePrecLowerConst L / (2 * holePrecUpperConst fam)`:
1. `P_s_flat` is Hermitian with uniform spectral bounds
   `[2 * holePrecLowerConst L / 3, 2 * holePrecUpperConst fam]`;
2. `0 < P_s_flat.det`, `0 < gaussZ P_s_flat`, and `IsProbabilityMeasure (centeredGaussProb P_s_flat)`;
3. Against `A_ext_flat = holeExteriorTensorPrec fam h m d H_hole 1`:
   `Real.sqrt (∑ i, ((P_s_flat - A_ext_flat) *ᵥ v) i ^ 2) ≤ (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2)`;
4. Every linear functional `Z ↦ ∑ i, v i * Z i` under `centeredGaussProb P_s_flat` has exact
   centered Gaussian law `gaussianReal 0 σsq` with `(b, m, H_hole, R_win)`-independent ceiling
   `(σsq : ℝ) ≤ (3 / (2 * holePrecLowerConst L)) * ∑ i, v i ^ 2`! -/
public theorem holeWindowSymmTensorPrec_props {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m d : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (hρ_small : holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) ≤
      holePrecLowerConst L / (2 * holePrecUpperConst fam)) :
    let ρ_win := holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)
    let P_flat := holeWindowSymmTensorPrec fam h m d H_hole R_win
    let A_flat := holeExteriorTensorPrec fam h m d H_hole 1
    P_flat.IsHermitian ∧
    (∀ v, (2 * holePrecLowerConst L / 3) * (∑ i, v i ^ 2) ≤ dotProduct v (P_flat *ᵥ v)) ∧
    (∀ v, dotProduct v (P_flat *ᵥ v) ≤ (2 * holePrecUpperConst fam) * (∑ i, v i ^ 2)) ∧
    0 < P_flat.det ∧
    0 < gaussZ P_flat ∧
    IsProbabilityMeasure (centeredGaussProb P_flat) ∧
    (∀ v, Real.sqrt (∑ i, ((P_flat - A_flat) *ᵥ v) i ^ 2) ≤
      (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2)) ∧
    (∀ (v : Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ),
      ∃ σsq : NNReal,
        (σsq : ℝ) ≤ (3 / (2 * holePrecLowerConst L)) * ∑ i, v i ^ 2 ∧
        HasLaw (fun Z => ∑ i, v i * Z i) (gaussianReal 0 σsq) (centeredGaussProb P_flat)) := by
  intro ρ_win P_flat A_flat
  let E_ext := {x // x ∈ holeExteriorSites m L H_hole}
  let e := extFlatIdx E_ext d
  let A_ext := holeExteriorMatrix fam h m H_hole
  let Pi_ext := holeWindowApproxInv fam h m H_hole R_win
  let P_s := ((1 / 2 : ℝ) • (Pi_ext + Pi_extᵀ))⁻¹
  have hphys := physical_hole_window_symm_cov_and_precision_diff hL fam hL_hist h m H_hole
    R_win hR hρ_small
  have hPs_herm : P_s.IsHermitian := hphys.2.2.2.2.2.2.2.1
  have hPs_lo : ∀ v, (2 * holePrecLowerConst L / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v) :=
    hphys.2.2.2.2.2.2.2.2.1
  have hPs_hi : ∀ v, dotProduct v (P_s *ᵥ v) ≤ (2 * holePrecUpperConst fam) * ∑ i, v i ^ 2 :=
    hphys.2.2.2.2.2.2.2.2.2.1
  have hPs_diff : ∀ v, Real.sqrt (∑ i, ((P_s - A_ext) *ᵥ v) i ^ 2) ≤
      (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2) :=
    hphys.2.2.2.2.2.2.2.2.2.2
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hC_pos : 0 < holePrecUpperConst fam := holePrecUpperConst_pos fam
  have hρ_nn : 0 ≤ ρ_win := by
    dsimp only [ρ_win, holeWinConst]
    have hK_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
      have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
      linarith only [h0, Real.exp_pos 1]
    exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hc_pos.le) hK_nn)
      (sq_nonneg _)) (Real.exp_pos _).le
  -- 1. Hermitian symmetry of `P_flat`
  have hPf_herm : P_flat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    change P_flat j i = P_flat i j
    dsimp only [P_flat, holeWindowSymmTensorPrec]
    by_cases h : (e.symm i).2 = (e.symm j).2
    · rw [ite_eq_left h.symm, ite_eq_left h]
      have hsym : P_s (e.symm j).1 (e.symm i).1 = P_s (e.symm i).1 (e.symm j).1 := by
        have := congrFun (congrFun hPs_herm.eq (e.symm i).1) (e.symm j).1
        simpa [Matrix.conjTranspose_apply] using this
      exact hsym
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  -- 2. Quadratic decomposition across tangent colors `a : Fin d`
  have hquad_decomp : ∀ v : Fin (Fintype.card E_ext * d) → ℝ,
      dotProduct v (P_flat *ᵥ v) =
        ∑ a : Fin d, dotProduct (fun x : E_ext => v (e (x, a)))
          (P_s *ᵥ (fun x : E_ext => v (e (x, a)))) := by
    intro v
    have hsum_i : dotProduct v (P_flat *ᵥ v) =
        ∑ p : E_ext × Fin d, ∑ q : E_ext × Fin d,
          v (e p) * P_flat (e p) (e q) * v (e q) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hsum_i, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ x : E_ext,
        (∑ q : E_ext × Fin d, v (e (x, a)) * P_flat (e (x, a)) (e q) * v (e q)) =
        v (e (x, a)) * ∑ y : E_ext, P_s x y * v (e (y, a)) := by
      intro x
      rw [Fintype.sum_prod_type_right, Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hP_eq : P_flat (e (x, a)) (e (y, a)) = P_s x y := by
          dsimp only [P_flat, holeWindowSymmTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_left rfl]
        rw [hP_eq]; ring
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun y _ => ?_
        have hP0 : P_flat (e (x, a)) (e (y, a')) = 0 := by
          dsimp only [P_flat, holeWindowSymmTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right (Ne.symm ha')]
        rw [hP0, mul_zero, zero_mul]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    simp_rw [hinner]; rfl
  have hnorm_decomp : ∀ v : Fin (Fintype.card E_ext * d) → ℝ,
      ∑ i, v i ^ 2 = ∑ a : Fin d, ∑ x : E_ext, v (e (x, a)) ^ 2 := by
    intro v
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
  have hlo : ∀ v, (2 * holePrecLowerConst L / 3) * ∑ i, v i ^ 2 ≤ dotProduct v (P_flat *ᵥ v) := by
    intro v
    rw [hquad_decomp, hnorm_decomp, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hPs_lo _
  have hhi : ∀ v, dotProduct v (P_flat *ᵥ v) ≤ (2 * holePrecUpperConst fam) * ∑ i, v i ^ 2 := by
    intro v
    rw [hquad_decomp, hnorm_decomp, Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => hPs_hi _
  -- 3. `det > 0`, `gaussZ > 0`, `IsProbabilityMeasure`
  have hc_min_pos : 0 < 2 * holePrecLowerConst L / 3 := by positivity
  have hgz := gaussZ_exact_formula P_flat hPf_herm (2 * holePrecLowerConst L / 3) hc_min_pos hlo
  have hprob := centeredGaussProb_isProb P_flat hPf_herm (2 * holePrecLowerConst L / 3) hc_min_pos hlo
  -- 4. Blockwise `ℓ²` operator bound for `P_flat - A_flat`
  have hdiff_flat : ∀ v : Fin (Fintype.card E_ext * d) → ℝ,
      Real.sqrt (∑ i, ((P_flat - A_flat) *ᵥ v) i ^ 2) ≤
        (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2) := by
    intro v
    have hact : ∀ (x : E_ext) (a : Fin d),
        ((P_flat - A_flat) *ᵥ v) (e (x, a)) = ((P_s - A_ext) *ᵥ (fun y : E_ext => v (e (y, a)))) x := by
      intro x a
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right, Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun y _ => ?_
        have hM : (P_flat - A_flat) (e (x, a)) (e (y, a)) = (P_s - A_ext) x y := by
          change P_flat (e (x, a)) (e (y, a)) - A_flat (e (x, a)) (e (y, a)) = P_s x y - A_ext x y
          dsimp only [P_flat, A_flat, holeWindowSymmTensorPrec, holeExteriorTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_left rfl, ite_eq_left rfl,
            one_mul]
        rw [hM]
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun y _ => ?_
        have hM0 : (P_flat - A_flat) (e (x, a)) (e (y, a')) = 0 := by
          change P_flat (e (x, a)) (e (y, a')) - A_flat (e (x, a)) (e (y, a')) = 0
          dsimp only [P_flat, A_flat, holeWindowSymmTensorPrec, holeExteriorTensorPrec, e]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ite_eq_right (Ne.symm ha'),
            ite_eq_right (Ne.symm ha'), sub_self]
        rw [hM0, zero_mul]
      · intro ha; exact (ha (Finset.mem_univ a)).elim
    have hsq_bd : ∑ i, ((P_flat - A_flat) *ᵥ v) i ^ 2 ≤
        (2 * holePrecUpperConst fam * ρ_win) ^ 2 * ∑ i, v i ^ 2 := by
      rw [hnorm_decomp ((P_flat - A_flat) *ᵥ v), hnorm_decomp v, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : ∑ x : E_ext, ((P_flat - A_flat) *ᵥ v) (e (x, a)) ^ 2 =
          ∑ x : E_ext, ((P_s - A_ext) *ᵥ (fun y : E_ext => v (e (y, a)))) x ^ 2 :=
        Finset.sum_congr rfl fun x _ => by rw [hact x a]
      rw [h1]
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hPs_diff (fun y : E_ext => v (e (y, a)))) 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h2
      exact h2
    calc Real.sqrt (∑ i, ((P_flat - A_flat) *ᵥ v) i ^ 2)
        ≤ Real.sqrt ((2 * holePrecUpperConst fam * ρ_win) ^ 2 * ∑ i, v i ^ 2) :=
          Real.sqrt_le_sqrt hsq_bd
      _ = (2 * holePrecUpperConst fam * ρ_win) * Real.sqrt (∑ i, v i ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- 5. Exact centered Gaussian `HasLaw` with universal ceiling `c_* = 3 / (2 * holePrecLowerConst L)`
  have hlaw : ∀ (v : Fin (Fintype.card E_ext * d) → ℝ), ∃ σsq : NNReal,
      (σsq : ℝ) ≤ (3 / (2 * holePrecLowerConst L)) * ∑ i, v i ^ 2 ∧
      HasLaw (fun Z => ∑ i, v i * Z i) (gaussianReal 0 σsq) (centeredGaussProb P_flat) := by
    intro v
    have hPf_inv : P_flat * P_flat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv P_flat (isUnit_iff_ne_zero.mpr hgz.1.ne')
    obtain ⟨σsq, _, hle, hl⟩ := centeredGaussProb_linear_hasLaw P_flat P_flat⁻¹ hPf_herm
      (2 * holePrecLowerConst L / 3) hc_min_pos hlo hPf_inv v
    have hinv_eq : (2 * holePrecLowerConst L / 3)⁻¹ = 3 / (2 * holePrecLowerConst L) := by
      field_simp [hc_pos.ne']
    rw [hinv_eq] at hle
    exact ⟨σsq, hle, hl⟩
  exact ⟨hPf_herm, hlo, hhi, hgz.1, hgz.2.1, hprob, hdiff_flat, hlaw⟩

/-! ### 3. Unconditional Block-Diagonal Gaussian Factorization -/

/-- **Unconditional Block-Diagonal Gaussian Factorization (`[SharpO4 §5.5–§5.7]`):**
for ANY symmetric positive-definite precision `P_s : Matrix (Fin D) (Fin D) ℝ`
(`c_min ‖Z‖² ≤ ⟨Z, P_s Z⟩`), ANY coordinate subset `I : Finset (Fin D)` with zero cross-coupling
`∀ i ∈ I, ∀ j ∉ I, P_s i j = 0`, and ANY measurable `f, g : (Fin D → ℝ) → ℝ` with
`DependsOnlyOn I f` and `DependsOnlyOn Iᶜ g`:
`∫ Z, f Z * g Z ∂(centeredGaussProb P_s) = (∫ Z, f Z ∂(centeredGaussProb P_s)) * (∫ Z, g Z ∂(centeredGaussProb P_s))`! -/
public theorem centeredGaussProb_block_factorize {D : ℕ}
    (P_s : Matrix (Fin D) (Fin D) ℝ) (hPs : P_s.IsHermitian)
    {c_min : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ v : Fin D → ℝ, c_min * ∑ i, v i ^ 2 ≤ dotProduct v (P_s *ᵥ v))
    (I : Finset (Fin D))
    (hblock : ∀ i ∈ I, ∀ j ∉ I, P_s i j = 0)
    (f g : (Fin D → ℝ) → ℝ)
    (hf_loc : DependsOnlyOn I f) (hg_loc : DependsOnlyOn Iᶜ g) :
    ∫ Z : Fin D → ℝ, f Z * g Z ∂(centeredGaussProb P_s) =
      (∫ Z : Fin D → ℝ, f Z ∂(centeredGaussProb P_s)) *
      (∫ Z : Fin D → ℝ, g Z ∂(centeredGaussProb P_s)) := by
  have hZ_pos : 0 < gaussZ P_s := (gaussZ_exact_formula P_s hPs c_min hc_pos hlo).2.1
  have hPs_sym : ∀ i j : Fin D, P_s j i = P_s i j := fun i j => by
    have := congrFun (congrFun hPs.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hblock' : ∀ i ∉ I, ∀ j ∈ I, P_s i j = 0 := fun i hi j hj => by
    rw [hPs_sym]; exact hblock j hj i hi
  -- Split `Fin D → ℝ` via `MeasurableEquiv.piEquivPiSubtypeProd` (using `p` opaque to `Finset.Subtype.fintype`)
  let p : Fin D → Prop := fun i => decide (i ∈ I) = true
  have hp_iff : ∀ i : Fin D, p i ↔ i ∈ I := fun i => decide_eq_true_iff
  let e : (Fin D → ℝ) ≃ᵐ ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin D => ℝ) p
  have hmp : MeasurePreserving e (volume : Measure (Fin D → ℝ))
      ((volume : Measure ({i : Fin D // p i} → ℝ)).prod
       (volume : Measure ({i : Fin D // ¬ p i} → ℝ))) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : Fin D => (volume : Measure ℝ)) p
  -- Restricted block precision matrices `P_I`, `P_Ic` and their Gaussian densities
  let P_I : Matrix {i : Fin D // p i} {i : Fin D // p i} ℝ := fun a b => P_s a.1 b.1
  let P_Ic : Matrix {i : Fin D // ¬ p i} {i : Fin D // ¬ p i} ℝ := fun a b => P_s a.1 b.1
  let gd_I : ({i : Fin D // p i} → ℝ) → ℝ := fun u =>
    Real.exp (-(1 / 2 : ℝ) * dotProduct u (P_I *ᵥ u))
  let gd_Ic : ({i : Fin D // ¬ p i} → ℝ) → ℝ := fun v =>
    Real.exp (-(1 / 2 : ℝ) * dotProduct v (P_Ic *ᵥ v))
  -- Exact factorization of `gaussDensity P_s (e.symm (u, v)) = gd_I u * gd_Ic v`
  have hgd_split : ∀ uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ),
      gaussDensity P_s (e.symm uv) = gd_I uv.1 * gd_Ic uv.2 := by
    intro ⟨u, v⟩
    let Z : Fin D → ℝ := e.symm (u, v)
    have hZ_I : ∀ a : {i : Fin D // p i}, Z a.1 = u a := fun a => by
      have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (u, v))) a
      simpa [Z, e] using h
    have hZ_Ic : ∀ a : {i : Fin D // ¬ p i}, Z a.1 = v a := fun a => by
      have h := congrFun (congrArg Prod.snd (e.apply_symm_apply (u, v))) a
      simpa [Z, e] using h
    have hquad : dotProduct Z (P_s *ᵥ Z) =
        dotProduct u (P_I *ᵥ u) + dotProduct v (P_Ic *ᵥ v) := by
      have hsplit_sum : ∀ h : Fin D → ℝ,
          ∑ i : Fin D, h i = (∑ a : {i : Fin D // p i}, h a.1) +
            ∑ a : {i : Fin D // ¬ p i}, h a.1 := fun h =>
        (Fintype.sum_subtype_add_sum_subtype p h).symm
      have h1 : dotProduct Z (P_s *ᵥ Z) =
          (∑ a : {i : Fin D // p i}, Z a.1 * (P_s *ᵥ Z) a.1) +
          ∑ a : {i : Fin D // ¬ p i}, Z a.1 * (P_s *ᵥ Z) a.1 := hsplit_sum _
      rw [h1]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [hZ_I a]; congr 1
        change ∑ j : Fin D, P_s a.1 j * Z j = ∑ b : {i : Fin D // p i}, P_s a.1 b.1 * u b
        rw [hsplit_sum]
        have hzero : ∑ b : {i : Fin D // ¬ p i}, P_s a.1 b.1 * Z b.1 = 0 :=
          Finset.sum_eq_zero fun b _ => by
            rw [hblock a.1 ((hp_iff a.1).mp a.2) b.1 (mt (hp_iff b.1).mpr b.2), zero_mul]
        rw [hzero, add_zero]
        exact Finset.sum_congr rfl fun b _ => by rw [hZ_I b]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [hZ_Ic a]; congr 1
        change ∑ j : Fin D, P_s a.1 j * Z j = ∑ b : {i : Fin D // ¬ p i}, P_s a.1 b.1 * v b
        rw [hsplit_sum]
        have hzero : ∑ b : {i : Fin D // p i}, P_s a.1 b.1 * Z b.1 = 0 :=
          Finset.sum_eq_zero fun b _ => by
            rw [hblock' a.1 (mt (hp_iff a.1).mpr a.2) b.1 ((hp_iff b.1).mp b.2), zero_mul]
        rw [hzero, zero_add]
        exact Finset.sum_congr rfl fun b _ => by rw [hZ_Ic b]
    dsimp only [gaussDensity, gd_I, gd_Ic]
    change Real.exp (-(1 / 2 : ℝ) * dotProduct Z (P_s *ᵥ Z)) = _
    rw [hquad, mul_add, Real.exp_add]
  -- Coordinate-localized functions `f_I u` and `g_Ic v`
  let f_I : ({i : Fin D // p i} → ℝ) → ℝ := fun u => f (e.symm (u, 0))
  let g_Ic : ({i : Fin D // ¬ p i} → ℝ) → ℝ := fun v => g (e.symm (0, v))
  have he_fst : ∀ (u : {i : Fin D // p i} → ℝ) (v : {i : Fin D // ¬ p i} → ℝ)
      (a : {i : Fin D // p i}), e.symm (u, v) a.1 = u a := fun u v a => by
    have h := congrFun (congrArg Prod.fst (e.apply_symm_apply (u, v))) a
    simpa [e] using h
  have he_snd : ∀ (u : {i : Fin D // p i} → ℝ) (v : {i : Fin D // ¬ p i} → ℝ)
      (a : {i : Fin D // ¬ p i}), e.symm (u, v) a.1 = v a := fun u v a => by
    have h := congrFun (congrArg Prod.snd (e.apply_symm_apply (u, v))) a
    simpa [e] using h
  have hf_eq : ∀ uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ),
      f (e.symm uv) = f_I uv.1 := by
    intro ⟨u, v⟩
    exact hf_loc (e.symm (u, v)) (e.symm (u, 0)) fun i hi =>
      (he_fst u v ⟨i, (hp_iff i).mpr hi⟩).trans (he_fst u 0 ⟨i, (hp_iff i).mpr hi⟩).symm
  have hg_eq : ∀ uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ),
      g (e.symm uv) = g_Ic uv.2 := by
    intro ⟨u, v⟩
    refine hg_loc (e.symm (u, v)) (e.symm (0, v)) fun i hi => ?_
    have hpi : ¬ p i := mt (hp_iff i).mp (Finset.mem_compl.mp hi)
    exact (he_snd u v ⟨i, hpi⟩).trans (he_snd 0 v ⟨i, hpi⟩).symm
  -- Rewrite any `∫ Z, H Z ∂(centeredGaussProb P_s)` as `(gaussZ P_s)⁻¹ * ∫ uv, gd_I uv.1 * gd_Ic uv.2 * H (e.symm uv)`
  have hgd_meas : Measurable (fun Z : Fin D → ℝ => ENNReal.ofReal (gaussDensity P_s Z / gaussZ P_s)) := by
    have hcont : Continuous (gaussDensity P_s) := by
      unfold gaussDensity dotProduct Matrix.mulVec
      exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_apply j))))
    exact ENNReal.measurable_ofReal.comp (hcont.measurable.div_const _)
  have hcg_eq : ∀ H : (Fin D → ℝ) → ℝ,
      ∫ Z : Fin D → ℝ, H Z ∂(centeredGaussProb P_s) =
        (gaussZ P_s)⁻¹ * ∫ uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ),
          gd_I uv.1 * gd_Ic uv.2 * H (e.symm uv) ∂(volume.prod volume) := by
    intro H
    unfold centeredGaussProb
    rw [integral_withDensity_eq_integral_toReal_smul hgd_meas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have h1 : (∫ Z : Fin D → ℝ,
          (ENNReal.ofReal (gaussDensity P_s Z / gaussZ P_s)).toReal • H Z) =
        (gaussZ P_s)⁻¹ * ∫ Z : Fin D → ℝ, gaussDensity P_s Z * H Z := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
      dsimp only
      have hnn : 0 ≤ gaussDensity P_s Z / gaussZ P_s := by
        unfold gaussDensity; exact div_nonneg (Real.exp_pos _).le hZ_pos.le
      rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, div_eq_inv_mul]; ring
    rw [h1]
    congr 1
    have hcov := hmp.symm.integral_comp e.symm.measurableEmbedding
      (fun Z => gaussDensity P_s Z * H Z)
    rw [← hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun uv => ?_)
    dsimp only
    rw [hgd_split uv]
  -- Evaluate `gaussZ P_s = Z_I * Z_Ic` using `integral_prod_mul`!
  let Z_I : ℝ := ∫ u : {i : Fin D // p i} → ℝ, gd_I u
  let Z_Ic : ℝ := ∫ v : {i : Fin D // ¬ p i} → ℝ, gd_Ic v
  have hZ_fac : gaussZ P_s = Z_I * Z_Ic := by
    have h1 : gaussZ P_s = ∫ uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ),
        gd_I uv.1 * gd_Ic uv.2 ∂(volume.prod volume) := by
      have hcov := hmp.symm.integral_comp e.symm.measurableEmbedding (gaussDensity P_s)
      unfold gaussZ
      rw [← hcov]
      exact integral_congr_ae (Filter.Eventually.of_forall hgd_split)
    rw [h1]
    exact MeasureTheory.integral_prod_mul gd_I gd_Ic
  -- Now apply `integral_prod_mul` to `f * g`, `f`, and `g`!
  have hfg : ∫ Z : Fin D → ℝ, f Z * g Z ∂(centeredGaussProb P_s) =
      (gaussZ P_s)⁻¹ * ((∫ u, gd_I u * f_I u) * (∫ v, gd_Ic v * g_Ic v)) := by
    rw [hcg_eq]
    congr 1
    have hrew : (fun uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ) =>
        gd_I uv.1 * gd_Ic uv.2 * (f (e.symm uv) * g (e.symm uv))) =
        fun uv => (gd_I uv.1 * f_I uv.1) * (gd_Ic uv.2 * g_Ic uv.2) := by
      ext uv; rw [hf_eq uv, hg_eq uv]; ring
    rw [hrew]
    exact MeasureTheory.integral_prod_mul (fun u => gd_I u * f_I u) (fun v => gd_Ic v * g_Ic v)
  have hf_int : ∫ Z : Fin D → ℝ, f Z ∂(centeredGaussProb P_s) =
      (gaussZ P_s)⁻¹ * ((∫ u, gd_I u * f_I u) * Z_Ic) := by
    rw [hcg_eq]
    congr 1
    have hrew : (fun uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ) =>
        gd_I uv.1 * gd_Ic uv.2 * f (e.symm uv)) =
        fun uv => (gd_I uv.1 * f_I uv.1) * gd_Ic uv.2 := by
      ext uv; rw [hf_eq uv]; ring
    rw [hrew]
    exact MeasureTheory.integral_prod_mul (fun u => gd_I u * f_I u) gd_Ic
  have hg_int : ∫ Z : Fin D → ℝ, g Z ∂(centeredGaussProb P_s) =
      (gaussZ P_s)⁻¹ * (Z_I * (∫ v, gd_Ic v * g_Ic v)) := by
    rw [hcg_eq]
    congr 1
    have hrew : (fun uv : ({i : Fin D // p i} → ℝ) × ({i : Fin D // ¬ p i} → ℝ) =>
        gd_I uv.1 * gd_Ic uv.2 * g (e.symm uv)) =
        fun uv => gd_I uv.1 * (gd_Ic uv.2 * g_Ic uv.2) := by
      ext uv; rw [hg_eq uv]; ring
    rw [hrew]
    exact MeasureTheory.integral_prod_mul gd_I (fun v => gd_Ic v * g_Ic v)
  rw [hfg, hf_int, hg_int]
  have hZ_ne : gaussZ P_s ≠ 0 := hZ_pos.ne'
  calc (gaussZ P_s)⁻¹ * ((∫ u, gd_I u * f_I u) * (∫ v, gd_Ic v * g_Ic v))
      = (gaussZ P_s)⁻¹ * (gaussZ P_s)⁻¹ * (gaussZ P_s) *
          ((∫ u, gd_I u * f_I u) * (∫ v, gd_Ic v * g_Ic v)) := by
          field_simp [hZ_ne]
    _ = (gaussZ P_s)⁻¹ * (gaussZ P_s)⁻¹ * (Z_I * Z_Ic) *
          ((∫ u, gd_I u * f_I u) * (∫ v, gd_Ic v * g_Ic v)) := by rw [hZ_fac]
    _ = ((gaussZ P_s)⁻¹ * ((∫ u, gd_I u * f_I u) * Z_Ic)) *
        ((gaussZ P_s)⁻¹ * (Z_I * (∫ v, gd_Ic v * g_Ic v))) := by ring

/-! ### 4. Physical Finite-Torus Shifted-Window Profile-Opening Bound -/

/-- **Physical Finite-Torus Shifted-Window Profile-Opening Bound (`[SharpO4 §5.3–§5.5]`):**
directly instantiates `profile_opening_overlapping_failure_bound` on the concrete finite-torus
shifted-window Gaussian law `P_win := centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)`
with disjoint site-tangent coordinates `extFlatIdx E_ext d (x, a)` and universal chart-failure rate
`τ_c = (ρ / (2 * g * √d)) ^ 2 * holePrecLowerConst L / 6` (completely independent of `m, H_hole, b, R_win`!). -/
public theorem physical_hole_window_profile_opening_bound
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m d : ℕ) [NeZero m] (hd : 1 ≤ d)
    (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (hρ_small : holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win) ≤
      holePrecLowerConst L / (2 * holePrecUpperConst fam))
    {g ρ R h_cost : ℝ} (hg : 0 < g) (hρ : 0 < ρ) (hh_nn : 0 ≤ h_cost)
    (F : Finset {x // x ∈ holeExteriorSites m L H_hole})
    (μ : {x // x ∈ holeExteriorSites m L H_hole} → Fin d → ℝ)
    (hμ_bd : ∀ x ∈ F, ∑ a : Fin d, (μ x a) ^ 2 ≤ (ρ / 2) ^ 2)
    (prof cut detJ : {x // x ∈ holeExteriorSites m L H_hole} → (Fin d → ℝ) → ℝ)
    (hprof_01 : ∀ x ∈ F, ∀ v, 0 ≤ prof x v ∧ prof x v ≤ 1)
    (hcut_01 : ∀ x ∈ F, ∀ v, 0 ≤ cut x v ∧ cut x v ≤ 1)
    (hprof_plat : ∀ x ∈ F, ∀ v, ∑ a : Fin d, (v a) ^ 2 ≤ ρ ^ 2 → prof x v = 1)
    (hcut_supp : ∀ x ∈ F, ∀ v, cut x v ≠ 0 → ∑ a : Fin d, (v a) ^ 2 ≤ R ^ 2)
    (hdetJ_cost : ∀ x ∈ F, ∀ v, ∑ a : Fin d, (v a) ^ 2 ≤ R ^ 2 → |detJ x v - 1| ≤ h_cost)
    (hlog : Real.log (2 * (d : ℝ)) ≤
      (ρ / (2 * g * Real.sqrt (d : ℝ))) ^ 2 * holePrecLowerConst L / 6)
    {E_other : Set (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ)}
    (hEo_meas : MeasurableSet E_other)
    {τ_o : ℝ} {n : ℕ}
    (hEo_prob : ((centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)) E_other).toReal ≤
      Real.exp (-τ_o * (n : ℝ)))
    (M_rem : (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ) → ℝ)
    (hM_meas : Measurable M_rem) (hM_nn : ∀ Z, 0 ≤ M_rem Z)
    (hM_sq_int : Integrable (fun Z => M_rem Z ^ 2)
      (centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)))
    {B_rem : ℝ} (hB_nn : 0 ≤ B_rem)
    (hM_l2 : ∫ Z, M_rem Z ^ 2 ∂(centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)) ≤
      B_rem ^ 2)
    (hδ_meas : ∀ x ∈ F, Measurable (fun Z : Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ =>
      let e := extFlatIdx {x // x ∈ holeExteriorSites m L H_hole} d
      let y : Fin d → ℝ := fun a => μ x a + g * Z (e (x, a))
      (prof x y - 1) + prof x y * cut x y * (detJ x y - 1))) :
    let e := extFlatIdx {x // x ∈ holeExteriorSites m L H_hole} d
    let P_win := centeredGaussProb (holeWindowSymmTensorPrec fam h m d H_hole R_win)
    let τ_c : ℝ := (ρ / (2 * g * Real.sqrt (d : ℝ))) ^ 2 * holePrecLowerConst L / 6
    let δ_site : (Fin (Fintype.card {x // x ∈ holeExteriorSites m L H_hole} * d) → ℝ) →
        {x // x ∈ holeExteriorSites m L H_hole} → ℝ := fun Z x =>
      let y : Fin d → ℝ := fun a => μ x a + g * Z (e (x, a))
      (prof x y - 1) + prof x y * cut x y * (detJ x y - 1)
    ∫ Z, E_other.indicator (fun Z => |∏ x ∈ F, δ_site Z x| * M_rem Z) Z ∂P_win ≤
      B_rem * Real.exp (-τ_o * (n : ℝ) / 4) * (h_cost + Real.exp (-τ_c / 4)) ^ F.card := by
  intro e P_win τ_c δ_site
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hprops := holeWindowSymmTensorPrec_props hL fam hL_hist h m d H_hole R_win hR hρ_small
  have : IsProbabilityMeasure P_win := hprops.2.2.2.2.2.1
  have hcoord_inj : ∀ x₁ x₂ a₁ a₂, e (x₁, a₁) = e (x₂, a₂) → x₁ = x₂ ∧ a₁ = a₂ := by
    intro x₁ x₂ a₁ a₂ heq
    have hpair := e.injective heq
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hc_star_pos : 0 < 3 / (2 * holePrecLowerConst L) := by positivity
  have hτ_eq : (ρ / (2 * g * Real.sqrt (d : ℝ))) ^ 2 / (4 * (3 / (2 * holePrecLowerConst L))) =
      τ_c := by
    dsimp only [τ_c]; field_simp [hc_pos.ne']; ring
  have hlog' : Real.log (2 * (d : ℝ)) ≤
      (ρ / (2 * g * Real.sqrt (d : ℝ))) ^ 2 / (4 * (3 / (2 * holePrecLowerConst L))) := by
    rwa [hτ_eq]
  have hmain := profile_opening_overlapping_failure_bound P_win hd hc_star_pos hg hρ hh_nn
    (fun Z => Z) (fun i => measurable_pi_apply i) hprops.2.2.2.2.2.2.2
    (fun x a => e (x, a)) hcoord_inj F μ hμ_bd prof cut detJ
    hprof_01 hcut_01 hprof_plat hcut_supp hdetJ_cost hlog'
    hEo_meas hEo_prob M_rem hM_meas hM_nn hM_sq_int hB_nn hM_l2 hδ_meas
  simpa only [hτ_eq] using hmain

end PCMMassGap
