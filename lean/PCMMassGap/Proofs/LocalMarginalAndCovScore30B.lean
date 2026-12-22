-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.WindowResolvent30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.FrozenAngleChartsAndHoleResolvent30B
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Purely Local Symmetrized Marginal Gaussian Law, Linear-Interpolation Covariance-Variation Score & Shifted Window Residual Difference

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing three
exact local marginal and history-comparison bridges for Section 3 (`[SharpO4 §5.4–5.6]`):

1. **Purely Local Symmetrized Marginal Covariance `localSymmMarginalCov` & Local `HasLaw`
   (`local_symm_marginal_spectral_and_law`):**
   - Restricts `tensorIdMat (holeSymmLocalCov fam h m H_hole R_win) d` to ANY finite local read set
     `I` (never reading holes outside radius `R_win`!).
   - Whenever `c_L⁻¹ * ρ_win ≤ (2 * C_L)⁻¹`, proves `IsHermitian`, two-sided spectral bounds
     `(2 * C_L)⁻¹ I ≤ S_loc ≤ U I` (`U := c_L⁻¹ + (2 * C_L)⁻¹`), invertibility, precision bounds
     `U⁻¹ I ≤ S_loc⁻¹ ≤ (2 * C_L) I`, and exact `HasLaw` under `centeredGaussProb S_loc⁻¹` with
     variance ceiling `c_star = U`!
2. **Exact Linear-Interpolation Covariance-Variation Score & `L⁴` Bound
   (`covInterpScore`, `cov_interp_score_L4_bound`):**
   - For ANY two symmetric PD covariances `Σ₁, Σ₂` obeying `λ_min I ≤ Σ_r ≤ U I`, `H := Σ₂ - Σ₁`,
     and any `t ∈ [0, 1]`, the convex interpolation `Σ_t = (1 - t) • Σ₁ + t • Σ₂` preserves
     `λ_min I ≤ Σ_t ≤ U I`, and the exact covariance-variation score
     `covInterpScore Σ_t H z = (1/2) ∑ i, protectedReadSecondScore Σ_t univ (e_i) (H e_i) z`
     obeys `(∫ covInterpScore⁴ dγ_{Q_t})^{1/4} ≤ 3 * λ_min⁻¹ * ∑ i, ‖H e_i‖₂`
     (hence `≤ 6 * C_L * k * g_0² * η` for `λ_min = (2 * C_L)⁻¹` and `‖H e_i‖₂ ≤ g_0² * η`!).
3. **Exact Shifted Residual Difference with Extra `exp(-(α / 4) * R_win)` Window Gain
   (`hole_window_shifted_residual_diff_bound`):**
   - For any two histories `h₁, h₂`, radius `R_win ≥ 0`, shift `u ≥ 0`, and
     `E_r := (A_r + u • 1) * Pi_r - 1`, proves exact interior vanishing `(E₂ - E₁) y x = 0` on
     `W x`, exact exterior identity `(E₂ - E₁) y x = (ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x`, and
     the weighted `α / 4` residual bound
     `∑ y, |E₂ y x - E₁ y x| * exp((α/4) dist y x) ≤ exp(-(α/4) R_win) * η * (g_u + (famKExpConst fam + exp 1) * g_u²)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Purely Local Symmetrized Marginal Gaussian Law & Local `App D` Closure -/

/-- Purely local symmetrized marginal covariance matrix `Σ_loc = (C_s ⊗ I_d)|_{I × I}` on any
finite local read subset `I` of exterior site-color coordinates, reindexed to `Fin k`. -/
noncomputable def localSymmMarginalCov {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (H_hole : Finset (TorusSite (m * L))) (R_win : ℝ) (d k : ℕ)
    (I : Finset ({z // z ∈ holeExteriorSites m L H_hole} × Fin d))
    (eI : I ≃ Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => tensorIdMat (holeSymmLocalCov fam h m H_hole R_win) d (eI.symm i).1 (eI.symm j).1

/-- **Purely Local Symmetrized Marginal Spectral Bounds, `HasLaw` & Local `App D` Wiring:**
whenever `c_L⁻¹ * ρ_win ≤ (2 * C_L)⁻¹`, `Σ_loc = localSymmMarginalCov ...` obeys
`(2 * C_L)⁻¹ I ≤ Σ_loc ≤ U I` (`U = c_L⁻¹ + (2 * C_L)⁻¹`), its precision `Q_loc = Σ_loc⁻¹` obeys
`U⁻¹ I ≤ Q_loc ≤ (2 * C_L) I`, and `centeredGaussProb Q_loc` discharges `HasLaw` with `c_star = U`! -/
public theorem local_symm_marginal_spectral_and_law {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win)
    (hsmall : (holePrecLowerConst L)⁻¹ *
        (holeWinConst fam * Real.exp (-(holeCTRate fam / 2) * R_win)) ≤
      (2 * holePrecUpperConst fam)⁻¹)
    (d k : ℕ)
    (I : Finset ({z // z ∈ holeExteriorSites m L H_hole} × Fin d))
    (eI : I ≃ Fin k) :
    let S_loc := localSymmMarginalCov fam h m H_hole R_win d k I eI
    let Q_loc := S_loc⁻¹
    let C_L := holePrecUpperConst fam
    let U := (holePrecLowerConst L)⁻¹ + (2 * C_L)⁻¹
    S_loc.IsHermitian ∧
    (∀ w : Fin k → ℝ, (2 * C_L)⁻¹ * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (S_loc *ᵥ w) ∧
      dotProduct w (S_loc *ᵥ w) ≤ U * (∑ i : Fin k, w i ^ 2)) ∧
    Q_loc.IsHermitian ∧
    Q_loc * S_loc = 1 ∧
    (∀ w : Fin k → ℝ, U⁻¹ * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (Q_loc *ᵥ w) ∧
      dotProduct w (Q_loc *ᵥ w) ≤ (2 * C_L) * (∑ i : Fin k, w i ^ 2)) ∧
    IsProbabilityMeasure (centeredGaussProb Q_loc) ∧
    (∀ v : Fin k → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ U * ∑ i : Fin k, (v i) ^ 2 ∧
      HasLaw (fun z : Fin k → ℝ => ∑ i : Fin k, v i * z i)
        (gaussianReal 0 σsq) (centeredGaussProb Q_loc)) := by
  intro S_loc Q_loc C_L U
  have hc_pos : 0 < holePrecLowerConst L := holePrecLowerConst_pos hL
  have hC_pos : 0 < C_L := holePrecUpperConst_pos fam
  have hU_pos : 0 < U := by dsimp only [U]; positivity
  have h2C_pos : 0 < (2 * C_L)⁻¹ := by positivity
  have hsymm := hole_symm_local_cov_properties hL fam hL_hist h m H_hole R_win hR
  have hCs_herm : (holeSymmLocalCov fam h m H_hole R_win).IsHermitian := hsymm.1
  have hCs_T : (holeSymmLocalCov fam h m H_hole R_win)ᵀ = holeSymmLocalCov fam h m H_hole R_win := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hCs_herm
  have hCs_bd := (hsymm.2.2.2.2.2.1 hsmall).1
  have hS_herm : S_loc.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [Matrix.transpose_apply, S_loc, localSymmMarginalCov, tensorIdMat]
    by_cases hc : (eI.symm j).1.2 = (eI.symm i).1.2
    · rw [ite_eq_left hc, ite_eq_left hc.symm]
      exact congrFun (congrFun hCs_T (eI.symm i).1.1) (eI.symm j).1.1
    · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc)]
  -- Extend `w : Fin k → ℝ` by zero to `{z // z ∈ E_ext} × Fin d`
  have hS_bd : ∀ w : Fin k → ℝ, (2 * C_L)⁻¹ * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (S_loc *ᵥ w) ∧
      dotProduct w (S_loc *ᵥ w) ≤ U * (∑ i : Fin k, w i ^ 2) := by
    intro w
    let extW : {z // z ∈ holeExteriorSites m L H_hole} × Fin d → ℝ :=
      fun p => if hp : p ∈ I then w (eI ⟨p, hp⟩) else 0
    have hnorm : ∑ a : Fin d, ∑ x, extW (x, a) ^ 2 = ∑ i : Fin k, w i ^ 2 := by
      rw [← Fintype.sum_prod_type_right (f := fun p : {z // z ∈ holeExteriorSites m L H_hole} × Fin d => extW p ^ 2)]
      have h1 : ∑ p : {z // z ∈ holeExteriorSites m L H_hole} × Fin d, extW p ^ 2 =
          ∑ p ∈ I, extW p ^ 2 := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [extW, hp]
      rw [h1, ← Finset.sum_coe_sort I, ← eI.sum_comp (fun i => w i ^ 2)]
      exact Finset.sum_congr rfl fun p _ => by simp [extW, p.2]
    have hquad : ∑ a : Fin d, dotProduct (fun x => extW (x, a))
        (holeSymmLocalCov fam h m H_hole R_win *ᵥ (fun x => extW (x, a))) =
        dotProduct w (S_loc *ᵥ w) := by
      change ∑ a : Fin d, ∑ x, extW (x, a) *
          (∑ y, holeSymmLocalCov fam h m H_hole R_win x y * extW (y, a)) =
        ∑ i : Fin k, w i * (∑ j : Fin k, S_loc i j * w j)
      rw [← Fintype.sum_prod_type_right (f := fun p : {z // z ∈ holeExteriorSites m L H_hole} × Fin d =>
        extW p * (∑ y, holeSymmLocalCov fam h m H_hole R_win p.1 y * extW (y, p.2)))]
      have hsub1 : ∑ p : {z // z ∈ holeExteriorSites m L H_hole} × Fin d,
          extW p * (∑ y, holeSymmLocalCov fam h m H_hole R_win p.1 y * extW (y, p.2)) =
          ∑ p ∈ I, extW p * (∑ y, holeSymmLocalCov fam h m H_hole R_win p.1 y * extW (y, p.2)) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by simp [extW, hp]
      rw [hsub1, ← Finset.sum_coe_sort I, ← eI.sum_comp (fun i => w i * ∑ j : Fin k, S_loc i j * w j)]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [extW, p.2, ↓reduceDIte]
      congr 1
      rw [← eI.sum_comp (fun j => S_loc (eI p) j * w j)]
      have hsub2 : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          holeSymmLocalCov fam h m H_hole R_win p.1.1 y *
            (if h : (y, p.1.2) ∈ I then w (eI ⟨(y, p.1.2), h⟩) else 0) =
          ∑ q : {z // z ∈ holeExteriorSites m L H_hole} × Fin d,
            tensorIdMat (holeSymmLocalCov fam h m H_hole R_win) d p.1 q * extW q := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single p.1.2]
        · dsimp only [tensorIdMat, extW]; rw [ite_eq_left rfl]
        · intro b _ hb; dsimp only [tensorIdMat]; rw [ite_eq_right (Ne.symm hb), zero_mul]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      rw [hsub2]
      have hsub3 : ∑ q : {z // z ∈ holeExteriorSites m L H_hole} × Fin d,
          tensorIdMat (holeSymmLocalCov fam h m H_hole R_win) d p.1 q * extW q =
          ∑ q ∈ I, tensorIdMat (holeSymmLocalCov fam h m H_hole R_win) d p.1 q * extW q := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq => by simp [extW, hq]
      rw [hsub3, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [S_loc, localSymmMarginalCov, extW]
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, dite_eq_left q.2]
    rw [← hquad, ← hnorm, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun a _ => (hCs_bd (fun x => extW (x, a))).1,
      Finset.sum_le_sum fun a _ => (hCs_bd (fun x => extW (x, a))).2⟩
  have hpd := pd_shift_invertible_and_bounds S_loc hS_herm (2 * C_L)⁻¹ U 0 h2C_pos le_rfl
    (fun w => (hS_bd w).1) (fun w => (hS_bd w).2)
  simp only [zero_smul, add_zero] at hpd
  have hQ_herm : Q_loc.IsHermitian := hpd.2.2.2.1
  have hQS : Q_loc * S_loc = 1 := hpd.2.2.1
  have hQ_bd : ∀ w : Fin k → ℝ, U⁻¹ * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (Q_loc *ᵥ w) ∧
      dotProduct w (Q_loc *ᵥ w) ≤ (2 * C_L) * (∑ i : Fin k, w i ^ 2) := fun w => by
    have hlo := hpd.2.2.2.2.2.2 w hU_pos
    have hhi := hpd.2.2.2.2.2.1 w
    rw [inv_inv] at hhi
    exact ⟨hlo, hhi⟩
  have hprob : IsProbabilityMeasure (centeredGaussProb Q_loc) :=
    centeredGaussProb_isProb Q_loc hQ_herm U⁻¹ (inv_pos.mpr hU_pos) (fun w => (hQ_bd w).1)
  have hlaw : ∀ v : Fin k → ℝ, ∃ σsq : NNReal,
      (σsq : ℝ) ≤ U * ∑ i : Fin k, (v i) ^ 2 ∧
      HasLaw (fun z : Fin k → ℝ => ∑ i : Fin k, v i * z i)
        (gaussianReal 0 σsq) (centeredGaussProb Q_loc) := fun v => by
    obtain ⟨σsq, _, hle, hl⟩ := centeredGaussProb_linear_hasLaw Q_loc S_loc hQ_herm U⁻¹
      (inv_pos.mpr hU_pos) (fun w => (hQ_bd w).1) hQS v
    rw [inv_inv] at hle
    exact ⟨σsq, hle, hl⟩
  exact ⟨hS_herm, hS_bd, hQ_herm, hQS, hQ_bd, hprob, hlaw⟩

/-! ### 2. Linear-Interpolation Covariance-Variation Score & Exact `L⁴` Bound -/

/-- Exact covariance-variation score along a linear covariance interpolation
`S_t = (1 - t) • S₁ + t • S₂` (`H = S₂ - S₁`):
`covInterpScore S_t H z = (1/2) * ∑ i, (s_{e_i}(z) * s_{H e_i}(z) - e_iᵀ S_t⁻¹ H e_i)`. -/
noncomputable def covInterpScore {k : ℕ} (S_t H : Matrix (Fin k) (Fin k) ℝ)
    (z : Fin k → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin k,
    protectedReadSecondScore S_t Finset.univ
      (fun j => (Pi.single i (1 : ℝ) : Fin k → ℝ) j.1)
      (fun j => (H *ᵥ (Pi.single i (1 : ℝ) : Fin k → ℝ)) j.1) z

/-- Elementary 2-term `L⁴` Minkowski triangle inequality on `centeredGaussProb Q`
via `a, b ≥ 0 ⟹ ((a + b)^4) ≤ (A + B)^4` after scaling by `A, B > 0`. -/
private lemma L4_add_le {N : ℕ} {P : Measure (Fin N → ℝ)}
    {f g : (Fin N → ℝ) → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : Integrable (fun z => (f z) ^ 4) P) (hg : Integrable (fun z => (g z) ^ 4) P)
    (hfg : Integrable (fun z => (f z + g z) ^ 4) P)
    (hfA : (∫ z, (f z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ A)
    (hgB : (∫ z, (g z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ B) :
    (∫ z, (f z + g z) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ A + B := by
  have hIf_nn : 0 ≤ ∫ z, (f z) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hIg_nn : 0 ≤ ∫ z, (g z) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hIfg_nn : 0 ≤ ∫ z, (f z + g z) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  have hIf_le : ∫ z, (f z) ^ 4 ∂P ≤ A ^ 4 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hIf_nn _) hfA (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul hIf_nn, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  have hIg_le : ∫ z, (g z) ^ 4 ∂P ≤ B ^ 4 := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hIg_nn _) hgB (by norm_num : (0 : ℝ) ≤ 4)
    rw [← Real.rpow_mul hIg_nn, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  -- Handle `A = 0` or `B = 0` cleanly; otherwise use convexity of `x ↦ x^4` on `ℝ`!
  by_cases hA0 : A = 0
  · subst hA0
    have hIf0 : ∫ z, (f z) ^ 4 ∂P = 0 := le_antisymm (by simpa using hIf_le) hIf_nn
    have hae0 : (fun z => (f z) ^ 4) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hf).mp hIf0
    have hcongr : ∫ z, (f z + g z) ^ 4 ∂P = ∫ z, (g z) ^ 4 ∂P :=
      integral_congr_ae (hae0.mono fun z hz => by
        have hfz : f z = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hz
        dsimp only []; rw [hfz, zero_add])
    rw [hcongr, zero_add]; exact hgB
  · by_cases hB0 : B = 0
    · subst hB0
      have hIg0 : ∫ z, (g z) ^ 4 ∂P = 0 := le_antisymm (by simpa using hIg_le) hIg_nn
      have hae0 : (fun z => (g z) ^ 4) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hg).mp hIg0
      have hcongr : ∫ z, (f z + g z) ^ 4 ∂P = ∫ z, (f z) ^ 4 ∂P :=
        integral_congr_ae (hae0.mono fun z hz => by
          have hgz : g z = 0 := (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hz
          dsimp only []; rw [hgz, add_zero])
      rw [hcongr, add_zero]; exact hfA
    · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
      have hAB_pos : 0 < A + B := by linarith only [hA_pos, hB_pos]
      -- Convexity of `t ↦ t^4` with weights `θ = A / (A + B)` and `1 - θ = B / (A + B)`:
      -- `((f + g)/(A + B))^4 = (θ (f/A) + (1-θ) (g/B))^4 ≤ θ (f/A)^4 + (1-θ) (g/B)^4`!
      have hconv4 : ∀ θ u v : ℝ, 0 ≤ θ → θ ≤ 1 →
          (θ * u + (1 - θ) * v) ^ 4 ≤ θ * u ^ 4 + (1 - θ) * v ^ 4 := by
        intro θ u v hθ0 hθ1
        have h1 : (θ * u + (1 - θ) * v) ^ 2 ≤ θ * u ^ 2 + (1 - θ) * v ^ 2 := by
          have hsq : 0 ≤ θ * (1 - θ) * (u - v) ^ 2 :=
            mul_nonneg (mul_nonneg hθ0 (by linarith only [hθ1])) (sq_nonneg _)
          nlinarith only [hsq]
        have h2 : (θ * u ^ 2 + (1 - θ) * v ^ 2) ^ 2 ≤ θ * (u ^ 2) ^ 2 + (1 - θ) * (v ^ 2) ^ 2 := by
          have hsq : 0 ≤ θ * (1 - θ) * (u ^ 2 - v ^ 2) ^ 2 :=
            mul_nonneg (mul_nonneg hθ0 (by linarith only [hθ1])) (sq_nonneg _)
          nlinarith only [hsq]
        have h3 : ((θ * u + (1 - θ) * v) ^ 2) ^ 2 ≤ (θ * u ^ 2 + (1 - θ) * v ^ 2) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
        have h4 : (θ * u + (1 - θ) * v) ^ 4 = ((θ * u + (1 - θ) * v) ^ 2) ^ 2 := by ring
        have h5 : θ * (u ^ 2) ^ 2 + (1 - θ) * (v ^ 2) ^ 2 = θ * u ^ 4 + (1 - θ) * v ^ 4 := by ring
        linarith only [h2, h3, h4, h5]
      have hpt : ∀ z, (f z + g z) ^ 4 ≤
          (A + B) ^ 3 / A ^ 3 * (f z) ^ 4 + (A + B) ^ 3 / B ^ 3 * (g z) ^ 4 := by
        intro z
        have hc := hconv4 (A / (A + B)) (f z / A) (g z / B)
          (div_nonneg hA_pos.le hAB_pos.le) (div_le_one_of_le₀ (by linarith only [hB_pos]) hAB_pos.le)
        have h1m : 1 - A / (A + B) = B / (A + B) := by field_simp [hAB_pos.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hc (pow_nonneg hAB_pos.le 4)
        have hL : (A + B) ^ 4 * (A / (A + B) * (f z / A) + (1 - A / (A + B)) * (g z / B)) ^ 4 =
            (f z + g z) ^ 4 := by
          rw [h1m]
          have : A / (A + B) * (f z / A) + B / (A + B) * (g z / B) = (f z + g z) / (A + B) := by
            field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
          rw [this, div_pow]; field_simp [hAB_pos.ne']
        have hR : (A + B) ^ 4 * (A / (A + B) * (f z / A) ^ 4 + (1 - A / (A + B)) * (g z / B) ^ 4) =
            (A + B) ^ 3 / A ^ 3 * (f z) ^ 4 + (A + B) ^ 3 / B ^ 3 * (g z) ^ 4 := by
          rw [h1m, div_pow, div_pow]; field_simp [hA_pos.ne', hB_pos.ne', hAB_pos.ne']
        linarith only [hmul, hL, hR]
      have hint_rhs : Integrable (fun z => (A + B) ^ 3 / A ^ 3 * (f z) ^ 4 +
          (A + B) ^ 3 / B ^ 3 * (g z) ^ 4) P :=
        (hf.const_mul _).add (hg.const_mul _)
      have hle_int := integral_mono hfg hint_rhs hpt
      rw [integral_add (hf.const_mul _) (hg.const_mul _), integral_const_mul, integral_const_mul] at hle_int
      have hbound4 : ∫ z, (f z + g z) ^ 4 ∂P ≤ (A + B) ^ 4 := by
        have h1 : (A + B) ^ 3 / A ^ 3 * ∫ z, (f z) ^ 4 ∂P ≤ (A + B) ^ 3 * A := by
          have := mul_le_mul_of_nonneg_left hIf_le (by positivity : 0 ≤ (A + B) ^ 3 / A ^ 3)
          have hEq : (A + B) ^ 3 / A ^ 3 * A ^ 4 = (A + B) ^ 3 * A := by field_simp [hA_pos.ne']
          linarith only [this, hEq]
        have h2 : (A + B) ^ 3 / B ^ 3 * ∫ z, (g z) ^ 4 ∂P ≤ (A + B) ^ 3 * B := by
          have := mul_le_mul_of_nonneg_left hIg_le (by positivity : 0 ≤ (A + B) ^ 3 / B ^ 3)
          have hEq : (A + B) ^ 3 / B ^ 3 * B ^ 4 = (A + B) ^ 3 * B := by field_simp [hB_pos.ne']
          linarith only [this, hEq]
        have h3 : (A + B) ^ 3 * A + (A + B) ^ 3 * B = (A + B) ^ 4 := by ring
        linarith only [hle_int, h1, h2, h3]
      calc (∫ z, (f z + g z) ^ 4 ∂P) ^ (1 / 4 : ℝ)
          ≤ ((A + B) ^ 4) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hIfg_nn hbound4 (by norm_num)
        _ = A + B := by
            rw [← Real.rpow_natCast (A + B) 4, ← Real.rpow_mul hAB_pos.le,
              show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **Exact Linear-Interpolation Covariance-Variation Score `L⁴` Bound:**
for ANY two symmetric PD covariances `Σ₁, Σ₂ : Matrix (Fin k) (Fin k) ℝ` satisfying
`λ_min I ≤ Σ_r ≤ U I`, `H := Σ₂ - Σ₁`, and ANY `t ∈ [0, 1]`:
`Σ_t = (1 - t) • Σ₁ + t • Σ₂` is symmetric with `λ_min I ≤ Σ_t ≤ U I`, its precision `Q_t = Σ_t⁻¹`
satisfies `U⁻¹ I ≤ Q_t ≤ λ_min⁻¹ I`, and `covInterpScore Σ_t H` is `L⁴`-integrable under
`centeredGaussProb Q_t` with exact Minkowski bound
`(∫ covInterpScore⁴ dγ_{Q_t})^{1/4} ≤ 3 * λ_min⁻¹ * ∑ i, √(∑ j, (H j i)²)`! -/
public theorem cov_interp_score_L4_bound {k : ℕ}
    (S₁ S₂ : Matrix (Fin k) (Fin k) ℝ)
    (hS₁ : S₁.IsHermitian) (hS₂ : S₂.IsHermitian)
    {lam_min U : ℝ} (hlam : 0 < lam_min) (hU : 0 < U)
    (hbd₁ : ∀ w : Fin k → ℝ, lam_min * (∑ i, w i ^ 2) ≤ dotProduct w (S₁ *ᵥ w) ∧
      dotProduct w (S₁ *ᵥ w) ≤ U * (∑ i, w i ^ 2))
    (hbd₂ : ∀ w : Fin k → ℝ, lam_min * (∑ i, w i ^ 2) ≤ dotProduct w (S₂ *ᵥ w) ∧
      dotProduct w (S₂ *ᵥ w) ≤ U * (∑ i, w i ^ 2))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let S_t := (1 - t) • S₁ + t • S₂
    let Q_t := S_t⁻¹
    let H := S₂ - S₁
    S_t.IsHermitian ∧
    Q_t.IsHermitian ∧
    Q_t * S_t = 1 ∧
    Measurable (covInterpScore S_t H) ∧
    Integrable (fun z : Fin k → ℝ => (covInterpScore S_t H z) ^ 4) (centeredGaussProb Q_t) ∧
    (∫ z : Fin k → ℝ, (covInterpScore S_t H z) ^ 4 ∂(centeredGaussProb Q_t)) ^ (1 / 4 : ℝ) ≤
      3 * lam_min⁻¹ * ∑ i : Fin k, Real.sqrt (∑ j : Fin k, (H j i) ^ 2) := by
  intro S_t Q_t H
  have hSt_herm : S_t.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1 : S₁ᵀ = S₁ := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS₁
    have h2 : S₂ᵀ = S₂ := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS₂
    dsimp only [S_t]
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, h1, h2]
  have hSt_bd : ∀ w : Fin k → ℝ, lam_min * (∑ i, w i ^ 2) ≤ dotProduct w (S_t *ᵥ w) ∧
      dotProduct w (S_t *ᵥ w) ≤ U * (∑ i, w i ^ 2) := fun w => by
    have hsplit : dotProduct w (S_t *ᵥ w) =
        (1 - t) * dotProduct w (S₁ *ᵥ w) + t * dotProduct w (S₂ *ᵥ w) := by
      dsimp only [S_t]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [hsplit]
    have h1 := hbd₁ w
    have h2 := hbd₂ w
    have h1t : 0 ≤ 1 - t := by linarith only [ht1]
    constructor
    · nlinarith only [h1.1, h2.1, ht0, h1t]
    · nlinarith only [h1.2, h2.2, ht0, h1t]
  have hpd := pd_shift_invertible_and_bounds S_t hSt_herm lam_min U 0 hlam le_rfl
    (fun w => (hSt_bd w).1) (fun w => (hSt_bd w).2)
  simp only [zero_smul, add_zero] at hpd
  have hQt_herm : Q_t.IsHermitian := hpd.2.2.2.1
  have hQtSt : Q_t * S_t = 1 := hpd.2.2.1
  have hQt_lo : ∀ w, U⁻¹ * (∑ i, w i ^ 2) ≤ dotProduct w (Q_t *ᵥ w) := fun w => hpd.2.2.2.2.2.2 w hU
  have hQt_hi : ∀ w, dotProduct w (Q_t *ᵥ w) ≤ lam_min⁻¹ * (∑ i, w i ^ 2) := hpd.2.2.2.2.2.1
  -- Per-index 2nd-order protected score `f i`
  let f : Fin k → (Fin k → ℝ) → ℝ := fun i =>
    protectedReadSecondScore S_t Finset.univ
      (fun j => (Pi.single i (1 : ℝ) : Fin k → ℝ) j.1)
      (fun j => (H *ᵥ (Pi.single i (1 : ℝ) : Fin k → ℝ)) j.1)
  have hf_props : ∀ i : Fin k,
      Measurable (f i) ∧
      Integrable (fun z => (f i z) ^ 4) (centeredGaussProb Q_t) ∧
      (∫ z, (f i z) ^ 4 ∂(centeredGaussProb Q_t)) ^ (1 / 4 : ℝ) ≤
        6 * lam_min⁻¹ * Real.sqrt (∑ j : Fin k, (H j i) ^ 2) := by
    intro i
    have h2 := centeredGaussProb_protected_second_order_ibp Q_t S_t hQt_herm U⁻¹ lam_min⁻¹
      (inv_pos.mpr hU) (inv_pos.mpr hlam) hQt_lo hQt_hi hQtSt Finset.univ
      (fun j => (Pi.single i (1 : ℝ) : Fin k → ℝ) j.1)
      (fun j => (H *ᵥ (Pi.single i (1 : ℝ) : Fin k → ℝ)) j.1)
    have hu_norm : ∑ j : (Finset.univ : Finset (Fin k)), ((Pi.single i (1 : ℝ) : Fin k → ℝ) j.1) ^ 2 = 1 := by
      rw [Finset.sum_coe_sort Finset.univ (fun j : Fin k => ((Pi.single i (1 : ℝ) : Fin k → ℝ) j) ^ 2)]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hv_norm : ∑ j : (Finset.univ : Finset (Fin k)), ((H *ᵥ (Pi.single i (1 : ℝ) : Fin k → ℝ)) j.1) ^ 2 =
        ∑ j : Fin k, (H j i) ^ 2 := by
      rw [Finset.sum_coe_sort Finset.univ (fun j : Fin k => ((H *ᵥ (Pi.single i (1 : ℝ) : Fin k → ℝ)) j) ^ 2)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mulVec_single]; simp
    refine ⟨h2.1, h2.2.1, ?_⟩
    have hb := h2.2.2.1
    rw [hu_norm, Real.sqrt_one, mul_one, hv_norm] at hb
    exact hb
  have hmeas_sum : Measurable (covInterpScore S_t H) :=
    (Finset.measurable_sum Finset.univ fun i _ => (hf_props i).1).const_mul (1 / 2 : ℝ)
  -- Induction on `s : Finset (Fin k)` for `L⁴` integrability and Minkowski triangle bound!
  have hind : ∀ s : Finset (Fin k),
      Integrable (fun z => (∑ i ∈ s, f i z) ^ 4) (centeredGaussProb Q_t) ∧
      (∫ z, (∑ i ∈ s, f i z) ^ 4 ∂(centeredGaussProb Q_t)) ^ (1 / 4 : ℝ) ≤
        ∑ i ∈ s, (6 * lam_min⁻¹ * Real.sqrt (∑ j : Fin k, (H j i) ^ 2)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_pow (by decide : 4 ≠ 0)]
      exact ⟨integrable_zero _ _ _, by simp⟩
    | @insert a s ha ih =>
      have hmeas_ins : Measurable (fun z => (f a z + ∑ i ∈ s, f i z) ^ 4) :=
        ((hf_props a).1.add (Finset.measurable_sum s fun i _ => (hf_props i).1)).pow_const 4
      have hint_ins : Integrable (fun z => (f a z + ∑ i ∈ s, f i z) ^ 4) (centeredGaussProb Q_t) := by
        refine (((hf_props a).2.1.add ih.1).const_mul 8).mono' hmeas_ins.aestronglyMeasurable
          (Filter.Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        dsimp only [Pi.add_apply]
        have hident : 8 * ((f a z) ^ 4 + (∑ i ∈ s, f i z) ^ 4) - (f a z + ∑ i ∈ s, f i z) ^ 4 =
            (f a z - ∑ i ∈ s, f i z) ^ 2 *
              (5 * (f a z + ∑ i ∈ s, f i z) ^ 2 + 2 * (f a z) ^ 2 + 2 * (∑ i ∈ s, f i z) ^ 2) := by ring
        have hnn : 0 ≤ (f a z - ∑ i ∈ s, f i z) ^ 2 *
            (5 * (f a z + ∑ i ∈ s, f i z) ^ 2 + 2 * (f a z) ^ 2 + 2 * (∑ i ∈ s, f i z) ^ 2) :=
          mul_nonneg (sq_nonneg _) (by positivity)
        linarith only [hident, hnn]
      have hsum_eq : (fun z => (∑ i ∈ insert a s, f i z) ^ 4) =
          fun z => (f a z + ∑ i ∈ s, f i z) ^ 4 := by
        ext z; rw [Finset.sum_insert ha]
      rw [hsum_eq, Finset.sum_insert ha]
      refine ⟨hint_ins, L4_add_le (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        (hf_props a).2.1 ih.1 hint_ins (hf_props a).2.2 ih.2⟩
  obtain ⟨hint_univ, hbd_univ⟩ := hind Finset.univ
  have hcov_pow4 : (fun z => (covInterpScore S_t H z) ^ 4) =
      fun z => ((1 / 2 : ℝ) ^ 4) * (∑ i : Fin k, f i z) ^ 4 := by
    ext z; unfold covInterpScore; rw [mul_pow]
  refine ⟨hSt_herm, hQt_herm, hQtSt, hmeas_sum, ?_, ?_⟩
  · rw [hcov_pow4]; exact hint_univ.const_mul _
  · rw [hcov_pow4, integral_const_mul, Real.mul_rpow (by positivity) (integral_nonneg fun _ => by positivity)]
    have hhalf4 : ((1 / 2 : ℝ) ^ 4) ^ (1 / 4 : ℝ) = 1 / 2 := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ) 4, ← Real.rpow_mul (by norm_num),
        show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    rw [hhalf4]
    calc (1 / 2 : ℝ) * (∫ z, (∑ i : Fin k, f i z) ^ 4 ∂(centeredGaussProb Q_t)) ^ (1 / 4 : ℝ)
        ≤ (1 / 2 : ℝ) * ∑ i : Fin k, (6 * lam_min⁻¹ * Real.sqrt (∑ j : Fin k, (H j i) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd_univ (by norm_num)
      _ = 3 * lam_min⁻¹ * ∑ i : Fin k, Real.sqrt (∑ j : Fin k, (H j i) ^ 2) := by
          rw [← Finset.mul_sum]; ring

/-! ### 3. Shifted Window Residual Difference with Extra `exp(-(α / 4) * R_win)` Gain -/

/-- **Exact Shifted Window Residual Difference with `exp(-(α / 4) * R_win)` Gain:**
for ANY two histories `h₁, h₂` on the same hole set `H_hole`, radius `R_win ≥ 0`, shift `u ≥ 0`,
with `E_r := (A_r + u • 1) * Pi_r - 1` (`r = 1, 2`) and `ΔA := A₂ - A₁`:
1. Interior vanishing: for every `y ∈ W x`, `(E₂ - E₁) y x = 0`.
2. Exterior identity: for every `y ∉ W x`, `(E₂ - E₁) y x = (ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x`.
3. Weighted `α / 4` residual bound: for any uniform `α / 2`-weighted bound `η` on `|ΔA|`:
   `∑ y, |E₂ y x - E₁ y x| * exp((α/4) dist y x) ≤ exp(-(α/4) R_win) * η * (g_u + (famKExpConst fam + exp 1) * g_u²)`! -/
public theorem hole_window_shifted_residual_diff_bound {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (h₁ h₂ m : ℕ) [NeZero m] (H_hole : Finset (TorusSite (m * L)))
    (R_win : ℝ) (hR : 0 ≤ R_win) (u : ℝ) (hu : 0 ≤ u) :
    let A₁ := holeExteriorMatrix fam h₁ m H_hole
    let A₂ := holeExteriorMatrix fam h₂ m H_hole
    let ΔA := A₂ - A₁
    let W := holeExtWindow m L H_hole R_win
    let Pi₁ := principalWindowInvMat (A₁ + u • 1) W
    let Pi₂ := principalWindowInvMat (A₂ + u • 1) W
    let E₁ := (A₁ + u • 1) * Pi₁ - 1
    let E₂ := (A₂ + u • 1) * Pi₂ - 1
    let α := holeCTRate fam
    let c_L := holePrecLowerConst L
    let g_u : ℝ := (2 / (c_L + u)) * (2 / (1 - Real.exp (-(α / 2)))) ^ 2
    (∀ x y, y ∈ W x → E₂ y x - E₁ y x = 0) ∧
    (∀ x y, y ∉ W x → E₂ y x - E₁ y x = (ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x) ∧
    (∀ η : ℝ, (∀ b, ∑ a, |ΔA a b| * Real.exp ((α / 2) * torusL1Dist (m * L) a.1 b.1) ≤ η) →
      ∀ x, ∑ y, |E₂ y x - E₁ y x| * Real.exp ((α / 4) * torusL1Dist (m * L) y.1 x.1) ≤
        Real.exp (-(α / 4) * R_win) * η * (g_u + (famKExpConst fam + Real.exp 1) * g_u ^ 2)) := by
  intro A₁ A₂ ΔA W Pi₁ Pi₂ E₁ E₂ α c_L g_u
  have hc_pos : 0 < c_L := holePrecLowerConst_pos hL
  have hα_pos : 0 < α := holeCTRate_pos hL fam
  have hcu_pos : 0 < c_L + u := by linarith only [hc_pos, hu]
  have hhist := hole_window_history_diff_bound hL fam hL_hist h₁ h₂ m H_hole R_win hR u hu
  -- Interior vanishing of `E_r` via `principalWindowInvMat`
  have hE_int : ∀ (h : ℕ) (x y : {z // z ∈ holeExteriorSites m L H_hole}), y ∈ W x →
      ((holeExteriorMatrix fam h m H_hole + u • 1) *
        principalWindowInvMat (holeExteriorMatrix fam h m H_hole + u • 1) W - 1) y x = 0 := by
    intro h x y hy
    have hx_in : x ∈ W x := by
      dsimp only [W, holeExtWindow]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusL1Dist_self]; exact hR
    have hsp := holeExteriorMatrix_spectral_bounds hL fam hL_hist h m H_hole
    -- Principal submatrix on `W x` is strictly PD (hence invertible)
    let AW : Matrix (W x) (W x) ℝ := fun a b => (holeExteriorMatrix fam h m H_hole + u • 1) a.1 b.1
    have hAW_herm : AW.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext a b
      have hT : (holeExteriorMatrix fam h m H_hole)ᵀ = holeExteriorMatrix fam h m H_hole := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp.1
      change (holeExteriorMatrix fam h m H_hole + u • 1) b.1 a.1 =
        (holeExteriorMatrix fam h m H_hole + u • 1) a.1 b.1
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have hsym : holeExteriorMatrix fam h m H_hole b.1 a.1 = holeExteriorMatrix fam h m H_hole a.1 b.1 :=
        congrFun (congrFun hT a.1) b.1
      by_cases hab : a.1 = b.1
      · simp [hab]
      · simp [hsym, hab, Ne.symm hab]
    have hAW_lo : ∀ v : W x → ℝ, (c_L + u) * (∑ a : W x, v a ^ 2) ≤ dotProduct v (AW *ᵥ v) := by
      intro v
      let vExt : {z // z ∈ holeExteriorSites m L H_hole} → ℝ := fun z => if hz : z ∈ W x then v ⟨z, hz⟩ else 0
      have hnorm : ∑ z, vExt z ^ 2 = ∑ a : W x, v a ^ 2 := by
        have h1 : ∑ z, vExt z ^ 2 = ∑ z ∈ W x, vExt z ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [vExt, hz]
        rw [h1, ← Finset.sum_coe_sort (W x)]
        exact Finset.sum_congr rfl fun a _ => by simp [vExt, a.2]
      have hquad : dotProduct vExt ((holeExteriorMatrix fam h m H_hole + u • 1) *ᵥ vExt) =
          dotProduct v (AW *ᵥ v) := by
        change ∑ z, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w =
          ∑ a : W x, v a * ∑ b : W x, AW a b * v b
        have h1 : ∑ z, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w =
            ∑ z ∈ W x, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [vExt, hz]
        rw [h1, ← Finset.sum_coe_sort (W x)]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [vExt, a.2, ↓reduceDIte]; congr 1
        have h2 : ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) a.1 w *
              (if hw : w ∈ W x then v ⟨w, hw⟩ else 0) =
            ∑ w ∈ W x, (holeExteriorMatrix fam h m H_hole + u • 1) a.1 w *
              (if hw : w ∈ W x then v ⟨w, hw⟩ else 0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by simp [hw]
        rw [h2, ← Finset.sum_coe_sort (W x)]
        exact Finset.sum_congr rfl fun b _ => by simp [AW, b.2]
      have hlo_A := hsp.2.1 vExt
      have h1_quad : dotProduct vExt ((u • (1 : Matrix _ _ ℝ)) *ᵥ vExt) = u * ∑ z, vExt z ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; unfold dotProduct; refine Finset.sum_congr rfl fun z _ => (sq _).symm
      rw [← hquad, ← hnorm, Matrix.add_mulVec, dotProduct_add, h1_quad]
      nlinarith only [hlo_A]
    have hAW_hi : ∀ v : W x → ℝ, dotProduct v (AW *ᵥ v) ≤
        (holePrecUpperConst fam + u) * (∑ a : W x, v a ^ 2) := by
      intro v
      let vExt : {z // z ∈ holeExteriorSites m L H_hole} → ℝ := fun z => if hz : z ∈ W x then v ⟨z, hz⟩ else 0
      have hnorm : ∑ z, vExt z ^ 2 = ∑ a : W x, v a ^ 2 := by
        have h1 : ∑ z, vExt z ^ 2 = ∑ z ∈ W x, vExt z ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [vExt, hz]
        rw [h1, ← Finset.sum_coe_sort (W x)]
        exact Finset.sum_congr rfl fun a _ => by simp [vExt, a.2]
      have hquad : dotProduct vExt ((holeExteriorMatrix fam h m H_hole + u • 1) *ᵥ vExt) =
          dotProduct v (AW *ᵥ v) := by
        change ∑ z, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w =
          ∑ a : W x, v a * ∑ b : W x, AW a b * v b
        have h1 : ∑ z, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w =
            ∑ z ∈ W x, vExt z * ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) z w * vExt w := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by simp [vExt, hz]
        rw [h1, ← Finset.sum_coe_sort (W x)]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [vExt, a.2, ↓reduceDIte]; congr 1
        have h2 : ∑ w, (holeExteriorMatrix fam h m H_hole + u • 1) a.1 w *
              (if hw : w ∈ W x then v ⟨w, hw⟩ else 0) =
            ∑ w ∈ W x, (holeExteriorMatrix fam h m H_hole + u • 1) a.1 w *
              (if hw : w ∈ W x then v ⟨w, hw⟩ else 0) := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => by simp [hw]
        rw [h2, ← Finset.sum_coe_sort (W x)]
        exact Finset.sum_congr rfl fun b _ => by simp [AW, b.2]
      have hhi_A := hsp.2.2.1 vExt
      have h1_quad : dotProduct vExt ((u • (1 : Matrix _ _ ℝ)) *ᵥ vExt) = u * ∑ z, vExt z ^ 2 := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
        congr 1; unfold dotProduct; refine Finset.sum_congr rfl fun z _ => (sq _).symm
      rw [← hquad, ← hnorm, Matrix.add_mulVec, dotProduct_add, h1_quad]
      nlinarith only [hhi_A]
    have hAW_pd := pd_shift_invertible_and_bounds AW hAW_herm (c_L + u) (holePrecUpperConst fam + u)
      0 hcu_pos le_rfl hAW_lo hAW_hi
    simp only [zero_smul, add_zero] at hAW_pd
    simp only [Matrix.sub_apply, Matrix.mul_apply]
    have hsub_sum : ∑ z, (holeExteriorMatrix fam h m H_hole + u • 1) y z *
          principalWindowInvMat (holeExteriorMatrix fam h m H_hole + u • 1) W z x =
        ∑ z ∈ W x, (holeExteriorMatrix fam h m H_hole + u • 1) y z *
          principalWindowInvMat (holeExteriorMatrix fam h m H_hole + u • 1) W z x := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
        dsimp only [principalWindowInvMat]; rw [dite_eq_right hz, mul_zero]
    rw [hsub_sum, ← Finset.sum_coe_sort (W x)]
    have hmul_eq : ∑ z : W x, (holeExteriorMatrix fam h m H_hole + u • 1) y z.1 *
          principalWindowInvMat (holeExteriorMatrix fam h m H_hole + u • 1) W z.1 x =
        (AW * AW⁻¹) ⟨y, hy⟩ ⟨x, hx_in⟩ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun z _ => ?_
      dsimp only [AW, principalWindowInvMat]
      rw [dite_eq_left z.2, dite_eq_left hx_in]; rfl
    rw [hmul_eq, hAW_pd.2.1]
    simp only [Matrix.one_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : (⟨y, hy⟩ : W x) ≠ ⟨x, hx_in⟩ := fun heq => hyx (congrArg Subtype.val heq)
      simp [hyx, hne]
  have hint_zero : ∀ x y, y ∈ W x → E₂ y x - E₁ y x = 0 := fun x y hy => by
    dsimp only [E₂, E₁, A₂, A₁, Pi₂, Pi₁]
    rw [hE_int h₂ x y hy, hE_int h₁ x y hy, sub_self]
  have hext_eq : ∀ x y, y ∉ W x → E₂ y x - E₁ y x = (ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x := by
    intro x y hy
    have hPi1_0 : Pi₁ y x = 0 := by dsimp only [Pi₁, principalWindowInvMat]; rw [dite_eq_right hy]
    have hPi2_0 : Pi₂ y x = 0 := by dsimp only [Pi₂, principalWindowInvMat]; rw [dite_eq_right hy]
    have halg : E₂ - E₁ = ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁) + u • (Pi₂ - Pi₁) := by
      dsimp only [E₁, E₂, ΔA]
      rw [Matrix.add_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, smul_sub]
      abel
    have hpt := congrFun (congrFun halg y) x
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hpt
    rw [hpt, hPi2_0, hPi1_0, sub_self, mul_zero, add_zero]; rfl
  refine ⟨hint_zero, hext_eq, fun η hη x => ?_⟩
  -- For every `y ∉ W x`, `R_win < torusL1Dist (m * L) y.1 x.1`, yielding `exp(-(α/4) R_win)`!
  have hgain : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |E₂ y x - E₁ y x| * Real.exp ((α / 4) * torusL1Dist (m * L) y.1 x.1) ≤
      Real.exp (-(α / 4) * R_win) *
        ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          |(ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases hy : y ∈ W x
    · rw [hint_zero x y hy, abs_zero, zero_mul]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    · rw [hext_eq x y hy]
      have hgt : R_win < torusL1Dist (m * L) y.1 x.1 := by
        dsimp only [W, holeExtWindow] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hy
        rwa [torusL1Dist_symm (m * L) x.1 y.1] at hy
      have hexp_le : Real.exp ((α / 4) * torusL1Dist (m * L) y.1 x.1) ≤
          Real.exp (-(α / 4) * R_win) * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [hα_pos, hgt])
      have h1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg ((ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x))
      linarith only [h1]
  rw [mul_assoc (Real.exp (-(α / 4) * R_win))]
  refine hgain.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  -- Bound `∑ y, |(ΔA * Pi₂) y x| * exp((α/2) dist y x) ≤ η * g_u`
  -- and `∑ y, |(A₁ * (Pi₂ - Pi₁)) y x| * exp((α/2) dist y x) ≤ (famKExpConst fam + exp 1) * g_u² * η`!
  have hPi2_col : ∑ b : {z // z ∈ holeExteriorSites m L H_hole},
      |Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) ≤ g_u := by
    -- Every entry of `Pi₂` is bounded by `F_u b x = (2/(c_L+u)) exp(-α dist b x)` via `hole_window_history_diff_bound`?
    -- Directly: `|Pi₂ b x| ≤ (2/(c_L+u)) exp(-α dist b x)` by `hole_exterior_combes_thomas_decay` on `W x`!
    let F_u : {z // z ∈ holeExteriorSites m L H_hole} → {z // z ∈ holeExteriorSites m L H_hole} → ℝ :=
      fun y z => (2 / (c_L + u)) * Real.exp (-α * torusL1Dist (m * L) y.1 z.1)
    have hPi2_le : ∀ b, |Pi₂ b x| ≤ F_u b x := by
      intro b
      by_cases hb : b ∈ W x
      · have hx_in : x ∈ W x := by
          dsimp only [W, holeExtWindow]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, torusL1Dist_self]; exact hR
        let H_sub : Finset (TorusSite (m * L)) := Finset.univ \ (W x).image Subtype.val
        have hE_eq : holeExteriorSites m L H_sub = (W x).image Subtype.val := by
          ext z; simp [holeExteriorSites, H_sub]
        let eW : {z // z ∈ W x} ≃ {z // z ∈ holeExteriorSites m L H_sub} :=
          { toFun := fun a => ⟨a.1.1, by rw [hE_eq]; exact Finset.mem_image_of_mem _ a.2⟩
            invFun := fun c =>
              let hc : c.1 ∈ (W x).image Subtype.val := by rw [← hE_eq]; exact c.2
              let hxm : c.1 ∈ holeExteriorSites m L H_hole := by
                rcases Finset.mem_image.mp hc with ⟨a, _, hae⟩; rw [← hae]; exact a.2
              ⟨⟨c.1, hxm⟩, by
                rcases Finset.mem_image.mp hc with ⟨a, ha, hae⟩
                have : a = ⟨c.1, hxm⟩ := Subtype.ext hae
                rwa [← this]⟩
            left_inv := fun a => Subtype.ext (Subtype.ext rfl)
            right_inv := fun c => Subtype.ext rfl }
        let AW : Matrix (W x) (W x) ℝ := fun p q => (A₂ + u • 1) p.1 q.1
        let A_sub := holeExteriorMatrix fam h₂ m H_sub
        have hsp_sub := holeExteriorMatrix_spectral_bounds hL fam hL_hist h₂ m H_sub
        have hpd_sub := pd_shift_invertible_and_bounds A_sub hsp_sub.1 c_L (holePrecUpperConst fam)
          u hc_pos hu hsp_sub.2.1 hsp_sub.2.2.1
        have hAW_eq : ∀ p q : W x, AW p q = (A_sub + u • 1) (eW p) (eW q) := fun p q => by
          dsimp only [AW, A₂, A_sub]
          simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          have hbase : holeExteriorMatrix fam h₂ m H_hole p.1 q.1 =
              holeExteriorMatrix fam h₂ m H_sub (eW p) (eW q) := rfl
          rw [hbase]; congr 1
          have hiff : (p.1 = q.1) ↔ (eW p = eW q) :=
            ⟨fun h1 => congrArg eW (Subtype.ext h1), fun h1 => congrArg Subtype.val (eW.injective h1)⟩
          by_cases hpq : p.1 = q.1
          · simp [hpq, hiff.mp hpq]
          · have hne : eW p ≠ eW q := fun h1 => hpq (hiff.mpr h1)
            simp [hpq, hne]
        let P_inv : Matrix (W x) (W x) ℝ := fun p q => (A_sub + u • 1)⁻¹ (eW p) (eW q)
        have hmul_R : AW * P_inv = 1 := by
          ext p q; rw [Matrix.mul_apply]
          have hcongr : ∑ r : W x, AW p r * P_inv r q =
              ∑ r : W x, (A_sub + u • 1) (eW p) (eW r) * (A_sub + u • 1)⁻¹ (eW r) (eW q) :=
            Finset.sum_congr rfl fun r _ => by rw [hAW_eq p r]
          rw [hcongr, eW.sum_comp (fun r => (A_sub + u • 1) (eW p) r * (A_sub + u • 1)⁻¹ r (eW q)),
            ← Matrix.mul_apply, hpd_sub.2.1]
          simp only [Matrix.one_apply]
          by_cases hpq : p = q
          · subst hpq; simp
          · have hne : eW p ≠ eW q := fun heq => hpq (eW.injective heq)
            simp [hpq, hne]
        have hunit : IsUnit AW.det :=
          isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hmul_R, Matrix.det_one]))
        have hinv_eq : AW⁻¹ = P_inv := by
          calc AW⁻¹ = AW⁻¹ * 1 := (Matrix.mul_one _).symm
            _ = AW⁻¹ * (AW * P_inv) := by rw [hmul_R]
            _ = (AW⁻¹ * AW) * P_inv := (Matrix.mul_assoc _ _ _).symm
            _ = 1 * P_inv := by rw [Matrix.nonsing_inv_mul AW hunit]
            _ = P_inv := Matrix.one_mul _
        have hPi2_val : Pi₂ b x = AW⁻¹ ⟨b, hb⟩ ⟨x, hx_in⟩ := by
          dsimp only [Pi₂, principalWindowInvMat]
          rw [dite_eq_left hb, dite_eq_left hx_in]; rfl
        rw [hPi2_val, hinv_eq]
        exact hole_exterior_combes_thomas_decay hL fam hL_hist h₂ m H_sub u hu (eW ⟨b, hb⟩) (eW ⟨x, hx_in⟩)
      · have h0 : Pi₂ b x = 0 := by dsimp only [Pi₂, principalWindowInvMat]; rw [dite_eq_right hb]
        rw [h0, abs_zero]
        exact mul_nonneg (div_nonneg (by norm_num) hcu_pos.le) (Real.exp_pos _).le
    have hstep1 : ∑ b : {z // z ∈ holeExteriorSites m L H_hole},
          |Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) ≤
        (2 / (c_L + u)) * ∑ b : {z // z ∈ holeExteriorSites m L H_hole},
          Real.exp (-(α / 2) * torusL1Dist (m * L) x.1 b.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have h := mul_le_mul_of_nonneg_right (hPi2_le b)
        (Real.exp_pos ((α / 2) * torusL1Dist (m * L) b.1 x.1)).le
      refine h.trans_eq ?_
      dsimp only [F_u]; rw [mul_assoc, ← Real.exp_add, torusL1Dist_symm (m * L) b.1 x.1]
      congr 2; ring
    refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg (by norm_num) hcu_pos.le))
    let β : ℝ := α / 2
    have hβ_pos : 0 < β := half_pos hα_pos
    have h1d : ∀ a : ZMod (m * L),
        ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤ 2 / (1 - Real.exp (-β)) := by
      intro a
      have hlt1 : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
      have hden_pos : 0 < 1 - Real.exp (-β) := by linarith only [hlt1]
      have hsplit : ∑ b : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) a b : ℝ)) ≤
          (∑ b : ZMod (m * L), Real.exp (-β * ((b - a).val : ℝ))) +
          (∑ b : ZMod (m * L), Real.exp (-β * ((a - b).val : ℝ))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        unfold zmodDist
        rcases le_total (a - b).val (b - a).val with hle | hle
        · rw [min_eq_left hle]; linarith only [Real.exp_pos (-β * ((b - a).val : ℝ))]
        · rw [min_eq_right hle]; linarith only [Real.exp_pos (-β * ((a - b).val : ℝ))]
      have hgeom : ∀ (f : ZMod (m * L) → ZMod (m * L)), Function.Bijective f →
          ∑ b : ZMod (m * L), Real.exp (-β * ((f b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β)) := by
        intro f hf
        let eF := Equiv.ofBijective f hf
        change ∑ b : ZMod (m * L), Real.exp (-β * ((eF b).val : ℝ)) ≤ 1 / (1 - Real.exp (-β))
        rw [eF.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
        have heqv : ∑ c : ZMod (m * L), Real.exp (-β * (c.val : ℝ)) =
            ∑ k ∈ Finset.range (m * L), Real.exp (-β) ^ k := by
          rw [← Fin.sum_univ_eq_sum_range]
          let ez : Fin (m * L) ≃ ZMod (m * L) :=
            { toFun := fun k => (k.1 : ZMod (m * L))
              invFun := fun c => ⟨c.val, c.val_lt⟩
              left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
              right_inv := fun c => ZMod.natCast_zmod_val c }
          rw [← ez.sum_comp (fun c : ZMod (m * L) => Real.exp (-β * (c.val : ℝ)))]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hval : (ez k).val = k.1 := ZMod.val_natCast_of_lt k.isLt
          rw [hval, ← Real.exp_nat_mul]; congr 1; ring
        rw [heqv, geom_sum_eq hlt1.ne]
        have hpow_nn : 0 ≤ Real.exp (-β) ^ (m * L) := pow_nonneg (Real.exp_pos _).le _
        have hnum : (Real.exp (-β) ^ (m * L) - 1) / (Real.exp (-β) - 1) =
            (1 - Real.exp (-β) ^ (m * L)) / (1 - Real.exp (-β)) := by
          field_simp [hden_pos.ne', (sub_ne_zero.mpr hlt1.ne)]; ring
        rw [hnum]
        exact div_le_div_of_nonneg_right (by linarith only [hpow_nn]) hden_pos.le
      have h1 := hgeom (fun b => b - a) ⟨fun u v h => by linear_combination h, fun c => ⟨c + a, by ring⟩⟩
      have h2 := hgeom (fun b => a - b) ⟨fun u v h => by linear_combination -h, fun c => ⟨a - c, by ring⟩⟩
      have hadd2 : 1 / (1 - Real.exp (-β)) + 1 / (1 - Real.exp (-β)) = 2 / (1 - Real.exp (-β)) := by ring
      linarith only [hsplit, h1, h2, hadd2]
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun b => Real.exp (-β * torusL1Dist (m * L) x.1 b))]
    refine (Finset.sum_le_univ_sum_of_nonneg (fun _ => (Real.exp_pos _).le)).trans ?_
    rw [Fintype.sum_prod_type]
    have hfact : ∀ y1 : ZMod (m * L),
        ∑ y2 : ZMod (m * L), Real.exp (-β * torusL1Dist (m * L) x.1 (y1, y2)) =
        Real.exp (-β * (zmodDist (m * L) x.1.1 y1 : ℝ)) *
          ∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.2 y2 : ℝ)) := fun y1 => by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y2 _ => ?_
      unfold torusL1Dist; rw [← Real.exp_add]; congr 1; ring
    simp_rw [hfact, ← Finset.sum_mul]
    have hnn : 0 ≤ 2 / (1 - Real.exp (-β)) := by
      have : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hβ_pos])
      exact div_nonneg (by norm_num) (by linarith only [this])
    calc (∑ y1 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.1 y1 : ℝ))) *
          (∑ y2 : ZMod (m * L), Real.exp (-β * (zmodDist (m * L) x.1.2 y2 : ℝ)))
        ≤ (2 / (1 - Real.exp (-β))) * (2 / (1 - Real.exp (-β))) :=
          mul_le_mul (h1d x.1.1) (h1d x.1.2) (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) hnn
      _ = (2 / (1 - Real.exp (-β))) ^ 2 := (sq _).symm
  -- Weighted `α / 2` bound for `A₁` columns (by symmetry of `A₁`)
  have hA1_col : ∀ b : {z // z ∈ holeExteriorSites m L H_hole},
      ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |A₁ y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) ≤
      famKExpConst fam + Real.exp 1 := by
    intro b
    have hsp1 := holeExteriorMatrix_spectral_bounds hL fam hL_hist h₁ m H_hole
    have hT1 : A₁ᵀ = A₁ := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hsp1.1
    have h1 : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          |A₁ y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) ≤
        ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
          |A₁ b y| * Real.exp (α * torusL1Dist (m * L) b.1 y.1) := by
      refine Finset.sum_le_sum fun y _ => ?_
      have hsym_e : A₁ y b = A₁ b y := congrFun (congrFun hT1 b) y
      rw [hsym_e, torusL1Dist_symm (m * L) y.1 b.1]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
      nlinarith only [hα_pos, torusL1Dist_nonneg (m * L) b.1 y.1]
    refine h1.trans ?_
    change ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |torusCondPrec fam h₁ m b.1 y.1| * Real.exp (holeCTRate fam * torusL1Dist (m * L) b.1 y.1) ≤ _
    rw [Finset.sum_coe_sort (holeExteriorSites m L H_hole)
      (fun y => |torusCondPrec fam h₁ m b.1 y| * Real.exp (holeCTRate fam * torusL1Dist (m * L) b.1 y))]
    exact (Finset.sum_le_univ_sum_of_nonneg fun y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans
      (torusCondPrec_exp_row_sum_le hL fam h₁ m b.1)
  have hη_nn : 0 ≤ η :=
    (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hη x)
  have hB_nn : 0 ≤ famKExpConst fam + Real.exp 1 := by
    have h0 : 0 ≤ famKExpConst fam := le_trans (sq_nonneg fam.C_M) (le_max_right _ _)
    linarith only [h0, Real.exp_pos 1]
  -- Split `|ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)|` into two submultiplicative weighted `α / 2` terms
  have hterm1 : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |(ΔA * Pi₂) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤ η * g_u := by
    calc ∑ y, |(ΔA * Pi₂) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
        ≤ ∑ y, ∑ b, (|ΔA y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
            (|Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Matrix.mul_apply]
          refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul]
          have htri := torusL1Dist_triangle (m * L) y.1 b.1 x.1
          have hexp : Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤
              Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) *
              Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hα_pos, htri])
          calc |ΔA y b| * |Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
              ≤ |ΔA y b| * |Pi₂ b x| * (Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) *
                  Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = (|ΔA y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
                (|Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by ring
      _ = ∑ b, (∑ y, |ΔA y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
            (|Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ b, η * (|Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hη b)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = η * ∑ b, |Pi₂ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ η * g_u := mul_le_mul_of_nonneg_left hPi2_col hη_nn
  have hterm2 : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |(A₁ * (Pi₂ - Pi₁)) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤
      (famKExpConst fam + Real.exp 1) * (g_u ^ 2 * η) := by
    calc ∑ y, |(A₁ * (Pi₂ - Pi₁)) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
        ≤ ∑ y, ∑ b, (|A₁ y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
            (|Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [Matrix.mul_apply]
          refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Matrix.sub_apply, abs_mul]
          have htri := torusL1Dist_triangle (m * L) y.1 b.1 x.1
          have hexp : Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤
              Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) *
              Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith only [hα_pos, htri])
          calc |A₁ y b| * |Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)
              ≤ |A₁ y b| * |Pi₂ b x - Pi₁ b x| *
                  (Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1) *
                   Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
                mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = (|A₁ y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
                (|Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by ring
      _ = ∑ b, (∑ y, |A₁ y b| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 b.1)) *
            (|Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ b, (famKExpConst fam + Real.exp 1) *
            (|Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1)) :=
          Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hA1_col b)
            (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = (famKExpConst fam + Real.exp 1) *
            ∑ b, |Pi₂ b x - Pi₁ b x| * Real.exp ((α / 2) * torusL1Dist (m * L) b.1 x.1) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (famKExpConst fam + Real.exp 1) * (g_u ^ 2 * η) :=
          mul_le_mul_of_nonneg_left (hhist.2 η hη x) hB_nn
  have htri_sum : ∑ y : {z // z ∈ holeExteriorSites m L H_hole},
        |(ΔA * Pi₂ + A₁ * (Pi₂ - Pi₁)) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1) ≤
      (∑ y, |(ΔA * Pi₂) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)) +
      (∑ y, |(A₁ * (Pi₂ - Pi₁)) y x| * Real.exp ((α / 2) * torusL1Dist (m * L) y.1 x.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← add_mul, Matrix.add_apply]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
  linarith only [htri_sum, hterm1, hterm2]

end PCMMassGap
