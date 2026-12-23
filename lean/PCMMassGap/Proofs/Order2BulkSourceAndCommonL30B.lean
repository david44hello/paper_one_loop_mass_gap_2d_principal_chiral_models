-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.GroupObservationKernel
public import PCMMassGap.Proofs.PhysicalProjTaylorAndKernel30B
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unified Single-`L` Selector, Zero-Output Cubic Evenness, Square-Averaged Isotropic
Hessian Identification, Canonical Order-2 Bulk Recursion & Uniform-in-`s` Winding Tail

Pure-Lean formalization (standard axioms only) closing five structural interfaces
for Sections 3–4 (`v1.tex §§3–4`):

1. **Unified Single-`L` Selector (`exists_single_dyadic_L_full_30B`):**
   - Selects ONE dyadic `L = 2^q ≥ 16`, ONE `fam : ScalarBlockOperatorFamily smoothL5Profile1D L`,
     and ONE `smoothL5GroupObsSpec` simultaneously satisfying:
     - uniform-in-`h` coercivity `fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350`,
     - `C_B / L ≤ η`, `L⁻¹ ≤ η`, `C_sub / L ≤ 1 / 4`, `C_mask / L ≤ c_seed / 4`,
     - BOTH full infinite-support strict contractions (`≤ 1 / 2`) in `FullPathCoeffSpace n` (`3 ≤ n ≤ 6`)
       and `FullQuadCoeffSpace` (`n = 2`) at this EXACT `L`,
     - `fullQuadSubstOp_raw_affine_trace_zero` AND `canonical_quad_step_alpha_and_compensation`
       at this EXACT `L` (eliminating any separate threshold on `L`),
     - `smoothL5PhysicalKernelForL` and ALL SEVEN `common_P_and_L_closure_30B` inequalities at this `L`.
2. **Pointwise Zero-Output Cubic Vanishing & Conditional Bidegree `(2,1)/(1,2)` Covariance Split:**
   - `proj_conjTranspose_on_tube`: inside the `δ`-tube, `spec.proj (Aᴴ) = (spec.proj A)⁻¹`.
   - `zero_output_kinetic_and_obs_even`: for ANY skew-Hermitian fluctuation `X`, both real scalar
     spin convolutions `‖∑ c_y (exp(t X_y) - I)‖_HS²` and the projected observation chord at
     identity output `δ(1, proj(m(exp(t X))))²` are EXACTLY EVEN under `t ↦ -t` (pointwise
     vanishing of the pure-fluctuation cubic along every tangent ray!).
   - `centeredGaussProb_cubic_bidegree_21_12_cov`: for `C(Z) = C₂₁(Z) + C₁₂(Z)` with `C₂₁` odd
     and `C₁₂` even in `Z`, `E[C₂₁ * C₁₂] = 0` and `Var(C₂₁ + C₁₂) = E[C₂₁²] + Var(C₁₂)`
     (integrability via `2 |a b| ≤ a² + b²`, requiring ONLY 2nd and 4th conditional Gaussian moments).
3. **Square-Averaged Isotropic Hessian Identification (`v1.tex:1196–1228`):**
   - `squareAvg_affine_quad_eval`: for EVERY `(a₁, a₂) ∈ ℝ²` and `r, s : LatticeSite`,
     `(1 / 8) ∑_{g : Fin 8} (a · g r)(a · g s) = (1 / 2) (r · s) (a₁² + a₂²)`.
   - `fullQuad_squareAvg_affine_eval_eq_rawTrace`: for EVERY `c : FullQuadCoeffSpace σ` and EVERY
     `(a₁, a₂) ∈ ℝ²`, the square-averaged affine evaluation equals
     `(1 / 2) * fullQuadRawAffineCoeff c * (a₁² + a₂²)` (and on an orthonormal Lie basis `{T_a}`,
     equals `(1 / 2) * fullQuadRawAffineCoeff c * (‖A₁‖_HS² + ‖A₂‖_HS²)`), so zero raw trace
     implies IDENTICAL vanishing on all affine slopes `(a₁, a₂)`, not just on the trace!
4. **Canonical Order-2 Bulk Recursion & Geometric Convergence (`order2_canonical_recursion`):**
   - At the unified single `L`, proves that the recursive canonical compensated orbit
     `Q_comp 0 = 0`, `Q_raw h = fullQuadSubstOp (fam.P h) (0,0) Q_comp h + S2_raw h`,
     `α_h = fullQuadRawAffineCoeff (Q_raw h)`, `Q_comp (h + 1) = Q_raw h + α_h • c_kin (h + 1)`
     satisfies `α_h = fullQuadRawAffineCoeff (S2_raw h)`, `fullQuadRawAffineCoeff (Q_comp h) = 0`,
     uniform norm bound in `FullQuadCoeffSpace (fam.m_op / 2)`, and geometric convergence
     `|α_h - α_lim| ≤ C_α * ρ^h`.
5. **Uniform-in-`s` Layer-Summed Winding Tail (`layer_winding_sum_uniform_le`):**
   - Proves `∑_{j < s} C_W (m L^{j+1})² exp(-λ m L^{j+1}) ≤ C_W (8 / λ²) (1 - exp(-λ/2))⁻¹ exp(-(λ/2) m)`
     uniformly in `s : ℕ`, hence `< ε` for all `s` once `m ≥ 4` is chosen large enough!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 1. Unified Single-`L` Selector (Full-Space Contractions + Zero Raw Trace + 7 Inequalities) -/

/-- **Unified Single-`L` Selector for Sections 3 and 4:**
chooses ONE dyadic `L = 2^q ≥ 16`, ONE `ScalarBlockOperatorFamily smoothL5Profile1D L`, and
ONE attached `smoothL5GroupObsSpec` simultaneously satisfying:
1. `fam.C_hist / (fam.m_op ^ 2 * L) ≤ 1 / 1350`,
2. `C_B / L ≤ η`, `L⁻¹ ≤ η`, `C_sub / L ≤ 1 / 4`, `C_mask / L ≤ c_seed / 4`,
3. Full infinite-support strict contractions (`≤ 1 / 2`) for BOTH `fullHigherSubstOp` (`3 ≤ n ≤ 6`)
   and `fullQuadSubstOp` (`n = 2`) at `σ = fam.m_op / 2` and `fam.P h`,
4. Full infinite-support vanishing raw affine trace (`fullQuadRawAffineCoeff (fullQuadSubstOp ...) = 0`)
   AND `canonical_quad_step_alpha_and_compensation` at this EXACT `L`, `fam`, and `h` (NO separate `L`!),
5. `smoothL5PhysicalKernelForL` and ALL SEVEN `common_P_and_L_closure_30B` inequalities at this `L`! -/
public theorem exists_single_dyadic_L_full_30B
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (S4 : SharpO4ClusterBlockInputs)
    {η C_sub C_mask c_seed d0 R_star δ_obs : ℝ}
    (hη : 0 < η) (hCsub : 0 ≤ C_sub) (hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star)
    (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM)
    (D k_der : ℕ) :
    let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ)
    ∃ (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)),
      0 < C_B ∧
      let L : ℕ := 2 ^ q
      haveI : NeZero L := ⟨pow_ne_zero q (by norm_num)⟩
      fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 ∧
      C_B / (L : ℝ) ≤ η ∧
      (L : ℝ)⁻¹ ≤ η ∧
      C_sub / (L : ℝ) ≤ 1 / 4 ∧
      C_mask / (L : ℝ) ≤ c_seed / 4 ∧
      -- Full infinite-support strict contractions (`≤ 1/2`) at this exact `L`, `fam`, `σ = fam.m_op / 2`
      (∀ (h : ℕ),
        (∀ (n : ℕ), 3 ≤ n → n ≤ 6 →
          ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullPathCoeffSpace n (fam.m_op / 2)) (A_norm : ℝ),
            0 ≤ A_norm →
            (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
            weightedL1Norm (fullHigherSubstOp L n (fam.P h) O c₁ -
              fullHigherSubstOp L n (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm) ∧
        (∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)) (A2_norm : ℝ),
          0 ≤ A2_norm →
          (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
          weightedL1Norm (fullQuadSubstOp L (fam.P h) O c₁ -
            fullQuadSubstOp L (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A2_norm)) ∧
      -- Full infinite-support vanishing raw affine trace & canonical step at this exact `L`, `fam`, `h`
      (∀ (h : ℕ) (O : LatticeSite) (Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)),
        fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O Q_comp) = 0) ∧
      (∀ (h : ℕ) (O : LatticeSite) (Q_comp : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2))
        (S2_raw c_kin : FullQuadCoeffSpace (fam.m_op / 2)),
        (∀ R : ℕ,
          weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
            c_kin (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam (h + 1) R))) ≤
          kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ))) →
        let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
          fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
        let Q_raw := weightedL1Add hw_nn (fullQuadSubstOp L (fam.P h) O Q_comp) S2_raw
        let α := fullQuadRawAffineCoeff Q_raw
        let Q_next := weightedL1Add hw_nn Q_raw (weightedL1Smul α c_kin)
        α = fullQuadRawAffineCoeff S2_raw ∧ fullQuadRawAffineCoeff Q_next = 0) ∧
      -- Physical `smoothL5` kernel attached at this exact `L`
      (let hL6 : 6 ≤ L := by
         have h16 : 16 ≤ 2 ^ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
         dsimp only [L]; omega
       let spec := smoothL5GroupObsSpec M hM L hL6 δ_obs hδ_pos hδ_le
       ∃ _hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
           spec.proj (blockMatrixMean M spec cfg)),
         ∀ p : Fin L × Fin L, spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1.val p.2.val) ∧
      -- All seven `common_P_and_L_closure_30B` inequalities with the original `C_sub` at this exact `L`
      (∀ {γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
          C_p C_e c_L B' C_prot C_D c_M C_load : ℝ},
        0 < γ → 0 < C_L → 0 ≤ C_tail → 0 ≤ C_hess →
        0 ≤ C_reg → 0 ≤ C_old → 0 ≤ C_comp → 0 < c_comp →
        0 ≤ C_fail → 0 < c_fail →
        1 ≤ C_p → 0 < C_e → 0 < c_L → 0 ≤ B' →
        0 ≤ C_prot → 0 ≤ C_D → 0 < c_M → 0 ≤ C_load →
        ∃ H₀ : ℝ, max 8 (γ + 8) ≤ H₀ ∧ Real.exp (2 * P) < H₀ ∧
          ∀ H_j b o₁ : ℝ, H₀ ≤ H_j → H_j / 2 ≤ b → b ≤ 2 * H_j → o₁ ≤ 1 / 4 →
            let Hprev : ℝ := H_j - γ
            let M_win : ℝ := (Nat.ceil ((Real.log H_j) ^ 2) : ℝ)
            let p_j : ℝ := (Real.log H_j) ^ P
            let g : ℝ := b ^ (-(1 / 2 : ℝ))
            let t : ℝ := terminalCutoff P H_j
            let T : ℝ := H_j ^ (-(0.49 : ℝ))
            ((C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) + C_tail * g ^ (4.6 : ℝ) ≤
                Hprev ^ (-(2.05 : ℝ)) ∧
              ∀ Δ : ℝ, |Δ| ≤ C_hess * (terminalCutoff P Hprev) ^ (-(2 : ℝ)) * H_j ^ (-(2.05 : ℝ)) →
                |Δ| ≤ C_hess * H_j ^ (-(1.05 : ℝ))) ∧
            Real.exp (-(p_j ^ (3 / 10 : ℝ))) ≤ Real.exp (-(((Real.log Hprev) ^ P) ^ (1 / 4 : ℝ))) ∧
            (let η_reg := C_reg * g * M_win ^ D * p_j ^ D
             let η_old := C_old * M_win ^ D * H_j ^ (-(2.05 : ℝ))
             let compTerm : ℕ → ℝ := fun s =>
               (C_comp * M_win ^ D) ^ (s + 1) * Real.exp (-c_comp * p_j ^ 2 * ((s + 1 : ℕ) : ℝ))
             let η_fail := C_fail * M_win ^ D * Real.exp (-c_fail * p_j ^ 2 / M_win ^ D)
             let pathTerm : ℕ → ℝ := fun r =>
               (C_p * M_win ^ D) ^ (r + 2) * (2 + (r : ℝ)) ^ D * Real.exp (B' * ((r + 1 : ℕ) : ℝ)) *
                 (C_e * Real.exp (-c_L * M_win * ((r + 1 : ℕ) : ℝ))) ^ (1 / 8 : ℝ)
             Summable compTerm ∧ Summable pathTerm ∧
             C_L * M_win ^ 2 * (η_reg + η_old + (∑' s : ℕ, compTerm s) + η_fail +
               (∑' r : ℕ, pathTerm r)) < 1 / 4) ∧
            (C_prot * (M_win ^ D) ^ k_der * g ^ (-(k_der : ℝ)) *
                Real.exp (-c_fail * p_j ^ 2 / M_win ^ D) ≤
              Real.exp (-(c_fail / 2) * p_j ^ 2 / M_win ^ D)) ∧
            (C_D * M_win ^ D / p_j ^ 2 ≤ 1 / 4) ∧
            (C_L * M_win ^ D * (t ^ 3 + t * T ^ 2 + t * Real.exp (-c_M * M_win)) ≤
              (c_seed / 4) * t ^ 2) ∧
            (∀ (m : ℕ) [NeZero m] (x₀ : TorusSite m),
              let R_pad := maskReadingRadius M t R_star
              let adj : TorusBond m → TorusBond m → Prop := fun a b => endpointMinDist m a b ≤ 2 * R_pad
              letI : DecidablePred (fun C : Finset (TorusBond m) =>
                C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C) := Classical.decPred _
              (∑ C ∈ Finset.univ.filter (fun C : Finset (TorusBond m) =>
                  C.Nonempty ∧ IsConnectedFinset adj C ∧ x₀ ∈ paddedSpinSupp R_pad C),
                Real.exp (C_load * (C.card : ℝ)) *
                  Real.exp (-((1 / 2 - d0) / 2) * p_j ^ 2 * (C.card : ℝ))) ≤
              Real.exp (-(p_j ^ (1 / 4 : ℝ))))) := by
  intro P
  rcases S4.sharpO4_scalar_operators smoothL5Profile1D with
    ⟨L₀_op, hL₀_op, m_op, C0, C1, C2, C_M, C_hist, hm_op, hC0, hC1, hC2, hC_M, hC_hist, _, _, _, hfam_all⟩
  rcases S4.sharpO4_appB_linear_substitution m_op C1 C2 (m_op / 2) hm_op hC1 hC2
      (half_pos hm_op) le_rfl with
    ⟨L₀_B, C_B, hL₀_B, hCB_pos, _⟩
  obtain ⟨L₁_full, hL1_full, hFull_strict⟩ :=
    fullSubstOp_strict_contraction_large_L S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L₀_tr, hL0_tr, hTrace_zero⟩ :=
    fullQuadSubstOp_raw_affine_trace_zero S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L₀_can, hL0_can, hCan_step⟩ :=
    canonical_quad_step_alpha_and_compensation S4 hm_op hC1 hC2
  let L_all : ℕ := max (max L₀_op L₀_B) (max L₁_full (max L₀_tr L₀_can))
  let R_req : ℝ := max (max (16 : ℝ) (L_all : ℝ))
    (max (max (C_B / η) (1 / η)) (1350 * C_hist / m_op ^ 2))
  let C_sub_star : ℝ := max C_sub (R_req / 4)
  have hCsub_star : 0 ≤ C_sub_star := le_trans hCsub (le_max_left _ _)
  obtain ⟨q, hq4, hL_sub_star, hL_mask, hseven⟩ :=
    common_P_and_L_closure_30B M hCsub_star hCmask hcs hd0 hd0_lt hR D k_der
  let L : ℕ := 2 ^ q
  have hL16 : 16 ≤ L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
  have hL6 : 6 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hR_le_L : R_req ≤ (L : ℝ) := by
    have h1 : R_req / 4 ≤ C_sub_star := le_max_right _ _
    have h2 : C_sub_star ≤ (L : ℝ) / 4 := by
      have := (div_le_iff₀ hL_pos).mp hL_sub_star; linarith
    linarith
  have hLall_le : L_all ≤ L := by
    have h1 : (L_all : ℝ) ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_left _ _)).trans hR_le_L
    exact_mod_cast h1
  have hL_op : L₀_op ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLall_le
  have hL_full : L₁_full ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLall_le
  have hL_tr : L₀_tr ≤ L := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLall_le
  have hL_can : L₀_can ≤ L := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hLall_le
  rcases hfam_all L hL_op ⟨q, rfl⟩ with ⟨fam, hm_eq, _, hC1_eq, hC2_eq, _, hChist_eq, _⟩
  have hhist_le : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
    rw [hm_eq, hChist_eq]
    have h1 : 1350 * C_hist / m_op ^ 2 ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_max_right _ _)).trans hR_le_L
    have h2 : 1350 * C_hist ≤ m_op ^ 2 * (L : ℝ) := by
      have := (div_le_iff₀ (sq_pos_of_pos hm_op)).mp h1; linarith
    rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hm_op) hL_pos) (by norm_num : (0 : ℝ) < 1350)]
    linarith
  have hCB_div : C_B / (L : ℝ) ≤ η := by
    have h1 : C_B / η ≤ (L : ℝ) :=
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hinv_le : (L : ℝ)⁻¹ ≤ η := by
    have h1 : 1 / η ≤ (L : ℝ) :=
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))).trans hR_le_L
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    have := (div_le_iff₀ hη).mp h1; linarith
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (le_max_left C_sub (R_req / 4)) hL_pos.le).trans hL_sub_star
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hproj_meas, hbwt_eq, _, _⟩ := smoothL5PhysicalKernelForL M hM L hL6 δ_obs hδ_pos hδ_le
  have hB5_fam : ∀ h : ℕ, SatisfiesAppB5 L m_op C1 C2 (fam.P h) := fun h => by
    rw [← hm_eq, ← hC1_eq, ← hC2_eq]; exact fam.P_satisfiesAppB5 h
  refine ⟨q, hq4, C_B, fam, hCB_pos, hhist_le, hCB_div, hinv_le, hL_sub, hL_mask, ?_, ?_, ?_,
    ⟨hproj_meas, hbwt_eq⟩, ?_⟩
  · intro h
    have hS := hFull_strict L hL_full (fam.P h) (hB5_fam h)
    rw [hm_eq]; exact hS
  · intro h O Q_comp
    have hT := hTrace_zero L hL_tr fam h (hB5_fam h) O
    have hEq : fam.m_op = m_op := hm_eq
    cases hEq
    exact hT Q_comp
  · intro h O Q_comp S2_raw c_kin hkin_lim
    exact hCan_step L hL_can fam h hm_eq (hB5_fam h) O Q_comp S2_raw c_kin hkin_lim
  · intro γ C_L C_tail C_hess C_reg C_old C_comp c_comp C_fail c_fail
      C_p C_e c_L B' C_prot C_D c_M C_load
      hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    obtain ⟨H₀, hH0_lo, hH0_exp, h7⟩ := hseven hγ hCL hCt hCh hCreg hCold hCcomp hccomp hCfail hcfail
      hCp hCe hcL hB' hCprot hCD hcM hCload
    refine ⟨H₀, hH0_lo, hH0_exp, fun H_j b o₁ hHj hb_lo hb_hi ho₁ => ?_⟩
    obtain ⟨⟨h1a, h1b⟩, h2, h3, h4, h5, h6, h7'⟩ := h7 H_j b o₁ hHj hb_lo hb_hi ho₁
    have hHj_pos : 0 < H_j := lt_of_lt_of_le (by norm_num)
      ((le_max_left 8 (γ + 8)).trans (hH0_lo.trans hHj))
    have hsub_mono : (C_sub / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) ≤
        (C_sub_star / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le) le_rfl)
        (Real.rpow_nonneg hHj_pos.le _)
    exact ⟨⟨by linarith, h1b⟩, h2, h3, h4, h5, h6, fun m _ x₀ => by
      refine le_trans ?_ (h7' m x₀)
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      ext C; dsimp only [P]; simp⟩

/-! ### 2. Pointwise Zero-Output Cubic Vanishing & Conditional Bidegree `(2,1)/(1,2)` Split -/

private lemma real_smul_eq_complex_smul_o2 {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    r • A = (r : ℂ) • A := by
  ext i j; simp [Complex.real_smul]

private lemma conjTranspose_sum_o2 {ι : Type*} {N : ℕ} (s : Finset ι)
    (f : ι → Matrix (Fin N) (Fin N) ℂ) :
    (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, (f i)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.conjTranspose_add, ih]

private lemma exp_conjTranspose_o2 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp A)ᴴ = NormedSpace.exp (Aᴴ) := by
  let _ := Matrix.linftyOpNormedRing (n := Fin N) (α := ℂ)
  let _ := Matrix.linftyOpNormedAlgebra (n := Fin N) (R := ℂ) (α := ℂ)
  have hsumA : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • A ^ n) (NormedSpace.exp A) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).hasSum
  have hsumAh : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n) (NormedSpace.exp (Aᴴ)) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℂ) Aᴴ).hasSum
  let ctLin : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r X => by
        rw [real_smul_eq_complex_smul_o2, real_smul_eq_complex_smul_o2,
          Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
        rfl }
  have hct_cont : Continuous ctLin := LinearMap.continuous_of_finiteDimensional ctLin
  have hmap : HasSum (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ)) (NormedSpace.exp A)ᴴ :=
    hsumA.map ctLin.toAddMonoidHom hct_cont
  have hterm : (fun n : ℕ => ((((n.factorial : ℂ)⁻¹) • A ^ n)ᴴ)) =
      fun n : ℕ => ((n.factorial : ℂ)⁻¹) • (Aᴴ) ^ n := by
    ext n
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, map_natCast,
      Matrix.conjTranspose_pow]
  rw [hterm] at hmap
  exact hmap.unique hsumAh

/-- Exact Frobenius-norm invariance under conjugate transpose: `‖Aᴴ‖_HS² = ‖A‖_HS²`. -/
public lemma frobNormSq_conjTranspose_eq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (Aᴴ) = frobNormSq A := by
  unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

private lemma rho_inv_eq_conjTranspose_o2 (M : PCMGroupRep) (v : M.G) :
    M.ρ v⁻¹ = (M.ρ v)ᴴ := by
  have hmul : (M.ρ v)ᴴ * M.ρ v = 1 := M.ρ_unitary v
  have hmul2 : M.ρ v * M.ρ v⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  calc M.ρ v⁻¹ = 1 * M.ρ v⁻¹ := (Matrix.one_mul _).symm
    _ = ((M.ρ v)ᴴ * M.ρ v) * M.ρ v⁻¹ := by rw [hmul]
    _ = (M.ρ v)ᴴ * (M.ρ v * M.ρ v⁻¹) := Matrix.mul_assoc _ _ _
    _ = (M.ρ v)ᴴ := by rw [hmul2, Matrix.mul_one]

/-- Inside the `δ`-tube, nearest-point projection commutes with adjunction/inversion:
`spec.proj (Aᴴ) = (spec.proj A)⁻¹`! -/
public theorem proj_conjTranspose_on_tube (M : PCMGroupRep) {L : ℕ} (spec : GroupObsSpec M L)
    (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA : ∃ g : M.G, frobNormSq (A - M.ρ g) < spec.δ ^ 2) :
    (∃ g : M.G, frobNormSq (Aᴴ - M.ρ g) < spec.δ ^ 2) ∧
    spec.proj (Aᴴ) = (spec.proj A)⁻¹ := by
  have hdist : ∀ g : M.G, frobNormSq (Aᴴ - M.ρ g) = frobNormSq (A - M.ρ g⁻¹) := by
    intro g
    rw [← frobNormSq_conjTranspose_eq (Aᴴ - M.ρ g), Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, ← rho_inv_eq_conjTranspose_o2 M g]
  have hAh : ∃ g : M.G, frobNormSq (Aᴴ - M.ρ g) < spec.δ ^ 2 := by
    rcases hA with ⟨g, hg⟩
    exact ⟨g⁻¹, by rw [hdist g⁻¹, inv_inv]; exact hg⟩
  refine ⟨hAh, ?_⟩
  apply spec.proj_unique Aᴴ hAh
  · exact spec.proj_nearest Aᴴ hAh
  · intro g
    rw [hdist (spec.proj A)⁻¹, inv_inv, hdist g]
    exact spec.proj_nearest A hA g⁻¹

/-- **Pointwise Zero-Output Evenness of Both Kinetic Convolutions and Projected Observation Chord:**
at zero output (`V = 1`), flipping the sign of ANY skew-Hermitian fluctuation `X ↦ -X` replaces
every fine spin `exp(t X_p)` by its adjoint `exp(-t X_p) = (exp(t X_p))ᴴ`:
1. Every real scalar spin convolution `frobNormSq (∑ c_i (ρ(U_-(i)) - I))` is IDENTICALLY EVEN,
2. Every bond squared chord `M.chordDist (U_-(x)) (U_-(y)) ^ 2` is IDENTICALLY EVEN,
3. Inside the `δ`-tube (`inObsTube M spec U_+`), `inObsTube M spec U_-` holds AND
   `M.chordDist 1 (spec.proj (blockMatrixMean M spec U_-)) ^ 2 = M.chordDist 1 (spec.proj (blockMatrixMean M spec U_+)) ^ 2`!
Hence along every tangent ray `t ↦ exp(t X)`, the pure-fluctuation cubic vanishes IDENTICALLY! -/
public theorem zero_output_kinetic_and_obs_even (M : PCMGroupRep) {L : ℕ}
    (spec : GroupObsSpec M L) :
    -- (1) Any real scalar linear combination of spins minus identity has even squared norm
    (∀ {ι : Type*} (s : Finset ι) (c : ι → ℝ)
      (X : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (U_pos U_neg : ι → M.G),
      (∀ i ∈ s, (X i)ᴴ = -X i) →
      (∀ i ∈ s, M.ρ (U_pos i) = NormedSpace.exp (X i)) →
      (∀ i ∈ s, M.ρ (U_neg i) = NormedSpace.exp (-X i)) →
      frobNormSq (∑ i ∈ s, (c i : ℂ) • (M.ρ (U_neg i) - 1)) =
        frobNormSq (∑ i ∈ s, (c i : ℂ) • (M.ρ (U_pos i) - 1))) ∧
    -- (2) Any pairwise bond squared chord is even under `X ↦ -X`
    (∀ (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (u_p u_n v_p v_n : M.G),
      Xᴴ = -X → Yᴴ = -Y →
      M.ρ u_p = NormedSpace.exp X → M.ρ u_n = NormedSpace.exp (-X) →
      M.ρ v_p = NormedSpace.exp Y → M.ρ v_n = NormedSpace.exp (-Y) →
      M.chordDist u_n v_n ^ 2 = M.chordDist u_p v_p ^ 2) ∧
    -- (3) Projected observation chord at identity output `v = 1` is even inside the tube
    (∀ (X : (Fin L × Fin L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
      (U_pos U_neg : (Fin L × Fin L) → M.G),
      (∀ p, (X p)ᴴ = -X p) →
      (∀ p, M.ρ (U_pos p) = NormedSpace.exp (X p)) →
      (∀ p, M.ρ (U_neg p) = NormedSpace.exp (-X p)) →
      inObsTube M spec U_pos →
      inObsTube M spec U_neg ∧
      M.chordDist 1 (spec.proj (blockMatrixMean M spec U_neg)) ^ 2 =
        M.chordDist 1 (spec.proj (blockMatrixMean M spec U_pos)) ^ 2) := by
  have hexp_neg : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Xᴴ = -X → NormedSpace.exp (-X) = (NormedSpace.exp X)ᴴ := fun X hX => by
    rw [← hX, exp_conjTranspose_o2]
  refine ⟨?_, ?_, ?_⟩
  · intro ι s c X U_pos U_neg hX hUp hUn
    have hsum : (∑ i ∈ s, (c i : ℂ) • (M.ρ (U_neg i) - 1)) =
        (∑ i ∈ s, (c i : ℂ) • (M.ρ (U_pos i) - 1))ᴴ := by
      rw [conjTranspose_sum_o2]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hUn i hi, hexp_neg (X i) (hX i hi), ← hUp i hi,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hsum, frobNormSq_conjTranspose_eq]
  · intro X Y u_p u_n v_p v_n hX hY hup hun hvp hvn
    unfold PCMGroupRep.chordDist
    have hnn : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq A := fun A => by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    rw [Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _)]
    have hsub : M.ρ u_n - M.ρ v_n = (M.ρ u_p - M.ρ v_p)ᴴ := by
      rw [hun, hvn, hexp_neg X hX, hexp_neg Y hY, ← hup, ← hvp, Matrix.conjTranspose_sub]
    rw [hsub, frobNormSq_conjTranspose_eq]
  · intro X U_pos U_neg hX hUp hUn htube
    have hmean : blockMatrixMean M spec U_neg = (blockMatrixMean M spec U_pos)ᴴ := by
      unfold blockMatrixMean
      rw [conjTranspose_sum_o2]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hUn p, hexp_neg (X p) (hX p), ← hUp p,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    obtain ⟨htube_neg, hproj_neg⟩ :=
      proj_conjTranspose_on_tube M spec (blockMatrixMean M spec U_pos) htube
    rw [← hmean] at htube_neg hproj_neg
    refine ⟨htube_neg, ?_⟩
    rw [hproj_neg]
    unfold PCMGroupRep.chordDist
    have hnn : ∀ A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ, 0 ≤ frobNormSq A := fun A => by
      unfold frobNormSq frobInner Matrix.trace Matrix.diag
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A j i).re, sq_nonneg (A j i).im]
    rw [Real.sq_sqrt (hnn _), Real.sq_sqrt (hnn _)]
    have hsub : M.ρ 1 - M.ρ (spec.proj (blockMatrixMean M spec U_pos))⁻¹ =
        (M.ρ 1 - M.ρ (spec.proj (blockMatrixMean M spec U_pos)))ᴴ := by
      rw [map_one, rho_inv_eq_conjTranspose_o2, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    rw [hsub, frobNormSq_conjTranspose_eq]

/-- **Exact Centered Gaussian Bidegree `(2,1) + (1,2)` Covariance Split (Zero 6th Moments Needed):**
under `centeredGaussProb Q` (which is symmetric under `z ↦ -z`), for ANY measurable functions
`f_odd` (`f_odd (-z) = -f_odd z`, e.g. bidegree `(2, 1)` linear in fluctuation `Z`) and
`f_even` (`f_even (-z) = f_even z`, e.g. bidegree `(1, 2)` quadratic in fluctuation `Z`) that are
square-integrable:
1. `E[f_odd] = 0`,
2. `f_odd * f_even` is integrable (via `2 |a b| ≤ a² + b²`) and `E[f_odd * f_even] = 0`,
3. `Var(f_odd + f_even) = E[f_odd²] + Var(f_even)` (using ONLY 2nd and 4th conditional moments!). -/
public theorem centeredGaussProb_cubic_bidegree_21_12_cov {N : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℝ)
    (f_odd f_even : (Fin N → ℝ) → ℝ)
    (hodd_meas : Measurable f_odd) (heven_meas : Measurable f_even)
    (hodd : ∀ z, f_odd (-z) = -f_odd z) (heven : ∀ z, f_even (-z) = f_even z)
    (hodd_int : Integrable f_odd (centeredGaussProb Q))
    (heven_int : Integrable f_even (centeredGaussProb Q))
    (hodd_sq : Integrable (fun z => f_odd z ^ 2) (centeredGaussProb Q))
    (heven_sq : Integrable (fun z => f_even z ^ 2) (centeredGaussProb Q)) :
    (∫ z, f_odd z ∂(centeredGaussProb Q)) = 0 ∧
    Integrable (fun z => f_odd z * f_even z) (centeredGaussProb Q) ∧
    (∫ z, f_odd z * f_even z ∂(centeredGaussProb Q)) = 0 ∧
    (∫ z, (f_odd z + f_even z) ^ 2 ∂(centeredGaussProb Q)) -
      (∫ z, (f_odd z + f_even z) ∂(centeredGaussProb Q)) ^ 2 =
      (∫ z, f_odd z ^ 2 ∂(centeredGaussProb Q)) +
        ((∫ z, f_even z ^ 2 ∂(centeredGaussProb Q)) -
          (∫ z, f_even z ∂(centeredGaussProb Q)) ^ 2) := by
  -- Negation invariance of `centeredGaussProb Q`
  have hneg_mp : MeasurePreserving (fun z : Fin N → ℝ => -z) (centeredGaussProb Q) (centeredGaussProb Q) := by
    have hvol_mp : MeasurePreserving (fun z : Fin N → ℝ => -z) (volume : Measure (Fin N → ℝ)) volume :=
      Measure.measurePreserving_neg volume
    have hdens_even : ∀ z : Fin N → ℝ, gaussDensity Q (-z) = gaussDensity Q z := by
      intro z; unfold gaussDensity
      rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    have hmeas_d : Measurable (fun z : Fin N → ℝ => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)) := by
      have hcont : Continuous (gaussDensity Q) := by
        unfold gaussDensity dotProduct Matrix.mulVec
        exact Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          (continuous_apply i).mul (continuous_finsetSum _ fun j _ =>
            continuous_const.mul (continuous_apply j))))
      exact ENNReal.continuous_ofReal.measurable.comp (hcont.div_const _).measurable
    refine ⟨measurable_neg, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply measurable_neg hs]
    unfold centeredGaussProb
    rw [withDensity_apply _ (measurable_neg hs), withDensity_apply _ hs]
    rw [← lintegral_indicator (measurable_neg hs), ← lintegral_indicator hs]
    have hcomp := hvol_mp.lintegral_comp
      (f := Set.indicator s (fun z => ENNReal.ofReal (gaussDensity Q z / gaussZ Q)))
      (hmeas_d.indicator hs)
    rw [← hcomp]
    refine lintegral_congr fun z => ?_
    by_cases hz : -z ∈ s
    · rw [Set.indicator_of_mem (show z ∈ (fun x : Fin N → ℝ => -x) ⁻¹' s from hz),
        Set.indicator_of_mem hz, hdens_even z]
    · rw [Set.indicator_of_notMem (show z ∉ (fun x : Fin N → ℝ => -x) ⁻¹' s from hz),
        Set.indicator_of_notMem hz]
  have hodd_zero : ∀ g : (Fin N → ℝ) → ℝ, (∀ z, g (-z) = -g z) →
      (∫ z, g z ∂(centeredGaussProb Q)) = 0 := by
    intro g hg
    have h1 : (∫ z, g (-z) ∂(centeredGaussProb Q)) = ∫ z, g z ∂(centeredGaussProb Q) :=
      hneg_mp.integral_comp (MeasurableEquiv.neg (Fin N → ℝ)).measurableEmbedding g
    have h2 : (fun z => g (-z)) = fun z => -g z := funext hg
    rw [h2, integral_neg] at h1
    linarith
  have hprod_int : Integrable (fun z => f_odd z * f_even z) (centeredGaussProb Q) := by
    refine ((hodd_sq.add heven_sq).div_const 2).mono'
      (hodd_meas.mul heven_meas).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f_odd z| * |f_even z| ≤ (f_odd z ^ 2 + f_even z ^ 2) / 2
    have hsq : 0 ≤ (|f_odd z| - |f_even z|) ^ 2 := sq_nonneg _
    have h1 : |f_odd z| ^ 2 = f_odd z ^ 2 := sq_abs _
    have h2 : |f_even z| ^ 2 = f_even z ^ 2 := sq_abs _
    nlinarith
  have hodd0 : (∫ z, f_odd z ∂(centeredGaussProb Q)) = 0 := hodd_zero f_odd hodd
  have hprod0 : (∫ z, f_odd z * f_even z ∂(centeredGaussProb Q)) = 0 :=
    hodd_zero (fun z => f_odd z * f_even z) (fun z => by rw [hodd z, heven z]; ring)
  refine ⟨hodd0, hprod_int, hprod0, ?_⟩
  have h12_int : Integrable (fun z => f_odd z ^ 2 + 2 * (f_odd z * f_even z)) (centeredGaussProb Q) :=
    hodd_sq.add (hprod_int.const_mul 2)
  have hsq_eq : (fun z => (f_odd z + f_even z) ^ 2) =
      fun z => (f_odd z ^ 2 + 2 * (f_odd z * f_even z)) + f_even z ^ 2 := by
    ext z; ring
  rw [hsq_eq, integral_add h12_int heven_sq, integral_add hodd_sq (hprod_int.const_mul 2),
    integral_const_mul, hprod0, mul_zero, add_zero,
    integral_add hodd_int heven_int, hodd0, zero_add]
  ring

/-! ### 3. Square-Averaged Isotropic Hessian Identification (`v1.tex:1196–1228`) -/

/-- Exact 8-fold dihedral square average of an arbitrary affine linear field `u(z) = a₁ z₁ + a₂ z₂`
evaluated on ANY pair of offsets `(r, s)`:
`(1 / 8) ∑_{g : Fin 8} (a · squareSym g r) (a · squareSym g s) = (1 / 2) (r · s) (a₁² + a₂²)`.
Cross terms `a₁ a₂` and anisotropic terms `a₁² - a₂²` vanish identically for EVERY `(r, s)`! -/
public theorem squareAvg_affine_quad_eval (a₁ a₂ : ℝ) (r s : LatticeSite) :
    (1 / 8 : ℝ) * ∑ g : Fin 8,
        (a₁ * ((squareSym g r).1 : ℝ) + a₂ * ((squareSym g r).2 : ℝ)) *
        (a₁ * ((squareSym g s).1 : ℝ) + a₂ * ((squareSym g s).2 : ℝ)) =
      (1 / 2 : ℝ) * ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) * (a₁ ^ 2 + a₂ ^ 2) := by
  rw [Fin.sum_univ_eight]
  simp only [squareSym]
  push_cast
  ring

/-- **Full-Space Square-Averaged Isotropic Affine Evaluation Theorem:**
for EVERY `σ > 0`, EVERY `c : FullQuadCoeffSpace σ`, and EVERY affine slope `(a₁, a₂) ∈ ℝ²`:
1. the square-averaged affine sum is absolutely summable, AND
2. `∑' rs, c.coeff rs * ((1 / 8) ∑_{g : Fin 8} (a · g rs.1)(a · g rs.2)) = (1 / 2) * fullQuadRawAffineCoeff c * (a₁² + a₂²)`!
In particular, `fullQuadRawAffineCoeff c = 0` guarantees that the square-averaged quadratic form
vanishes identically on ALL affine fields `(a₁, a₂) ∈ ℝ²`, completely ruling out anisotropic
zero-trace combinations like east-east minus north-north! -/
public theorem fullQuad_squareAvg_affine_eval_eq_rawTrace {σ : ℝ}
    (c : FullQuadCoeffSpace σ) (a₁ a₂ : ℝ) :
    Summable (fun rs : LatticeSite × LatticeSite =>
      |c.coeff rs * ((1 / 8 : ℝ) * ∑ g : Fin 8,
        (a₁ * ((squareSym g rs.1).1 : ℝ) + a₂ * ((squareSym g rs.1).2 : ℝ)) *
        (a₁ * ((squareSym g rs.2).1 : ℝ) + a₂ * ((squareSym g rs.2).2 : ℝ)))|) ∧
    (∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * ((1 / 8 : ℝ) * ∑ g : Fin 8,
        (a₁ * ((squareSym g rs.1).1 : ℝ) + a₂ * ((squareSym g rs.1).2 : ℝ)) *
        (a₁ * ((squareSym g rs.2).1 : ℝ) + a₂ * ((squareSym g rs.2).2 : ℝ)))) =
      (1 / 2 : ℝ) * fullQuadRawAffineCoeff c * (a₁ ^ 2 + a₂ ^ 2) := by
  have hrew : ∀ rs : LatticeSite × LatticeSite,
      c.coeff rs * ((1 / 8 : ℝ) * ∑ g : Fin 8,
        (a₁ * ((squareSym g rs.1).1 : ℝ) + a₂ * ((squareSym g rs.1).2 : ℝ)) *
        (a₁ * ((squareSym g rs.2).1 : ℝ) + a₂ * ((squareSym g rs.2).2 : ℝ))) =
      ((1 / 2 : ℝ) * (a₁ ^ 2 + a₂ ^ 2)) *
        (c.coeff rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ)) := by
    intro rs; rw [squareAvg_affine_quad_eval a₁ a₂ rs.1 rs.2]; ring
  have hs := fullQuadRawAffineCoeff_abs_summable c
  refine ⟨?_, ?_⟩
  · simp_rw [hrew]
    exact (hs.mul_left |(1 / 2 : ℝ) * (a₁ ^ 2 + a₂ ^ 2)|).congr fun rs => by rw [← abs_mul]
  · simp_rw [hrew]
    rw [tsum_mul_left]
    unfold fullQuadRawAffineCoeff
    ring

/-- **Lie-Algebra Orthonormal-Basis Isotropic Hessian Identification (`v1.tex:1196–1228`):**
summing the square-averaged affine quadratic form over the `M.dim` coordinates of an orthonormal
Lie-algebra basis `{T_a}` (`frobInner (T a) (T b) = δ_{ab}`) evaluates on ANY linear field
`X(z) = z₁ A₁ + z₂ A₂` (`A₁ = ∑ a, u₁ a • T a`, `A₂ = ∑ a, u₂ a • T a`) to
`(1 / 2) * fullQuadRawAffineCoeff c * (frobNormSq A₁ + frobNormSq A₂)`! -/
public theorem fullQuad_squareAvg_lie_hessian_eq_rawTrace (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b : Fin M.dim, frobInner (T a) (T b) = if a = b then 1 else 0)
    {σ : ℝ} (c : FullQuadCoeffSpace σ) (u₁ u₂ : Fin M.dim → ℝ) :
    let A₁ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a : Fin M.dim, (u₁ a : ℂ) • T a
    let A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ := ∑ a : Fin M.dim, (u₂ a : ℂ) • T a
    (∑ a : Fin M.dim, ∑' rs : LatticeSite × LatticeSite,
      c.coeff rs * ((1 / 8 : ℝ) * ∑ g : Fin 8,
        (u₁ a * ((squareSym g rs.1).1 : ℝ) + u₂ a * ((squareSym g rs.1).2 : ℝ)) *
        (u₁ a * ((squareSym g rs.2).1 : ℝ) + u₂ a * ((squareSym g rs.2).2 : ℝ)))) =
      (1 / 2 : ℝ) * fullQuadRawAffineCoeff c * (frobNormSq A₁ + frobNormSq A₂) := by
  intro A₁ A₂
  have hnorm : ∀ u : Fin M.dim → ℝ,
      frobNormSq (∑ a : Fin M.dim, (u a : ℂ) • T a) = ∑ a : Fin M.dim, u a ^ 2 := by
    intro u
    unfold frobNormSq frobInner
    rw [conjTranspose_sum_o2, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [Finset.sum_eq_single a]
    · rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have hre : (((u a : ℂ) * (u a : ℂ)) * ((T a)ᴴ * T a).trace).re =
          u a ^ 2 * frobInner (T a) (T a) := by
        unfold frobInner
        have hc : (u a : ℂ) * (u a : ℂ) = ((u a ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, horth a a, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b _ hba
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have hre : (((u a : ℂ) * (u b : ℂ)) * ((T a)ᴴ * T b).trace).re =
          (u a * u b) * frobInner (T a) (T b) := by
        unfold frobInner
        have hc : (u a : ℂ) * (u b : ℂ) = ((u a * u b : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hre, horth a b, ite_eq_right_iff.mpr (fun h => absurd h.symm hba), mul_zero]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hev : ∀ a : Fin M.dim,
      (∑' rs : LatticeSite × LatticeSite,
        c.coeff rs * ((1 / 8 : ℝ) * ∑ g : Fin 8,
          (u₁ a * ((squareSym g rs.1).1 : ℝ) + u₂ a * ((squareSym g rs.1).2 : ℝ)) *
          (u₁ a * ((squareSym g rs.2).1 : ℝ) + u₂ a * ((squareSym g rs.2).2 : ℝ)))) =
      (1 / 2 : ℝ) * fullQuadRawAffineCoeff c * (u₁ a ^ 2 + u₂ a ^ 2) := fun a =>
    (fullQuad_squareAvg_affine_eval_eq_rawTrace c (u₁ a) (u₂ a)).2
  simp_rw [hev]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hnorm u₁, ← hnorm u₂]

/-! ### 4. Canonical Order-2 Bulk Recursion & Geometric Convergence of `α_h` -/

private lemma weightedL1_ext_o2 {ι : Type*} {w : ι → ℝ} {a b : WeightedL1 ι w}
    (h : ∀ r, a.coeff r = b.coeff r) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- **Canonical Order-2 Bulk Recursion & Geometric Convergence Theorem:**
given ONE `L ≥ 6`, `fam : ScalarBlockOperatorFamily smoothL5Profile1D L` satisfying the strict
full-space contraction (`≤ 1 / 2`) and vanishing raw trace of `fullQuadSubstOp` at `fam.P h`,
ANY sequence of kinetic-compensation limits `c_kin : ℕ → FullQuadCoeffSpace (fam.m_op / 2)`
(from `kineticCompList_limit_in_FullQuadCoeffSpace`), and ANY sequence of raw order-2 sources
`S2_raw : ℕ → FullQuadCoeffSpace (fam.m_op / 2)` with uniform norm `≤ M_S` and geometric history
convergence `‖S2_raw hbar - S2_raw h‖ ≤ C_S * ρ^h` (`0 ≤ ρ < 1`):
the recursive canonical compensated sequence
- `Q_comp 0 = 0`,
- `Q_raw h = fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => Q_comp h) + S2_raw h`,
- `α h = fullQuadRawAffineCoeff (Q_raw h)` (read BEFORE adding kinetic compensation!),
- `Q_comp (h + 1) = Q_raw h + α h • c_kin (h + 1)`
satisfies for EVERY `h : ℕ`:
1. `α h = fullQuadRawAffineCoeff (S2_raw h)` (exact decoupling from `Q_comp h`),
2. `fullQuadRawAffineCoeff (Q_comp h) = 0` (exact preservation of zero raw affine trace),
3. Uniform norm bound `weightedL1Norm (Q_comp h) ≤ 2 * (1 + (pathWeight (fam.m_op / 2) 3)⁻¹ * C_kin) * M_S`,
4. Existence of a unique limit `α_lim : ℝ` with exact geometric convergence
   `|α h - α_lim| ≤ ((pathWeight (fam.m_op / 2) 3)⁻¹ * C_S) * ρ^h`! -/
public theorem order2_canonical_recursion {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hcontr : ∀ (h : ℕ) (O : LatticeSite)
      (c₁ c₂ : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)) (A2_norm : ℝ),
      0 ≤ A2_norm →
      (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
      weightedL1Norm (fullQuadSubstOp L (fam.P h) O c₁ -
        fullQuadSubstOp L (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A2_norm)
    (htrace0 : ∀ (h : ℕ) (O : LatticeSite)
      (c : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)),
      fullQuadRawAffineCoeff (fullQuadSubstOp L (fam.P h) O c) = 0)
    (c_kin : ℕ → FullQuadCoeffSpace (fam.m_op / 2))
    (hc_kin_norm : ∀ h : ℕ, weightedL1Norm (c_kin h) ≤ kineticCompConst fam.m_op * famKExpConst fam)
    (hc_kin_lim : ∀ h R : ℕ,
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        (c_kin h) (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
      kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)))
    (S2_raw : ℕ → FullQuadCoeffSpace (fam.m_op / 2))
    {M_S C_S ρ : ℝ} (hMS : 0 ≤ M_S) (hCS : 0 ≤ C_S) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hS_norm : ∀ h : ℕ, weightedL1Norm (S2_raw h) ≤ M_S)
    (hS_hist : ∀ h hbar : ℕ, h ≤ hbar →
      weightedL1Norm (weightedL1Sub (fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le)
        (S2_raw hbar) (S2_raw h)) ≤ C_S * ρ ^ h) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    let Q_comp : ℕ → FullQuadCoeffSpace (fam.m_op / 2) :=
      Nat.rec weightedL1Zero (fun h Qh =>
        let Q_raw := weightedL1Add hw_nn (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => Qh)) (S2_raw h)
        let α_h := fullQuadRawAffineCoeff Q_raw
        weightedL1Add hw_nn Q_raw (weightedL1Smul α_h (c_kin (h + 1))))
    let α : ℕ → ℝ := fun h =>
      fullQuadRawAffineCoeff
        (weightedL1Add hw_nn (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => Q_comp h)) (S2_raw h))
    let C_kin : ℝ := kineticCompConst fam.m_op * famKExpConst fam
    let w3inv : ℝ := (pathWeight (fam.m_op / 2) 3)⁻¹
    (∀ h : ℕ, α h = fullQuadRawAffineCoeff (S2_raw h)) ∧
    (∀ h : ℕ, fullQuadRawAffineCoeff (Q_comp h) = 0) ∧
    (∀ h : ℕ, weightedL1Norm (Q_comp h) ≤ 2 * (1 + w3inv * C_kin) * M_S) ∧
    (∃ α_lim : ℝ, ∀ h : ℕ, |α h - α_lim| ≤ (w3inv * C_S) * ρ ^ h) := by
  intro hw_nn Q_comp α C_kin w3inv
  have hw3_pos : 0 < pathWeight (fam.m_op / 2) 3 := by unfold pathWeight; positivity
  have hw3inv_nn : 0 ≤ w3inv := inv_nonneg.mpr hw3_pos.le
  have hCkin_nn : 0 ≤ C_kin :=
    (weightedL1Norm_nonneg hw_nn (c_kin 0)).trans (hc_kin_norm 0)
  have hα_eq : ∀ h : ℕ, α h = fullQuadRawAffineCoeff (S2_raw h) := by
    intro h
    dsimp only [α]
    rw [fullQuadRawAffineCoeff_add, htrace0 h (0, 0) (fun _ => Q_comp h), zero_add]
  have hQ_trace0 : ∀ h : ℕ, fullQuadRawAffineCoeff (Q_comp h) = 0 := by
    intro h
    cases h with
    | zero =>
      dsimp only [Q_comp, fullQuadRawAffineCoeff, weightedL1Zero]
      simp
    | succ k =>
      change fullQuadRawAffineCoeff (weightedL1Add hw_nn
        (weightedL1Add hw_nn (fullQuadSubstOp L (fam.P k) (0, 0) (fun _ => Q_comp k)) (S2_raw k))
        (weightedL1Smul (α k) (c_kin (k + 1)))) = 0
      have hkin1 : fullQuadRawAffineCoeff (c_kin (k + 1)) = -1 :=
        fullQuadRawAffineCoeff_kineticCompLimit_eq_neg_one hL fam (k + 1) (c_kin (k + 1))
          (hc_kin_lim (k + 1))
      rw [fullQuadRawAffineCoeff_add, fullQuadRawAffineCoeff_smul, hkin1]
      dsimp only [α]
      ring
  -- Helper: `fullQuadSubstOp` maps `0` to `0`, hence `‖fullQuadSubstOp ... Q‖ ≤ (1/2) * ‖Q‖`
  have hsubst_zero : ∀ h : ℕ,
      fullQuadSubstOp (σ := fam.m_op / 2) L (fam.P h) (0, 0) (fun _ => weightedL1Zero) = weightedL1Zero := by
    intro h
    have hcoeff0 : fullQuadSubstCoeff L (fam.P h) (0, 0)
        (fun _ => (weightedL1Zero : FullQuadCoeffSpace (fam.m_op / 2))) = fun _ => 0 := by
      ext uu; unfold fullQuadSubstCoeff weightedL1Zero; simp
    unfold fullQuadSubstOp
    rw [hcoeff0]
    have hs0 : Summable (fun uu : LatticeSite × LatticeSite =>
        |(0 : ℝ)| * quadPacketWeight (fam.m_op / 2) uu) := by simp
    simp only [hs0, ↓reduceDIte]
    rfl
  have hsubst_norm : ∀ (h : ℕ) (q : FullQuadCoeffSpace (fam.m_op / 2)),
      weightedL1Norm (fullQuadSubstOp L (fam.P h) (0, 0) (fun _ => q)) ≤ (1 / 2 : ℝ) * weightedL1Norm q := by
    intro h q
    have hsub0 : ∀ x : FullQuadCoeffSpace (fam.m_op / 2), x - weightedL1Zero = x := fun x =>
      weightedL1_ext_o2 fun rs => by change x.coeff rs + -(0 : ℝ) = x.coeff rs; ring
    have hbd := hcontr h (0, 0) (fun _ => q) (fun _ => weightedL1Zero) (weightedL1Norm q)
      (weightedL1Norm_nonneg hw_nn q) (fun _ _ => by rw [hsub0 q])
    rw [hsubst_zero h, hsub0] at hbd
    exact hbd
  have hα_abs_le : ∀ h : ℕ, |α h| ≤ w3inv * M_S := by
    intro h
    rw [hα_eq h]
    have hlip := fullQuadRawAffineCoeff_lip (S2_raw h) weightedL1Zero
    dsimp only [] at hlip
    have h0 : fullQuadRawAffineCoeff (weightedL1Zero : FullQuadCoeffSpace (fam.m_op / 2)) = 0 := by
      unfold fullQuadRawAffineCoeff weightedL1Zero; simp
    have hsub : weightedL1Sub hw_nn (S2_raw h) weightedL1Zero = S2_raw h :=
      weightedL1_ext_o2 fun rs => by simp [weightedL1Sub, weightedL1Add, weightedL1Neg, weightedL1Zero]
    rw [h0, sub_zero, hsub] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left (hS_norm h) hw3inv_nn)
  have hQ_norm : ∀ h : ℕ, weightedL1Norm (Q_comp h) ≤ 2 * (1 + w3inv * C_kin) * M_S := by
    intro h
    induction h with
    | zero =>
      have h0 : weightedL1Norm (Q_comp 0) = 0 := by simp [Q_comp, weightedL1Norm, weightedL1Zero]
      rw [h0]; positivity
    | succ k ih =>
      let Q_raw := weightedL1Add hw_nn (fullQuadSubstOp L (fam.P k) (0, 0) (fun _ => Q_comp k)) (S2_raw k)
      have htri : weightedL1Norm (Q_comp (k + 1)) ≤
          weightedL1Norm (fullQuadSubstOp L (fam.P k) (0, 0) (fun _ => Q_comp k)) +
          weightedL1Norm (S2_raw k) +
          |α k| * weightedL1Norm (c_kin (k + 1)) := by
        change weightedL1Norm (weightedL1Add hw_nn Q_raw (weightedL1Smul (α k) (c_kin (k + 1)))) ≤ _
        have h1 := weightedL1Norm_add_le hw_nn Q_raw (weightedL1Smul (α k) (c_kin (k + 1)))
        have h2 := weightedL1Norm_add_le hw_nn
          (fullQuadSubstOp L (fam.P k) (0, 0) (fun _ => Q_comp k)) (S2_raw k)
        have h3 : weightedL1Norm (weightedL1Smul (α k) (c_kin (k + 1))) =
            |α k| * weightedL1Norm (c_kin (k + 1)) := weightedL1Norm_smul (α k) (c_kin (k + 1))
        linarith
      have hs1 := hsubst_norm k (Q_comp k)
      have hs2 := hS_norm k
      have hs3 : |α k| * weightedL1Norm (c_kin (k + 1)) ≤ (w3inv * M_S) * C_kin :=
        mul_le_mul (hα_abs_le k) (hc_kin_norm (k + 1))
          (weightedL1Norm_nonneg hw_nn _) (mul_nonneg hw3inv_nn hMS)
      nlinarith
  -- Geometric Cauchy sequence & limit `α_lim`
  have hα_diff : ∀ h hbar : ℕ, h ≤ hbar → |α hbar - α h| ≤ (w3inv * C_S) * ρ ^ h := by
    intro h hbar hh
    rw [hα_eq hbar, hα_eq h]
    have hlip := fullQuadRawAffineCoeff_lip (S2_raw hbar) (S2_raw h)
    calc |fullQuadRawAffineCoeff (S2_raw hbar) - fullQuadRawAffineCoeff (S2_raw h)|
        ≤ w3inv * weightedL1Norm (weightedL1Sub hw_nn (S2_raw hbar) (S2_raw h)) := hlip
      _ ≤ w3inv * (C_S * ρ ^ h) := mul_le_mul_of_nonneg_left (hS_hist h hbar hh) hw3inv_nn
      _ = (w3inv * C_S) * ρ ^ h := by ring
  have hcauchy : CauchySeq α := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun h : ℕ => (w3inv * C_S) * ρ ^ h) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul (w3inv * C_S)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hle | hle
    · rw [abs_sub_comm]
      have h1 := hα_diff m n hle
      have h2 := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hw3inv_nn hCS) (pow_nonneg hρ0 m))] at h2
      exact lt_of_le_of_lt h1 h2
    · have h1 := hα_diff n m hle
      have h2 := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg hw3inv_nn hCS) (pow_nonneg hρ0 n))] at h2
      exact lt_of_le_of_lt h1 h2
  obtain ⟨α_lim, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨hα_eq, hQ_trace0, hQ_norm, ⟨α_lim, fun h => ?_⟩⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  let hbar := max h N
  have h1 : |α hbar - α_lim| < ε := by
    simpa [Real.dist_eq] using hN hbar (le_max_right h N)
  have h2 := hα_diff h hbar (le_max_left h N)
  have htri : |α h - α_lim| ≤ |α h - α hbar| + |α hbar - α_lim| := abs_sub_le _ _ _
  rw [abs_sub_comm (α h) (α hbar)] at htri
  linarith

/-! ### 5. Uniform-in-`s` Layer-Summed Doubled Winding Tail (`PerEpsDoubledLayerExpansion`) -/

private lemma sq_mul_exp_neg_half_le {lam x : ℝ} (hlam : 0 < lam) (hx : 0 ≤ x) :
    x ^ 2 * Real.exp (-(lam / 2) * x) ≤ 8 / lam ^ 2 := by
  have ht : 0 ≤ (lam / 2) * x := mul_nonneg (half_pos hlam).le hx
  have hexp := Real.sum_le_exp_of_nonneg ht 3
  have hsq : ((lam / 2) * x) ^ 2 / 2 ≤ Real.exp ((lam / 2) * x) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
    norm_num at hexp
    linarith
  have hmul : x ^ 2 * (lam ^ 2 / 8) ≤ Real.exp ((lam / 2) * x) := by linarith [show ((lam / 2) * x) ^ 2 / 2 = x ^ 2 * (lam ^ 2 / 8) by ring]
  have hpos : 0 < Real.exp ((lam / 2) * x) := Real.exp_pos _
  have hinv : Real.exp (-(lam / 2) * x) = (Real.exp ((lam / 2) * x))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv, ← div_eq_mul_inv, div_le_div_iff₀ hpos (sq_pos_of_pos hlam)]
  linarith [show x ^ 2 * lam ^ 2 = 8 * (x ^ 2 * (lam ^ 2 / 8)) by ring]

/-- **Uniform-in-`s` Exponentially Decaying Layer Winding Sum:**
for EVERY `L ≥ 2`, `λ > 0`, `C_W ≥ 0`, `m ≥ 1`, and EVERY depth `s : ℕ`:
`∑ j ∈ Finset.range s, C_W * ((m * L ^ (j + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-λ * ((m * L ^ (j + 1) : ℕ) : ℝ))`
`≤ C_W * (8 / λ ^ 2) * (1 - Real.exp (-(λ / 2)))⁻¹ * Real.exp (-(λ / 2) * (m : ℝ))`!
Completely uniform in depth `s` and exponentially small in `m`! -/
public theorem layer_winding_sum_uniform_le {L m : ℕ} (hL : 2 ≤ L) (hm : 1 ≤ m)
    {lam C_W : ℝ} (hlam : 0 < lam) (hCW : 0 ≤ C_W) (s : ℕ) :
    (∑ j ∈ Finset.range s,
      C_W * ((m * L ^ (j + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-lam * ((m * L ^ (j + 1) : ℕ) : ℝ))) ≤
      C_W * (8 / lam ^ 2) * (1 - Real.exp (-(lam / 2)))⁻¹ * Real.exp (-(lam / 2) * (m : ℝ)) := by
  have hlt1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun j : ℕ => Real.exp (-(lam / 2)) ^ j) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hlt1
  have hterm : ∀ j : ℕ,
      C_W * ((m * L ^ (j + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-lam * ((m * L ^ (j + 1) : ℕ) : ℝ)) ≤
      (C_W * (8 / lam ^ 2) * Real.exp (-(lam / 2) * (m : ℝ))) * Real.exp (-(lam / 2)) ^ j := by
    intro j
    let x : ℝ := ((m * L ^ (j + 1) : ℕ) : ℝ)
    have hx_nn : 0 ≤ x := Nat.cast_nonneg _
    -- `m + j ≤ m * L ^ (j + 1)` since `m ≥ 1` and `2 ^ (j + 1) ≥ j + 1`
    have hpow_ge : j + 1 ≤ L ^ (j + 1) := by
      have h2 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      exact le_trans (Nat.le_of_lt h2) (Nat.pow_le_pow_left hL (j + 1))
    have hmj_nat : m + j ≤ m * L ^ (j + 1) := by
      have h1 : m * (j + 1) ≤ m * L ^ (j + 1) := Nat.mul_le_mul_left m hpow_ge
      have h2 : m + j ≤ m * (j + 1) := by nlinarith
      exact le_trans h2 h1
    have hmj : (m : ℝ) + (j : ℝ) ≤ x := by
      have hcast : ((m + j : ℕ) : ℝ) ≤ ((m * L ^ (j + 1) : ℕ) : ℝ) := Nat.cast_le.mpr hmj_nat
      simpa [x] using hcast
    have hsplit : Real.exp (-lam * x) = Real.exp (-(lam / 2) * x) * Real.exp (-(lam / 2) * x) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_tail : Real.exp (-(lam / 2) * x) ≤ Real.exp (-(lam / 2) * (m : ℝ)) * Real.exp (-(lam / 2)) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hlam, hmj])
    have hsq := sq_mul_exp_neg_half_le hlam hx_nn
    calc C_W * x ^ 2 * Real.exp (-lam * x)
        = C_W * (x ^ 2 * Real.exp (-(lam / 2) * x)) * Real.exp (-(lam / 2) * x) := by rw [hsplit]; ring
      _ ≤ C_W * (8 / lam ^ 2) * (Real.exp (-(lam / 2) * (m : ℝ)) * Real.exp (-(lam / 2)) ^ j) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsq hCW) hexp_tail (Real.exp_pos _).le (by positivity)
      _ = (C_W * (8 / lam ^ 2) * Real.exp (-(lam / 2) * (m : ℝ))) * Real.exp (-(lam / 2)) ^ j := by ring
  have hsum_le : (∑ j ∈ Finset.range s,
        C_W * ((m * L ^ (j + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-lam * ((m * L ^ (j + 1) : ℕ) : ℝ))) ≤
      (C_W * (8 / lam ^ 2) * Real.exp (-(lam / 2) * (m : ℝ))) * ∑ j ∈ Finset.range s, Real.exp (-(lam / 2)) ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hpart : (∑ j ∈ Finset.range s, Real.exp (-(lam / 2)) ^ j) ≤ (1 - Real.exp (-(lam / 2)))⁻¹ := by
    rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hlt1]
    exact hgeom.sum_le_tsum (Finset.range s) fun j _ => pow_nonneg (Real.exp_pos _).le j
  calc _ ≤ (C_W * (8 / lam ^ 2) * Real.exp (-(lam / 2) * (m : ℝ))) * (1 - Real.exp (-(lam / 2)))⁻¹ :=
        hsum_le.trans (mul_le_mul_of_nonneg_left hpart (by positivity))
    _ = C_W * (8 / lam ^ 2) * (1 - Real.exp (-(lam / 2)))⁻¹ * Real.exp (-(lam / 2) * (m : ℝ)) := by ring

/-- Choosing ONE fixed terminal period `m ≥ 4` makes the entire `s`-layer winding sum `≤ ε`
simultaneously for ALL depths `s : ℕ`! -/
public theorem exists_period_winding_sum_le_eps {L : ℕ} (hL : 2 ≤ L)
    {lam C_W ε : ℝ} (hlam : 0 < lam) (hCW : 0 ≤ C_W) (hε : 0 < ε) :
    ∃ m : ℕ, 4 ≤ m ∧ ∀ s : ℕ,
      (∑ j ∈ Finset.range s,
        C_W * ((m * L ^ (j + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-lam * ((m * L ^ (j + 1) : ℕ) : ℝ))) ≤ ε := by
  let A : ℝ := C_W * (8 / lam ^ 2) * (1 - Real.exp (-(lam / 2)))⁻¹
  have hlt1 : Real.exp (-(lam / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-(lam / 2)) := by linarith
  have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
  have htend : Tendsto (fun m : ℕ => A * Real.exp (-(lam / 2) * (m : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.exp (-(lam / 2) * (m : ℝ))) atTop (nhds 0) := by
      have heq : (fun m : ℕ => Real.exp (-(lam / 2) * (m : ℝ))) = fun m => Real.exp (-(lam / 2)) ^ m := by
        ext m; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [heq]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hlt1
    simpa using h1.const_mul A
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htend) ε hε
  let m : ℕ := max 4 M₀
  refine ⟨m, le_max_left 4 M₀, fun s => ?_⟩
  have hbd := layer_winding_sum_uniform_le hL (le_trans (by decide : 1 ≤ 4) (le_max_left 4 M₀)) hlam hCW s
  have hle : A * Real.exp (-(lam / 2) * (m : ℝ)) ≤ ε := by
    have h1 := hM₀ m (le_max_right 4 M₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hA_nn (Real.exp_pos _).le)] at h1
    exact h1.le
  exact hbd.trans hle

end PCMMassGap
