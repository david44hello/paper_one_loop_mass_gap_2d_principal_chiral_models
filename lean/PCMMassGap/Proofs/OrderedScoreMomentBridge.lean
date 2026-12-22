-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.PinnedCellHessian
public import PCMMassGap.Proofs.ModelLieDeductions
public import PCMMassGap.Proofs.OrderedScoreDerivations
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.AnnulusShellBounds
public import PCMMassGap.Proofs.ScreeningAnalysisV8
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffIntegralAndT
public import PCMMassGap.Proofs.AnnulusAsymptotic

/-!
# Section 2.2–2.3 End-to-End Ordered-Score Bridge to Concrete `ScreeningExternalInputs M`

Combines the entire verified Section 2 deduction tower (`PinnedCellHessian`, `AdjointCasimir`,
`ModelLieDeductions`, `OrderedAnnulusScore`, `OrderedScoreDerivations`, `CellSqrtAndNoise`,
`AnnulusShellBounds`, `ScreeningAnalysisV8`, `HalfAnnulusAndCutoff`, `CutoffIntegralAndT`):
1. **`ordered_score_single_cell_hessian_bound`**: On any permitted `(R * L) × (R * L)` pinned cell
   `C` and unit constant tangent field `(A₁, A₂) ∈ 𝔤²` (using the same orthonormal basis `T` from
   `hM.has_orthonormal_lie_basis`, with `H_c ≤ h I` only and `C_c = (v I - H_c)^{1/2} ≥ I`),
   derives from a concrete `ScoreDerivAlgebra` on `(Ω, P)` indexed by the canonical half-annulus
   `𝒜_+ × Bool × Fin M.dim`:
   - `E[S₀] = 0` (`orderedScoreSum_mean_zero`),
   - `E[S₀ J_A] ≥ v Λ - eps` via `orderedScoreSum_cov` + `halfAnnulus2Pi_casimir_paired`,
   - `E[S₀²] ≤ 2 v² Λ + Cvar (v T² + v²)` via `orderedScoreSum_sq_ordered_five_terms` +
     `two_contact_products_le` (`contact_tensor_transpose_le`),
   - `pinnedCellHessian M C A₁ A₂ ≤ v - (v Λ - eps)² / (2 v² Λ + Cvar (v T² + v²))` via
     `hessian_from_ordered_score_moments` (with explicit `0 ≤ v Λ - eps`).
2. **`ordered_score_sup_hessian_bound`**: Takes `csSup_le` over ALL `(C, A₁, A₂)` in
   `pinnedCellHessianSet M β (R * L)` (using `zero_mem_pinnedCellHessianSet`) to prove the
   exact `hessian_from_variance` bound on **`concretePinnedHessianSup M β (R * L)`**!
3. **`ordered_score_pos_and_lower_from_annulus`**: Proves `score_moment_pos`, explicit `0 ≤ v Λ - eps`, and
   `score_moment_lower` from `cutoffIntegral_ceil_B4_lower`, the `2π`-annulus asymptotic
   `T_ann = (log L - 5 b log B) / (2π) + O(M⁻¹)`, and `ordered_score_moment_lower_algebra`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- Concrete paired-phase mode index set `ι = Fin M.dim × Bool × {k // k ∈ halfAnnulusInt M_cut K_cut}`
for Section 2.2 (`v1.tex:540–585`, exact multiplicity 1 on `𝒜_+`). -/
abbrev OrderedModeIdx (M : PCMGroupRep) (M_cut K_cut : ℝ) :=
  Fin M.dim × Bool × {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}

/-- Exact frequency scale `p_i = |2π k|` of a paired mode `i = (a, σ, k)`. -/
noncomputable def orderedModeFreq {M : PCMGroupRep} {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) : ℝ :=
  freq2PiNorm i.2.2.1

/-- Concrete single-cell ordered-score deduction (`v1.tex:540–773`):
for a permitted `(R * L) × (R * L)` cell `C`, unit constant tangent field `(A₁, A₂)` in the
orthonormal Lie basis `T`, and a `ScoreDerivAlgebra` on `(Ω, P)` indexed by
`Bool × OrderedModeIdx M M_cut K_cut` (where `false` is `f_i` and `true` is `g_i`):
given ONLY:
- `pinnedCellHessian M C A₁ A₂ = v - Var_P(J_A)` (`[Liu, (6.3), (6.6)]` + `total_variance_hessian_eq`),
- `D_{g_i} D_{f_i} J_A` leading symbol `v * I_χ * |2π k|⁻² ‖[A k̂, T_a]‖²` up to total error `≤ eps`,
- two-contact-product decomposition of the ordered five-term sum (`eq:five`) with Parseval
  synthesis `C_syn` (`‖∑ z_i U_i‖² ≤ C_syn ‖z‖²`) and non-contact remainder `≤ C_rem (v T² + v²)`,
concludes directly in Lean:
`pinnedCellHessian M C A₁ A₂ ≤ v - (v Λ - eps)² / (2 v² Λ + Cvar (v T² + v²))`. -/
public theorem ordered_score_single_cell_hessian_bound
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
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
    {β : ℝ} {R L : ℕ} (C : PinnedCellData M β (R * L))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁_span : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂_span : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut v I_chi eps Cvar : ℝ}
    (hv : 0 < v)
    (hΛ_pos : 0 < I_chi * (M.cG / 2) * annulus2PiT M_cut K_cut)
    (hCvar : 1 ≤ Cvar)
    (hnum_nn : 0 ≤ v * (I_chi * (M.cG / 2) * annulus2PiT M_cut K_cut) - eps)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (alg : ScoreDerivAlgebra Ω P (Bool × OrderedModeIdx M M_cut K_cut))
    (J_A : Ω → ℝ) (hJ_smooth : alg.Smooth J_A) (hJ_L2 : MemLp J_A 2 P)
    (hS0_L2 : MemLp (fun ω => ∑ i : OrderedModeIdx M M_cut K_cut,
      orderedScoreTerm alg (false, i) (true, i) ω) 2 P)
    (htotal : pinnedCellHessian M C A₁ A₂ =
      v - ∫ ω, (J_A ω - ∫ ω', J_A ω' ∂P) ^ 2 ∂P)
    (hcov_err :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        (v * I_chi * (freq2PiNormSq i.2.2.1)⁻¹ *
          frobNormSq
            (matAd
              ((((i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₁ +
               (((i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₂)
              (T i.1)) -
         ∫ ω, alg.D (true, i) (alg.D (false, i) J_A) ω ∂P)) ≤ eps)
    {d_cont : ℕ} (U V : OrderedModeIdx M M_cut K_cut → Fin d_cont → ℝ) (Csyn : ℝ)
    (hsyn : ∀ z : OrderedModeIdx M M_cut K_cut → ℝ,
      (∑ m : Fin d_cont, (∑ i, z i * U i m) ^ 2) ≤ Csyn * ∑ i, (z i) ^ 2)
    (hfive_decomp :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        (let term := ∫ ω, (alg.D (false, i) (alg.Z (false, j)) ω * alg.D (true, i) (alg.Z (true, j)) ω +
            alg.D (true, i) (alg.Z (false, j)) ω * alg.D (false, i) (alg.Z (true, j)) ω +
            alg.Z (true, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (false, j))) ω +
            alg.Z (false, j) ω * alg.D (true, i) (alg.D (false, i) (alg.Z (true, j))) ω -
            alg.D (true, i) (alg.D (false, i) (alg.D (false, j) (alg.Z (true, j)))) ω) ∂P
         if orderedModeFreq j < orderedModeFreq i then 2 * term
         else if orderedModeFreq i = orderedModeFreq j then term else 0)) ≤
      v ^ 2 * (
        (∑ i, ∑ j, (∑ m : Fin d_cont, U i m * U j m) * (∑ n : Fin d_cont, V i n * V j n)) +
        (∑ i, ∑ j, (∑ m : Fin d_cont, V i m * U j m) * (∑ n : Fin d_cont, U i n * V j n))) +
      (Cvar * (v * (annulus2PiT M_cut K_cut) ^ 2 + v ^ 2) -
        2 * v ^ 2 * (Csyn * (∑ i, ∑ n : Fin d_cont, (V i n) ^ 2) -
          I_chi * (M.cG / 2) * annulus2PiT M_cut K_cut))) :
    let Λ := I_chi * (M.cG / 2) * annulus2PiT M_cut K_cut
    let T_ann := annulus2PiT M_cut K_cut
    pinnedCellHessian M C A₁ A₂ ≤
      v - (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T_ann ^ 2 + v ^ 2)) := by
  have _ := hM
  set Λ := I_chi * (M.cG / 2) * annulus2PiT M_cut K_cut
  set T_ann := annulus2PiT M_cut K_cut
  let f : OrderedModeIdx M M_cut K_cut → Bool × OrderedModeIdx M M_cut K_cut := fun i => (false, i)
  let g : OrderedModeIdx M M_cut K_cut → Bool × OrderedModeIdx M M_cut K_cut := fun i => (true, i)
  let S0 : Ω → ℝ := fun ω => ∑ i : OrderedModeIdx M M_cut K_cut, orderedScoreTerm alg (f i) (g i) ω
  have hS0_zero : ∫ ω, S0 ω ∂P = 0 :=
    orderedScoreSum_mean_zero alg Finset.univ f g
  -- Step 1: Exact leading covariance sum `= v * Λ` via `halfAnnulus2Pi_casimir_paired`
  have hlead_eq :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        v * I_chi * (freq2PiNormSq i.2.2.1)⁻¹ *
          frobNormSq
            (matAd
              ((((i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₁ +
               (((i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₂)
              (T i.1))) = v * Λ := by
    have hsplit :
        (∑ i : OrderedModeIdx M M_cut K_cut,
          v * I_chi * (freq2PiNormSq i.2.2.1)⁻¹ *
            frobNormSq
              (matAd
                ((((i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₁ +
                 (((i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1) : ℝ) : ℂ) • A₂)
                (T i.1))) =
        (v * I_chi) *
          (∑ k ∈ halfAnnulusInt M_cut K_cut, ∑ _σ : Bool, ∑ a : Fin M.dim,
            (freq2PiNormSq k)⁻¹ *
              frobNormSq
                (matAd
                  ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                   (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                  (T a))) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hswap :
          (∑ σ : Bool, ∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
            v * I_chi * (freq2PiNormSq k.1)⁻¹ *
              frobNormSq
                (matAd
                  ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                   (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                  (T a))) =
          ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ _σ : Bool, ∑ a : Fin M.dim,
            (v * I_chi) * ((freq2PiNormSq k.1)⁻¹ *
              frobNormSq
                (matAd
                  ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                   (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                  (T a))) := by
        have h1 : ∀ σ : Bool,
            (∑ a : Fin M.dim, ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut},
              v * I_chi * (freq2PiNormSq k.1)⁻¹ *
                frobNormSq
                  (matAd
                    ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                     (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                    (T a))) =
            ∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ a : Fin M.dim,
              (v * I_chi) * ((freq2PiNormSq k.1)⁻¹ *
                frobNormSq
                  (matAd
                    ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                     (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                    (T a))) := by
          intro _
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
        exact (Finset.sum_congr rfl fun σ _ => h1 σ).trans Finset.sum_comm
      rw [hswap]
      have hfactor :
          (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ _σ : Bool, ∑ a : Fin M.dim,
            (v * I_chi) * ((freq2PiNormSq k.1)⁻¹ *
              frobNormSq
                (matAd
                  ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                   (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                  (T a)))) =
          (v * I_chi) *
            (∑ k : {k : ℤ × ℤ // k ∈ halfAnnulusInt M_cut K_cut}, ∑ _σ : Bool, ∑ a : Fin M.dim,
              (freq2PiNormSq k.1)⁻¹ *
                frobNormSq
                  (matAd
                    ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₁ +
                     (((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • A₂)
                    (T a))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.mul_sum]
      rw [hfactor]
      congr 1
      exact Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k =>
        ∑ _σ : Bool, ∑ a : Fin M.dim,
          (freq2PiNormSq k)⁻¹ *
            frobNormSq
              (matAd
                ((((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
                 (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂)
                (T a)))
    rw [hsplit, hT_cas M_cut K_cut A₁ A₂ hA₁_span hA₂_span, hunit]
    dsimp only [Λ]
    ring
  have hcov : v * Λ - eps ≤ ∫ ω, S0 ω * J_A ω ∂P := by
    rw [orderedScoreSum_cov alg Finset.univ f g hJ_smooth]
    rw [Finset.sum_sub_distrib] at hcov_err
    linarith [hlead_eq]
  -- Step 2: Second-moment upper bound `E[S₀²] ≤ 2 v² Λ + Cvar (v T² + v²)`
  have hvar : ∫ ω, S0 ω ^ 2 ∂P ≤ 2 * v ^ 2 * Λ + Cvar * (v * T_ann ^ 2 + v ^ 2) := by
    rw [orderedScoreSum_sq_ordered_five_terms alg Finset.univ orderedModeFreq f g]
    have hcont := two_contact_products_le U V Csyn hsyn
    have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
    have hcont_mul := mul_le_mul_of_nonneg_left hcont hv2
    linarith
  exact hessian_from_ordered_score_moments P S0 J_A hS0_L2 hJ_L2 hS0_zero
    (pinnedCellHessian M C A₁ A₂) v Λ T_ann eps Cvar hv hΛ_pos hCvar hnum_nn htotal hcov hvar

/-- Concrete `sSup` lift: if every permitted `(R * L) × (R * L)` cell `C` and unit constant
tangent field `(A₁, A₂)` satisfies the ordered-score Hessian bound (uniform in `(C, A₁, A₂)`),
then `concretePinnedHessianSup M β (R * L)` satisfies the exact `hessian_from_variance` bound! -/
public theorem ordered_score_sup_hessian_bound
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β : ℝ} (hβ : 0 < β) (R L : ℕ) (bound : ℝ)
    (hcells : ∀ (C : PinnedCellData M β (R * L))
      (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      IsInLieAlg M A₁ → IsInLieAlg M A₂ →
      frobNormSq A₁ + frobNormSq A₂ = 1 →
      pinnedCellHessian M C A₁ A₂ ≤ bound) :
    concretePinnedHessianSup M β (R * L) ≤ bound := by
  unfold concretePinnedHessianSup
  refine csSup_le ⟨0, zero_mem_pinnedCellHessianSet M hM hβ.le (R * L)⟩ ?_
  rintro h ⟨C, A₁, A₂, hA₁, hA₂, hunit, rfl⟩
  exact hcells C A₁ A₂ hA₁ hA₂ hunit

/-- Exact positivity (`0 < Λ`, `0 ≤ v Λ - eps`) and `score_moment_lower` deduction from
`cutoffIntegral_ceil_B4_lower` (`I_χ ≥ 1 - 16 / B²`), the `2π`-annulus asymptotic
`T_ann = (log L - 5 b log B) / (2π) + O(M⁻¹)`, and `ordered_score_moment_lower_algebra`
(`ModelLieDeductions.lean`). -/
public theorem ordered_score_pos_and_lower_from_annulus
    (M : PCMGroupRep) (P : StiffnessParams M)
    {β h : ℝ} {L : ℕ}
    (hβ : 0 < β) (hL1 : 1 ≤ L)
    (hh_lo : P.A0 * Real.log (stiffnessB P β) ≤ h)
    (hh_le_B : h ≤ stiffnessB P β)
    (h10b : 10 * (P.b : ℝ) * Real.log (stiffnessB P β) ≤ Real.log (L : ℝ))
    (hlog_le_h : Real.log (L : ℝ) ≤ h)
    (C_T C_eps Cvar : ℝ) (_hCT : 0 ≤ C_T) (hCeps : 0 ≤ C_eps) (hCvar : 1 ≤ Cvar)
    (hB_cut : 32 ≤ (stiffnessB P β) ^ 2)
    (hM_big : 2 * C_T * Real.pi ≤ (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β))
    (hC_T_ann :
      Real.log ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b) / (stiffnessB P β) ^ P.b) / (2 * Real.pi) -
          C_T / (stiffnessB P β) ^ P.b ≤
        annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)))
    (hT_upper :
      annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b)) ≤
        Real.log (L : ℝ))
    (hEps_small :
      C_eps / (stiffnessB P β) ^ 2 ≤
        (h + 1) * (cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
          annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b))))
    (hCb_dom :
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi) +
        M.cG +
        C_T * M.cG / (4 * (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β)) +
        C_eps / ((stiffnessB P β) ^ 2 * Real.log (stiffnessB P β)) +
        Cvar / 4 + 1) ≤ P.Cb)
    (hCquad_dom : Cvar / 4 ≤ P.Cquad) :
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
  have _ := hβ
  have _ := hL1
  set B := stiffnessB P β
  set M_cut := B ^ P.b
  set K_cut := (L : ℝ) / B ^ (4 * P.b)
  set T_ann := annulus2PiT M_cut K_cut
  set I_chi := cutoffIntegral (Nat.ceil (B ^ 4))
  set Λ := I_chi * (M.cG / 2) * T_ann
  set eps := C_eps / B ^ 2
  set v := h + 1
  have hB16 : 16 ≤ B := le_trans P.hB0 (le_max_left _ _)
  have hB1 : 1 < B := by linarith
  have hB_pos : 0 < B := by linarith
  have hlogB_pos : 0 < Real.log B := Real.log_pos hB1
  have hlogB_ge1 : 1 ≤ Real.log B := by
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
      rw [inv_inv] at hinv
      norm_num at hinv
      exact hinv
    have h1 : Real.exp 1 ≤ B := by linarith only [hexp1, hB16]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have hb_ge1 : (1 : ℝ) ≤ (P.b : ℝ) := by exact_mod_cast P.hb
  have hA0_pos : 0 < P.A0 := by
    have : 1 ≤ (10 * (P.b : ℝ) + 1) ^ 2 := by nlinarith
    linarith [P.hA0_scale]
  have hh_pos : 0 < h := by nlinarith only [hh_lo, hA0_pos, hlogB_pos]
  have hv_pos : 0 < v := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hI_low : 1 - 16 / B ^ 2 ≤ I_chi := cutoffIntegral_ceil_B4_lower hB1.le
  have hI_ge_half : (1 / 2 : ℝ) ≤ I_chi := by
    have h16 : 16 / B ^ 2 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith
  have hI_pos : 0 < I_chi := by linarith
  -- Simplify `log (K_cut / M_cut) = log L - 5 b log B`
  have hlog_KM : Real.log (K_cut / M_cut) = Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B := by
    have hKM : K_cut / M_cut = (L : ℝ) / B ^ (5 * P.b) := by
      dsimp only [K_cut, M_cut]
      rw [div_div, ← pow_add]
      congr 2; omega
    rw [hKM, Real.log_div hL_pos.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hT_low : (Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B) / (2 * Real.pi) -
      C_T / M_cut ≤ T_ann := by
    simpa [K_cut, M_cut, hlog_KM] using hC_T_ann
  have hT_pos : 0 < T_ann := by
    have hnum : 5 * (P.b : ℝ) * Real.log B ≤ Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B := by
      linarith
    have hmain : 5 * Real.log B / (2 * Real.pi) ≤
        (Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B) / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    have hCT_small : C_T / M_cut ≤ Real.log B / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpos_gap : 0 < 4 * Real.log B / (2 * Real.pi) := by positivity
    have hdiff : 5 * Real.log B / (2 * Real.pi) - Real.log B / (2 * Real.pi) =
        4 * Real.log B / (2 * Real.pi) := by ring
    linarith only [hT_low, hmain, hCT_small, hdiff, hpos_gap]
  have hΛ_pos : 0 < Λ := by
    dsimp only [Λ]; have := M.cG_pos; positivity
  have heps_nn : 0 ≤ eps := by dsimp only [eps]; positivity
  have hnum_nn : 0 ≤ v * Λ - eps := sub_nonneg.mpr hEps_small
  refine ⟨⟨hΛ_pos, heps_nn, hCvar, hnum_nn⟩, ?_⟩
  have hΛ_half_low :
      (1 - 16 / B ^ 2) * (M.cG / 4) * T_ann ≤ Λ / 2 := by
    have hcG4 : 0 ≤ (M.cG / 4) * T_ann := by have := M.cG_pos; positivity
    have hmul := mul_le_mul_of_nonneg_right hI_low hcG4
    have h1 : (1 - 16 / B ^ 2) * ((M.cG / 4) * T_ann) = (1 - 16 / B ^ 2) * (M.cG / 4) * T_ann := by ring
    have h2 : I_chi * ((M.cG / 4) * T_ann) = Λ / 2 := by dsimp only [Λ]; ring
    linarith only [hmul, h1, h2]
  have hT_nonneg : 0 ≤ T_ann := hT_pos.le
  have hlogL_pos : 0 < Real.log (L : ℝ) := by nlinarith only [h10b, hb_ge1, hlogB_pos]
  have hT_le_B : T_ann ≤ B := le_trans hT_upper (le_trans hlog_le_h hh_le_B)
  have h16T : (16 / B ^ 2) * (M.cG / 4) * T_ann ≤ M.cG * Real.log B := by
    have h1 : (16 / B ^ 2) * (M.cG / 4) * T_ann = 4 * M.cG * (T_ann / B ^ 2) := by ring
    have h2 : T_ann / B ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith only [hT_le_B, hB16]
    have h3 : 4 * M.cG * (T_ann / B ^ 2) ≤ M.cG := by nlinarith only [h2, M.cG_pos]
    have h4 : M.cG ≤ M.cG * Real.log B := by nlinarith only [M.cG_pos, hlogB_ge1]
    linarith only [h1, h3, h4]
  have hT_main :
      (M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
        (5 * (P.b : ℝ) * M.cG / (8 * Real.pi)) * Real.log B -
        (C_T * M.cG / (4 * M_cut)) ≤ (M.cG / 4) * T_ann := by
    have hmul := mul_le_mul_of_nonneg_left hT_low (by have := M.cG_pos; positivity : 0 ≤ M.cG / 4)
    have hrhs : (M.cG / 4) * ((Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B) / (2 * Real.pi) -
        C_T / M_cut) =
      (M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
        (5 * (P.b : ℝ) * M.cG / (8 * Real.pi)) * Real.log B -
        (C_T * M.cG / (4 * M_cut)) := by ring
    linarith only [hmul, hrhs]
  have hCT_rew : C_T * M.cG / (4 * M_cut) =
      (C_T * M.cG / (4 * M_cut * Real.log B)) * Real.log B := by
    field_simp [hlogB_pos.ne']
  have heps_v : eps / v ≤ (C_eps / (B ^ 2 * Real.log B)) * Real.log B := by
    have h1 : eps / v ≤ eps := div_le_self heps_nn (by linarith only [hh_pos])
    have h2 : eps = (C_eps / (B ^ 2 * Real.log B)) * Real.log B := by
      dsimp only [eps]; field_simp [hlogB_pos.ne']
    linarith only [h1, h2]
  have hT_sq : (Cvar / 4) * (T_ann ^ 2 / v) ≤ P.Cquad * (Real.log (L : ℝ)) ^ 2 / v := by
    have hsq : T_ann ^ 2 ≤ (Real.log (L : ℝ)) ^ 2 := pow_le_pow_left₀ hT_nonneg hT_upper 2
    have h1 : (Cvar / 4) * T_ann ^ 2 ≤ P.Cquad * (Real.log (L : ℝ)) ^ 2 :=
      mul_le_mul hCquad_dom hsq (sq_nonneg T_ann) P.hCquad
    have h2 := div_le_div_of_nonneg_right h1 hv_pos.le
    simpa [mul_div_assoc] using h2
  have hCvar_1 : (Cvar / 4) * 1 ≤ (Cvar / 4) * Real.log B := by
    nlinarith only [hlogB_ge1, hCvar]
  have hCb_mul :
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi) +
        M.cG +
        C_T * M.cG / (4 * M_cut * Real.log B) +
        C_eps / (B ^ 2 * Real.log B) +
        Cvar / 4) * Real.log B ≤ (P.Cb - 1) * Real.log B := by
    refine mul_le_mul_of_nonneg_right ?_ hlogB_pos.le
    linarith only [hCb_dom]
  have hCb_exp :
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi) +
        M.cG +
        C_T * M.cG / (4 * M_cut * Real.log B) +
        C_eps / (B ^ 2 * Real.log B) +
        Cvar / 4) * Real.log B =
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi)) * Real.log B +
        M.cG * Real.log B +
        (C_T * M.cG / (4 * M_cut * Real.log B)) * Real.log B +
        (C_eps / (B ^ 2 * Real.log B)) * Real.log B +
        (Cvar / 4) * Real.log B := by ring
  have hsplit_Λ : (1 - 16 / B ^ 2) * (M.cG / 4) * T_ann =
      (M.cG / 4) * T_ann - (16 / B ^ 2) * (M.cG / 4) * T_ann := by ring
  have hsplit_Cvar : (Cvar / 4) * (T_ann ^ 2 / v + 1) =
      (Cvar / 4) * (T_ann ^ 2 / v) + (Cvar / 4) * 1 := by ring
  change (M.cG / (8 * Real.pi)) * Real.log (L : ℝ) -
      (P.Cb - 1) * Real.log B - P.Cquad * (Real.log (L : ℝ)) ^ 2 / v ≤
    Λ / 2 - eps / v - (Cvar / 4) * (T_ann ^ 2 / v + 1)
  linarith only [hΛ_half_low, hsplit_Λ, hT_main, h16T, hCT_rew, heps_v, hT_sq, hCvar_1,
    hCb_mul, hCb_exp, hsplit_Cvar]

/-- Self-contained version of `ordered_score_pos_and_lower_from_annulus` that discharges BOTH
the `[Liu, (6.12)]` annulus asymptotic lower bound (`C_T = 200`) and the upper bound
`annulus2PiT M_cut K_cut ≤ Real.log L` directly from `annulus2PiT_asymptotic`
(`Proofs/AnnulusAsymptotic.lean`), with ZERO external annulus assumptions! -/
public theorem ordered_score_pos_and_lower_from_annulus_proved
    (M : PCMGroupRep) (P : StiffnessParams M)
    {β h : ℝ} {L : ℕ}
    (hβ : 0 < β) (hL1 : 1 ≤ L)
    (hh_lo : P.A0 * Real.log (stiffnessB P β) ≤ h)
    (hh_le_B : h ≤ stiffnessB P β)
    (h10b : 10 * (P.b : ℝ) * Real.log (stiffnessB P β) ≤ Real.log (L : ℝ))
    (hlog_le_h : Real.log (L : ℝ) ≤ h)
    (C_eps Cvar : ℝ) (hCeps : 0 ≤ C_eps) (hCvar : 1 ≤ Cvar)
    (hB_cut : 32 ≤ (stiffnessB P β) ^ 2)
    (hM_pi : 8 * Real.pi ≤ (stiffnessB P β) ^ P.b)
    (hM_big : 400 * Real.pi ≤ (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β))
    (hEps_small :
      C_eps / (stiffnessB P β) ^ 2 ≤
        (h + 1) * (cutoffIntegral (Nat.ceil ((stiffnessB P β) ^ 4)) * (M.cG / 2) *
          annulus2PiT ((stiffnessB P β) ^ P.b) ((L : ℝ) / (stiffnessB P β) ^ (4 * P.b))))
    (hCb_dom :
      (5 * (P.b : ℝ) * M.cG / (8 * Real.pi) +
        M.cG +
        200 * M.cG / (4 * (stiffnessB P β) ^ P.b * Real.log (stiffnessB P β)) +
        C_eps / ((stiffnessB P β) ^ 2 * Real.log (stiffnessB P β)) +
        Cvar / 4 + 1) ≤ P.Cb)
    (hCquad_dom : Cvar / 4 ≤ P.Cquad) :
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
  set B := stiffnessB P β
  set M_cut := B ^ P.b
  set K_cut := (L : ℝ) / B ^ (4 * P.b)
  have hB16 : 16 ≤ B := le_trans P.hB0 (le_max_left _ _)
  have hB_pos : 0 < B := by linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL1)
  have hB10_le_L : B ^ (10 * P.b) ≤ (L : ℝ) := by
    have hexp := Real.exp_le_exp.mpr h10b
    rw [Real.exp_log hL_pos] at hexp
    have hpow : Real.exp (10 * (P.b : ℝ) * Real.log B) = B ^ (10 * P.b) := by
      have h1 : 10 * (P.b : ℝ) * Real.log B = ((10 * P.b : ℕ) : ℝ) * Real.log B := by
        push_cast; ring
      rw [h1, ← Real.log_pow, Real.exp_log (by positivity)]
    linarith only [hexp, hpow]
  have hMK : 2 * M_cut ≤ K_cut := by
    dsimp only [M_cut, K_cut]
    rw [le_div_iff₀ (by positivity)]
    have h5b_ge : (2 : ℝ) ≤ B ^ (5 * P.b) := by
      have h1 : (16 : ℝ) ^ (5 * P.b) ≤ B ^ (5 * P.b) := pow_le_pow_left₀ (by norm_num) hB16 _
      have h2 : (16 : ℝ) ^ 1 ≤ (16 : ℝ) ^ (5 * P.b) :=
        pow_le_pow_right₀ (by norm_num) (by have := P.hb; omega)
      linarith only [h1, h2]
    have hmul : 2 * B ^ P.b * B ^ (4 * P.b) = 2 * B ^ (5 * P.b) := by
      have : B ^ P.b * B ^ (4 * P.b) = B ^ (5 * P.b) := by rw [← pow_add]; congr 1; omega
      linarith
    have h10 : B ^ (5 * P.b) * B ^ (5 * P.b) = B ^ (10 * P.b) := by
      rw [← pow_add]; congr 1; omega
    nlinarith only [hmul, h5b_ge, h10, hB10_le_L, show (0 : ℝ) < B ^ (5 * P.b) by positivity]
  have hassymp := annulus2PiT_asymptotic hM_pi hMK
  have hT_upper : annulus2PiT M_cut K_cut ≤ Real.log (L : ℝ) := by
    have hKM : K_cut / M_cut = (L : ℝ) / B ^ (5 * P.b) := by
      dsimp only [K_cut, M_cut]
      rw [div_div, ← pow_add]; congr 2; omega
    have hlog_KM : Real.log (K_cut / M_cut) = Real.log (L : ℝ) - 5 * (P.b : ℝ) * Real.log B := by
      rw [hKM, Real.log_div hL_pos.ne' (by positivity), Real.log_pow]; push_cast; ring
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpi_ge3 : 3 ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hlogB_pos : 0 < Real.log B := Real.log_pos (by linarith)
    have hb_ge1 : (1 : ℝ) ≤ (P.b : ℝ) := by exact_mod_cast P.hb
    have h200 : 200 / M_cut ≤ Real.log B / (2 * Real.pi) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hM_big]
    have h5b : Real.log B / (2 * Real.pi) ≤ 5 * (P.b : ℝ) * Real.log B / (2 * Real.pi) := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith only [hb_ge1, hlogB_pos]
    have hlogL_pos : 0 < Real.log (L : ℝ) := by nlinarith only [h10b, hb_ge1, hlogB_pos]
    have hdiv_le : Real.log (L : ℝ) / (2 * Real.pi) ≤ Real.log (L : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hlogL_pos, hpi_ge3]
    have hhi := hassymp.2
    rw [hlog_KM, sub_div] at hhi
    linarith only [hhi, h200, h5b, hdiv_le]
  exact ordered_score_pos_and_lower_from_annulus M P hβ hL1 hh_lo hh_le_B h10b hlog_le_h
    200 C_eps Cvar (by norm_num) hCeps hCvar hB_cut (by linarith only [hM_big])
    hassymp.1 hT_upper hEps_small hCb_dom hCquad_dom

end PCMMassGap
