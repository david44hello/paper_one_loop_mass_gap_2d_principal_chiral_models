-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.SectionFourBase30B
import Mathlib

/-!
# Section 4: one block size for all coefficient lists

For all large dyadic `L` the operator family supplied by `[SharpO4, Lemmas 4.1, 4.2]` satisfies
`SectionFourRates` (`v1.tex` lines 1217-1228).

* `sectionFourRates_of_large_L`: the threshold on `L`, for fixed rate and constants.
* `DyadicBlockSelection`: the list of properties of one block size `L = 2 ^ q` and one operator family
  that `exists_single_dyadic_L_full_with_coeff_eq_30B` supplies.
* `exists_single_dyadic_L_sectionFour`: the same selection together with `SectionFourRates`. The
  constants of the operator family are fixed before the parameters of Section 3 and before `L`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-- For fixed rate and constants, every family at a large enough `L` satisfies `SectionFourRates`. -/
theorem sectionFourRates_of_large_L (S4 : SharpO4ClusterBlockInputs)
    {m_op C1 C2 C_hist : ℝ} (hm_op : 0 < m_op) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC_hist : 0 ≤ C_hist) :
    ∃ L₀ : ℕ, 16 ≤ L₀ ∧ ∀ (L : ℕ), L₀ ≤ L →
      ∀ fam : ScalarBlockOperatorFamily smoothL5Profile1D L,
        fam.m_op = m_op → fam.C1 = C1 → fam.C2 = C2 → fam.C_hist = C_hist → SectionFourRates fam := by
  have hquarter : 0 < m_op / 4 := by positivity
  have hquarter' : 0 < m_op / 2 / 2 := by positivity
  obtain ⟨L_hi, C_hi, hLhi, hChi, hhi⟩ :=
    fullHigherSubstOp_diff_contraction S4 hm_op hC1 hC2 hquarter (by linarith)
  obtain ⟨L_q, C_q, _, hCq, hq⟩ :=
    fullQuadSubstOp_diff_contraction S4 hm_op hC1 hC2 hquarter' (by linarith)
  obtain ⟨L_tr, _, htr⟩ :=
    fullQuadSubstOp_raw_affine_trace_zero S4 hm_op hC1 hC2 hquarter' (by linarith)
  refine ⟨L_hi + L_q + L_tr + ⌈2 * C_hi⌉₊ + ⌈2 * C_q⌉₊ + ⌈1350 * C_hist / (m_op / 2) ^ 2⌉₊,
    by omega, fun L hL fam hm h1 h2 hh => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hChi_L : 2 * C_hi ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hCq_L : 2 * C_q ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hhist_L : 1350 * C_hist / (m_op / 2) ^ 2 ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hB5 : ∀ h : ℕ, SatisfiesAppB5 L m_op C1 C2 (fam.P h) := fun h => by
    rw [← hm, ← h1, ← h2]; exact fam.P_satisfiesAppB5 h
  have hrate_hi : C_hi * (L : ℝ) ^ ((2 : ℤ) - ((4 : ℕ) : ℤ)) ≤ 1 / 2 := by
    have hpow : (L : ℝ) ^ ((2 : ℤ) - ((4 : ℕ) : ℤ)) ≤ (L : ℝ)⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ hL_ge1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left hpow hChi.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
    linarith
  have hrate_q : C_q / (L : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hL_pos]
    linarith
  subst hm
  refine ⟨?_, fun h O c₁ c₂ A_norm hA hdiff => ?_, fun h O c₁ c₂ A2_norm hA hdiff => ?_,
    fun h O c => htr L (by omega) fam h (hB5 h) O c⟩
  · have hsq : 0 < (fam.m_op / 2) ^ 2 := by positivity
    rw [div_le_iff₀ hsq] at hhist_L
    rw [hh, div_le_iff₀ (mul_pos hsq hL_pos)]
    linarith
  · obtain ⟨hc1, hc2, _, hbd⟩ :=
      hhi L (by omega) (fam.P h) (hB5 h) 4 (by norm_num) (by norm_num) O c₁ c₂ A_norm hA hdiff
    exact ⟨hc1, hc2, hbd.trans (mul_le_mul_of_nonneg_right hrate_hi hA)⟩
  · obtain ⟨hc1, hc2, _, hbd⟩ := hq L (by omega) (fam.P h) (hB5 h) O c₁ c₂ A2_norm hA hdiff
    exact ⟨hc1, hc2, hbd.trans (mul_le_mul_of_nonneg_right hrate_q hA)⟩

/-! ### One block size for Sections 3 and 4 -/

/-- The properties of one dyadic block size `L = 2 ^ q`, one constant `C_B` and one operator family
`fam` at that `L` that Sections 3 and 4 use: smallness of `C_hist / (m_op² L)`, `C_B / L`, `1 / L`,
`C_sub / L` and `C_mask / L`; the linear substitutions of degrees 2 to 6 act by their defining series
and contract by `1/2`; the raw affine trace vanishes and the kinetic compensation keeps it zero; the
smooth block observation kernel exists at this `L`; and the inequalities for the couplings hold from
some `H₀` on. -/
def DyadicBlockSelection (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (η C_sub C_mask c_seed d0 R_star : ℝ) {δ_obs : ℝ}
    (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) (D k_der : ℕ)
    (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)) :
    Prop :=
  let P : ℝ := max 2 ((2 * D + 1 : ℕ) : ℝ);
  0 < C_B ∧
  let L : ℕ := 2 ^ q
  haveI : NeZero L := ⟨pow_ne_zero q (by norm_num)⟩
  fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 ∧
  C_B / (L : ℝ) ≤ η ∧
  (L : ℝ)⁻¹ ≤ η ∧
  C_sub / (L : ℝ) ≤ 1 / 4 ∧
  C_mask / (L : ℝ) ≤ c_seed / 4 ∧
  -- Degrees `3 ≤ n ≤ 6`: defining series, linearity and contraction by `1/2`
  (∀ (h n : ℕ), 3 ≤ n → n ≤ 6 →
    ∀ (O : LatticeSite) (c₁ c₂ : LatticeSite → FullPathCoeffSpace n (fam.m_op / 2)) (A_norm : ℝ),
      0 ≤ A_norm →
      (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
      (∀ u, (fullHigherSubstOp L n (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L n (fam.P h) O c₁ u) ∧
      (∀ u, (fullHigherSubstOp L n (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L n (fam.P h) O c₂ u) ∧
      fullHigherSubstOp L n (fam.P h) O (fun o => c₁ o - c₂ o) =
        fullHigherSubstOp L n (fam.P h) O c₁ - fullHigherSubstOp L n (fam.P h) O c₂ ∧
      weightedL1Norm (fullHigherSubstOp L n (fam.P h) O c₁ -
        fullHigherSubstOp L n (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm) ∧
  -- Degree 2: defining series, linearity and contraction by `1/2`
  (∀ (h : ℕ) (O : LatticeSite) (c₁ c₂ : LatticeSite → FullQuadCoeffSpace (fam.m_op / 2)) (A2_norm : ℝ),
    0 ≤ A2_norm →
    (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A2_norm) →
    (∀ uu, (fullQuadSubstOp L (fam.P h) O c₁).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₁ uu) ∧
    (∀ uu, (fullQuadSubstOp L (fam.P h) O c₂).coeff uu = fullQuadSubstCoeff L (fam.P h) O c₂ uu) ∧
    fullQuadSubstOp L (fam.P h) O (fun o => c₁ o - c₂ o) =
      fullQuadSubstOp L (fam.P h) O c₁ - fullQuadSubstOp L (fam.P h) O c₂ ∧
    weightedL1Norm (fullQuadSubstOp L (fam.P h) O c₁ -
      fullQuadSubstOp L (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A2_norm) ∧
  -- The raw affine trace vanishes, and the kinetic compensation keeps it zero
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
  -- The smooth block observation kernel at this `L`
  (let hL6 : 6 ≤ L := by
     have h16 : 16 ≤ 2 ^ q := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
     dsimp only [L]; omega
   let spec := smoothL5GroupObsSpec M hM L hL6 δ_obs hδ_pos hδ_le
   ∃ _hproj_meas : Measurable (fun cfg : (Fin L × Fin L) → M.G =>
       spec.proj (blockMatrixMean M spec cfg)),
     ∀ p : Fin L × Fin L, spec.b_wt p = blockAvgWeight smoothL5Profile1D L p.1.val p.2.val) ∧
  -- The seven inequalities of `common_P_and_L_closure_30B` at this `L`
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
          Real.exp (-(p_j ^ (1 / 4 : ℝ)))))

/-- The property list is the conclusion of `exists_single_dyadic_L_full_with_coeff_eq_30B`. -/
theorem exists_dyadicBlockSelection (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (S4 : SharpO4ClusterBlockInputs) {η C_sub C_mask c_seed d0 R_star δ_obs : ℝ}
    (hη : 0 < η) (hCsub : 0 ≤ C_sub) (hCmask : 0 ≤ C_mask) (hcs : 0 < c_seed)
    (hd0 : 0 ≤ d0) (hd0_lt : d0 < 1 / 2) (hR : 0 < R_star)
    (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) (D k_der : ℕ) :
    ∃ (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ) (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)),
      DyadicBlockSelection M hM η C_sub C_mask c_seed d0 R_star hδ_pos hδ_le D k_der q hq4 C_B fam :=
  exists_single_dyadic_L_full_with_coeff_eq_30B M hM S4 hη hCsub hCmask hcs hd0 hd0_lt hR
    hδ_pos hδ_le D k_der

/-- One dyadic block size for Sections 3 and 4 (`v1.tex` lines 1217-1228). The decay rate `m_op` and
the constants of the operator family depend only on the operator input `[SharpO4, Lemmas 4.1, 4.2]`.
They are fixed first. For all later choices of the parameters of Section 3 there is then one
`L = 2 ^ q` and one family with exactly these constants that has all properties of
`DyadicBlockSelection` and satisfies `SectionFourRates`. -/
theorem exists_single_dyadic_L_sectionFour (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (S4 : SharpO4ClusterBlockInputs) :
    ∃ m_op C0 C1 C2 C_M C_hist c0 : ℝ,
      0 < m_op ∧ 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C_M ∧ 0 ≤ C_hist ∧ 0 < c0 ∧ c0 ≤ 1 ∧
      ∀ {η C_sub C_mask c_seed d0 R_star δ_obs : ℝ},
        0 < η → 0 ≤ C_sub → 0 ≤ C_mask → 0 < c_seed →
        0 ≤ d0 → d0 < 1 / 2 → 0 < R_star →
        ∀ (hδ_pos : 0 < δ_obs) (hδ_le : δ_obs ≤ generalTubeMaxRadius M hM) (D k_der : ℕ),
        ∃ (q : ℕ) (hq4 : 4 ≤ q) (C_B : ℝ)
          (fam : ScalarBlockOperatorFamily smoothL5Profile1D (2 ^ q)),
          fam.m_op = m_op ∧ fam.C0 = C0 ∧ fam.C1 = C1 ∧ fam.C2 = C2 ∧ fam.C_M = C_M ∧
          fam.C_hist = C_hist ∧ fam.c0 = c0 ∧
          DyadicBlockSelection M hM η C_sub C_mask c_seed d0 R_star hδ_pos hδ_le D k_der q hq4 C_B
            fam ∧
          SectionFourRates fam := by
  obtain ⟨L_op, _, m_op, C0, C1, C2, C_M, C_hist, hm_op, hC0, hC1, hC2, hC_M, hC_hist, c0, hc0,
    hc0_le, hfam_all⟩ := S4.sharpO4_scalar_operators smoothL5Profile1D
  refine ⟨m_op, C0, C1, C2, C_M, C_hist, c0, hm_op, hC0, hC1, hC2, hC_M, hC_hist, hc0, hc0_le, ?_⟩
  intro η C_sub C_mask c_seed d0 R_star δ_obs hη hCsub hCmask hcs hd0 hd0_lt hR hδ_pos hδ_le D k_der
  obtain ⟨L_hi, C_hi, _, hChi, hhi⟩ :=
    fullHigherSubstOp_diff_contraction S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L_q, C_q, _, hCq, hq⟩ :=
    fullQuadSubstOp_diff_contraction S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L_tr, _, htr⟩ :=
    fullQuadSubstOp_raw_affine_trace_zero S4 hm_op hC1 hC2 (half_pos hm_op) le_rfl
  obtain ⟨L_can, _, hcan⟩ := canonical_quad_step_alpha_and_compensation S4 hm_op hC1 hC2
  obtain ⟨L_rates, _, hrates⟩ := sectionFourRates_of_large_L S4 hm_op hC1 hC2 hC_hist
  obtain ⟨C_B, hC_B⟩ : ∃ C_B : ℝ, C_B = max C_hi C_q := ⟨_, rfl⟩
  have hChi_le : C_hi ≤ C_B := hC_B ▸ le_max_left _ _
  have hCq_le : C_q ≤ C_B := hC_B ▸ le_max_right _ _
  -- The sum of all thresholds on `L`.
  obtain ⟨L_all, hL_all⟩ : ∃ N : ℕ, N = L_op + L_hi + L_q + L_tr + L_can + L_rates + ⌈2 * C_B⌉₊ +
      ⌈C_B / η⌉₊ + ⌈1 / η⌉₊ + ⌈1350 * C_hist / m_op ^ 2⌉₊ := ⟨_, rfl⟩
  have hCsub_star : 0 ≤ max C_sub ((L_all : ℝ) / 4) := hCsub.trans (le_max_left _ _)
  obtain ⟨q, hq4, hL_sub_star, hL_mask, hseven⟩ :=
    common_P_and_L_closure_30B M hCsub_star hCmask hcs hd0 hd0_lt hR D k_der
  let L : ℕ := 2 ^ q
  have hL16 : 16 ≤ L := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq4)
  have hL6 : 6 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
  have hL_all_le : L_all ≤ L := by
    have h1 : (L_all : ℝ) / 4 ≤ max C_sub ((L_all : ℝ) / 4) := le_max_right _ _
    have h2 : max C_sub ((L_all : ℝ) / 4) ≤ 1 / 4 * (L : ℝ) := (div_le_iff₀ hL_pos).mp hL_sub_star
    have h3 : (L_all : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast h3
  have h2CB_le : 2 * C_B ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hCBη_le : C_B / η ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hη_le : 1 / η ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  have hhist_L : 1350 * C_hist / m_op ^ 2 ≤ (L : ℝ) := Nat.ceil_le.mp (by omega)
  obtain ⟨fam, hm_eq, hC0_eq, hC1_eq, hC2_eq, hCM_eq, hChist_eq, hc0_eq⟩ :=
    hfam_all L (by omega) ⟨q, rfl⟩
  have hhist_le : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350 := by
    have hsq : 0 < m_op ^ 2 := by positivity
    rw [div_le_iff₀ hsq] at hhist_L
    rw [hm_eq, hChist_eq, div_le_iff₀ (mul_pos hsq hL_pos)]
    linarith
  have hCB_div : C_B / (L : ℝ) ≤ η := by
    rw [div_le_iff₀ hη] at hCBη_le
    rw [div_le_iff₀ hL_pos]
    linarith
  have hinv_le : (L : ℝ)⁻¹ ≤ η := by
    rw [div_le_iff₀ hη] at hη_le
    rw [inv_eq_one_div, div_le_iff₀ hL_pos]
    linarith
  have hL_sub : C_sub / (L : ℝ) ≤ 1 / 4 :=
    (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le).trans hL_sub_star
  have : NeZero L := ⟨by omega⟩
  obtain ⟨hproj_meas, hbwt_eq, _, _⟩ := smoothL5PhysicalKernelForL M hM L hL6 δ_obs hδ_pos hδ_le
  have hB5 : ∀ h : ℕ, SatisfiesAppB5 L m_op C1 C2 (fam.P h) := fun h => by
    rw [← hm_eq, ← hC1_eq, ← hC2_eq]; exact fam.P_satisfiesAppB5 h
  refine ⟨q, hq4, C_B, fam, hm_eq, hC0_eq, hC1_eq, hC2_eq, hCM_eq, hChist_eq, hc0_eq,
    ⟨hChi.trans_le hChi_le, hhist_le, hCB_div, hinv_le, hL_sub, hL_mask, ?_, ?_, ?_, ?_,
      ⟨hproj_meas, hbwt_eq⟩, ?_⟩,
    hrates L (by omega) fam hm_eq hC1_eq hC2_eq hChist_eq⟩
  · intro h n hn3 hn6 O c₁ c₂ A_norm hA hdiff
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    obtain ⟨hc1, hc2, hsub, hbd⟩ :=
      hhi L (by omega) (fam.P h) (hB5 h) n hn3 hn6 O c₁ c₂ A_norm hA hdiff
    refine ⟨hc1, hc2, hsub, hbd.trans (mul_le_mul_of_nonneg_right ?_ hA)⟩
    have hpow : (L : ℝ) ^ ((2 : ℤ) - (n : ℤ)) ≤ (L : ℝ)⁻¹ := by
      rw [← zpow_neg_one]
      exact zpow_le_zpow_right₀ hL_ge1 (by omega)
    refine (mul_le_mul_of_nonneg_left hpow hChi.le).trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hL_pos]
    linarith
  · intro h O c₁ c₂ A2_norm hA hdiff
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    obtain ⟨hc1, hc2, hsub, hbd⟩ := hq L (by omega) (fam.P h) (hB5 h) O c₁ c₂ A2_norm hA hdiff
    refine ⟨hc1, hc2, hsub, hbd.trans (mul_le_mul_of_nonneg_right ?_ hA)⟩
    rw [div_le_iff₀ hL_pos]
    linarith
  · intro h O Q_comp
    have hzero := htr L (by omega) fam h (hB5 h) O
    have hm_save : fam.m_op = m_op := hm_eq
    cases hm_save
    exact hzero Q_comp
  · intro h O Q_comp S2_raw c_kin hkin_lim
    exact hcan L (by omega) fam h hm_eq (hB5 h) O Q_comp S2_raw c_kin hkin_lim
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
        (max C_sub ((L_all : ℝ) / 4) / (L : ℝ) + o₁) * H_j ^ (-(2.05 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) hL_pos.le) le_rfl)
        (Real.rpow_nonneg hHj_pos.le _)
    exact ⟨⟨by linarith, h1b⟩, h2, h3, h4, h5, h6, fun m _ x₀ => by
      refine le_trans ?_ (h7' m x₀)
      refine le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl)
      ext C; simp⟩

/-- The older selector follows from `exists_single_dyadic_L_sectionFour`. -/
theorem exists_single_dyadic_L_of_sectionFour :
    type_of% @exists_single_dyadic_L_full_with_coeff_eq_30B := by
  intro M hM S4 η C_sub C_mask c_seed d0 R_star δ_obs hη hCsub hCmask hcs hd0 hd0_lt hR
    hδ_pos hδ_le D k_der
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsel⟩ :=
    exists_single_dyadic_L_sectionFour M hM S4
  obtain ⟨q, hq4, C_B, fam, _, _, _, _, _, _, _, hold, _⟩ :=
    hsel hη hCsub hCmask hcs hd0 hd0_lt hR hδ_pos hδ_le D k_der
  exact ⟨q, hq4, C_B, fam, hold⟩

end PCMMassGap
