-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteEqRes1And2Bounds29
public import PCMMassGap.Proofs.ConcreteHigherOrderRes29
public import PCMMassGap.Proofs.ConcreteEqRes1Order2Bounds29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29
public import PCMMassGap.Proofs.ConcretePhysicalLattice29
public import PCMMassGap.Proofs.ConcretePhysicalContact29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Final29
public import PCMMassGap.Proofs.ConcretePhysicalEqRes2Columns29

/-!
# Section 2.2 Physical Higher-Order Error & Scale Bounds

Clean, modular error-bound helpers for `ConcretePhysicalAssembly29.lean` (pure standard axioms,
zero `L`-growth across every term at scale exponent `b ≥ 30`):
1. **`jointSmoothPoly_jointDerivRNoise_29`, `jointSmoothPoly_jointDerivRDet_29`,
   `integral_jointDerivRNoise_eq_zero_29`**: polynomial smoothness and zero mean of the
   concrete remainders `R_det` and `R_noise`.
2. **`subcellSiteSup_normPhysMode_le_29`, `bracket_subcell_C1_and_osc_le_29`**: uniform subcell `C¹`, oscillation, sup, and anchor `ℓ²`
   stability for single physical modes and arbitrary nested brackets `B_u F`.
3. **`phys_covclaim_err_le_29`**: full `eq:covclaim` error bound (`≤ C_eps / B²`).
4. **`phys_B34_err_le_29`**: unified `B_3_err` / `B_4_err` bound (`isG_j : Bool`, `≤ 1`).
5. **`phys_B5_le_29`**: full `B_5` bound (`≤ 128 d² v T_ann² + 1`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Smoothness & Zero-Mean Helpers for `jointDerivRDet` and `jointDerivRNoise` -/

private lemma jointDerivRNoise_eq_linearNoiseObs_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    let w : ({x // x ∈ ringSites R L} → M.G) → Fin L × Fin L → Fin (2 * M.dim) → ℝ := fun ω c =>
      let Cc := subcellSqrtMat M C h T ω c
      let Ac := adMatrix M T (u_anc c)
      let Ec := subcellSqrtDeriv M C h T u hu ω c - (Ac * Cc - Cc * Ac)
      let fc : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
      let bfc : Fin (2 * M.dim) → ℝ := (BuF_anc c) ∘ finProdFinEquiv.symm
      Ec.transpose.mulVec fc + Cc.mulVec (-(Ac.mulVec fc) - bfc)
    jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc = linearNoiseObs M R L w ∧
    (∀ c i, RingSmooth M R L (fun ω => w ω c i)) := by
  intro w
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  constructor
  · funext p; unfold jointDerivRNoise linearNoiseObs
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [w]; rw [add_dotProduct]; congr 1
    · simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · have hsym : ∀ i j, subcellSqrtMat M C h T p.1 c i j = subcellSqrtMat M C h T p.1 c j i := fun i j => by
        have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
      simp only [dotProduct, Matrix.mulVec]
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsym i j]; ring
  · intro c i
    have hC_sm : ∀ a b, RingSmooth M R L (fun ω => subcellSqrtMat M C h T ω c a b) :=
      fun a b => ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
    have hEc_sm : ∀ a b, RingSmooth M R L (fun ω =>
        (subcellSqrtDeriv M C h T u hu ω c -
          (adMatrix M T (u_anc c) * subcellSqrtMat M C h T ω c -
           subcellSqrtMat M C h T ω c * adMatrix M T (u_anc c))) a b) := fun a b => by
      simp only [Matrix.sub_apply, Matrix.mul_apply]
      exact ringSmooth_sub M R L (ringSmooth_ringDeriv M u hu (hC_sm a b))
        (ringSmooth_sub M R L
          (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (ringSmooth_const M R L _) (hC_sm k b))
          (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm a k) (ringSmooth_const M R L _)))
    dsimp only [w]; simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact ringSmooth_add M R L
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hEc_sm k i) (ringSmooth_const M R L _))
      (ringSmooth_sum M R L Finset.univ _ fun k _ => ringSmooth_mul M R L (hC_sm i k) (ringSmooth_const M R L _))

/-- `jointDerivRNoise` is always a `JointSmoothPoly`. -/
public lemma jointSmoothPoly_jointDerivRNoise_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    JointSmoothPoly M R L (jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc) := by
  have hlin := jointDerivRNoise_eq_linearNoiseObs_29 M hM hβ hh hR C T hskew horth hexp hsup u hu u_anc F_anc BuF_anc
  rw [hlin.1]; unfold linearNoiseObs
  refine jointSmoothPoly_mul M R L (jointSmoothPoly_const M R L _)
    (jointSmoothPoly_sum M R L Finset.univ _ fun c _ =>
      jointSmoothPoly_sum M R L Finset.univ _ fun i _ =>
        jointSmoothPoly_mul M R L (jointSmoothPoly_of_ringSmooth M R L (hlin.2 c i))
          (jointSmoothPoly_noiseCoord M R L (c, finProdFinEquiv.symm i)))

/-- `jointDerivRNoise` has mean ZERO on `jointCellMeasure M C`. -/
public lemma integral_jointDerivRNoise_eq_zero_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    ∫ p, jointDerivRNoise M (h := h) C T u hu u_anc F_anc BuF_anc p ∂(jointCellMeasure M C) = 0 := by
  have hlin := jointDerivRNoise_eq_linearNoiseObs_29 M hM hβ hh hR C T hskew horth hexp hsup u hu u_anc F_anc BuF_anc
  rw [hlin.1]
  exact integral_linearNoiseObs_eq_zero M hR hL C _ hlin.2

/-- `fun p => jointDerivRDet ... p.1` is automatically `JointSmoothPoly` from
`jointDeriv_jointCurrentOfField_eq_named`! -/
public lemma jointSmoothPoly_jointDerivRDet_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_anc_skew : ∀ c, (u_anc c)ᴴ = -u_anc c)
    (dSu_anc F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    JointSmoothPoly M R L (fun p => jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ p.1) := by
  have hfun : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
      jointDerivRDet M C T u dSu_anc F_anc F₁ F₂ p.1) =
      fun p => jointDeriv M C h T u hu u_anc dSu_anc (jointCurrentOfField M C h T F₁ F₂ F_anc) p -
        (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          dotProduct ((dSu_anc c) ∘ finProdFinEquiv.symm) ((F_anc c) ∘ finProdFinEquiv.symm)) -
        jointCurrentOfField M C h T
          (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 (fun _ _ => 0) p -
        jointDerivRNoise M (h := h) C T u hu u_anc F_anc (fun _ _ => 0) p := by
    funext p
    have heq := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
      u hu hbdry u_anc hu_anc_skew dSu_anc F_anc (fun _ _ => 0) F₁ F₂ p
    linarith only [heq]
  rw [hfun]
  exact jointSmoothPoly_sub M R L
    (jointSmoothPoly_sub M R L
      (jointSmoothPoly_sub M R L
        (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup u hu u_anc dSu_anc
          (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup F₁ F₂ F_anc))
        (jointSmoothPoly_const M R L _))
      (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _))
    (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup u hu u_anc F_anc (fun _ _ => 0))

/-! ### 2. Subcell `C¹`, Oscillation, Sup, & Nested-Bracket Stability Helpers -/

private lemma cutoffChiReal_bounds_01_eb29 (m : ℕ) (z₁ z₂ : ℝ) :
    0 ≤ cutoffChiReal m z₁ z₂ ∧ cutoffChiReal m z₁ z₂ ≤ 1 := by
  unfold cutoffChiReal
  have h1 : 0 ≤ 1 - Real.cos (Real.pi * z₁) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * z₁) ^ (2 * m) ≤ 1 := by
    rw [pow_mul]
    have hsq0 : 0 ≤ Real.cos (Real.pi * z₁) ^ 2 := sq_nonneg _
    have hsq1 : Real.cos (Real.pi * z₁) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    exact ⟨by linarith [pow_le_one₀ hsq0 hsq1 (n := m)], by linarith [pow_nonneg hsq0 m]⟩
  have h2 : 0 ≤ 1 - Real.cos (Real.pi * z₂) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * z₂) ^ (2 * m) ≤ 1 := by
    rw [pow_mul]
    have hsq0 : 0 ≤ Real.cos (Real.pi * z₂) ^ 2 := sq_nonneg _
    have hsq1 : Real.cos (Real.pi * z₂) ^ 2 ≤ 1 := Real.cos_sq_le_one _
    exact ⟨by linarith [pow_le_one₀ hsq0 hsq1 (n := m)], by linarith [pow_nonneg hsq0 m]⟩
  have hmul0 : 0 ≤ (1 - Real.cos (Real.pi * z₁) ^ (2 * m)) * (1 - Real.cos (Real.pi * z₂) ^ (2 * m)) :=
    mul_nonneg h1.1 h2.1
  have hmul1 : (1 - Real.cos (Real.pi * z₁) ^ (2 * m)) * (1 - Real.cos (Real.pi * z₂) ^ (2 * m)) ≤ 1 :=
    (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (one_mul 1)
  exact ⟨sq_nonneg _, pow_le_one₀ hmul0 hmul1 (n := 2)⟩

/-- Exact frequency-weighted `subcellSiteSup` bound for any normalized physical mode `u`:
`subcellSiteSup R L c u ≤ 2 * (orderedModeFreq j)⁻¹ * C_col`! -/
public lemma subcellSiteSup_normPhysMode_le_29
    {M : PCMGroupRep} {R L m : ℕ} {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut)
    (isG : Bool) (j : OrderedModeIdx M M_cut K_cut)
    (col_j : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {C_col : ℝ} (hCcol : 0 ≤ C_col) (hcol_bd : frobNormSq col_j ≤ C_col ^ 2)
    (c : Fin L × Fin L) :
    let S : ℕ := R * L
    let u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x =>
      ((normPhysModeScalar m isG j ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_j
    subcellSiteSup R L c u ≤ 2 * (orderedModeFreq j)⁻¹ * C_col := by
  intro S u
  have hp_pos : 0 < orderedModeFreq j :=
    lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le j.2.2.2).1)
  have hcol_rt : Real.sqrt (frobNormSq col_j) ≤ C_col :=
    (Real.sqrt_le_sqrt hcol_bd).trans_eq (Real.sqrt_sq hCcol)
  have hrt2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq (by norm_num)
  unfold subcellSiteSup finsetSupNonneg
  split_ifs with hne
  · refine max_le (by positivity) (Finset.sup'_le hne _ fun q _ => ?_)
    dsimp only [u]; unfold normPhysModeScalar
    have hsc : ∀ (r : ℝ), Real.sqrt (frobNormSq (((r : ℝ) : ℂ) • col_j)) = |r| * Real.sqrt (frobNormSq col_j) := fun r => by
      have hsq : frobNormSq (((r : ℝ) : ℂ) • col_j) = r ^ 2 * frobNormSq col_j := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    rw [hsc, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hnp : norm2Pi j.2.2.1 = orderedModeFreq j := (freq2PiNorm_eq_norm2Pi j.2.2.1).symm
    rw [hnp, abs_inv, abs_of_pos hp_pos]
    have hχ : |cutoffChiReal m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ))
        (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))| ≤ 1 := by
      have h01 := cutoffChiReal_bounds_01_eb29 m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ))
        (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))
      rw [abs_of_nonneg h01.1]; exact h01.2
    have hφ : |if isG then modePhaseG j.2.1
          (2 * Real.pi * ((j.2.2.1.1 : ℝ) * (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) +
            (j.2.2.1.2 : ℝ) * (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))))
        else modePhaseF j.2.1
          (2 * Real.pi * ((j.2.2.1.1 : ℝ) * (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) +
            (j.2.2.1.2 : ℝ) * (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))))| ≤ 1 := by
      cases isG <;> cases j.2.1 <;> simp [modePhaseF, modePhaseG, Real.abs_cos_le_one, Real.abs_sin_le_one]
    have h1 : Real.sqrt 2 * (orderedModeFreq j)⁻¹ *
        |cutoffChiReal m (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ))
          (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))| *
        |if isG then modePhaseG j.2.1
            (2 * Real.pi * ((j.2.2.1.1 : ℝ) * (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) +
              (j.2.2.1.2 : ℝ) * (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))))
          else modePhaseF j.2.1
            (2 * Real.pi * ((j.2.2.1.1 : ℝ) * (((subcellShiftSite R c q).1 : ℝ) / (S : ℝ)) +
              (j.2.2.1.2 : ℝ) * (((subcellShiftSite R c q).2 : ℝ) / (S : ℝ))))| ≤ 2 * (orderedModeFreq j)⁻¹ := by
      calc _ ≤ (2 * (orderedModeFreq j)⁻¹) * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hrt2 (by positivity)) hχ (abs_nonneg _) (by positivity))
              hφ (abs_nonneg _) (by positivity)
        _ = 2 * (orderedModeFreq j)⁻¹ := by ring
    exact mul_le_mul h1 hcol_rt (Real.sqrt_nonneg _) (by positivity)
  · positivity

/-- Subadditivity of `staggeredCellC1Norm` for sums of staggered edge fields. -/
private lemma staggeredCellC1Norm_add_le_29 {N : ℕ} (R : ℕ)
    (A₁ A₂ B₁ B₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    staggeredCellC1Norm R (fun q => A₁ q + B₁ q) (fun q => A₂ q + B₂ q) ≤
      staggeredCellC1Norm R A₁ A₂ + staggeredCellC1Norm R B₁ B₂ := by
  have htri : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq (X + Y)) ≤ Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y) := fun X Y => by
    have hcs := (le_abs_self _).trans (abs_frobInner_le_sqrt_mul X Y)
    have hexp : frobNormSq (X + Y) = frobNormSq X + frobNormSq Y + 2 * frobInner X Y := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
      have hsym : ((Yᴴ * X).trace).re = ((Xᴴ * Y).trace).re := by
        have hct := Matrix.trace_conjTranspose (Xᴴ * Y)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def] using congrArg Complex.re hct
      linarith
    have hle : frobNormSq (X + Y) ≤ (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hsup_add : ∀ (s : Finset LatticeSite) (f g : LatticeSite → ℝ),
      (∀ p ∈ s, 0 ≤ f p) → (∀ p ∈ s, 0 ≤ g p) →
      finsetSupNonneg s (fun p => f p + g p) ≤ finsetSupNonneg s f + finsetSupNonneg s g := by
    intro s f g _ _
    unfold finsetSupNonneg
    split_ifs with hs
    · refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) (Finset.sup'_le hs _ fun p hp => ?_)
      exact add_le_add ((Finset.le_sup' f hp).trans (le_max_right _ _))
        ((Finset.le_sup' g hp).trans (le_max_right _ _))
    · simp
  have hsup_mono : ∀ (s : Finset LatticeSite) (f g : LatticeSite → ℝ),
      (∀ p ∈ s, f p ≤ g p) → finsetSupNonneg s f ≤ finsetSupNonneg s g := by
    intro s f g hfg
    unfold finsetSupNonneg; split_ifs with hs
    · exact max_le (le_max_left _ _) (Finset.sup'_le hs _ fun p hp => (hfg p hp).trans ((Finset.le_sup' g hp).trans (le_max_right _ _)))
    · exact le_rfl
  have h1 : finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (A₁ p + B₁ p))) ≤
      finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (A₁ p))) +
      finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (B₁ p))) :=
    (hsup_mono _ _ _ fun p _ => htri _ _).trans (hsup_add _ _ _ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
  have h2 : finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (A₂ p + B₂ p))) ≤
      finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (A₂ p))) +
      finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (B₂ p))) :=
    (hsup_mono _ _ _ fun p _ => htri _ _).trans (hsup_add _ _ _ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
  have hdiff : ∀ (s : Finset LatticeSite) (F G : LatticeSite → Matrix (Fin N) (Fin N) ℂ) (δ : LatticeSite),
      finsetSupNonneg s (fun p => Real.sqrt (frobNormSq ((F (p.1 + δ.1, p.2 + δ.2) + G (p.1 + δ.1, p.2 + δ.2)) - (F p + G p)))) ≤
      finsetSupNonneg s (fun p => Real.sqrt (frobNormSq (F (p.1 + δ.1, p.2 + δ.2) - F p))) +
      finsetSupNonneg s (fun p => Real.sqrt (frobNormSq (G (p.1 + δ.1, p.2 + δ.2) - G p))) := fun s F G δ =>
    (hsup_mono _ _ _ fun p _ => by
      have : (F (p.1 + δ.1, p.2 + δ.2) + G (p.1 + δ.1, p.2 + δ.2)) - (F p + G p) =
          (F (p.1 + δ.1, p.2 + δ.2) - F p) + (G (p.1 + δ.1, p.2 + δ.2) - G p) := by abel
      rw [this]; exact htri _ _).trans
      (hsup_add _ _ _ (fun _ _ => Real.sqrt_nonneg _) (fun _ _ => Real.sqrt_nonneg _))
  have h3 := hdiff (validGridNeighbors (cellHorizEdges R) (1, 0)) A₁ B₁ (1, 0)
  have h4 := hdiff (validGridNeighbors (cellHorizEdges R) (0, 1)) A₁ B₁ (0, 1)
  have h5 := hdiff (validGridNeighbors (cellVertEdges R) (1, 0)) A₂ B₂ (1, 0)
  have h6 := hdiff (validGridNeighbors (cellVertEdges R) (0, 1)) A₂ B₂ (0, 1)
  simp only [add_zero] at h3 h4 h5 h6
  unfold staggeredCellC1Norm
  have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
  nlinarith only [h1, h2, h3, h4, h5, h6, hRnn]

/-- Subcell oscillation of `u - u(R c + (0,0))` is at most `2 * L⁻¹ * staggeredCellC1Norm R dSu_c`! -/
private lemma subcellSiteSup_sub_corner_le_29 {N : ℕ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (c : Fin L × Fin L) (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    subcellSiteSup R L c (fun x => u x - u (subcellShiftSite R c (0, 0))) ≤
      2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hS_pos : (0 : ℝ) < ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  set G1 := finsetSupNonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).1 (subcellShiftSite R c q))))
  set G2 := finsetSupNonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).2 (subcellShiftSite R c q))))
  have hG1_nn : 0 ≤ G1 := finsetSupNonneg_nonneg _ _
  have hG2_nn : 0 ≤ G2 := finsetSupNonneg_nonneg _ _
  have hG_le : G1 + G2 ≤ staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) := by
    unfold staggeredCellC1Norm
    have hnn3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).1 (subcellShiftSite R c (p.1 + 1, p.2)) -
        (discreteGradField (R * L) u).1 (subcellShiftSite R c p))))
    have hnn4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).1 (subcellShiftSite R c (p.1, p.2 + 1)) -
        (discreteGradField (R * L) u).1 (subcellShiftSite R c p))))
    have hnn5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).2 (subcellShiftSite R c (p.1 + 1, p.2)) -
        (discreteGradField (R * L) u).2 (subcellShiftSite R c p))))
    have hnn6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).2 (subcellShiftSite R c (p.1, p.2 + 1)) -
        (discreteGradField (R * L) u).2 (subcellShiftSite R c p))))
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith only [hnn3, hnn4, hnn5, hnn6, hRnn]
  have htri : ∀ X Y : Matrix (Fin N) (Fin N) ℂ,
      Real.sqrt (frobNormSq (X + Y)) ≤ Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y) := fun X Y => by
    have hcs := (le_abs_self _).trans (abs_frobInner_le_sqrt_mul X Y)
    have hexp : frobNormSq (X + Y) = frobNormSq X + frobNormSq Y + 2 * frobInner X Y := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
      have hsym : ((Yᴴ * X).trace).re = ((Xᴴ * Y).trace).re := by
        have hct := Matrix.trace_conjTranspose (Xᴴ * Y)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def] using congrArg Complex.re hct
      linarith
    have hle : frobNormSq (X + Y) ≤ (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hstep_h : ∀ (a b : ℕ), a < R → b ≤ R →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a + 1 : ℕ), (b : ℤ))) - u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) ≤
        ((R * L : ℕ) : ℝ)⁻¹ * G1 := fun a b ha hb => by
    have hmem : ((a : ℤ), (b : ℤ)) ∈ cellHorizEdges R :=
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hle := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).1 (subcellShiftSite R c q)))) hmem
    have hshift : subcellShiftSite R c ((a + 1 : ℕ), (b : ℤ)) =
        ((subcellShiftSite R c ((a : ℤ), (b : ℤ))).1 + 1, (subcellShiftSite R c ((a : ℤ), (b : ℤ))).2) := by
      unfold subcellShiftSite; ext <;> push_cast <;> ring
    have hsc : Real.sqrt (frobNormSq ((discreteGradField (R * L) u).1 (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) =
        ((R * L : ℕ) : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a + 1 : ℕ), (b : ℤ))) -
          u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) := by
      unfold discreteGradField; dsimp only; rw [← hshift]
      have hsq : frobNormSq ((((R * L : ℕ) : ℝ) : ℂ) • (u (subcellShiftSite R c ((a + 1 : ℕ), (b : ℤ))) -
          u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) =
          (((R * L : ℕ) : ℝ) ^ 2) * frobNormSq (u (subcellShiftSite R c ((a + 1 : ℕ), (b : ℤ))) -
            u (subcellShiftSite R c ((a : ℤ), (b : ℤ)))) := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS_pos.le]
    rw [hsc] at hle
    exact (le_inv_mul_iff₀ hS_pos).mpr hle
  have hstep_v : ∀ (a b : ℕ), a ≤ R → b < R →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a : ℤ), (b + 1 : ℕ))) - u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) ≤
        ((R * L : ℕ) : ℝ)⁻¹ * G2 := fun a b ha hb => by
    have hmem : ((a : ℤ), (b : ℤ)) ∈ cellVertEdges R :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have hle := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq ((discreteGradField (R * L) u).2 (subcellShiftSite R c q)))) hmem
    have hshift : subcellShiftSite R c ((a : ℤ), (b + 1 : ℕ)) =
        ((subcellShiftSite R c ((a : ℤ), (b : ℤ))).1, (subcellShiftSite R c ((a : ℤ), (b : ℤ))).2 + 1) := by
      unfold subcellShiftSite; ext <;> push_cast <;> ring
    have hsc : Real.sqrt (frobNormSq ((discreteGradField (R * L) u).2 (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) =
        ((R * L : ℕ) : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a : ℤ), (b + 1 : ℕ))) -
          u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) := by
      unfold discreteGradField; dsimp only; rw [← hshift]
      have hsq : frobNormSq ((((R * L : ℕ) : ℝ) : ℂ) • (u (subcellShiftSite R c ((a : ℤ), (b + 1 : ℕ))) -
          u (subcellShiftSite R c ((a : ℤ), (b : ℤ))))) =
          (((R * L : ℕ) : ℝ) ^ 2) * frobNormSq (u (subcellShiftSite R c ((a : ℤ), (b + 1 : ℕ))) -
            u (subcellShiftSite R c ((a : ℤ), (b : ℤ)))) := by
        unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
          Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
          ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hS_pos.le]
    rw [hsc] at hle
    exact (le_inv_mul_iff₀ hS_pos).mpr hle
  have hind_h : ∀ a : ℕ, a ≤ R →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a : ℤ), 0)) - u (subcellShiftSite R c (0, 0)))) ≤
        (a : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G1) := by
    intro a ha; induction a with
    | zero => simp [frobNormSq, frobInner]
    | succ k ih =>
      have hk : k < R := by omega
      have hsplit : u (subcellShiftSite R c (((k + 1 : ℕ) : ℤ), 0)) - u (subcellShiftSite R c (0, 0)) =
          (u (subcellShiftSite R c (((k + 1 : ℕ) : ℤ), 0)) - u (subcellShiftSite R c ((k : ℤ), 0))) +
          (u (subcellShiftSite R c ((k : ℤ), 0)) - u (subcellShiftSite R c (0, 0))) := by abel
      rw [hsplit]
      calc Real.sqrt (frobNormSq _)
          ≤ Real.sqrt (frobNormSq _) + Real.sqrt (frobNormSq _) := htri _ _
        _ ≤ ((R * L : ℕ) : ℝ)⁻¹ * G1 + (k : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G1) :=
            add_le_add (hstep_h k 0 hk (Nat.zero_le R)) (ih hk.le)
        _ = ((k + 1 : ℕ) : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G1) := by push_cast; ring
  have hind_v : ∀ a b : ℕ, a ≤ R → b ≤ R →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c ((a : ℤ), (b : ℤ))) - u (subcellShiftSite R c ((a : ℤ), 0)))) ≤
        (b : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G2) := by
    intro a b ha hb; induction b with
    | zero => simp [frobNormSq, frobInner]
    | succ k ih =>
      have hk : k < R := by omega
      have hsplit : u (subcellShiftSite R c ((a : ℤ), ((k + 1 : ℕ) : ℤ))) - u (subcellShiftSite R c ((a : ℤ), 0)) =
          (u (subcellShiftSite R c ((a : ℤ), ((k + 1 : ℕ) : ℤ))) - u (subcellShiftSite R c ((a : ℤ), (k : ℤ)))) +
          (u (subcellShiftSite R c ((a : ℤ), (k : ℤ))) - u (subcellShiftSite R c ((a : ℤ), 0))) := by abel
      rw [hsplit]
      calc Real.sqrt (frobNormSq _)
          ≤ Real.sqrt (frobNormSq _) + Real.sqrt (frobNormSq _) := htri _ _
        _ ≤ ((R * L : ℕ) : ℝ)⁻¹ * G2 + (k : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G2) :=
            add_le_add (hstep_v a k ha hk) (ih hk.le)
        _ = ((k + 1 : ℕ) : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G2) := by push_cast; ring
  have hC1_nn : 0 ≤ staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) := staggeredCellC1Norm_nonneg R _ _
  unfold subcellSiteSup finsetSupNonneg
  split_ifs with hne
  · refine max_le (mul_nonneg (by positivity) hC1_nn) (Finset.sup'_le hne _ fun q hq => ?_)
    rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
    rcases Finset.mem_Icc.mp hq1 with ⟨hq1_lo, hq1_hi⟩
    rcases Finset.mem_Icc.mp hq2 with ⟨hq2_lo, hq2_hi⟩
    set a : ℕ := q.1.toNat
    set b : ℕ := q.2.toNat
    have ha_eq : (a : ℤ) = q.1 := Int.toNat_of_nonneg hq1_lo
    have hb_eq : (b : ℤ) = q.2 := Int.toNat_of_nonneg hq2_lo
    have haR : a ≤ R := by omega
    have hbR : b ≤ R := by omega
    have hq_eq : q = ((a : ℤ), (b : ℤ)) := Prod.ext ha_eq.symm hb_eq.symm
    rw [hq_eq]
    have hsplit : u (subcellShiftSite R c ((a : ℤ), (b : ℤ))) - u (subcellShiftSite R c (0, 0)) =
        (u (subcellShiftSite R c ((a : ℤ), (b : ℤ))) - u (subcellShiftSite R c ((a : ℤ), 0))) +
        (u (subcellShiftSite R c ((a : ℤ), 0)) - u (subcellShiftSite R c (0, 0))) := by abel
    dsimp only; rw [hsplit]
    calc Real.sqrt (frobNormSq _)
        ≤ (b : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G2) + (a : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G1) :=
          (htri _ _).trans (add_le_add (hind_v a b haR hbR) (hind_h a haR))
      _ ≤ (R : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G2) + (R : ℝ) * (((R * L : ℕ) : ℝ)⁻¹ * G1) :=
          add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hbR) (by positivity))
            (mul_le_mul_of_nonneg_right (by exact_mod_cast haR) (by positivity))
      _ = (L : ℝ)⁻¹ * (G1 + G2) := by push_cast; field_simp [hR_pos.ne', hL_pos.ne']; ring
      _ ≤ 2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R _ _ := by
          have h1 := mul_le_mul_of_nonneg_left hG_le (by positivity : 0 ≤ (L : ℝ)⁻¹)
          nlinarith only [h1, hC1_nn, inv_nonneg.mpr hL_pos.le]
  · exact mul_nonneg (by positivity) hC1_nn

/-- Unified subcell `C¹` and oscillation stability for ANY endpoint-averaged bracket `B_u F`
with exact corner anchor `BuF_anc c = cornerBracketCoords M T (F_anc c) (u(R c + (0,0)))`! -/
public lemma bracket_subcell_C1_and_osc_le_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (_hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_span : u (subcellShiftSite R c (0, 0)) ∈ Submodule.span ℝ (Set.range T))
    (F_anc : Fin 2 × Fin M.dim → ℝ)
    {U0 U1 F0 Fosc : ℝ} (hU0 : 0 ≤ U0) (_hU1 : 0 ≤ U1) (hF0 : 0 ≤ F0) (hFosc : 0 ≤ Fosc)
    (hsu : subcellSiteSup R L c u ≤ U0)
    (hdu : (L : ℝ)⁻¹ * staggeredCellC1Norm R
      (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
      (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) ≤ U1)
    (hF : staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) ≤ F0)
    (hFo : staggeredCellC1Norm R
      (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T F_anc).1)
      (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T F_anc).2) ≤ Fosc) :
    let u0 := u (subcellShiftSite R c (0, 0))
    let BuF_anc := cornerBracketCoords M T F_anc u0
    staggeredCellC1Norm R
      (fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q))
      (fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)) ≤ 4 * F0 * (U0 + U1) ∧
    staggeredCellC1Norm R
      (fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q) - (linCombPair T BuF_anc).1)
      (fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q) - (linCombPair T BuF_anc).2) ≤
      12 * F0 * U1 + 4 * Fosc * U0 ∧
    dotProduct (BuF_anc ∘ finProdFinEquiv.symm) (BuF_anc ∘ finProdFinEquiv.symm) ≤
      4 * U0 ^ 2 * dotProduct (F_anc ∘ finProdFinEquiv.symm) (F_anc ∘ finProdFinEquiv.symm) := by
  intro u0 BuF_anc
  have hlc_in : (linCombPair T F_anc).1 ∈ Submodule.span ℝ (Set.range T) ∧
      (linCombPair T F_anc).2 ∈ Submodule.span ℝ (Set.range T) := by
    unfold linCombPair; dsimp only
    exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (F_anc (0, b)) (Submodule.subset_span (Set.mem_range_self b)),
      Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (F_anc (1, b)) (Submodule.subset_span (Set.mem_range_self b))⟩
  have hBu_lc : (linCombPair T BuF_anc).1 = matAd (linCombPair T F_anc).1 u0 ∧
      (linCombPair T BuF_anc).2 = matAd (linCombPair T F_anc).2 u0 := by
    unfold linCombPair BuF_anc cornerBracketCoords
    constructor
    · simp only [↓reduceIte]; exact (eq_sum_frobInner_of_mem_span M T horth (matAd_mem_span_of_closed T hclosed hlc_in.1 hu_span)).symm
    · simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      exact (eq_sum_frobInner_of_mem_span M T horth (matAd_mem_span_of_closed T hclosed hlc_in.2 hu_span)).symm
  have hu0_le : Real.sqrt (frobNormSq u0) ≤ U0 := by
    have h0mem : (0, 0) ∈ cellSites R :=
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩, Finset.mem_Icc.mpr ⟨le_rfl, Nat.cast_nonneg R⟩⟩
    exact (le_subcellSiteSup (u := u) h0mem).trans hsu
  refine ⟨?_, ?_, ?_⟩
  · have h1 := staggeredCellC1Norm_endpointAvgBracket_le hR hL c u F₁ F₂
    have h2 : staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) *
        (subcellSiteSup R L c u + (L : ℝ)⁻¹ * staggeredCellC1Norm R
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) ≤ F0 * (U0 + U1) :=
      mul_le_mul hF (add_le_add hsu hdu)
        (add_nonneg (subcellSiteSup_nonneg R L c u) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) hF0
    linarith only [h1, h2]
  · -- Split `B_u F - [F_anc, u0] = B_{u - u0} F + B_{u0} (F - F_anc)`!
    have hsplit1 : (fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q) - (linCombPair T BuF_anc).1) =
        fun q => (endpointAvgBracketField (fun x => u x - u0) F₁ F₂).1 (subcellShiftSite R c q) +
          (endpointAvgBracketField (fun _ => u0) (fun x => F₁ x - (linCombPair T F_anc).1)
            (fun x => F₂ x - (linCombPair T F_anc).2)).1 (subcellShiftSite R c q) := by
      funext q; rw [hBu_lc.1]; unfold endpointAvgBracketField matAd; dsimp only
      have h2 : ((1 / 2 : ℝ) : ℂ) • (u0 + u0) = u0 := by rw [← two_smul ℂ u0, smul_smul]; norm_num
      have hsub : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          ((1 / 2 : ℝ) : ℂ) • ((X - u0) + (Y - u0)) = ((1 / 2 : ℝ) : ℂ) • (X + Y) - u0 := fun X Y => by
        rw [show (X - u0) + (Y - u0) = (X + Y) - (u0 + u0) by abel, smul_sub, h2]
      rw [h2, hsub]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    have hsplit2 : (fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q) - (linCombPair T BuF_anc).2) =
        fun q => (endpointAvgBracketField (fun x => u x - u0) F₁ F₂).2 (subcellShiftSite R c q) +
          (endpointAvgBracketField (fun _ => u0) (fun x => F₁ x - (linCombPair T F_anc).1)
            (fun x => F₂ x - (linCombPair T F_anc).2)).2 (subcellShiftSite R c q) := by
      funext q; rw [hBu_lc.2]; unfold endpointAvgBracketField matAd; dsimp only
      have h2 : ((1 / 2 : ℝ) : ℂ) • (u0 + u0) = u0 := by rw [← two_smul ℂ u0, smul_smul]; norm_num
      have hsub : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          ((1 / 2 : ℝ) : ℂ) • ((X - u0) + (Y - u0)) = ((1 / 2 : ℝ) : ℂ) • (X + Y) - u0 := fun X Y => by
        rw [show (X - u0) + (Y - u0) = (X + Y) - (u0 + u0) by abel, smul_sub, h2]
      rw [h2, hsub]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit1, hsplit2]
    refine (staggeredCellC1Norm_add_le_29 R _ _ _ _).trans ?_
    have hA := staggeredCellC1Norm_endpointAvgBracket_le hR hL c (fun x => u x - u0) F₁ F₂
    have hB := staggeredCellC1Norm_endpointAvgBracket_le hR hL c (fun _ => u0)
      (fun x => F₁ x - (linCombPair T F_anc).1) (fun x => F₂ x - (linCombPair T F_anc).2)
    have hd_sub : discreteGradField (R * L) (fun x => u x - u0) = discreteGradField (R * L) u := by
      unfold discreteGradField; ext x <;> simp [sub_sub_sub_cancel_right]
    have hd_const : discreteGradField (R * L) (fun _ => u0) = (fun _ => 0, fun _ => 0) := by
      unfold discreteGradField; ext x <;> simp
    have hC1_zero : staggeredCellC1Norm R (fun _ => (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ))
        (fun _ => (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by
      have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by simp [frobNormSq, frobInner]
      have hsup0 : ∀ s : Finset LatticeSite, finsetSupNonneg s (fun _ => (0 : ℝ)) = 0 := fun s => by
        unfold finsetSupNonneg; split_ifs with h
        · rw [Finset.sup'_const, max_self]
        · rfl
      unfold staggeredCellC1Norm; simp_rw [sub_self, h0, hsup0]; ring
    have hsup_const : subcellSiteSup R L c (fun _ => u0) ≤ U0 := by
      unfold subcellSiteSup finsetSupNonneg; split_ifs with h
      · exact max_le hU0 (Finset.sup'_le h _ fun _ _ => hu0_le)
      · exact hU0
    dsimp only at hA hB; rw [hd_sub] at hA; rw [hd_const] at hB; dsimp only at hB; rw [hC1_zero, mul_zero, add_zero] at hB
    have hosc_u : subcellSiteSup R L c (fun x => u x - u0) ≤ 2 * U1 :=
      (subcellSiteSup_sub_corner_le_29 hR hL c u).trans (by
        have : 2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) =
          2 * ((L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) := by ring
        linarith only [this, hdu])
    have hA' : staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField (fun x => u x - u0) F₁ F₂).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField (fun x => u x - u0) F₁ F₂).2 (subcellShiftSite R c q)) ≤ 12 * F0 * U1 := by
      have h1 : staggeredCellC1Norm R (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q)) *
          (subcellSiteSup R L c (fun x => u x - u0) + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))) ≤ F0 * (2 * U1 + U1) :=
        mul_le_mul hF (add_le_add hosc_u hdu)
          (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) hF0
      linarith only [hA, h1]
    have hB' : staggeredCellC1Norm R
        (fun q => (endpointAvgBracketField (fun _ => u0) (fun x => F₁ x - (linCombPair T F_anc).1)
          (fun x => F₂ x - (linCombPair T F_anc).2)).1 (subcellShiftSite R c q))
        (fun q => (endpointAvgBracketField (fun _ => u0) (fun x => F₁ x - (linCombPair T F_anc).1)
          (fun x => F₂ x - (linCombPair T F_anc).2)).2 (subcellShiftSite R c q)) ≤ 4 * Fosc * U0 := by
      have h1 : staggeredCellC1Norm R
          (fun q => F₁ (subcellShiftSite R c q) - (linCombPair T F_anc).1)
          (fun q => F₂ (subcellShiftSite R c q) - (linCombPair T F_anc).2) *
          subcellSiteSup R L c (fun _ => u0) ≤ Fosc * U0 :=
        mul_le_mul hFo hsup_const (subcellSiteSup_nonneg _ _ _ _) hFosc
      linarith only [hB, h1]
    linarith only [hA', hB']
  · -- `dotProduct BuF_anc BuF_anc = ‖[F_anc.1, u0]‖² + ‖[F_anc.2, u0]‖² ≤ 4 U0² (‖F_anc.1‖² + ‖F_anc.2‖²)`!
    have hdot_eq : ∀ a : Fin 2 × Fin M.dim → ℝ,
        dotProduct (a ∘ finProdFinEquiv.symm) (a ∘ finProdFinEquiv.symm) =
          frobNormSq (linCombPair T a).1 + frobNormSq (linCombPair T a).2 := fun a => by
      rw [linCombPair_frobNormSq T horth]; unfold dotProduct
      rw [← Equiv.sum_comp finProdFinEquiv]; refine Finset.sum_congr rfl fun i _ => by simp [sq]
    rw [hdot_eq BuF_anc, hdot_eq F_anc, hBu_lc.1, hBu_lc.2]
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_frobNormSq_matAd_le (linCombPair T F_anc).1 u0) 2
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sqrt_frobNormSq_matAd_le (linCombPair T F_anc).2 u0) 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _), mul_pow, mul_pow, Real.sq_sqrt (frobNormSq_nonneg _),
      Real.sq_sqrt (frobNormSq_nonneg _)] at h1 h2
    have hu0_sq : frobNormSq u0 ≤ U0 ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu0_le 2
      rwa [Real.sq_sqrt (frobNormSq_nonneg _)] at this
    have hf1_nn : 0 ≤ frobNormSq (linCombPair T F_anc).1 := frobNormSq_nonneg _
    have hf2_nn : 0 ≤ frobNormSq (linCombPair T F_anc).2 := frobNormSq_nonneg _
    nlinarith only [h1, h2, hu0_sq, hf1_nn, hf2_nn]

/-! ### 3. Common Frequency-Sum Helpers on `OrderedModeIdx` -/

/-- Exact sum of `(orderedModeFreq i)⁻²` over all `i : OrderedModeIdx M M_cut K_cut`:
equals `(M.dim : ℝ) * annulus2PiT M_cut K_cut`! -/
public lemma sum_orderedModeFreq_inv_sq_eq_29 (M : PCMGroupRep) (M_cut K_cut : ℝ) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ((orderedModeFreq i) ^ 2)⁻¹) =
      (M.dim : ℝ) * annulus2PiT M_cut K_cut := by
  have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
    unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
  have hhalf := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut) (fun k => (freq2PiNormSq k)⁻¹) heven
  have hsq : ∀ k : ℤ × ℤ, (freq2PiNorm k) ^ 2 = freq2PiNormSq k := fun k =>
    Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
  unfold OrderedModeIdx orderedModeFreq
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)]
  unfold annulus2PiT; push_cast; rw [hhalf]

/-- Sum of `(orderedModeFreq i)⁻¹` over `OrderedModeIdx M M_cut K_cut` is at most `6 * M.dim * K_cut`! -/
public lemma sum_orderedModeFreq_inv_le_29 (M : PCMGroupRep) {M_cut K_cut : ℝ}
    (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut) :
    (∑ i : OrderedModeIdx M M_cut K_cut, (orderedModeFreq i)⁻¹) ≤
      6 * (M.dim : ℝ) * K_cut := by
  unfold OrderedModeIdx orderedModeFreq
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Finset.sum_coe_sort (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNorm k)⁻¹)]
  push_cast
  have h1 := mul_le_mul_of_nonneg_left (halfAnnulus_inv_sum_le hM_pos hK) (by positivity : 0 ≤ 2 * (M.dim : ℝ))
  linarith only [h1]

/-! ### 4. Physical `eq:covclaim` Error Bound (`v1.tex:570–595`) -/

private lemma phys_covclaim_int_decomp_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ} (i : OrderedModeIdx M M_cut K_cut) :
    let S : ℕ := R * L
    let v : ℝ := h + 1
    let A_coords : Fin 2 × Fin M.dim → ℝ := fun j => frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
    let J_A := jointCurrentOfField M C h T (fun _ => A₁) (fun _ => A₂) (fun _ => A_coords)
    let f_i := physModeF M T S m i
    let g_i := physModeG M T A₁ A₂ S m i
    let hf_i : ∀ x, IsInLieAlg M (f_i x) := fun _ =>
      isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
    let hg_i : ∀ x, IsInLieAlg M (g_i x) := fun _ =>
      isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
        (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span ⟨i.1, rfl⟩)))
    let dSf := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
    let dSg := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
    let BF := endpointAvgBracketField f_i (fun _ => A₁) (fun _ => A₂)
    let B2F := endpointAvgBracketField g_i BF.1 BF.2
    let BuA : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c => cornerBracketCoords M T A_coords (f_i (subcellShiftSite R c (0, 0)))
    let B2A : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun c => cornerBracketCoords M T (BuA c) (g_i (subcellShiftSite R c (0, 0)))
    (∫ p, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf J_A) p
      ∂(jointCellMeasure M C)) =
    v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct ((dSg c) ∘ finProdFinEquiv.symm) ((BuA c) ∘ finProdFinEquiv.symm)) +
      (∫ p, jointCurrentOfField M C h T B2F.1 B2F.2 B2A p ∂(jointCellMeasure M C)) +
      (∫ p, jointDerivRDet M C T g_i dSg BuA BF.1 BF.2 p.1 ∂(jointCellMeasure M C)) +
      (∫ p, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
        (fun q => jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1) p ∂(jointCellMeasure M C)) +
      (∫ p, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
        (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA) p
        ∂(jointCellMeasure M C)) := by
  intro S v A_coords J_A f_i g_i hf_i hg_i dSf dSg BF B2F BuA B2A
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hf_bdry : ∀ x ∈ cellBoundary S, f_i x = 0 := fun x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ x ∈ cellBoundary S, g_i x = 0 := fun x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  let dir_g : ConcreteRotDir M R L :=
    ⟨g_i, hg_i, hg_bdry, fun c => g_i (subcellShiftSite R c (0, 0)), fun c => (hg_i _).1, dSg⟩
  let alg1 := concreteScoreDerivAlgebra M hM hβ hh hR hL C T hskew horth hexp hsup (Dir := Unit) (fun _ => dir_g)
  let c_f : ℝ := (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
    dotProduct ((dSf c) ∘ finProdFinEquiv.symm) (A_coords ∘ finProdFinEquiv.symm))
  let c_cov : ℝ := v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
    dotProduct ((dSg c) ∘ finProdFinEquiv.symm) ((BuA c) ∘ finProdFinEquiv.symm))
  have hD1 : jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf J_A =
      fun p => (c_f + jointCurrentOfField M C h T BF.1 BF.2 BuA p) +
        (jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) p.1 +
         jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA p) := by
    funext p
    have heq := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
      f_i hf_i hf_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1)
      dSf (fun _ => A_coords) BuA (fun _ => A₁) (fun _ => A₂) p
    linarith only [heq]
  have hsm_c : alg1.Smooth (fun _ => c_f) := alg1.smooth_const _
  have hsm_J : alg1.Smooth (jointCurrentOfField M C h T BF.1 BF.2 BuA) :=
    jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup BF.1 BF.2 BuA
  have hsm_rd : alg1.Smooth (fun q => jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1) :=
    jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      f_i hf_i hf_bdry (fun c => f_i (subcellShiftSite R c (0, 0))) (fun c => (hf_i _).1) dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂)
  have hsm_rn : alg1.Smooth (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA) :=
    jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
      f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA
  have hD2_pt : ∀ p,
      jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
        (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf J_A) p =
      ((((c_cov + jointCurrentOfField M C h T B2F.1 B2F.2 B2A p) + jointDerivRDet M C T g_i dSg BuA BF.1 BF.2 p.1) +
        jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuA B2A p) +
        alg1.D () (fun q => jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1) p) +
        alg1.D () (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA) p := fun p => by
    rw [hD1]
    have h1 := alg1.D_add () (alg1.smooth_add hsm_c hsm_J) (alg1.smooth_add hsm_rd hsm_rn) p
    rw [alg1.D_add () hsm_c hsm_J, alg1.D_add () hsm_rd hsm_rn, alg1.D_const () c_f p, zero_add] at h1
    have h2 := jointDeriv_jointCurrentOfField_eq_named M hM hβ hh hR hL C T hskew horth hexp hsup
      g_i hg_i hg_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1)
      dSg BuA B2A BF.1 BF.2 p
    have hLHS_eq : jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
        (fun q => ((c_f + jointCurrentOfField M C h T BF.1 BF.2 BuA q) +
          (jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1 +
           jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA q))) p =
        alg1.D () (fun q => ((c_f + jointCurrentOfField M C h T BF.1 BF.2 BuA q) +
          (jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1 +
           jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) (fun _ => A_coords) BuA q))) p := rfl
    rw [hLHS_eq, h1]
    have hJeq : alg1.D () (jointCurrentOfField M C h T BF.1 BF.2 BuA) p =
        jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
          (jointCurrentOfField M C h T BF.1 BF.2 BuA) p := rfl
    rw [hJeq]; dsimp only [c_cov, v, B2F] at h2 ⊢; linarith only [h2]
  have hfun : (fun p => jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
      (jointDeriv M C h T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0))) dSf J_A) p) = _ := funext hD2_pt
  rw [hfun]
  have hI_c : Integrable (fun _ => c_cov) (jointCellMeasure M C) := integrable_const _
  have hI_cur : Integrable (jointCurrentOfField M C h T B2F.1 B2F.2 B2A) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _)
  have hI_rd0 : Integrable (fun p => jointDerivRDet M C T g_i dSg BuA BF.1 BF.2 p.1) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      g_i hg_i hg_bdry (fun c => g_i (subcellShiftSite R c (0, 0))) (fun c => (hg_i _).1) dSg BuA BF.1 BF.2)
  have hI_rn0 : Integrable (jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuA B2A)
      (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointDerivRNoise_29 M hM hβ hh hR C T hskew horth hexp hsup
      g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuA B2A)
  have hI_rd1 := alg1.smooth_integrable (alg1.smooth_D () hsm_rd)
  have hI_rn1 := alg1.smooth_integrable (alg1.smooth_D () hsm_rn)
  have hzero_rn0 : ∫ p, jointDerivRNoise M (h := h) C T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuA B2A p ∂(jointCellMeasure M C) = 0 :=
    integral_jointDerivRNoise_eq_zero_29 M hM hβ hh hR hL C T hskew horth hexp hsup
      g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) BuA B2A
  have hadd1 := integral_add ((((hI_c.add hI_cur).add hI_rd0).add hI_rn0).add hI_rd1) hI_rn1
  have hadd2 := integral_add (((hI_c.add hI_cur).add hI_rd0).add hI_rn0) hI_rd1
  have hadd3 := integral_add ((hI_c.add hI_cur).add hI_rd0) hI_rn0
  have hadd4 := integral_add (hI_c.add hI_cur) hI_rd0
  have hadd5 := integral_add hI_c hI_cur
  simp only [Pi.add_apply, integral_const, probReal_univ, one_smul] at hadd1 hadd2 hadd3 hadd4 hadd5
  rw [hadd1, hadd2, hadd3, hadd4, hadd5, hzero_rn0, add_zero]; rfl

/-- Per-mode error bounds (`E_rdet0`, `E_rdet1`, `E_rnoise1`) for `phys_covclaim_err_le_29`. -/
private lemma phys_covclaim_mode_err_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 C_8 : ℝ, 0 < C_2 ∧ 0 < C_8 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hskew : ∀ a, (T a)ᴴ = -T a)
        (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
        (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
        (_hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
        {M_cut K_cut : ℝ} (_hM_pos : 0 < M_cut) (_hK : 0 ≤ K_cut)
        (_hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
        (_hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1)
        (i : OrderedModeIdx M M_cut K_cut),
        let S : ℕ := R * L
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        let A_coords : Fin 2 × Fin M.dim → ℝ := fun j => frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
        let f_i := physModeF M T S m i
        let g_i := physModeG M T A₁ A₂ S m i
        let hf_i : ∀ x, IsInLieAlg M (f_i x) := fun _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
        let hg_i : ∀ x, IsInLieAlg M (g_i x) := fun _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
            (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span ⟨i.1, rfl⟩)))
        let dSf := centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
        let dSg := centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
        let BF := endpointAvgBracketField f_i (fun _ => A₁) (fun _ => A₂)
        let BuA := fun c => cornerBracketCoords M T A_coords (f_i (subcellShiftSite R c (0, 0)))
        |∫ p, jointDerivRDet M C T g_i dSg BuA BF.1 BF.2 p.1 ∂(jointCellMeasure M C)| +
          |∫ p, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
            (fun q => jointDerivRDet M C T f_i dSf (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1) p
            ∂(jointCellMeasure M C)| ≤
          10 ^ 9 * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ ∧
        |∫ p, jointDeriv M C h T g_i hg_i (fun c => g_i (subcellShiftSite R c (0, 0))) dSg
          (jointDerivRNoise M (h := h) C T f_i hf_i (fun c => f_i (subcellShiftSite R c (0, 0)))
            (fun _ => A_coords) BuA) p ∂(jointCellMeasure M C)| ≤
          140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ := by
  obtain ⟨C_2a, hC2a, hRdet0⟩ := abs_jointDerivRDet_le_of_liu_5_1 M hM hLiu.liu_prop_5_1
  obtain ⟨C_8a, hC8a, hRdet1⟩ := abs_jointDeriv_jointDerivRDet_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_8b, C_2b, hC8b, hC2b, hRnoise1⟩ := abs_integral_jointDeriv_jointDerivRNoise_le_of_liu_5_1 M hM hLiu
  set C_2 := max C_2a C_2b
  set C_8 := max C_8a C_8b
  have hC2_pos : 0 < C_2 := lt_of_lt_of_le hC2a (le_max_left _ _)
  have hC8_pos : 0 < C_8 := lt_of_lt_of_le hC8a (le_max_left _ _)
  refine ⟨C_2, C_8, hC2_pos, hC8_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed
      hsup A₁ A₂ hA₁ hA₂ hunit M_cut K_cut hM_pos hK hMm hKL1 i => ?_⟩
  intro S α L8 M_sc H_sc E_sc C_op A_coords f_i0 g_i0 hf_i0 hg_i0 dSf0 dSg0 BF0 BuA0
  let f_i := fun j : OrderedModeIdx M M_cut K_cut => physModeF M T S m j
  let g_i := fun j : OrderedModeIdx M M_cut K_cut => physModeG M T A₁ A₂ S m j
  let hf_i : ∀ j x, IsInLieAlg M (f_i j x) := fun j _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.1, rfl⟩))
  let hg_i : ∀ j x, IsInLieAlg M (g_i j x) := fun j _ =>
    isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
      (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨j.1, rfl⟩)))
  let dSf := fun j : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeFCont M T m j)
  let dSg := fun j : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m j)
  have hS : 1 ≤ S := Nat.mul_pos hR hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
    linarith only [hR1])
  have hH_nn : 0 ≤ H_sc := by positivity
  have hM_nn : 0 ≤ M_sc := by positivity
  have hE_nn : 0 ≤ E_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  have hα_nn : 0 ≤ α := by positivity
  have hH_mono : ∀ c0, 0 ≤ c0 → c0 ≤ C_2 → β + (c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 ≤ H_sc := fun c0 hc0 hle => by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    dsimp only [H_sc]; linarith only [h2]
  have hM_mono : ∀ c0, 0 ≤ c0 → c0 ≤ C_8 →
      let m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      m0 * (1 + m0 ^ 2) ≤ M_sc * (1 + M_sc ^ 2) := fun c0 hc0 hle => by
    set m0 := 4 * β * Real.sqrt (M.repDim : ℝ) + c0 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
    have h1 : m0 ≤ M_sc := by
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ 1 + β * (M.repDim : ℝ))) hlog_nn
      dsimp only [m0, M_sc, L8]; linarith only [ha]
    exact mul_le_mul h1 (by have := pow_le_pow_left₀ (by positivity) h1 2; linarith only [this]) (by positivity) hM_nn
  have hlc_A : (linCombPair T A_coords).1 = A₁ ∧ (linCombPair T A_coords).2 = A₂ := by
    unfold linCombPair A_coords
    exact ⟨(eq_sum_frobInner_of_mem_span M T horth hA₁).symm, (eq_sum_frobInner_of_mem_span M T horth hA₂).symm⟩
  have hA_C1 : staggeredCellC1Norm R (fun _ => A₁) (fun _ => A₂) ≤ 2 := by
    have h1 : Real.sqrt (frobNormSq A₁) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg A₂, hunit])
    have h2 : Real.sqrt (frobNormSq A₂) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg A₁, hunit])
    have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by simp [frobNormSq, frobInner]
    have hsup_c : ∀ (s : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s (fun _ => r) ≤ r := fun s r hr => by
      unfold finsetSupNonneg; split_ifs with hs
      · rw [Finset.sup'_const]; exact max_le hr le_rfl
      · exact hr
    unfold staggeredCellC1Norm; simp_rw [sub_self, h0]
    have ha := (hsup_c (cellHorizEdges R) _ (Real.sqrt_nonneg _)).trans h1
    have hb := (hsup_c (cellVertEdges R) _ (Real.sqrt_nonneg _)).trans h2
    have h3 := hsup_c (validGridNeighbors (cellHorizEdges R) (1, 0)) 0 le_rfl
    have h4 := hsup_c (validGridNeighbors (cellHorizEdges R) (0, 1)) 0 le_rfl
    have h5 := hsup_c (validGridNeighbors (cellVertEdges R) (1, 0)) 0 le_rfl
    have h6 := hsup_c (validGridNeighbors (cellVertEdges R) (0, 1)) 0 le_rfl
    have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith only [ha, hb, h3, h4, h5, h6, hRnn]
  have hA_osc0 : staggeredCellC1Norm R (fun _ => A₁ - (linCombPair T A_coords).1)
      (fun _ => A₂ - (linCombPair T A_coords).2) = 0 := by
    rw [hlc_A.1, hlc_A.2, sub_self, sub_self]
    have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by simp [frobNormSq, frobInner]
    have hsup0 : ∀ s : Finset LatticeSite, finsetSupNonneg s (fun _ => (0 : ℝ)) = 0 := fun s => by
      unfold finsetSupNonneg; split_ifs with hs
      · rw [Finset.sup'_const, max_self]
      · rfl
    unfold staggeredCellC1Norm; simp_rw [sub_self, h0, hsup0]; ring
  have hA_dot1 : dotProduct (A_coords ∘ finProdFinEquiv.symm) (A_coords ∘ finProdFinEquiv.symm) = 1 := by
    have h1 : dotProduct (A_coords ∘ finProdFinEquiv.symm) (A_coords ∘ finProdFinEquiv.symm) =
        frobNormSq (linCombPair T A_coords).1 + frobNormSq (linCombPair T A_coords).2 := by
      rw [linCombPair_frobNormSq T horth]; unfold dotProduct
      rw [← Equiv.sum_comp finProdFinEquiv]; refine Finset.sum_congr rfl fun j _ => by simp [sq]
    rw [h1, hlc_A.1, hlc_A.2, hunit]
  let E_rdet0 : OrderedModeIdx M M_cut K_cut → ({x // x ∈ ringSites R L} → M.G) → ℝ := fun j =>
    let BF := endpointAvgBracketField (f_i j) (fun _ => A₁) (fun _ => A₂)
    let BuA := fun c => cornerBracketCoords M T A_coords (f_i j (subcellShiftSite R c (0, 0)))
    jointDerivRDet M C T (g_i j) (dSg j) BuA BF.1 BF.2
  let E_rdet1 : OrderedModeIdx M M_cut K_cut → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun j =>
    jointDeriv M C h T (g_i j) (hg_i j) (fun c => g_i j (subcellShiftSite R c (0, 0))) (dSg j)
      (fun q => jointDerivRDet M C T (f_i j) (dSf j) (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1)
  have hf_bdry : ∀ j x, x ∈ cellBoundary S → f_i j x = 0 := fun j x hx => by
    dsimp only [f_i]; unfold physModeF physModeFCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hg_bdry : ∀ j x, x ∈ cellBoundary S → g_i j x = 0 := fun j x hx => by
    dsimp only [g_i]; unfold physModeG physModeGCont; rw [cutoffChiReal_eq_zero_of_mem_cellBoundary hS hx]; simp
  have hres :
      |∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)| + |∫ p, E_rdet1 i p ∂(jointCellMeasure M C)| ≤
        10 ^ 9 * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ ∧
      |∫ p, jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
        (jointDerivRNoise M (h := h) C T (f_i i) (hf_i i) (fun c => f_i i (subcellShiftSite R c (0, 0)))
          (fun _ => A_coords) (fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))) p
        ∂(jointCellMeasure M C)| ≤
        140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ := by
    have hp_pos : 0 < orderedModeFreq i :=
      lt_of_lt_of_le hM_pos (by unfold orderedModeFreq; exact (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).1)
    have hp_leK : orderedModeFreq i ≤ K_cut := by
      unfold orderedModeFreq; exact mem_halfAnnulusInt_le_K hK i.2.2.2
    have hL_inv_le : (L : ℝ)⁻¹ ≤ α * (orderedModeFreq i)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hp_pos]
      have h1 : orderedModeFreq i ≤ K_cut + 4 * Real.pi * (m : ℝ) := by
        have hm_nn : 0 ≤ 4 * Real.pi * (m : ℝ) := by positivity
        linarith only [hp_leK, hm_nn]
      calc (L : ℝ)⁻¹ * orderedModeFreq i ≤ (L : ℝ)⁻¹ * (K_cut + 4 * Real.pi * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = α := by dsimp only [α]; ring
    -- Normalized mode representations of `f_i i` (`C_col = 1`) and `g_i i` (`C_col = 2 / p`)
    have hf_eq : f_i i = fun x => ((normPhysModeScalar m false i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • T i.1 := by
      funext x; dsimp only [f_i]; unfold physModeF physModeFCont normPhysModeScalar; simp
    have hT_bd : frobNormSq (T i.1) ≤ (1 : ℝ) ^ 2 := by unfold frobNormSq; simp [horth]
    have hf_b := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
      false i (T i.1) (Submodule.subset_span ⟨i.1, rfl⟩) zero_le_one hT_bd c
    have hf_sup := fun c => subcellSiteSup_normPhysMode_le_29 (R := R) (L := L) (m := m) hM_pos
      false i (T i.1) zero_le_one hT_bd c
    let col_g : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      (((orderedModeFreq i)⁻¹ : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i
    have hcg_span : col_g ∈ Submodule.span ℝ (Set.range T) := Submodule.smul_mem _ _
      (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨i.1, rfl⟩))
    have hcg_bd : frobNormSq col_g ≤ (2 * (orderedModeFreq i)⁻¹) ^ 2 := by
      have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos i
      have hsc : frobNormSq col_g = ((orderedModeFreq i)⁻¹) ^ 2 * frobNormSq (physModeGColor M T A₁ A₂ i) := by
        dsimp only [col_g]; unfold frobNormSq frobInner
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsc, mul_pow]; nlinarith [h4, sq_nonneg (orderedModeFreq i)⁻¹]
    have hg_eq : g_i i = fun x => ((normPhysModeScalar m true i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_g := by
      funext x; dsimp only [g_i, col_g]; unfold physModeG physModeGCont normPhysModeScalar; dsimp only
      have hnp : norm2Pi i.2.2.1 = orderedModeFreq i := (freq2PiNorm_eq_norm2Pi i.2.2.1).symm
      rw [hnp, smul_smul, ← Complex.ofReal_mul]; simp only [↓reduceIte]; congr 2; ring
    have hdSg_eq : dSg i = centeredHalfStepCornerCoords M S L T
        (fun x y => ((normPhysModeScalar m true i x y : ℝ) : ℂ) • col_g) := by
      funext c idx; dsimp only [dSg]; unfold centeredHalfStepCornerCoords physModeGCont normPhysModeScalar col_g
      have hnp : norm2Pi i.2.2.1 = orderedModeFreq i := (freq2PiNorm_eq_norm2Pi i.2.2.1).symm
      simp only [↓reduceIte, hnp, smul_smul, ← Complex.ofReal_mul]
      have hrew : ∀ a b : ℝ, Real.sqrt 2 * (orderedModeFreq i ^ 2)⁻¹ * a * b =
          Real.sqrt 2 * (orderedModeFreq i)⁻¹ * a * b * (orderedModeFreq i)⁻¹ := fun a b => by ring
      simp_rw [hrew]
    have hg_b := fun c => single_physMode_C1_and_osc_le M T hskew horth hR hL hM_pos hK hMm hKL1
      true i col_g hcg_span (by positivity) hcg_bd c
    have hg_sup := fun c => subcellSiteSup_normPhysMode_le_29 (R := R) (L := L) (m := m) hM_pos
      true i col_g (by positivity) hcg_bd c
    -- Bracket `B_{f_i} A` bounds via `bracket_subcell_C1_and_osc_le_29`!
    have hBF_b := fun c => bracket_subcell_C1_and_osc_le_29 M T hskew horth hclosed hR hL c
      (f_i i) (fun _ => A₁) (fun _ => A₂)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)) A_coords
      (by positivity : (0 : ℝ) ≤ 2 * (orderedModeFreq i)⁻¹)
      (by positivity : (0 : ℝ) ≤ 700 * (L : ℝ)⁻¹)
      (by norm_num : (0 : ℝ) ≤ 2) le_rfl
      (by rw [hf_eq]; exact (hf_sup c).trans_eq (mul_one _))
      (by rw [hf_eq]; exact (mul_le_mul_of_nonneg_left (hf_b c).1 (by positivity)).trans_eq (by ring))
      hA_C1 (le_of_eq hA_osc0)
    -- Bound 1: `|∫ E_rdet0 i p.1| ≤ sup |E_rdet0 i|` via `hRdet0`!
    have hE0_pt : ∀ ω, |E_rdet0 i ω| ≤ 10 ^ 8 * H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹ := fun ω => by
      have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
        isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
      have hg_sp : ∀ x, g_i i x ∈ Submodule.span ℝ (Set.range T) := fun x =>
        Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂)) (Submodule.subset_span ⟨i.1, rfl⟩))
      have hf_sp : ∀ x, f_i i x ∈ Submodule.span ℝ (Set.range T) := fun x =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
      have hlc_sp : ∀ a : Fin 2 × Fin M.dim → ℝ, (linCombPair T a).1 ∈ Submodule.span ℝ (Set.range T) ∧
          (linCombPair T a).2 ∈ Submodule.span ℝ (Set.range T) := fun a => by
        unfold linCombPair; dsimp only
        exact ⟨Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (0, b)) (Submodule.subset_span (Set.mem_range_self b)),
          Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (1, b)) (Submodule.subset_span (Set.mem_range_self b))⟩
      have hdSg_sp : ∀ e, (discreteGradField S (g_i i)).1 e ∈ Submodule.span ℝ (Set.range T) ∧
          (discreteGradField S (g_i i)).2 e ∈ Submodule.span ℝ (Set.range T) := fun e => by
        unfold discreteGradField; exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (hg_sp _) (hg_sp _)),
          Submodule.smul_mem _ _ (Submodule.sub_mem _ (hg_sp _) (hg_sp _))⟩
      have hBF_sp : ∀ e, (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 e ∈ Submodule.span ℝ (Set.range T) ∧
          (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 e ∈ Submodule.span ℝ (Set.range T) := fun e => by
        unfold endpointAvgBracketField
        exact ⟨matAd_mem_span_of_closed T hclosed hA₁ (Submodule.smul_mem _ _ (Submodule.add_mem _ (hf_sp _) (hf_sp _))),
          matAd_mem_span_of_closed T hclosed hA₂ (Submodule.smul_mem _ _ (Submodule.add_mem _ (hf_sp _) (hf_sp _)))⟩
      have hb := hRdet0 β hβ R L hR hL C T hskew horth hexp (g_i i) (dSg i)
        (fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))
        (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1
        (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2
        (fun e => hmem _ (hdSg_sp e).1) (fun e => hmem _ (hdSg_sp e).2)
        (fun e => hmem _ (hBF_sp e).1) (fun e => hmem _ (hBF_sp e).2)
        (fun c q => hmem _ (Submodule.sub_mem _ (hdSg_sp _).1 (hlc_sp _).1))
        (fun c q => hmem _ (Submodule.sub_mem _ (hdSg_sp _).2 (hlc_sp _).2))
        (fun c q => hmem _ (Submodule.sub_mem _ (hBF_sp _).1 (hlc_sp _).1))
        (fun c q => hmem _ (Submodule.sub_mem _ (hBF_sp _).2 (hlc_sp _).2)) ω
      have hHle := hH_mono C_2a hC2a.le (le_max_left _ _)
      have hcell : ∀ c : Fin L × Fin L,
          staggeredCellC1Norm R
              (fun q => (discreteGradField S (g_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).1)
              (fun q => (discreteGradField S (g_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).2) *
            staggeredCellC1Norm R
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q))
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q)) +
          staggeredCellC1Norm R (fun _ => (linCombPair T (dSg i c)).1) (fun _ => (linCombPair T (dSg i c)).2) *
            staggeredCellC1Norm R
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q) -
                (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).1)
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q) -
                (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).2) ≤
          10 ^ 8 * α * ((orderedModeFreq i) ^ 2)⁻¹ := fun c => by
        have hgo : staggeredCellC1Norm R
            (fun q => (discreteGradField S (g_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).1)
            (fun q => (discreteGradField S (g_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).2) ≤
            3200 * (orderedModeFreq i)⁻¹ * α := by
          rw [hg_eq, hdSg_eq]; exact (hg_b c).2.1.trans_eq (by ring)
        have hBF1 : staggeredCellC1Norm R
            (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q))
            (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q)) ≤
            6000 * (orderedModeFreq i)⁻¹ := by
          have h1 := (hBF_b c).1
          have h2 : 700 * (L : ℝ)⁻¹ ≤ 700 * (orderedModeFreq i)⁻¹ := by
            have h3 : α * (orderedModeFreq i)⁻¹ ≤ 1 * (orderedModeFreq i)⁻¹ :=
              mul_le_mul_of_nonneg_right hKL1 (by positivity)
            linarith only [hL_inv_le, h3]
          linarith only [h1, h2, inv_nonneg.mpr hp_pos.le]
        have hga : staggeredCellC1Norm R (fun _ => (linCombPair T (dSg i c)).1) (fun _ => (linCombPair T (dSg i c)).2) ≤
            400 * (orderedModeFreq i)⁻¹ := by
          have hdot : dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((dSg i c) ∘ finProdFinEquiv.symm) ≤
              40000 * ((orderedModeFreq i)⁻¹) ^ 2 := by
            rw [hdSg_eq]; exact (hg_b c).2.2.1.trans_eq (by ring)
          have hfr : frobNormSq (linCombPair T (dSg i c)).1 + frobNormSq (linCombPair T (dSg i c)).2 ≤
              40000 * ((orderedModeFreq i)⁻¹) ^ 2 := by
            rw [linCombPair_frobNormSq T horth]
            refine le_trans ?_ hdot
            unfold dotProduct; rw [← Equiv.sum_comp finProdFinEquiv]
            exact le_of_eq (Finset.sum_congr rfl fun j _ => by simp [sq])
          have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by simp [frobNormSq, frobInner]
          have hsup_c : ∀ (s : Finset LatticeSite) (r : ℝ), 0 ≤ r → finsetSupNonneg s (fun _ => r) ≤ r := fun s r hr => by
            unfold finsetSupNonneg; split_ifs with hs
            · rw [Finset.sup'_const]; exact max_le hr le_rfl
            · exact hr
          have h1 : Real.sqrt (frobNormSq (linCombPair T (dSg i c)).1) ≤ 200 * (orderedModeFreq i)⁻¹ := by
            calc _ ≤ Real.sqrt ((200 * (orderedModeFreq i)⁻¹) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (linCombPair T (dSg i c)).2, hfr])
              _ = 200 * (orderedModeFreq i)⁻¹ := Real.sqrt_sq (by positivity)
          have h2 : Real.sqrt (frobNormSq (linCombPair T (dSg i c)).2) ≤ 200 * (orderedModeFreq i)⁻¹ := by
            calc _ ≤ Real.sqrt ((200 * (orderedModeFreq i)⁻¹) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (linCombPair T (dSg i c)).1, hfr])
              _ = 200 * (orderedModeFreq i)⁻¹ := Real.sqrt_sq (by positivity)
          unfold staggeredCellC1Norm; simp_rw [sub_self, h0]
          have ha := (hsup_c (cellHorizEdges R) _ (Real.sqrt_nonneg _)).trans h1
          have hb := (hsup_c (cellVertEdges R) _ (Real.sqrt_nonneg _)).trans h2
          have h3 := hsup_c (validGridNeighbors (cellHorizEdges R) (1, 0)) 0 le_rfl
          have h4 := hsup_c (validGridNeighbors (cellHorizEdges R) (0, 1)) 0 le_rfl
          have h5 := hsup_c (validGridNeighbors (cellVertEdges R) (1, 0)) 0 le_rfl
          have h6 := hsup_c (validGridNeighbors (cellVertEdges R) (0, 1)) 0 le_rfl
          have hRnn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
          nlinarith only [ha, hb, h3, h4, h5, h6, hRnn]
        have hBFo : staggeredCellC1Norm R
            (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q) -
              (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).1)
            (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q) -
              (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).2) ≤
            16800 * α * (orderedModeFreq i)⁻¹ := by
          have h1 := (hBF_b c).2.1
          have h2 : 12 * 2 * (700 * (L : ℝ)⁻¹) + 4 * 0 * (2 * (orderedModeFreq i)⁻¹) ≤
              16800 * (α * (orderedModeFreq i)⁻¹) := by linarith only [hL_inv_le]
          linarith only [h1, h2]
        have hm1 := mul_le_mul hgo hBF1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
        have hm2 := mul_le_mul hga hBFo (staggeredCellC1Norm_nonneg R _ _) (by positivity)
        have hinv2 : (orderedModeFreq i)⁻¹ * (orderedModeFreq i)⁻¹ = ((orderedModeFreq i) ^ 2)⁻¹ := by rw [← mul_inv, sq]
        have hrew1 : (3200 * (orderedModeFreq i)⁻¹ * α) * (6000 * (orderedModeFreq i)⁻¹) =
            19200000 * (α * ((orderedModeFreq i) ^ 2)⁻¹) := by rw [← hinv2]; ring
        have hrew2 : (400 * (orderedModeFreq i)⁻¹) * (16800 * α * (orderedModeFreq i)⁻¹) =
            6720000 * (α * ((orderedModeFreq i) ^ 2)⁻¹) := by rw [← hinv2]; ring
        have hnn : 0 ≤ α * ((orderedModeFreq i) ^ 2)⁻¹ := by positivity
        linarith only [hm1, hm2, hrew1, hrew2, hnn]
      have havg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) (g_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).1)
              (fun q => (discreteGradField (R * L) (g_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSg i c)).2) *
            staggeredCellC1Norm R
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q))
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q)) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSg i c)).1) (fun _ => (linCombPair T (dSg i c)).2) *
            staggeredCellC1Norm R
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1 (subcellShiftSite R c q) -
                (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).1)
              (fun q => (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2 (subcellShiftSite R c q) -
                (linCombPair T (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))).2)) ≤
          10 ^ 8 * α * ((orderedModeFreq i) ^ 2)⁻¹ := by
        calc _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (10 ^ 8 * α * ((orderedModeFreq i) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp [hL_pos.ne']
      calc |E_rdet0 i ω| ≤ H_sc * (10 ^ 8 * α * ((orderedModeFreq i) ^ 2)⁻¹) :=
            hb.trans (mul_le_mul hHle havg (mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ =>
              add_nonneg (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _))
                (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)))) hH_nn)
        _ = 10 ^ 8 * H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹ := by ring
    -- Bound 2: `|E_rdet1 i p| ≤ 2 * 10^8 * M_sc (1 + M_sc²) * α * p⁻²` via `hRdet1`!
    have hE1_pt : ∀ p, |E_rdet1 i p| ≤ 2 * 10 ^ 8 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ := fun p => by
      have hmem : ∀ X, X ∈ Submodule.span ℝ (Set.range T) → IsInLieAlg M X := fun X hX =>
        isInLieAlg_of_mem_span_29 M T hskew horth hexp hX
      have hf_sp : ∀ x, f_i i x ∈ Submodule.span ℝ (Set.range T) := fun x =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
      have hdSf_sp : ∀ e, (discreteGradField S (f_i i)).1 e ∈ Submodule.span ℝ (Set.range T) ∧
          (discreteGradField S (f_i i)).2 e ∈ Submodule.span ℝ (Set.range T) := fun e => by
        unfold discreteGradField; exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf_sp _) (hf_sp _)),
          Submodule.smul_mem _ _ (Submodule.sub_mem _ (hf_sp _) (hf_sp _))⟩
      have hb := hRdet1 β hβ R L hR hL C h T hskew horth hexp hspan hclosed (f_i i) (g_i i) (hg_i i) (hg_bdry i)
        (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i) (dSf i) (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂)
        (fun e => hmem _ (hdSf_sp e).1) (fun e => hmem _ (hdSf_sp e).2) (fun _ => hmem _ hA₁) (fun _ => hmem _ hA₂) p
      have hMle := hM_mono C_8a hC8a.le (le_max_left _ _)
      have hcell : ∀ c : Fin L × Fin L,
          (staggeredCellC1Norm R
              (fun q => (discreteGradField S (f_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).1)
              (fun q => (discreteGradField S (f_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).2) *
            staggeredCellC1Norm R (fun _ => A₁) (fun _ => A₂) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSf i c)).1) (fun _ => (linCombPair T (dSf i c)).2) *
            staggeredCellC1Norm R (fun _ => A₁ - (linCombPair T A_coords).1) (fun _ => A₂ - (linCombPair T A_coords).2)) *
          (subcellSiteSup R L c (g_i i) + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField S (g_i i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField S (g_i i)).2 (subcellShiftSite R c q))) ≤
          5000000 * α * ((orderedModeFreq i) ^ 2)⁻¹ := fun c => by
        rw [hA_osc0, mul_zero, add_zero]
        have hfo : staggeredCellC1Norm R
            (fun q => (discreteGradField S (f_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).1)
            (fun q => (discreteGradField S (f_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).2) ≤
            1600 * α := by
          have hdSf_eq : dSf i = centeredHalfStepCornerCoords M S L T
              (fun x y => ((normPhysModeScalar m false i x y : ℝ) : ℂ) • T i.1) := by
            funext c' idx'; dsimp only [dSf]; unfold centeredHalfStepCornerCoords physModeFCont normPhysModeScalar; simp
          rw [hf_eq, hdSf_eq]; exact (hf_b c).2.1.trans_eq (by ring)
        have hVg : subcellSiteSup R L c (g_i i) + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField S (g_i i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField S (g_i i)).2 (subcellShiftSite R c q)) ≤ 1404 * ((orderedModeFreq i) ^ 2)⁻¹ := by
          rw [hg_eq]
          have hinv2 : (orderedModeFreq i)⁻¹ * (orderedModeFreq i)⁻¹ = ((orderedModeFreq i) ^ 2)⁻¹ := by rw [← mul_inv, sq]
          have h1 : subcellSiteSup R L c (fun x => ((normPhysModeScalar m true i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) : ℝ) : ℂ) • col_g) ≤
              4 * ((orderedModeFreq i) ^ 2)⁻¹ :=
            (hg_sup c).trans_eq (by calc 2 * (orderedModeFreq i)⁻¹ * (2 * (orderedModeFreq i)⁻¹) = 4 * ((orderedModeFreq i)⁻¹ * (orderedModeFreq i)⁻¹) := by ring
              _ = 4 * ((orderedModeFreq i) ^ 2)⁻¹ := by rw [hinv2])
          have h2 : (L : ℝ)⁻¹ * staggeredCellC1Norm R _ _ ≤ (L : ℝ)⁻¹ * (700 * (2 * (orderedModeFreq i)⁻¹)) :=
            mul_le_mul_of_nonneg_left (hg_b c).1 (by positivity)
          have h3 : (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ ≤ ((orderedModeFreq i) ^ 2)⁻¹ := by
            have h4 : α * (orderedModeFreq i)⁻¹ ≤ (orderedModeFreq i)⁻¹ :=
              (mul_le_mul_of_nonneg_right hKL1 (by positivity)).trans_eq (one_mul _)
            exact (mul_le_mul_of_nonneg_right (hL_inv_le.trans h4) (by positivity : 0 ≤ (orderedModeFreq i)⁻¹)).trans_eq hinv2
          have h2' : (L : ℝ)⁻¹ * (700 * (2 * (orderedModeFreq i)⁻¹)) = 1400 * ((L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹) := by ring
          linarith only [h1, h2, h2', h3]
        have hm1 := mul_le_mul hfo hA_C1 (staggeredCellC1Norm_nonneg R _ _) (by positivity)
        have hm2 := mul_le_mul hm1 hVg (add_nonneg (subcellSiteSup_nonneg _ _ _ _)
          (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))) (by positivity)
        have hnn : 0 ≤ α * ((orderedModeFreq i) ^ 2)⁻¹ := by positivity
        nlinarith only [hm2, hnn]
      have havg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((staggeredCellC1Norm R
              (fun q => (discreteGradField (R * L) (f_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).1)
              (fun q => (discreteGradField (R * L) (f_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).2) *
            staggeredCellC1Norm R (fun _ => A₁) (fun _ => A₂) +
           staggeredCellC1Norm R (fun _ => (linCombPair T (dSf i c)).1) (fun _ => (linCombPair T (dSf i c)).2) *
            staggeredCellC1Norm R (fun _ => A₁ - (linCombPair T A_coords).1) (fun _ => A₂ - (linCombPair T A_coords).2)) *
          (subcellSiteSup R L c (g_i i) + (L : ℝ)⁻¹ * staggeredCellC1Norm R
            (fun q => (discreteGradField (R * L) (g_i i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField (R * L) (g_i i)).2 (subcellShiftSite R c q)))) ≤
          5000000 * α * ((orderedModeFreq i) ^ 2)⁻¹ := by
        calc _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (5000000 * α * ((orderedModeFreq i) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp [hL_pos.ne']
      calc |E_rdet1 i p| ≤ 32 * (M_sc * (1 + M_sc ^ 2)) * (5000000 * α * ((orderedModeFreq i) ^ 2)⁻¹) := by
            have hsum_nn : 0 ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
                (staggeredCellC1Norm R
                    (fun q => (discreteGradField S (f_i i)).1 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).1)
                    (fun q => (discreteGradField S (f_i i)).2 (subcellShiftSite R c q) - (linCombPair T (dSf i c)).2) *
                  staggeredCellC1Norm R (fun _ => A₁) (fun _ => A₂) +
                 staggeredCellC1Norm R (fun _ => (linCombPair T (dSf i c)).1) (fun _ => (linCombPair T (dSf i c)).2) *
                  staggeredCellC1Norm R (fun _ => A₁ - (linCombPair T A_coords).1) (fun _ => A₂ - (linCombPair T A_coords).2)) *
                (subcellSiteSup R L c (g_i i) + (L : ℝ)⁻¹ * staggeredCellC1Norm R
                  (fun q => (discreteGradField S (g_i i)).1 (subcellShiftSite R c q))
                  (fun q => (discreteGradField S (g_i i)).2 (subcellShiftSite R c q))) :=
              mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => mul_nonneg
                (add_nonneg (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _))
                  (mul_nonneg (staggeredCellC1Norm_nonneg R _ _) (staggeredCellC1Norm_nonneg R _ _)))
                (add_nonneg (subcellSiteSup_nonneg _ _ _ _) (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _))))
            refine hb.trans ?_
            have hm := mul_le_mul hMle havg hsum_nn (by positivity)
            linarith only [hm]
        _ ≤ 2 * 10 ^ 8 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ := by
            have hnn : 0 ≤ (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ := by positivity
            linarith only [hnn]
    constructor
    · have hI0 : |∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)| ≤ 10 ^ 8 * H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹ := by
        calc |∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)|
            ≤ ∫ p, |E_rdet0 i p.1| ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
          _ ≤ ∫ _p, (10 ^ 8 * H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹) ∂(jointCellMeasure M C) :=
              integral_mono (jointSmoothPoly_integrable M hR hL C
                (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
                  (g_i i) (hg_i i) (hg_bdry i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (fun c => (hg_i i _).1)
                  (dSg i) (fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))
                  (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).1
                  (endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)).2)).abs
                (integrable_const _) fun p => hE0_pt p.1
          _ = _ := by rw [integral_const, probReal_univ, one_smul]
      have hI1 : |∫ p, E_rdet1 i p ∂(jointCellMeasure M C)| ≤ 2 * 10 ^ 8 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ := by
        calc |∫ p, E_rdet1 i p ∂(jointCellMeasure M C)|
            ≤ ∫ p, |E_rdet1 i p| ∂(jointCellMeasure M C) := abs_integral_le_integral_abs
          _ ≤ ∫ _p, (2 * 10 ^ 8 * (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹) ∂(jointCellMeasure M C) :=
              integral_mono (jointSmoothPoly_integrable M hR hL C
                (jointSmoothPoly_jointDeriv M hM hβ hh hR C T hskew horth hexp hsup
                  (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
                  (jointSmoothPoly_jointDerivRDet_29 M hM hβ hh hR hL C T hskew horth hexp hsup
                    (f_i i) (hf_i i) (hf_bdry i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (fun c => (hf_i i _).1)
                    (dSf i) (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂)))).abs
                (integrable_const _) fun p => hE1_pt p
          _ = _ := by rw [integral_const, probReal_univ, one_smul]
      have hnn1 : 0 ≤ H_sc * α * ((orderedModeFreq i) ^ 2)⁻¹ := by positivity
      have hnn2 : 0 ≤ (M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹ := by positivity
      linarith only [hI0, hI1, hnn1, hnn2]
    · -- Bound 3: `|∫ E_rnoise1 i| ≤ 140000 * E_sc * C_op * L⁻¹ * p⁻¹` via `hRnoise1` (`nd = 0`!)
      have hb := hRnoise1 β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
        (f_i i) (g_i i) (hf_i i) (hf_bdry i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0)))
        (dSg i) (fun _ => A_coords) (fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0))))
      have hMle := hM_mono C_8b hC8b.le (le_max_right _ _)
      have hHle := hH_mono C_2b hC2b.le (le_max_right _ _)
      set M_b := 4 * β * Real.sqrt (M.repDim : ℝ) + C_8b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
      set H_b := β + (C_2b * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
      have hEb_le : (2 * (M.dim : ℝ)) * (48 * M_b * (1 + M_b ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_b) ≤ E_sc := by
        dsimp only [E_sc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := mul_le_mul_of_nonneg_left hMle (by norm_num : (0 : ℝ) ≤ 48)
        have h2 := mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 8 * (2 * (M.dim : ℝ)))
        linarith only [h1, h2]
      have hCop_b : Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_b) ≤ C_op :=
        Real.sqrt_le_sqrt (by have := mul_le_mul_of_nonneg_left hHle (by positivity : 0 ≤ 2 * (M.dim : ℝ)); linarith only [this])
      have hcell : ∀ c : Fin L × Fin L,
          ((2 * (M.dim : ℝ)) * (48 * M_b * (1 + M_b ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_b) *
              ((L : ℝ)⁻¹ * staggeredCellC1Norm R
                (fun q => (discreteGradField S (f_i i)).1 (subcellShiftSite R c q))
                (fun q => (discreteGradField S (f_i i)).2 (subcellShiftSite R c q))) *
              Real.sqrt (dotProduct (A_coords ∘ finProdFinEquiv.symm) (A_coords ∘ finProdFinEquiv.symm)) +
            Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_b) *
              Real.sqrt (dotProduct
                (-((adMatrix M T (f_i i (subcellShiftSite R c (0, 0)))).mulVec (A_coords ∘ finProdFinEquiv.symm)) -
                  (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))) ∘ finProdFinEquiv.symm)
                (-((adMatrix M T (f_i i (subcellShiftSite R c (0, 0)))).mulVec (A_coords ∘ finProdFinEquiv.symm)) -
                  (cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))) ∘ finProdFinEquiv.symm))) *
          (Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_b) *
            Real.sqrt (dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((dSg i c) ∘ finProdFinEquiv.symm))) ≤
          140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ := fun c => by
        rw [adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero, dotProduct_zero, Real.sqrt_zero,
          mul_zero, add_zero, hA_dot1, Real.sqrt_one, mul_one]
        have hf1 : staggeredCellC1Norm R
            (fun q => (discreteGradField S (f_i i)).1 (subcellShiftSite R c q))
            (fun q => (discreteGradField S (f_i i)).2 (subcellShiftSite R c q)) ≤ 700 := by
          rw [hf_eq]; exact (hf_b c).1.trans_eq (mul_one _)
        have hns : Real.sqrt (dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((dSg i c) ∘ finProdFinEquiv.symm)) ≤
            200 * (orderedModeFreq i)⁻¹ := by
          rw [hdSg_eq]
          calc _ ≤ Real.sqrt ((200 * (orderedModeFreq i)⁻¹) ^ 2) :=
                Real.sqrt_le_sqrt ((hg_b c).2.2.1.trans_eq (by ring))
            _ = 200 * (orderedModeFreq i)⁻¹ := Real.sqrt_sq (by positivity)
        have hL_term : (2 * (M.dim : ℝ)) * (48 * M_b * (1 + M_b ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_b) *
            ((L : ℝ)⁻¹ * staggeredCellC1Norm R _ _) ≤ E_sc * ((L : ℝ)⁻¹ * 700) :=
          mul_le_mul hEb_le (mul_le_mul_of_nonneg_left hf1 (by positivity))
            (mul_nonneg (by positivity) (staggeredCellC1Norm_nonneg R _ _)) hE_nn
        have hR_term : Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_b) *
            Real.sqrt (dotProduct ((dSg i c) ∘ finProdFinEquiv.symm) ((dSg i c) ∘ finProdFinEquiv.symm)) ≤
            C_op * (200 * (orderedModeFreq i)⁻¹) :=
          mul_le_mul hCop_b hns (Real.sqrt_nonneg _) hCop_nn
        exact (mul_le_mul hL_term hR_term (by positivity) (by positivity)).trans_eq (by ring)
      refine hb.trans ?_
      calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
          ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, (140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
        _ = 140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            push_cast; field_simp [hL_pos.ne']
  exact hres

/-- Full physical `eq:covclaim` error bound: combines `covclaim_contact_sum_sub_le`,
`paired_bool_double_jointCurrent_eq_zero`, `phys_covclaim_int_decomp_29`, and
`phys_covclaim_mode_err_29` with ZERO `L`-growth! -/
public theorem phys_covclaim_err_le_29
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuPinnedCellInputs) :
    ∃ C_2 C_8 : ℝ, 0 < C_2 ∧ 0 < C_8 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L m : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hskew : ∀ a, (T a)ᴴ = -T a)
        (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hT_cas : ∀ (M_cut K_cut : ℝ) (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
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
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
        (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
        (_hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
        {M_cut K_cut : ℝ} (_hM_pos : 0 < M_cut) (_hK : 0 ≤ K_cut)
        (_hMm : 4 * Real.pi * (m : ℝ) ≤ M_cut)
        (_hKL1 : (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ) ≤ 1),
        let S : ℕ := R * L
        let v : ℝ := h + 1
        let α : ℝ := (K_cut + 4 * Real.pi * (m : ℝ)) / (L : ℝ)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let E_sc : ℝ := (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc)
        let C_op : ℝ := Real.sqrt (h + 1 + 2 * (M.dim : ℝ) * H_sc)
        let A_coords : Fin 2 × Fin M.dim → ℝ := fun j => frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
        let J_A := jointCurrentOfField M C h T (fun _ => A₁) (fun _ => A₂) (fun _ => A_coords)
        let f_i := fun i : OrderedModeIdx M M_cut K_cut => physModeF M T S m i
        let g_i := fun i : OrderedModeIdx M M_cut K_cut => physModeG M T A₁ A₂ S m i
        let hf_i : ∀ i x, IsInLieAlg M (f_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩))
        let hg_i : ∀ i x, IsInLieAlg M (g_i i x) := fun i _ =>
          isInLieAlg_of_mem_span_29 M T hskew horth hexp (Submodule.smul_mem _ _
            (matAd_mem_span_of_closed T hclosed (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
              (Submodule.subset_span ⟨i.1, rfl⟩)))
        let dSf := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeFCont M T m i)
        let dSg := fun i : OrderedModeIdx M M_cut K_cut => centeredHalfStepCornerCoords M S L T (physModeGCont M T A₁ A₂ m i)
        (∑ i : OrderedModeIdx M M_cut K_cut,
          (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i) -
            ∫ p, jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
              (jointDeriv M C h T (f_i i) (hf_i i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i) J_A) p
              ∂(jointCellMeasure M C))) ≤
          v * (8 * Real.pi * M.cG * (m : ℝ) / (L : ℝ) + 256 * Real.pi * (M.dim : ℝ) * (m : ℝ) / (L : ℝ) +
            (M.dim : ℝ) * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) * annulus2PiT M_cut K_cut +
          10 ^ 9 * (M.dim : ℝ) * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * annulus2PiT M_cut K_cut +
          10 ^ 6 * (M.dim : ℝ) * E_sc * C_op * (K_cut / (L : ℝ)) := by
  obtain ⟨C_2, C_8, hC2_pos, hC8_pos, hmode_raw⟩ := phys_covclaim_mode_err_29 M hM hLiu
  refine ⟨C_2, C_8, hC2_pos, hC8_pos, fun β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed hT_cas
      hsup A₁ A₂ hA₁ hA₂ hunit M_cut K_cut hM_pos hK hMm hKL1 => ?_⟩
  intro S v α L8 M_sc H_sc E_sc C_op A_coords J_A f_i g_i hf_i hg_i dSf dSg
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have hR1 : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR; linarith only [hR1])
  have hE_nn : 0 ≤ E_sc := by positivity
  have hCop_nn : 0 ≤ C_op := Real.sqrt_nonneg _
  let c_cov : OrderedModeIdx M M_cut K_cut → ℝ := fun i =>
    v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct ((dSg i c) ∘ finProdFinEquiv.symm)
        ((cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))) ∘ finProdFinEquiv.symm))
  let Curr2 : OrderedModeIdx M M_cut K_cut → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i =>
    let BF := endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)
    let B2F := endpointAvgBracketField (g_i i) BF.1 BF.2
    let BuA := fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))
    let B2A := fun c => cornerBracketCoords M T (BuA c) (g_i i (subcellShiftSite R c (0, 0)))
    jointCurrentOfField M C h T B2F.1 B2F.2 B2A
  let E_rdet0 : OrderedModeIdx M M_cut K_cut → ({x // x ∈ ringSites R L} → M.G) → ℝ := fun i =>
    let BF := endpointAvgBracketField (f_i i) (fun _ => A₁) (fun _ => A₂)
    let BuA := fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))
    jointDerivRDet M C T (g_i i) (dSg i) BuA BF.1 BF.2
  let E_rdet1 : OrderedModeIdx M M_cut K_cut → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i =>
    jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
      (fun q => jointDerivRDet M C T (f_i i) (dSf i) (fun _ => A_coords) (fun _ => A₁) (fun _ => A₂) q.1)
  let E_rnoise1 : OrderedModeIdx M M_cut K_cut → (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) → ℝ := fun i =>
    let BuA := fun c => cornerBracketCoords M T A_coords (f_i i (subcellShiftSite R c (0, 0)))
    jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
      (jointDerivRNoise M (h := h) C T (f_i i) (hf_i i) (fun c => f_i i (subcellShiftSite R c (0, 0)))
        (fun _ => A_coords) BuA)
  have hint_eq : ∀ i : OrderedModeIdx M M_cut K_cut,
      (∫ p, jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
        (jointDeriv M C h T (f_i i) (hf_i i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i) J_A) p
        ∂(jointCellMeasure M C)) =
      c_cov i + (∫ p, Curr2 i p ∂(jointCellMeasure M C)) +
        (∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)) +
        (∫ p, E_rdet1 i p ∂(jointCellMeasure M C)) +
        (∫ p, E_rnoise1 i p ∂(jointCellMeasure M C)) := fun i =>
    phys_covclaim_int_decomp_29 M hM hβ hh hR hL C T hskew horth hexp hclosed hsup A₁ A₂ hA₁ hA₂ i
  have hCurr2_zero : (∑ i : OrderedModeIdx M M_cut K_cut, ∫ p, Curr2 i p ∂(jointCellMeasure M C)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← integral_finsetSum Finset.univ fun σ _ =>
      jointSmoothPoly_integrable M hR hL C (jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup _ _ _)]
    have hpt0 : (fun p => ∑ σ : Bool, Curr2 (a, (σ, k)) p) = fun _ => 0 := funext fun p =>
      paired_bool_double_jointCurrent_eq_zero M C h T horth hclosed A₁ A₂ a k (fun _ => A₁) (fun _ => A₂) (fun _ => A_coords) p
    rw [hpt0, integral_zero]
  have hmode_err := fun i => hmode_raw β h hβ hh R L m hR hL C T hskew horth hexp hspan hclosed hsup
    A₁ A₂ hA₁ hA₂ hunit hM_pos hK hMm hKL1 i
  -- Combine `covclaim_contact_sum_sub_le`, `hCurr2_zero`, and `hmode_err`!
  have hcov_con := covclaim_contact_sum_sub_le M T hskew horth hclosed hT_cas (m := m) hR hL hM_pos hK (by linarith only [hh] : 0 ≤ v)
    A₁ A₂ hA₁ hA₂ hunit
  have hrew_sum :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i) -
          ∫ p, jointDeriv M C h T (g_i i) (hg_i i) (fun c => g_i i (subcellShiftSite R c (0, 0))) (dSg i)
            (jointDeriv M C h T (f_i i) (hf_i i) (fun c => f_i i (subcellShiftSite R c (0, 0))) (dSf i) J_A) p
            ∂(jointCellMeasure M C))) =
      (∑ i : OrderedModeIdx M M_cut K_cut,
        (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i) - c_cov i)) -
      (∑ i : OrderedModeIdx M M_cut K_cut, ∫ p, Curr2 i p ∂(jointCellMeasure M C)) +
      (∑ i : OrderedModeIdx M M_cut K_cut, (-(∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)) -
        ∫ p, E_rdet1 i p ∂(jointCellMeasure M C))) +
      (∑ i : OrderedModeIdx M M_cut K_cut, -(∫ p, E_rnoise1 i p ∂(jointCellMeasure M C))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hint_eq i]; ring
  rw [hrew_sum, hCurr2_zero, sub_zero]
  have hS1 : (∑ i : OrderedModeIdx M M_cut K_cut, (-(∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C)) -
      ∫ p, E_rdet1 i p ∂(jointCellMeasure M C))) ≤
      10 ^ 9 * (M.dim : ℝ) * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * annulus2PiT M_cut K_cut := by
    calc _ ≤ ∑ i : OrderedModeIdx M M_cut K_cut, (10 ^ 9 * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * ((orderedModeFreq i) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun i _ => by
            have h := (hmode_err i).1
            have ha := neg_le_abs (∫ p, E_rdet0 i p.1 ∂(jointCellMeasure M C))
            have hb := neg_le_abs (∫ p, E_rdet1 i p ∂(jointCellMeasure M C))
            linarith only [h, ha, hb]
      _ = 10 ^ 9 * (H_sc + M_sc * (1 + M_sc ^ 2)) * α * ∑ i, ((orderedModeFreq i) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ = _ := by rw [sum_orderedModeFreq_inv_sq_eq_29]; ring
  have hS2 : (∑ i : OrderedModeIdx M M_cut K_cut, -(∫ p, E_rnoise1 i p ∂(jointCellMeasure M C))) ≤
      10 ^ 6 * (M.dim : ℝ) * E_sc * C_op * (K_cut / (L : ℝ)) := by
    calc _ ≤ ∑ i : OrderedModeIdx M M_cut K_cut, (140000 * E_sc * C_op * (L : ℝ)⁻¹ * (orderedModeFreq i)⁻¹) :=
          Finset.sum_le_sum fun i _ => (neg_le_abs _).trans (hmode_err i).2
      _ = (140000 * E_sc * C_op * (L : ℝ)⁻¹) * ∑ i, (orderedModeFreq i)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (140000 * E_sc * C_op * (L : ℝ)⁻¹) * (6 * (M.dim : ℝ) * K_cut) :=
          mul_le_mul_of_nonneg_left (sum_orderedModeFreq_inv_le_29 M hM_pos hK) (by positivity)
      _ ≤ 10 ^ 6 * (M.dim : ℝ) * E_sc * C_op * (K_cut / (L : ℝ)) := by
          have hnn : 0 ≤ (M.dim : ℝ) * E_sc * C_op * (K_cut / (L : ℝ)) := by positivity
          have hrew : (140000 * E_sc * C_op * (L : ℝ)⁻¹) * (6 * (M.dim : ℝ) * K_cut) =
              840000 * ((M.dim : ℝ) * E_sc * C_op * (K_cut / (L : ℝ))) := by ring
          linarith only [hnn, hrew]
  linarith only [hcov_con, hS1, hS2]

end PCMMassGap
