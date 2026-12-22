-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Schur Block Covariances, Finite-Torus Dihedral Averaging, Raw Trace & Reversed-`P` Cycle Bounds

Pure-Lean formalization (standard axioms only) closing the four technical bridges
between `GaussianWickAndSchur30B`, `KineticCompensationAndBulkDrift30B`, and `FullCoeffSpace30B`:

1. **Exact Block-Diagonal Schur Covariance Identification (`multiLayerGauss_schur_block_cov`):**
   - Uses `TorusPeriodizedOperators30B.torus_KC_plus_QstarQC_eq_I` + invertibility of
     `multiLayerSchurBlockDiag` to prove that under `centeredGaussProb (multiLayerFullMatrix spec m s eIdx)`:
     - Every residual layer `r : Fin s` has exact covariance
       `E[Z_r(x)_a Z_{r'}(y)_b] = δ_{a,b} δ_{r,r'} torusC fam (s - 1 - r) (torusDim m L r) x y`.
     - Every cross-covariance between the top layer `X_0` and any residual layer `Z_r` vanishes
       identically (`E[X_0(Y)_a Z_r(x)_b] = 0`).
2. **Finite-Torus Dihedral `D₄` Invariance of `torusK` & Exact 8-Fold Square-Averaged Packets:**
   - Defines `squareSymTorus n g` on `TorusSite n` matching `squareSym : Fin 8 → LatticeSite → LatticeSite`.
   - Proves `torusK_quad_nonneg_and_d4_invariant` directly by finite-torus Schur minimum induction
     using `torus_one_step_schur_quad` + `smoothL5BumpWeight_rev` (no infinite-inverse symmetry needed!).
   - Deduces `torus_dir_sub_K_half_eq_square_averaged_packets`, upgrading the midpoint packet identity
     to the exact 8-fold square-averaged compensated packet `torusSquareAvgQuadPacket` of
     `FullCoeffSpace30B` / `v1.tex:884–902`.
3. **Raw Pre-Compensation Trace `A = -1` & `FullQuadCoeffSpace (fam.m_op / 2)` Limit:**
   - `quadRawAffineCoeff_kineticCompList`: exact finite-radius formula
     `quadRawAffineCoeff (kineticCompList fam h R) = (1/4) ∑_{|z|₁ ≤ R} k_h(z) (z₁² + z₂²)`.
   - `quadRawAffineCoeff_kineticCompList_zero`: equals `-1` identically at `h = 0` for all `R ≥ 1`.
   - `quadRawAffineCoeff_kineticCompList_tendsto_neg_one`: converges to `-1` as `R → ∞` for EVERY `h`
     (confirming `α_h` must always be read BEFORE adding `α_h * kineticCompList`).
   - `kineticCompList_limit_in_FullQuadCoeffSpace`: constructs the exact Cauchy limit of
     `kineticCompList fam h R` in `FullQuadCoeffSpace (fam.m_op / 2)` with explicit tail bound.
4. **Reversed-`P` Weighted Column Sum Bound & Coupled Coarse-Unit Cycle Bound:**
   - `fam_P_col_exp_tsum_le`: `L²`-residue splitting proves
     `∑' x, |fam.P h x y| * exp(fam.m_op * siteDistToCoarse L x y) ≤ L² * fam.C0`.
   - `spanning_tree_inconsistent_edge_cycle_len`: any closed chain of coupled fine/coarse displacements
     `(x ↦ (x - c_L)/L, y ↦ y)` with nonzero integer period shift `m • k` (`k ≠ 0`) has total
     coarse-unit path length `≥ m`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory Filter

/-! ### 1. Exact Block-Diagonal Schur Covariance Identification (`torusC` on Every Residual Layer) -/

/-- Exact Schur-coordinate covariance identities under `centeredGaussProb (multiLayerFullMatrix spec m s eIdx)`:
writing `Z_r(x)_a = X_{r+1}(x)_a - (P_{s-1-r} X_r)(x)_a` for the residual at layer `r : Fin s`,
1. `E[Z_{r₁}(x)_a Z_{r₂}(y)_b] = δ_{a,b} δ_{r₁,r₂} torusC fam (s - 1 - r₁) (torusDim m L r₁) x y`,
2. `E[X_0(Y)_a Z_r(x)_b] = 0` for every top-layer site `Y` and every residual layer `r`. -/
public theorem multiLayerGauss_schur_block_cov
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let schurVal : (Fin D → ℝ) → MultiLayerSchurIdx m L s → Fin M.dim → ℝ :=
      fun z idx a => multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) idx
    (∀ (r₁ r₂ : Fin s) (x : TorusSite (torusDim m L r₁.succ.val))
       (y : TorusSite (torusDim m L r₂.succ.val)) (a b : Fin M.dim),
      ∫ z : Fin D → ℝ,
        schurVal z (Sum.inr ⟨r₁, x⟩) a * schurVal z (Sum.inr ⟨r₂, y⟩) b ∂(centeredGaussProb Q) =
      if a = b then
        if h : r₁ = r₂ then
          torusC fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val) x (h ▸ y)
        else 0
      else 0) ∧
    (∀ (Y : TopUnpinnedSite m) (r : Fin s) (x : TorusSite (torusDim m L r.succ.val)) (a b : Fin M.dim),
      ∫ z : Fin D → ℝ,
        schurVal z (Sum.inl Y) a * schurVal z (Sum.inr ⟨r, x⟩) b ∂(centeredGaussProb Q) = 0) := by
  intro Q schurVal
  obtain ⟨c_min, hc_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_det_pos : 0 < Q.det := (gaussZ_exact_formula Q hQ_herm c_min hc_pos hQ_lo).1
  have hQ_inv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ_det_pos.ne')
  have hm2 := (centeredGaussProb_wick_moments Q Q⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
  -- Scalar precision inverse `Cov_sc`
  obtain ⟨c_sc, hc_sc_pos, hQsc_lo⟩ := multiLayerScalarMatrix_posDef spec m s
  have hQsc_herm := multiLayerScalarMatrix_isHermitian spec m s
  let eSc := Fintype.equivFin (MultiLayerUnpinnedSite m L s)
  let Qsc_fin := Matrix.reindex eSc eSc (multiLayerScalarMatrix spec m s)
  have hQsc_fin_herm : Qsc_fin.IsHermitian := by
    ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Qsc_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hQsc_herm (eSc.symm i)) (eSc.symm j)
    simpa [Matrix.conjTranspose_apply] using this
  have hQsc_fin_lo : ∀ v : Fin _ → ℝ, c_sc * (∑ i, v i ^ 2) ≤ dotProduct v (Qsc_fin *ᵥ v) := by
    intro v
    have h1 := hQsc_lo (fun p => v (eSc p))
    have h2 : ∑ i, v i ^ 2 = ∑ p, v (eSc p) ^ 2 := (Equiv.sum_comp eSc (fun i => v i ^ 2)).symm
    have h3 : dotProduct v (Qsc_fin *ᵥ v) =
        dotProduct (fun p => v (eSc p)) (multiLayerScalarMatrix spec m s *ᵥ fun p => v (eSc p)) := by
      simp only [dotProduct, Matrix.mulVec, Qsc_fin]
      rw [← Equiv.sum_comp eSc]
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1; rw [← Equiv.sum_comp eSc]
      refine Finset.sum_congr rfl fun q _ => by simp [Matrix.reindex_apply]
    rw [h2, h3]; exact h1
  have hQsc_fin_det : 0 < Qsc_fin.det := (gaussZ_exact_formula Qsc_fin hQsc_fin_herm c_sc hc_sc_pos hQsc_fin_lo).1
  let Cov_sc : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
    Matrix.reindex eSc.symm eSc.symm Qsc_fin⁻¹
  have hCov_sc_mul : multiLayerScalarMatrix spec m s * Cov_sc = 1 := by
    have hinv := Matrix.mul_nonsing_inv Qsc_fin (isUnit_iff_ne_zero.mpr hQsc_fin_det.ne')
    ext p q
    have hij := congrFun (congrFun hinv (eSc p)) (eSc q)
    simp only [Matrix.mul_apply, Matrix.one_apply, Qsc_fin, Cov_sc, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hij ⊢
    rw [← Equiv.sum_comp eSc] at hij
    simpa [eSc.injective.eq_iff] using hij
  have hQinv_tensor : Q⁻¹ = Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by
    have hmul : Q * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Q, multiLayerFullMatrix, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.one_apply]
      rw [← Equiv.sum_comp eIdx, Fintype.sum_prod_type]
      rcases h1 : eIdx.symm i with ⟨p, a⟩
      rcases h2 : eIdx.symm j with ⟨q, b⟩
      simp only [tensorIdMat, Equiv.symm_apply_apply]
      have hinner : ∀ x : MultiLayerUnpinnedSite m L s,
          (∑ c : Fin M.dim, (if a = c then multiLayerScalarMatrix spec m s p x else 0) *
            (if c = b then Cov_sc x q else 0)) =
          if a = b then multiLayerScalarMatrix spec m s p x * Cov_sc x q else 0 := by
        intro x
        rw [Finset.sum_eq_single a]
        · by_cases hab : a = b <;> simp [hab]
        · intro c _ hca; simp [Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hinner]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        have hpq := congrFun (congrFun hCov_sc_mul p) q
        simp only [Matrix.mul_apply, Matrix.one_apply] at hpq
        rw [hpq]
        by_cases hpeq : p = q
        · subst hpeq
          have hij : i = j := eIdx.symm.injective (by rw [h1, h2])
          simp [hij]
        · have hij : i ≠ j := fun hc => hpeq (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.fst this)
          simp [hpeq, hij]
      · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
        have hij : i ≠ j := fun hc => hab (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.snd this)
        simp [hij]
    calc Q⁻¹ = Q⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = Q⁻¹ * (Q * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim)) := by rw [hmul]
      _ = (Q⁻¹ * Q) * Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by rw [Matrix.mul_assoc]
      _ = Matrix.reindex eIdx eIdx (tensorIdMat Cov_sc M.dim) := by
          rw [Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hQ_det_pos.ne'), Matrix.one_mul]
  -- Schur congruence `Sᵀ * B * S = Q_sc`, hence `B * (S * Cov_sc * Sᵀ) = 1` AND `(S * Cov_sc * Sᵀ) * B = 1`!
  let S : Matrix (MultiLayerSchurIdx m L s) (MultiLayerUnpinnedSite m L s) ℝ :=
    LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap
  let Sinv : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerSchurIdx m L s) ℝ :=
    LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).symm.toLinearMap
  have hS_Sinv : S * Sinv = 1 := by
    change LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap *
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hSinv_S : Sinv * S = 1 := by
    change LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).symm.toLinearMap *
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m s).toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
  have hcong := multiLayerSchur_matrix_congruence M hL fam spec hbwt m s
  let B := multiLayerSchurBlockDiag fam m s
  let Sig_schur := S * Cov_sc * Sᵀ
  have hB_Sig : B * Sig_schur = 1 := by
    have h1 : Sᵀ * B * S * Cov_sc = 1 := by rw [hcong]; exact hCov_sc_mul
    calc B * Sig_schur
        = (Sinvᵀ * Sᵀ) * (B * S * Cov_sc) * Sᵀ := by
            rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one, Matrix.one_mul]
            simp only [Sig_schur, Matrix.mul_assoc]
      _ = Sinvᵀ * (Sᵀ * B * S * Cov_sc) * Sᵀ := by simp only [Matrix.mul_assoc]
      _ = Sinvᵀ * Sᵀ := by rw [h1, Matrix.mul_one]
      _ = 1 := by rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one]
  have hCov_sc_left : Cov_sc * multiLayerScalarMatrix spec m s = 1 := by
    have hinv := Matrix.nonsing_inv_mul Qsc_fin (isUnit_iff_ne_zero.mpr hQsc_fin_det.ne')
    ext p q
    have hij := congrFun (congrFun hinv (eSc p)) (eSc q)
    simp only [Matrix.mul_apply, Matrix.one_apply, Qsc_fin, Cov_sc, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hij ⊢
    rw [← Equiv.sum_comp eSc] at hij
    simpa [eSc.injective.eq_iff] using hij
  have hSig_B : Sig_schur * B = 1 := by
    have h1 : Cov_sc * Sᵀ * B * S = 1 := by
      calc Cov_sc * Sᵀ * B * S = Cov_sc * (Sᵀ * B * S) := by simp only [Matrix.mul_assoc]
        _ = Cov_sc * multiLayerScalarMatrix spec m s := by rw [hcong]
        _ = 1 := hCov_sc_left
    calc Sig_schur * B
        = S * Cov_sc * Sᵀ * B * (S * Sinv) := by rw [hS_Sinv, Matrix.mul_one]
      _ = S * (Cov_sc * Sᵀ * B * S) * Sinv := by simp only [Matrix.mul_assoc]
      _ = S * (1 : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ) * Sinv := by rw [h1]
      _ = 1 := by rw [Matrix.mul_one, hS_Sinv]
  -- General bilinear Schur expectation formula: `E[schurVal i a * schurVal j b] = δ_{a,b} Sig_schur i j`!
  have hschur_exp : ∀ (i j : MultiLayerSchurIdx m L s) (a b : Fin M.dim),
      ∫ z : Fin D → ℝ, schurVal z i a * schurVal z j b ∂(centeredGaussProb Q) =
      if a = b then Sig_schur i j else 0 := by
    intro i j a b
    have hlin : ∀ (z : Fin D → ℝ) (k : MultiLayerSchurIdx m L s) (c : Fin M.dim),
        schurVal z k c = ∑ p : MultiLayerUnpinnedSite m L s, S k p * z (eIdx (p, c)) := by
      intro z k c
      have hmv := congrFun (LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m s).toLinearMap
        (fun p => z (eIdx (p, c)))) k
      exact hmv.symm
    have hprod_eq : (fun z : Fin D → ℝ => schurVal z i a * schurVal z j b) =
        fun z => ∑ p : MultiLayerUnpinnedSite m L s, ∑ q : MultiLayerUnpinnedSite m L s,
          (S i p * S j q) * (z (eIdx (p, a)) * z (eIdx (q, b))) := by
      ext z
      rw [hlin z i a, hlin z j b, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hprod_eq,
      integral_finsetSum (s := Finset.univ)
        (f := fun p (z : Fin D → ℝ) => ∑ q : MultiLayerUnpinnedSite m L s,
          (S i p * S j q) * (z (eIdx (p, a)) * z (eIdx (q, b))))
        (fun p _ => integrable_finsetSum (s := Finset.univ)
          (f := fun q (z : Fin D → ℝ) => (S i p * S j q) * (z (eIdx (p, a)) * z (eIdx (q, b))))
          (fun q _ => (hm2 _ _).1.const_mul _))]
    have hinner : ∀ p : MultiLayerUnpinnedSite m L s,
        (∫ z : Fin D → ℝ, ∑ q : MultiLayerUnpinnedSite m L s,
          (S i p * S j q) * (z (eIdx (p, a)) * z (eIdx (q, b))) ∂(centeredGaussProb Q)) =
        ∑ q : MultiLayerUnpinnedSite m L s,
          (S i p * S j q) * (if a = b then Cov_sc p q else 0) := by
      intro p
      rw [integral_finsetSum (s := Finset.univ)
        (f := fun q (z : Fin D → ℝ) => (S i p * S j q) * (z (eIdx (p, a)) * z (eIdx (q, b))))
        (fun q _ => (hm2 _ _).1.const_mul _)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_const_mul, (hm2 _ _).2, hQinv_tensor, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rfl
    simp_rw [hinner]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      dsimp only [Sig_schur]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => by ring
    · simp [hab]
  -- Identify the `Sum.inr` columns of `Sig_schur` using `torus_KC_plus_QstarQC_eq_I` + `hSig_B`!
  have hcol_inr : ∀ (i : MultiLayerSchurIdx m L s) (r : Fin s)
      (y : TorusSite (torusDim m L r.succ.val)),
      Sig_schur i (Sum.inr ⟨r, y⟩) =
        match i with
        | Sum.inl _ => 0
        | Sum.inr ⟨r₁, x⟩ =>
            if h : r₁ = r then
              torusC fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val) x (h ▸ y)
            else 0 := by
    intro i r y
    let v_C : MultiLayerSchurIdx m L s → ℝ := fun k =>
      match k with
      | Sum.inl _ => 0
      | Sum.inr ⟨r₁, x⟩ =>
          if h : r₁ = r then
            torusC fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val) x (h ▸ y)
          else 0
    -- Verify `B *ᵥ v_C = Pi.single (Sum.inr ⟨r, y⟩) 1` directly via `torus_KC_plus_QstarQC_eq_I`!
    have hBv : B *ᵥ v_C = Pi.single (Sum.inr ⟨r, y⟩) (1 : ℝ) := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [Fintype.sum_sum_type]
      have hl0 : (∑ Y : TopUnpinnedSite m, B k (Sum.inl Y) * v_C (Sum.inl Y)) = 0 :=
        Finset.sum_eq_zero fun _ _ => by simp [v_C]
      rw [hl0, zero_add, Fintype.sum_sigma]
      have hr_only : (∑ r₁ : Fin s, ∑ x : TorusSite (torusDim m L r₁.succ.val),
            B k (Sum.inr ⟨r₁, x⟩) * v_C (Sum.inr ⟨r₁, x⟩)) =
          ∑ x : TorusSite (torusDim m L r.succ.val),
            B k (Sum.inr ⟨r, x⟩) * torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x y := by
        rw [Finset.sum_eq_single r]
        · refine Finset.sum_congr rfl fun x _ => by dsimp only [v_C]; simp only [↓reduceDIte]
        · intro r₁ _ hr₁
          exact Finset.sum_eq_zero fun x _ => by dsimp only [v_C]; simp [hr₁]
        · intro h; exact absurd (Finset.mem_univ r) h
      rw [hr_only]
      cases k with
      | inl Y =>
        have h0 : (∑ x : TorusSite (torusDim m L r.succ.val),
            B (Sum.inl Y) (Sum.inr ⟨r, x⟩) *
              torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x y) = 0 :=
          Finset.sum_eq_zero fun _ _ => by simp [B, multiLayerSchurBlockDiag]
        rw [h0]; simp
      | inr rx =>
        rcases rx with ⟨r₁, x₁⟩
        by_cases hr1 : r₁ = r
        · subst hr1
          have hdiag : ∀ x : TorusSite (torusDim m L r₁.succ.val),
              B (Sum.inr ⟨r₁, x₁⟩) (Sum.inr ⟨r₁, x⟩) =
              torusK fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val * L) x₁ x +
                ∑ Y : TorusSite (torusDim m L r₁.castSucc.val),
                  torusQ smoothL5Profile1D L (torusDim m L r₁.castSucc.val) Y x₁ *
                  torusQ smoothL5Profile1D L (torusDim m L r₁.castSucc.val) Y x := fun x => by
            dsimp only [B, multiLayerSchurBlockDiag]; simp only [↓reduceDIte]
          simp_rw [hdiag]
          have hinv_id := torus_KC_plus_QstarQC_eq_I hL fam (s - 1 - r₁.val)
            (torusDim m L r₁.castSucc.val) x₁ y
          have hsplit : (∑ x : TorusSite (torusDim m L r₁.succ.val),
              (torusK fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val * L) x₁ x +
                ∑ Y : TorusSite (torusDim m L r₁.castSucc.val),
                  torusQ smoothL5Profile1D L (torusDim m L r₁.castSucc.val) Y x₁ *
                  torusQ smoothL5Profile1D L (torusDim m L r₁.castSucc.val) Y x) *
                torusC fam (s - 1 - r₁.val) (torusDim m L r₁.castSucc.val) x y) =
              if x₁ = y then 1 else 0 := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            exact hinv_id
          rw [hsplit]
          by_cases hxy : x₁ = y
          · subst hxy; simp
          · simp [hxy]
        · have h0 : (∑ x : TorusSite (torusDim m L r.succ.val),
              B (Sum.inr ⟨r₁, x₁⟩) (Sum.inr ⟨r, x⟩) *
                torusC fam (s - 1 - r.val) (torusDim m L r.castSucc.val) x y) = 0 :=
            Finset.sum_eq_zero fun x _ => by dsimp only [B, multiLayerSchurBlockDiag]; simp [hr1]
          rw [h0]
          have hne : (Sum.inr ⟨r₁, x₁⟩ : MultiLayerSchurIdx m L s) ≠ Sum.inr ⟨r, y⟩ := by
            intro hc; exact hr1 (congrArg Sigma.fst (Sum.inr.inj hc))
          simp [hne]
    have hmul_Sig := congrArg (fun u => (Sig_schur *ᵥ u) i) hBv
    rw [Matrix.mulVec_mulVec, hSig_B, Matrix.one_mulVec] at hmul_Sig
    have hrhs : (Sig_schur *ᵥ Pi.single (Sum.inr ⟨r, y⟩) (1 : ℝ)) i = Sig_schur i (Sum.inr ⟨r, y⟩) := by
      simp [Matrix.mulVec_single]
    rw [hrhs] at hmul_Sig
    exact hmul_Sig.symm
  refine ⟨fun r₁ r₂ x y a b => ?_, fun Y r x a b => ?_⟩
  · rw [hschur_exp (Sum.inr ⟨r₁, x⟩) (Sum.inr ⟨r₂, y⟩) a b, hcol_inr (Sum.inr ⟨r₁, x⟩) r₂ y]
  · rw [hschur_exp (Sum.inl Y) (Sum.inr ⟨r, x⟩) a b, hcol_inr (Sum.inl Y) r x]
    split_ifs <;> rfl

/-! ### 2. Finite-Torus Dihedral `D₄` Invariance of `torusK` & Exact 8-Fold Square-Averaged Packets -/

/-- Action of the 8 square symmetries `Fin 8` on `TorusSite n`, matching `squareSym` verbatim. -/
def squareSymTorus (n : ℕ) : Fin 8 → TorusSite n → TorusSite n
  | ⟨0, _⟩, p => (p.1, p.2)
  | ⟨1, _⟩, p => (-p.2, p.1)
  | ⟨2, _⟩, p => (-p.1, -p.2)
  | ⟨3, _⟩, p => (p.2, -p.1)
  | ⟨4, _⟩, p => (p.1, -p.2)
  | ⟨5, _⟩, p => (p.2, p.1)
  | ⟨6, _⟩, p => (-p.1, p.2)
  | ⟨7, _⟩, p => (-p.2, -p.1)

/-- Group inverse on `Fin 8` for `squareSym` / `squareSymTorus`. -/
def squareSymInv : Fin 8 → Fin 8
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨3, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨4, by decide⟩
  | ⟨5, _⟩ => ⟨5, by decide⟩
  | ⟨6, _⟩ => ⟨6, by decide⟩
  | ⟨7, _⟩ => ⟨7, by decide⟩

private lemma squareSymTorus_inv_left (n : ℕ) (g : Fin 8) (p : TorusSite n) :
    squareSymTorus n (squareSymInv g) (squareSymTorus n g p) = p := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv]

private lemma squareSymTorus_inv_right (n : ℕ) (g : Fin 8) (p : TorusSite n) :
    squareSymTorus n g (squareSymTorus n (squareSymInv g) p) = p := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> simp [squareSymTorus, squareSymInv]

private def squareSymTorusEquiv (n : ℕ) (g : Fin 8) : TorusSite n ≃ TorusSite n where
  toFun := squareSymTorus n g
  invFun := squareSymTorus n (squareSymInv g)
  left_inv := squareSymTorus_inv_left n g
  right_inv := squareSymTorus_inv_right n g

private lemma squareSymTorus_add (n : ℕ) (g : Fin 8) (p q : TorusSite n) :
    squareSymTorus n g (p + q) = squareSymTorus n g p + squareSymTorus n g q := by
  fin_cases g <;> rcases p with ⟨p1, p2⟩ <;> rcases q with ⟨q1, q2⟩ <;>
    exact Prod.ext (by simp [squareSymTorus]; try ring) (by simp [squareSymTorus]; try ring)

private lemma projTorus_squareSym (n : ℕ) (g : Fin 8) (z : LatticeSite) :
    projTorus n (squareSym g z) = squareSymTorus n g (projTorus n z) := by
  fin_cases g <;> rcases z with ⟨z1, z2⟩ <;> simp [squareSym, squareSymTorus, projTorus]

/-- Fine-grid offset `(d₁, d₂)` (`L - 1` in each reflected output coordinate, `0` otherwise)
so `x ↦ squareSymTorus (m * L) g x + L • b + d` intertwines `torusQ`! -/
private def squareSymFineShift (m L : ℕ) : Fin 8 → TorusSite (m * L)
  | ⟨0, _⟩ => (0, 0)
  | ⟨1, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), 0)
  | ⟨2, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨3, _⟩ => (0, ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨4, _⟩ => (0, ((L - 1 : ℕ) : ZMod (m * L)))
  | ⟨5, _⟩ => (0, 0)
  | ⟨6, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), 0)
  | ⟨7, _⟩ => (((L - 1 : ℕ) : ZMod (m * L)), ((L - 1 : ℕ) : ZMod (m * L)))

/-- In-block permutation `Fin L × Fin L ≃ Fin L × Fin L` induced by `g : Fin 8`. -/
private def squareSymBlockPerm (L : ℕ) : Fin 8 → (Fin L × Fin L ≃ Fin L × Fin L)
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ =>
      { toFun := fun p => (Fin.rev p.2, p.1)
        invFun := fun p => (p.2, Fin.rev p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨2, _⟩ =>
      { toFun := fun p => (Fin.rev p.1, Fin.rev p.2)
        invFun := fun p => (Fin.rev p.1, Fin.rev p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨3, _⟩ =>
      { toFun := fun p => (p.2, Fin.rev p.1)
        invFun := fun p => (Fin.rev p.2, p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨4, _⟩ =>
      { toFun := fun p => (p.1, Fin.rev p.2)
        invFun := fun p => (p.1, Fin.rev p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨5, _⟩ => Equiv.prodComm (Fin L) (Fin L)
  | ⟨6, _⟩ =>
      { toFun := fun p => (Fin.rev p.1, p.2)
        invFun := fun p => (Fin.rev p.1, p.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }
  | ⟨7, _⟩ =>
      { toFun := fun p => (Fin.rev p.2, Fin.rev p.1)
        invFun := fun p => (Fin.rev p.2, Fin.rev p.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, b⟩ => by simp }

private lemma smoothL5BumpWeight_squareSymBlockPerm (L : ℕ) (g : Fin 8) (p : Fin L × Fin L) :
    smoothL5BumpWeight L (squareSymBlockPerm L g p) = smoothL5BumpWeight L p := by
  have hswap : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.2, q.1) = smoothL5BumpWeight L q := fun q => by
    unfold smoothL5BumpWeight; ring
  have hrev1 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (Fin.rev q.1, q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).1
  have hrev2 : ∀ q : Fin L × Fin L, smoothL5BumpWeight L (q.1, Fin.rev q.2) = smoothL5BumpWeight L q :=
    fun q => (smoothL5BumpWeight_rev L q).2
  fin_cases g
  · rfl
  · exact (hrev1 (p.2, p.1)).trans (hswap p)
  · exact (hrev1 (p.1, Fin.rev p.2)).trans (hrev2 p)
  · exact (hrev2 (p.2, p.1)).trans (hswap p)
  · exact hrev2 p
  · exact hswap p
  · exact hrev1 p
  · exact (hrev1 (p.2, Fin.rev p.1)).trans ((hrev2 (p.2, p.1)).trans (hswap p))

private lemma zmod_mul_L_lift_add (m L : ℕ) [NeZero m] [NeZero L] (a b : ZMod m) :
    (((a + b).val * L : ℕ) : ZMod (m * L)) =
      ((a.val * L : ℕ) : ZMod (m * L)) + ((b.val * L : ℕ) : ZMod (m * L)) := by
  have h1 : (a.val + b.val) % m = (a + b).val := (ZMod.val_add a b).symm
  have h2 : ∃ q : ℕ, a.val + b.val = (a + b).val + m * q :=
    ⟨(a.val + b.val) / m, by rw [← h1, Nat.mod_add_div]⟩
  rcases h2 with ⟨q, hq⟩
  have hmul : (a.val + b.val) * L = (a + b).val * L + (m * L) * q := by nlinarith
  have hcast := congrArg (fun k : ℕ => (k : ZMod (m * L))) hmul
  rw [Nat.cast_add, Nat.cast_mul (m * L) q, ZMod.natCast_self, zero_mul, add_zero] at hcast
  rw [← hcast]
  push_cast; ring

private lemma zmod_mul_L_lift_neg (m L : ℕ) [NeZero m] [NeZero L] (a : ZMod m) :
    (((-a).val * L : ℕ) : ZMod (m * L)) = -((a.val * L : ℕ) : ZMod (m * L)) := by
  have h := zmod_mul_L_lift_add m L a (-a)
  simp only [add_neg_cancel, ZMod.val_zero, zero_mul, Nat.cast_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma zmod_fin_rev_cast (m L : ℕ) [NeZero L] (r : Fin L) :
    (((Fin.rev r).val : ℕ) : ZMod (m * L)) =
      (((L - 1 : ℕ) : ZMod (m * L))) - ((r.val : ℕ) : ZMod (m * L)) := by
  have h : (Fin.rev r).val + r.val = L - 1 := by
    simp only [Fin.val_rev]; have := r.isLt; omega
  have hcast := congrArg (fun k : ℕ => (k : ZMod (m * L))) h
  push_cast at hcast
  exact eq_sub_of_add_eq hcast

/-- Fine torus site `L * Y + p` inside block `Y : TorusSite m` at offset `p : Fin L × Fin L`. -/
private def torusBlockSite (m L : ℕ) (Y : TorusSite m) (p : Fin L × Fin L) : TorusSite (m * L) :=
  (((Y.1.val * L + p.1.val : ℕ) : ZMod (m * L)), ((Y.2.val * L + p.2.val : ℕ) : ZMod (m * L)))

private lemma torusBlockSite_squareSym {m L : ℕ} [NeZero m] [NeZero L]
    (g : Fin 8) (b : TorusSite m) (Y : TorusSite m) (p : Fin L × Fin L) :
    let bL : TorusSite (m * L) := (((b.1.val * L : ℕ) : ZMod (m * L)), ((b.2.val * L : ℕ) : ZMod (m * L)))
    torusBlockSite m L (squareSymTorus m g Y + b) (squareSymBlockPerm L g p) =
      squareSymTorus (m * L) g (torusBlockSite m L Y p) + bL + squareSymFineShift m L g := by
  intro bL
  fin_cases g <;>
  · rcases Y with ⟨Y1, Y2⟩; rcases b with ⟨b1, b2⟩; rcases p with ⟨p1, p2⟩
    unfold torusBlockSite squareSymTorus squareSymBlockPerm squareSymFineShift
    dsimp only [bL, Equiv.coe_fn_mk, Equiv.refl_apply, Equiv.prodComm_apply,
      Prod.mk_add_mk, Prod.swap_prod_mk]
    ext <;>
    · simp only [Nat.cast_add, zmod_mul_L_lift_add, zmod_mul_L_lift_neg, zmod_fin_rev_cast]
      simp only [Nat.cast_mul]
      ring

private lemma torusDirichletEnergy_d4_shift (n : ℕ) [NeZero n]
    (g : Fin 8) (b : TorusSite n) (v : TorusSite n → ℝ) :
    torusDirichletEnergy n (fun Y => v (squareSymTorus n g Y + b)) = torusDirichletEnergy n v := by
  have hstep_sum : ∀ st : TorusSite n,
      (∑ x : TorusSite n, (v (x + (-st)) - v x) ^ 2) = ∑ x : TorusSite n, (v (x + st) - v x) ^ 2 := by
    intro st
    let e : TorusSite n ≃ TorusSite n := Equiv.addRight (-st)
    rw [← e.sum_comp (fun x => (v (x + st) - v x) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (v (x + -st) - v x) ^ 2 = (v (x + -st + st) - v (x + -st)) ^ 2
    have h1 : x + -st + st = x := by abel
    rw [h1]; ring
  have hreidx : ∀ (st : TorusSite n),
      (∑ x : TorusSite n, (v (squareSymTorus n g (x + st) + b) - v (squareSymTorus n g x + b)) ^ 2) =
      ∑ y : TorusSite n, (v (y + squareSymTorus n g st) - v y) ^ 2 := by
    intro st
    let e : TorusSite n ≃ TorusSite n := (squareSymTorusEquiv n g).trans (Equiv.addRight b)
    rw [← e.sum_comp (fun y => (v (y + squareSymTorus n g st) - v y) ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (v (squareSymTorus n g (x + st) + b) - v (squareSymTorus n g x + b)) ^ 2 =
      (v (squareSymTorus n g x + b + squareSymTorus n g st) - v (squareSymTorus n g x + b)) ^ 2
    rw [squareSymTorus_add]
    have hadd : squareSymTorus n g x + squareSymTorus n g st + b =
        squareSymTorus n g x + b + squareSymTorus n g st := by abel
    rw [hadd]
  unfold torusDirichletEnergy
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hreidx (stepX n), hreidx (stepY n)]
  fin_cases g
  · rfl
  · have h1 : squareSymTorus n ⟨1, by decide⟩ (stepX n) = stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨1, by decide⟩ (stepY n) = -stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepX n), add_comm]
  · have h1 : squareSymTorus n ⟨2, by decide⟩ (stepX n) = -stepX n := by
      simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨2, by decide⟩ (stepY n) = -stepY n := by
      simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepX n), hstep_sum (stepY n)]
  · have h1 : squareSymTorus n ⟨3, by decide⟩ (stepX n) = -stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨3, by decide⟩ (stepY n) = stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepY n), add_comm]
  · have h1 : squareSymTorus n ⟨4, by decide⟩ (stepX n) = stepX n := by
      simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨4, by decide⟩ (stepY n) = -stepY n := by
      simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepY n)]
  · have h1 : squareSymTorus n ⟨5, by decide⟩ (stepX n) = stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨5, by decide⟩ (stepY n) = stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, add_comm]
  · have h1 : squareSymTorus n ⟨6, by decide⟩ (stepX n) = -stepX n := by
      simp [squareSymTorus, stepX]
    have h2 : squareSymTorus n ⟨6, by decide⟩ (stepY n) = stepY n := by
      simp [squareSymTorus, stepY]
    rw [h1, h2, hstep_sum (stepX n)]
  · have h1 : squareSymTorus n ⟨7, by decide⟩ (stepX n) = -stepY n := by
      simp [squareSymTorus, stepX, stepY]
    have h2 : squareSymTorus n ⟨7, by decide⟩ (stepY n) = -stepX n := by
      simp [squareSymTorus, stepX, stepY]
    rw [h1, h2, hstep_sum (stepX n), hstep_sum (stepY n), add_comm]

/-- **Exact Nonnegativity & Full Finite-Torus Dihedral `D₄` + Translation Invariance of `torusK`:**
for EVERY `L ≥ 6`, `fam`, `h : ℕ`, `m ≥ 1`, `g : Fin 8`, `b : TorusSite m`, and `v : TorusSite m → ℝ`:
1. `0 ≤ ⟨v, torusK fam h m v⟩`,
2. `⟨v ∘ (g · + b), torusK fam h m (v ∘ (g · + b))⟩ = ⟨v, torusK fam h m v⟩`!
Proved purely on finite tori via `torus_one_step_schur_quad` + `smoothL5BumpWeight_rev`! -/
public theorem torusK_quad_nonneg_and_d4_invariant {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    (∀ (m : ℕ) [NeZero m] (v : TorusSite m → ℝ),
      0 ≤ ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam h m Y Z * v Z) ∧
    (∀ (m : ℕ) [NeZero m] (g : Fin 8) (b : TorusSite m) (v : TorusSite m → ℝ),
      (∑ Y : TorusSite m, ∑ Z : TorusSite m,
        v (squareSymTorus m g Y + b) * torusK fam h m Y Z * v (squareSymTorus m g Z + b)) =
      ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam h m Y Z * v Z) := by
  induction h with
  | zero =>
    refine ⟨fun m _ v => ?_, fun m _ g b v => ?_⟩
    · rw [torusK_zero_quad fam m v]
      unfold torusDirichletEnergy
      exact Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [torusK_zero_quad fam m _, torusK_zero_quad fam m v]
      exact torusDirichletEnergy_d4_shift m g b v
  | succ h ih =>
    have hnn : ∀ (m : ℕ) [NeZero m] (v : TorusSite m → ℝ),
        0 ≤ ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam (h + 1) m Y Z * v Z := by
      intro m _ v
      let Pv : TorusSite (m * L) → ℝ := fun x => ∑ Y : TorusSite m, torusP fam h m x Y * v Y
      have hsch := torus_one_step_schur_quad hL fam h m Pv v
      dsimp only [] at hsch
      have hres0 : ∀ x : TorusSite (m * L), Pv x - ∑ Y : TorusSite m, torusP fam h m x Y * v Y = 0 :=
        fun x => sub_self _
      simp_rw [hres0, zero_mul, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, add_zero] at hsch
      have h1 := ih.1 (m * L) Pv
      have h2 : 0 ≤ ∑ Y : TorusSite m, (v Y - ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * Pv x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hle_dir : ∀ (m : ℕ) [NeZero m] (g : Fin 8) (b : TorusSite m) (v : TorusSite m → ℝ),
        (∑ Y : TorusSite m, ∑ Z : TorusSite m,
          v (squareSymTorus m g Y + b) * torusK fam (h + 1) m Y Z * v (squareSymTorus m g Z + b)) ≤
        ∑ Y : TorusSite m, ∑ Z : TorusSite m, v Y * torusK fam (h + 1) m Y Z * v Z := by
      intro m _ g b v
      let v' : TorusSite m → ℝ := fun Y => v (squareSymTorus m g Y + b)
      let Pv : TorusSite (m * L) → ℝ := fun x => ∑ Y : TorusSite m, torusP fam h m x Y * v Y
      let bL : TorusSite (m * L) := (((b.1.val * L : ℕ) : ZMod (m * L)), ((b.2.val * L : ℕ) : ZMod (m * L)))
      let shiftF : TorusSite (m * L) := bL + squareSymFineShift m L g
      let u' : TorusSite (m * L) → ℝ := fun x => Pv (squareSymTorus (m * L) g x + shiftF)
      -- Upper bound at `v'`: `E(h+1, v') ≤ E(h, u') + ‖v' - Q u'‖²`
      have hsch_v' := torus_one_step_schur_quad hL fam h m u' v'
      dsimp only [] at hsch_v'
      have hres_nn := ih.1 (m * L) (fun x => u' x - ∑ Y : TorusSite m, torusP fam h m x Y * v' Y)
      have hQr_nn : 0 ≤ ∑ Y : TorusSite m, (∑ x : TorusSite (m * L),
          torusQ smoothL5Profile1D L m Y x * (u' x - ∑ Z : TorusSite m, torusP fam h m x Z * v' Z)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      -- Exact equality at `v` with `Pv`: `E(h+1, v) = E(h, Pv) + ‖v - Q Pv‖²`
      have hsch_v := torus_one_step_schur_quad hL fam h m Pv v
      dsimp only [] at hsch_v
      have hres0 : ∀ x : TorusSite (m * L), Pv x - ∑ Y : TorusSite m, torusP fam h m x Y * v Y = 0 :=
        fun x => sub_self _
      simp_rw [hres0, zero_mul, mul_zero, Finset.sum_const_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, add_zero] at hsch_v
      -- By IH, `E(h, u') = E(h, Pv)`
      have hE_eq : (∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), u' x * torusK fam h (m * L) x y * u' y) =
          ∑ x : TorusSite (m * L), ∑ y : TorusSite (m * L), Pv x * torusK fam h (m * L) x y * Pv y :=
        ih.2 (m * L) g shiftF Pv
      -- By `torusBlockSite_squareSym` + `smoothL5BumpWeight_squareSymBlockPerm`, `Q u' Y = Q Pv (g Y + b)`!
      have hQ_eq : ∀ Y : TorusSite m,
          (∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u' x) =
          ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m (squareSymTorus m g Y + b) x * Pv x := by
        intro Y
        rw [torusQ_apply_eq hL m Y u', torusQ_apply_eq hL m (squareSymTorus m g Y + b) Pv]
        change (∑ p : Fin L × Fin L, smoothL5BumpWeight L p * u' (torusBlockSite m L Y p)) =
          ∑ p : Fin L × Fin L, smoothL5BumpWeight L p * Pv (torusBlockSite m L (squareSymTorus m g Y + b) p)
        rw [← (squareSymBlockPerm L g).sum_comp
          (fun p => smoothL5BumpWeight L p * Pv (torusBlockSite m L (squareSymTorus m g Y + b) p))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [smoothL5BumpWeight_squareSymBlockPerm L g p, torusBlockSite_squareSym g b Y p]
        congr 1; dsimp only [u', shiftF, bL]; congr 1; abel
      have hobs_eq : (∑ Y : TorusSite m, (v' Y - ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * u' x) ^ 2) =
          ∑ Y : TorusSite m, (v Y - ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * Pv x) ^ 2 := by
        simp_rw [hQ_eq]
        let e : TorusSite m ≃ TorusSite m := (squareSymTorusEquiv m g).trans (Equiv.addRight b)
        exact e.sum_comp (fun Y => (v Y - ∑ x : TorusSite (m * L), torusQ smoothL5Profile1D L m Y x * Pv x) ^ 2)
      linarith
    refine ⟨hnn, fun m _ g b v => le_antisymm (hle_dir m g b v) ?_⟩
    -- Apply `hle_dir` with `g⁻¹` and `-g⁻¹ b` to `v' := v ∘ (g · + b)`!
    let v' : TorusSite m → ℝ := fun Y => v (squareSymTorus m g Y + b)
    let b' : TorusSite m := -(squareSymTorus m (squareSymInv g) b)
    have hback : ∀ Y : TorusSite m, v' (squareSymTorus m (squareSymInv g) Y + b') = v Y := by
      intro Y
      dsimp only [v', b']
      rw [squareSymTorus_add, squareSymTorus_inv_right]
      have hneg : squareSymTorus m g (-squareSymTorus m (squareSymInv g) b) = -b := by
        have h1 : squareSymTorus m g (squareSymTorus m (squareSymInv g) b + -squareSymTorus m (squareSymInv g) b) = 0 := by
          rw [add_neg_cancel]; fin_cases g <;> simp [squareSymTorus]
        rw [squareSymTorus_add, squareSymTorus_inv_right] at h1
        exact eq_neg_of_add_eq_zero_right h1
      rw [hneg]; congr 1; abel
    have hrev := hle_dir m (squareSymInv g) b' v'
    simp_rw [hback] at hrev
    exact hrev

/-- Exact 8-fold square-averaged compensated degree-2 quadratic packet on `TorusSite n`,
matching `FullCoeffSpace30B.quadSubstKernel` and `v1.tex:884–902` verbatim! -/
noncomputable def torusSquareAvgQuadPacket (n : ℕ) [NeZero n] (v : TorusSite n → ℝ)
    (o : TorusSite n) (r s : LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * ∑ g : Fin 8,
      (v (o + projTorus n (squareSym g r)) - v o) * (v (o + projTorus n (squareSym g s)) - v o) -
    ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) *
      ((1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (o + projTorus n e) - v o) ^ 2)

/-- **Exact 8-Fold Square-Averaged Midpoint Packet Identity for `(Dir - K_h) / 2`:**
averaging `torus_dir_sub_K_half_eq_midpoint_packets` over `g : Fin 8` using `torusK_quad_nonneg_and_d4_invariant`
replaces the single-orientation packet `torusQuadPacket` with the exact square-averaged packet
`torusSquareAvgQuadPacket` of `FullCoeffSpace30B` / `v1.tex:884–902`! -/
public theorem torus_dir_sub_K_half_eq_square_averaged_packets {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h n : ℕ) [NeZero n]
    (v : TorusSite n → ℝ) :
    (torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 =
      (1 / 4 : ℝ) * ∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n,
          (torusSquareAvgQuadPacket n v o (midR z) (midR z) +
           torusSquareAvgQuadPacket n v o (midS z) (midS z) -
           2 * torusSquareAvgQuadPacket n v o (midR z) (midS z)) := by
  -- For each `g : Fin 8`, apply `torus_dir_sub_K_half_eq_midpoint_packets` to `v_g := v ∘ g`
  have hvg : ∀ g : Fin 8,
      (torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 =
      (1 / 4 : ℝ) * ∑' z : LatticeSite, fam.K h (0, 0) z *
        ∑ o : TorusSite n,
          (torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midR z) +
           torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midS z) (midS z) -
           2 * torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z)) := by
    intro g
    have hD := torusDirichletEnergy_d4_shift n g 0 v
    have hK := (torusK_quad_nonneg_and_d4_invariant hL fam h).2 n g 0 v
    simp only [add_zero] at hD hK
    rw [← hD, ← hK]
    exact torus_dir_sub_K_half_eq_midpoint_packets hL fam h n (fun y => v (squareSymTorus n g y))
  -- Summability of each `g`-series so `∑ g : Fin 8` commutes with `∑' z`
  have hK_abs : Summable (fun z : LatticeSite => |fam.K h (0, 0) z|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_) (fam_K_exp_tsum fam h (0, 0)).1
    exact le_mul_of_one_le_right (abs_nonneg _)
      (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity)))
  have hK_sq : Summable (fun z : LatticeSite => |fam.K h (0, 0) z| * (latDist (0, 0) z) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_)
      ((fam_K_exp_tsum fam h (0, 0)).1.mul_left (2 / fam.m_op ^ 2))
    have hd : 0 ≤ latDist (0, 0) z := by unfold latDist; positivity
    have hmt : 0 ≤ fam.m_op * latDist (0, 0) z := mul_nonneg fam.hm_op.le hd
    have hexp := Real.sum_le_exp_of_nonneg hmt 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    have hsq : (latDist (0, 0) z) ^ 2 ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist (0, 0) z) := by
      have h1 : (fam.m_op * latDist (0, 0) z) ^ 2 / 2 ≤ Real.exp (fam.m_op * latDist (0, 0) z) := by
        norm_num at hexp; linarith
      have h2 : (latDist (0, 0) z) ^ 2 * fam.m_op ^ 2 ≤ 2 * Real.exp (fam.m_op * latDist (0, 0) z) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos fam.hm_op)]; linarith
    calc |fam.K h (0, 0) z| * (latDist (0, 0) z) ^ 2
        ≤ |fam.K h (0, 0) z| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist (0, 0) z)) :=
          mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
      _ = _ := by ring
  let Mv := ∑ o : TorusSite n, |v o|
  have hMv : ∀ o : TorusSite n, |v o| ≤ Mv := fun o =>
    Finset.single_le_sum (f := fun x : TorusSite n => |v x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ o)
  have hsg : ∀ g : Fin 8, Summable (fun z : LatticeSite => fam.K h (0, 0) z *
      ∑ o : TorusSite n,
        (torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midR z) +
         torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midS z) (midS z) -
         2 * torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z))) := by
    intro g
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((hK_abs.mul_left ((Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2)).add
        (hK_sq.mul_left ((Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2))))
    rw [abs_mul]
    have hsum_bd : |∑ o : TorusSite n,
          (torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midR z) +
           torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midS z) (midS z) -
           2 * torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z))| ≤
        (Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2 * (1 + (latDist (0, 0) z) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ o : TorusSite n, |torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midR z) +
              torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midS z) (midS z) -
              2 * torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z)|
          ≤ ∑ _o : TorusSite n, (2 * Mv) ^ 2 * (1 + (latDist (0, 0) z) ^ 2) := by
            refine Finset.sum_le_sum fun o _ => ?_
            rw [← midpoint_packet_algebra n (fun y => v (squareSymTorus n g y)) o z]
            have hd_sq : ∀ x₁ x₂ : TorusSite n, (v x₁ - v x₂) ^ 2 ≤ (2 * Mv) ^ 2 := fun x₁ x₂ => by
              have h1 : |v x₁ - v x₂| ≤ 2 * Mv := by
                calc _ ≤ |v x₁| + |v x₂| := abs_sub _ _
                  _ ≤ Mv + Mv := add_le_add (hMv _) (hMv _)
                  _ = _ := by ring
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hz_sq : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ (latDist (0, 0) z) ^ 2 := by
              unfold latDist; simp only [zero_sub, abs_neg, Int.cast_add, Int.cast_abs]
              nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
            have h1 := hd_sq (squareSymTorus n g (o + projTorus n (midR z)))
              (squareSymTorus n g (o + projTorus n (midS z)))
            have h2 := hd_sq (squareSymTorus n g (o + stepX n)) (squareSymTorus n g o)
            have h3 := hd_sq (squareSymTorus n g (o + stepY n)) (squareSymTorus n g o)
            have h4 : 0 ≤ ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) *
                (((v (squareSymTorus n g (o + stepX n)) - v (squareSymTorus n g o)) ^ 2 +
                  (v (squareSymTorus n g (o + stepY n)) - v (squareSymTorus n g o)) ^ 2) / 2) := by positivity
            have h5 : ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) *
                (((v (squareSymTorus n g (o + stepX n)) - v (squareSymTorus n g o)) ^ 2 +
                  (v (squareSymTorus n g (o + stepY n)) - v (squareSymTorus n g o)) ^ 2) / 2) ≤
                (latDist (0, 0) z) ^ 2 * (2 * Mv) ^ 2 := by
              have ha : ((v (squareSymTorus n g (o + stepX n)) - v (squareSymTorus n g o)) ^ 2 +
                  (v (squareSymTorus n g (o + stepY n)) - v (squareSymTorus n g o)) ^ 2) / 2 ≤ (2 * Mv) ^ 2 := by
                linarith
              exact mul_le_mul hz_sq ha (by positivity) (sq_nonneg _)
            have htri := abs_sub
              ((v (squareSymTorus n g (o + projTorus n (midR z))) - v (squareSymTorus n g (o + projTorus n (midS z)))) ^ 2)
              (((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) *
                (((v (squareSymTorus n g (o + stepX n)) - v (squareSymTorus n g o)) ^ 2 +
                  (v (squareSymTorus n g (o + stepY n)) - v (squareSymTorus n g o)) ^ 2) / 2))
            rw [abs_of_nonneg (sq_nonneg (v (squareSymTorus n g (o + projTorus n (midR z))) -
              v (squareSymTorus n g (o + projTorus n (midS z))))), abs_of_nonneg h4] at htri
            linarith
        _ = (Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2 * (1 + (latDist (0, 0) z) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    calc |fam.K h (0, 0) z| * _ ≤ |fam.K h (0, 0) z| * ((Fintype.card (TorusSite n) : ℝ) * (2 * Mv) ^ 2 * (1 + (latDist (0, 0) z) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
      _ = _ := by ring
  -- Average over `g : Fin 8` and match each packet `(r, s)` summed over `o : TorusSite n`!
  have havg_pkt : ∀ (r s : LatticeSite),
      (1 / 8 : ℝ) * ∑ g : Fin 8, ∑ o : TorusSite n,
        torusQuadPacket n (fun y => v (squareSymTorus n g y)) o r s =
      ∑ o : TorusSite n, torusSquareAvgQuadPacket n v o r s := by
    intro r s
    have hreidx : ∀ g : Fin 8,
        (∑ o : TorusSite n, torusQuadPacket n (fun y => v (squareSymTorus n g y)) o r s) =
        ∑ o : TorusSite n,
          ((v (o + projTorus n (squareSym g r)) - v o) * (v (o + projTorus n (squareSym g s)) - v o) -
            ((r.1 * s.1 + r.2 * s.2 : ℤ) : ℝ) *
              (((v (o + squareSymTorus n g (stepX n)) - v o) ^ 2 +
                (v (o + squareSymTorus n g (stepY n)) - v o) ^ 2) / 2)) := by
      intro g
      symm
      rw [← (squareSymTorusEquiv n g).sum_comp]
      refine Finset.sum_congr rfl fun o _ => ?_
      unfold torusQuadPacket squareSymTorusEquiv
      dsimp only [Equiv.coe_fn_mk]
      rw [squareSymTorus_add, squareSymTorus_add, squareSymTorus_add, squareSymTorus_add,
        projTorus_squareSym, projTorus_squareSym]
    simp_rw [hreidx]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    unfold torusSquareAvgQuadPacket
    congr 1
    -- Match `(1/8) ∑_{g : Fin 8} ((v(o + g e₁) - v o)² + (v(o + g e₂) - v o)²) / 2` with `(1/4) ∑_{e ∈ unitSteps2D} (v(o + e) - v o)²`!
    have hsteps : (1 / 8 : ℝ) * ∑ g : Fin 8,
          (((v (o + squareSymTorus n g (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n g (stepY n)) - v o) ^ 2) / 2) =
        (1 / 4 : ℝ) * ∑ e ∈ unitSteps2D, (v (o + projTorus n e) - v o) ^ 2 := by
      have hd1 : ((1 : ℤ), (0 : ℤ)) ∉ ({(-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := by decide
      have hd2 : ((-1 : ℤ), (0 : ℤ)) ∉ ({(0, 1), (0, -1)} : Finset LatticeSite) := by decide
      have hd3 : ((0 : ℤ), (1 : ℤ)) ∉ ({(0, -1)} : Finset LatticeSite) := by decide
      unfold unitSteps2D
      rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton,
        Fin.sum_univ_eight]
      have hx1 : squareSymTorus n ⟨0, by decide⟩ (stepX n) = projTorus n (1, 0) := by simp [squareSymTorus, stepX, projTorus]
      have hy1 : squareSymTorus n ⟨0, by decide⟩ (stepY n) = projTorus n (0, 1) := by simp [squareSymTorus, stepY, projTorus]
      have hx2 : squareSymTorus n ⟨1, by decide⟩ (stepX n) = projTorus n (0, 1) := by simp [squareSymTorus, stepX, projTorus]
      have hy2 : squareSymTorus n ⟨1, by decide⟩ (stepY n) = projTorus n (-1, 0) := by simp [squareSymTorus, stepY, projTorus]
      have hx3 : squareSymTorus n ⟨2, by decide⟩ (stepX n) = projTorus n (-1, 0) := by simp [squareSymTorus, stepX, projTorus]
      have hy3 : squareSymTorus n ⟨2, by decide⟩ (stepY n) = projTorus n (0, -1) := by simp [squareSymTorus, stepY, projTorus]
      have hx4 : squareSymTorus n ⟨3, by decide⟩ (stepX n) = projTorus n (0, -1) := by simp [squareSymTorus, stepX, projTorus]
      have hy4 : squareSymTorus n ⟨3, by decide⟩ (stepY n) = projTorus n (1, 0) := by simp [squareSymTorus, stepY, projTorus]
      have hx5 : squareSymTorus n ⟨4, by decide⟩ (stepX n) = projTorus n (1, 0) := by simp [squareSymTorus, stepX, projTorus]
      have hy5 : squareSymTorus n ⟨4, by decide⟩ (stepY n) = projTorus n (0, -1) := by simp [squareSymTorus, stepY, projTorus]
      have hx6 : squareSymTorus n ⟨5, by decide⟩ (stepX n) = projTorus n (0, 1) := by simp [squareSymTorus, stepX, projTorus]
      have hy6 : squareSymTorus n ⟨5, by decide⟩ (stepY n) = projTorus n (1, 0) := by simp [squareSymTorus, stepY, projTorus]
      have hx7 : squareSymTorus n ⟨6, by decide⟩ (stepX n) = projTorus n (-1, 0) := by simp [squareSymTorus, stepX, projTorus]
      have hy7 : squareSymTorus n ⟨6, by decide⟩ (stepY n) = projTorus n (0, 1) := by simp [squareSymTorus, stepY, projTorus]
      have hx8 : squareSymTorus n ⟨7, by decide⟩ (stepX n) = projTorus n (0, -1) := by simp [squareSymTorus, stepX, projTorus]
      have hy8 : squareSymTorus n ⟨7, by decide⟩ (stepY n) = projTorus n (-1, 0) := by simp [squareSymTorus, stepY, projTorus]
      change (1 / 8 : ℝ) *
        ((((v (o + squareSymTorus n ⟨0, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨0, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨1, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨1, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨2, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨2, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨3, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨3, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨4, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨4, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨5, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨5, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨6, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨6, by decide⟩ (stepY n)) - v o) ^ 2) / 2) +
         (((v (o + squareSymTorus n ⟨7, by decide⟩ (stepX n)) - v o) ^ 2 +
            (v (o + squareSymTorus n ⟨7, by decide⟩ (stepY n)) - v o) ^ 2) / 2)) = _
      rw [hx1, hy1, hx2, hy2, hx3, hy3, hx4, hy4, hx5, hy5, hx6, hy6, hx7, hy7, hx8, hy8]
      ring
    rw [← mul_assoc, mul_comm (1 / 8 : ℝ), mul_assoc, hsteps]
  have havg_LHS :
      (torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2 =
      (1 / 8 : ℝ) * ∑ g : Fin 8,
        ((1 / 4 : ℝ) * ∑' z : LatticeSite, fam.K h (0, 0) z *
          ∑ o : TorusSite n,
            (torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midR z) +
             torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midS z) (midS z) -
             2 * torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z))) := by
    have hconst : (∑ _g : Fin 8,
        (torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2) =
        8 * ((torusDirichletEnergy n v - ∑ x : TorusSite n, ∑ y : TorusSite n, v x * torusK fam h n x y * v y) / 2) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have heq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => hvg g)
    rw [hconst] at heq
    linarith
  rw [havg_LHS, ← Finset.mul_sum, ← Summable.tsum_finsetSum (fun g _ => hsg g), ← mul_assoc,
    mul_comm (1 / 8 : ℝ) (1 / 4 : ℝ), mul_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun z => ?_
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / 8 : ℝ) (fam.K h (0, 0) z), mul_assoc]
  congr 1
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    mul_sub, mul_add]
  rw [havg_pkt (midR z) (midR z), havg_pkt (midS z) (midS z),
    show (1 / 8 : ℝ) * (2 * ∑ g : Fin 8, ∑ o : TorusSite n,
      torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z)) =
      2 * ((1 / 8 : ℝ) * ∑ g : Fin 8, ∑ o : TorusSite n,
        torusQuadPacket n (fun y => v (squareSymTorus n g y)) o (midR z) (midS z)) by ring,
    havg_pkt (midR z) (midS z)]

/-! ### 3. Raw Pre-Compensation Trace `A = -1` & `FullQuadCoeffSpace (fam.m_op / 2)` Limit -/

private lemma quadRawAffineCoeff_add (c₁ c₂ : QuadCoeffList) :
    quadRawAffineCoeff (c₁ + c₂) = quadRawAffineCoeff c₁ + quadRawAffineCoeff c₂ := by
  let S := c₁.support ∪ c₂.support
  have hrew : ∀ c : QuadCoeffList, c.support ⊆ S →
      quadRawAffineCoeff c = ∑ rs ∈ S, c rs * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) := fun c hS => by
    unfold quadRawAffineCoeff
    exact Finset.sum_subset hS fun rs _ hrs => by
      have h0 : c rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
      rw [h0, zero_mul]
  rw [hrew (c₁ + c₂) Finsupp.support_add, hrew c₁ Finset.subset_union_left,
    hrew c₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun rs _ => by simp [Finsupp.add_apply, add_mul]

private lemma quadRawAffineCoeff_neg (c : QuadCoeffList) :
    quadRawAffineCoeff (-c) = -quadRawAffineCoeff c := by
  unfold quadRawAffineCoeff
  rw [Finsupp.support_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun rs _ => by simp [Finsupp.neg_apply]

private lemma quadRawAffineCoeff_sub (c₁ c₂ : QuadCoeffList) :
    quadRawAffineCoeff (c₁ - c₂) = quadRawAffineCoeff c₁ - quadRawAffineCoeff c₂ := by
  rw [sub_eq_add_neg, quadRawAffineCoeff_add, quadRawAffineCoeff_neg, sub_eq_add_neg]

private lemma quadRawAffineCoeff_smul (a : ℝ) (c : QuadCoeffList) :
    quadRawAffineCoeff (a • c) = a * quadRawAffineCoeff c := by
  have hsub : (a • c).support ⊆ c.support := Finsupp.support_smul
  unfold quadRawAffineCoeff
  rw [Finset.sum_subset hsub (fun rs _ hrs => by
    have h0 : (a • c) rs = 0 := not_not.mp (Finsupp.mem_support_iff.not.mp hrs)
    rw [h0, zero_mul]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun rs _ => by simp [Finsupp.smul_apply, mul_assoc]

private lemma quadRawAffineCoeff_single (rs : LatticeSite × LatticeSite) (a : ℝ) :
    quadRawAffineCoeff (Finsupp.single rs a) = a * ((rs.1.1 * rs.2.1 + rs.1.2 * rs.2.2 : ℤ) : ℝ) := by
  unfold quadRawAffineCoeff
  rw [Finset.sum_subset Finsupp.support_single_subset (fun x _ hx => by
    have h0 : Finsupp.single rs a x = 0 := by simpa [Finsupp.mem_support_iff] using hx
    rw [h0, zero_mul]), Finset.sum_singleton, Finsupp.single_eq_same]

private lemma quadRawAffineCoeff_sum {ι : Type*} (S : Finset ι) (f : ι → QuadCoeffList) :
    quadRawAffineCoeff (∑ i ∈ S, f i) = ∑ i ∈ S, quadRawAffineCoeff (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => unfold quadRawAffineCoeff; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, quadRawAffineCoeff_add, ih]

/-- Exact finite-radius formula for `quadRawAffineCoeff (kineticCompList fam h R)`:
equals `(1 / 4) * ∑_{|z|₁ ≤ R} k_h(z) (z₁² + z₂²)`! -/
public theorem quadRawAffineCoeff_kineticCompList {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h R : ℕ) :
    quadRawAffineCoeff (kineticCompList fam h R) =
      (1 / 4 : ℝ) * ∑ z ∈ latticeBall R, fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) := by
  unfold kineticCompList
  rw [quadRawAffineCoeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [quadRawAffineCoeff_smul, quadRawAffineCoeff_sub, quadRawAffineCoeff_add,
    quadRawAffineCoeff_smul, quadRawAffineCoeff_single, quadRawAffineCoeff_single,
    quadRawAffineCoeff_single]
  unfold midR midS
  push_cast
  ring

/-- At `h = 0`, `quadRawAffineCoeff (kineticCompList fam 0 R) = -1` identically for all `R ≥ 1`! -/
public theorem quadRawAffineCoeff_kineticCompList_zero {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (R : ℕ) (hR : 1 ≤ R) :
    quadRawAffineCoeff (kineticCompList fam 0 R) = -1 := by
  rw [quadRawAffineCoeff_kineticCompList]
  let S : Finset LatticeSite := {(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)}
  have hsub : S ⊆ latticeBall R := by
    intro z hz
    rw [mem_latticeBall_iff]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have hzero : ∀ z ∈ latticeBall R, z ∉ S → fam.K 0 (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) = 0 := by
    rintro ⟨z1, z2⟩ _ hz
    rw [fam.K_zero]
    unfold discreteLaplacian2D
    have hne : ((0 : ℤ), (0 : ℤ)) ≠ (z1, z2) := fun h => hz (by simp [S, ← h])
    have hnd : |(0 : ℤ) - z1| + |(0 : ℤ) - z2| ≠ 1 := by
      intro h1
      simp only [zero_sub, abs_neg] at h1
      apply hz
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      rcases abs_cases z1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases z2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      · have hc : (z1 = 1 ∧ z2 = 0) ∨ (z1 = -1 ∧ z2 = 0) ∨ (z1 = 0 ∧ z2 = 1) ∨ (z1 = 0 ∧ z2 = -1) := by omega
        rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    simp only [hne, hnd, ↓reduceIte, zero_mul]
  rw [← Finset.sum_subset hsub hzero]
  have hd1 : ((0 : ℤ), (0 : ℤ)) ∉ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := by decide
  have hd2 : ((1 : ℤ), (0 : ℤ)) ∉ ({(-1, 0), (0, 1), (0, -1)} : Finset LatticeSite) := by decide
  have hd3 : ((-1 : ℤ), (0 : ℤ)) ∉ ({(0, 1), (0, -1)} : Finset LatticeSite) := by decide
  have hd4 : ((0 : ℤ), (1 : ℤ)) ∉ ({(0, -1)} : Finset LatticeSite) := by decide
  dsimp only [S]
  rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_insert hd4,
    Finset.sum_singleton]
  have hK0 : ∀ z : LatticeSite, fam.K 0 (0, 0) z = discreteLaplacian2D (0, 0) z := fam.K_zero (0, 0)
  simp only [hK0, discreteLaplacian2D]
  norm_num

/-- For EVERY `h : ℕ`, `quadRawAffineCoeff (kineticCompList fam h R) → -1` as `R → ∞`!
(Confirming that `α_h` must always be extracted BEFORE adding `α_h * kineticCompList`!) -/
public theorem quadRawAffineCoeff_kineticCompList_tendsto_neg_one {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    Tendsto (fun R : ℕ => quadRawAffineCoeff (kineticCompList fam h R)) atTop (nhds (-1)) := by
  have hmom := (fam_K_second_moment_tensor hL fam h).2.2.2
  have hs_abs : Summable (fun z : LatticeSite => |fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun z => ?_)
      ((fam_K_exp_tsum fam h (0, 0)).1.mul_left (2 / fam.m_op ^ 2))
    rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (z.1 : ℝ)) (sq_nonneg (z.2 : ℝ)))]
    have hz_sq : (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ (latDist (0, 0) z) ^ 2 := by
      unfold latDist; simp only [zero_sub, abs_neg, Int.cast_add, Int.cast_abs]
      nlinarith [abs_nonneg (z.1 : ℝ), abs_nonneg (z.2 : ℝ), sq_abs (z.1 : ℝ), sq_abs (z.2 : ℝ)]
    have hd : 0 ≤ latDist (0, 0) z := by unfold latDist; positivity
    have hmt : 0 ≤ fam.m_op * latDist (0, 0) z := mul_nonneg fam.hm_op.le hd
    have hexp := Real.sum_le_exp_of_nonneg hmt 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hexp
    have hsq : (latDist (0, 0) z) ^ 2 ≤ (2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist (0, 0) z) := by
      have h1 : (fam.m_op * latDist (0, 0) z) ^ 2 / 2 ≤ Real.exp (fam.m_op * latDist (0, 0) z) := by
        norm_num at hexp; linarith
      have h2 : (latDist (0, 0) z) ^ 2 * fam.m_op ^ 2 ≤ 2 * Real.exp (fam.m_op * latDist (0, 0) z) := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos fam.hm_op)]; linarith
    calc |fam.K h (0, 0) z| * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)
        ≤ |fam.K h (0, 0) z| * ((2 / fam.m_op ^ 2) * Real.exp (fam.m_op * latDist (0, 0) z)) :=
          mul_le_mul_of_nonneg_left (hz_sq.trans hsq) (abs_nonneg _)
      _ = _ := by ring
  have hhas : HasSum (fun z : LatticeSite => fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2)) (-4) := by
    rw [← hmom]; exact (Summable.of_abs hs_abs).hasSum
  have hball_tend : Tendsto (fun R : ℕ => latticeBall R) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    refine ⟨S.sup (fun z => (|z.1| + |z.2|).toNat), fun R hR z hz => ?_⟩
    rw [mem_latticeBall_iff]
    have hle : (|z.1| + |z.2|).toNat ≤ R := (Finset.le_sup (f := fun z : LatticeSite => (|z.1| + |z.2|).toNat) hz).trans hR
    have hnn : 0 ≤ |z.1| + |z.2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    omega
  have ht := (hhas.comp hball_tend).const_mul (1 / 4 : ℝ)
  have hrew : (fun R : ℕ => quadRawAffineCoeff (kineticCompList fam h R)) =
      fun R => (1 / 4 : ℝ) * ∑ z ∈ latticeBall R, fam.K h (0, 0) z * ((z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) :=
    funext fun R => quadRawAffineCoeff_kineticCompList fam h R
  rw [hrew]
  simpa [show (1 / 4 : ℝ) * (-4 : ℝ) = -1 by norm_num] using ht

private lemma weightedL1_ext {ι : Type*} {w : ι → ℝ} {a b : WeightedL1 ι w}
    (h : ∀ r, a.coeff r = b.coeff r) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- Embed a finitely supported `QuadCoeffList` into `FullQuadCoeffSpace σ`. -/
public noncomputable def quadCoeffListToFull (σ : ℝ) (c : QuadCoeffList) : FullQuadCoeffSpace σ where
  coeff := fun rs => c rs
  summable := summable_of_ne_finset_zero (s := c.support) fun rs hrs => by
    have h0 : c rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
    simp [h0]

/-- **Complete `FullQuadCoeffSpace (fam.m_op / 2)` Limit of `kineticCompList fam h R`:**
by `kineticCompList_cauchy_tail_le` + `weightedL1_complete`, there exists an exact limit
`c_lim : FullQuadCoeffSpace (fam.m_op / 2)` with explicit norm bound
`≤ kineticCompConst fam.m_op * famKExpConst fam` and exponential truncation error
`≤ kineticCompConst fam.m_op * famKExpConst fam * exp(-(fam.m_op / 4) * R)`! -/
public theorem kineticCompList_limit_in_FullQuadCoeffSpace {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    ∃ c_lim : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm c_lim ≤ kineticCompConst fam.m_op * famKExpConst fam ∧
      ∀ R : ℕ,
        weightedL1Norm (weightedL1Sub hw_nn c_lim
          (quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R))) ≤
        kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)) := by
  intro hw_nn
  have hw : ∀ rs, 0 < quadPacketWeight (fam.m_op / 2) rs := fun rs => quadPacketWeight_pos (fam.m_op / 2) rs
  let seq : ℕ → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun R => quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R)
  have hnorm_eq : ∀ c : QuadCoeffList,
      weightedL1Norm (quadCoeffListToFull (fam.m_op / 2) c) = quadCoeffNorm (fam.m_op / 2) c := by
    intro c
    unfold weightedL1Norm quadCoeffListToFull quadCoeffNorm
    rw [tsum_eq_sum (s := c.support) (fun rs hrs => by
      have h0 : c rs = 0 := by simpa [Finsupp.mem_support_iff] using hrs
      simp [h0])]
  have hdiff_eq : ∀ R₁ R₂ : ℕ,
      weightedL1Norm (weightedL1Sub hw_nn (seq R₂) (seq R₁)) =
        quadCoeffNorm (fam.m_op / 2) (kineticCompList fam h R₂ - kineticCompList fam h R₁) := by
    intro R₁ R₂
    have hsub_eq : weightedL1Sub hw_nn (seq R₂) (seq R₁) =
        quadCoeffListToFull (fam.m_op / 2) (kineticCompList fam h R₂ - kineticCompList fam h R₁) :=
      weightedL1_ext fun rs => by
        simp [weightedL1Sub, weightedL1Add, weightedL1Neg, quadCoeffListToFull, seq, sub_eq_add_neg]
    rw [hsub_eq, hnorm_eq]
  have hsub_symm : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) = weightedL1Norm (weightedL1Sub hw_nn b a) := by
    intro a b
    have hneg : weightedL1Sub hw_nn a b = weightedL1Neg (weightedL1Sub hw_nn b a) :=
      weightedL1_ext fun rs => by simp [weightedL1Sub, weightedL1Add, weightedL1Neg]
    rw [hneg, weightedL1Norm_neg]
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ R₁ ≥ N, ∀ R₂ ≥ N,
      weightedL1Norm (weightedL1Sub hw_nn (seq R₁) (seq R₂)) < ε := by
    intro ε hε
    let C := kineticCompConst fam.m_op * famKExpConst fam
    have hC_nn : 0 ≤ C := by
      have h1 : 0 ≤ kineticCompConst fam.m_op := by unfold kineticCompConst; positivity
      have h2 : 0 ≤ famKExpConst fam := by
        have := (fam_K_exp_tsum fam h (0, 0)).2
        exact (tsum_nonneg fun _ => by positivity).trans this
      exact mul_nonneg h1 h2
    have hα : 0 < fam.m_op / 4 := by linarith [fam.hm_op]
    have htend : Tendsto (fun R : ℕ => C * Real.exp (-(fam.m_op / 4) * (R : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) atTop (nhds 0) := by
        have heq : (fun R : ℕ => Real.exp (-(fam.m_op / 4) * (R : ℝ))) = fun R => Real.exp (-(fam.m_op / 4)) ^ R := by
          ext R; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [heq]
        exact tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      simpa using h1.const_mul C
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun R₁ h1 R₂ h2 => ?_⟩
    rcases le_total R₁ R₂ with hle | hle
    · rw [hsub_symm (seq R₁) (seq R₂), hdiff_eq R₁ R₂]
      have hbd := kineticCompList_cauchy_tail_le fam h R₁ R₂ hle
      have hN1 := hN R₁ h1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at hN1
      exact lt_of_le_of_lt hbd hN1
    · rw [hdiff_eq R₂ R₁]
      have hbd := kineticCompList_cauchy_tail_le fam h R₂ R₁ hle
      have hN2 := hN R₂ h2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_nn (Real.exp_pos _).le)] at hN2
      exact lt_of_le_of_lt hbd hN2
  obtain ⟨c_lim, hlim, _⟩ := weightedL1_complete hw seq hcauchy
  refine ⟨c_lim, ?_, fun R => ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim ε hε
    have htri : weightedL1Norm c_lim ≤
        weightedL1Norm (seq N) + weightedL1Norm (weightedL1Sub hw_nn c_lim (seq N)) := by
      have heq : c_lim = weightedL1Add hw_nn (seq N) (weightedL1Sub hw_nn c_lim (seq N)) :=
        weightedL1_ext fun rs => by simp [weightedL1Add, weightedL1Sub, weightedL1Neg]
      conv_lhs => rw [heq]
      exact weightedL1Norm_add_le hw_nn (seq N) (weightedL1Sub hw_nn c_lim (seq N))
    have h1 : weightedL1Norm (seq N) ≤ kineticCompConst fam.m_op * famKExpConst fam := by
      rw [hnorm_eq]; exact kineticCompList_norm_le fam h N
    have h2 : weightedL1Norm (weightedL1Sub hw_nn c_lim (seq N)) ≤ ε := by
      rw [hsub_symm]; exact hN N le_rfl
    linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim ε hε
    let R₂ := max R N
    have htri : weightedL1Norm (weightedL1Sub hw_nn c_lim (seq R)) ≤
        weightedL1Norm (weightedL1Sub hw_nn c_lim (seq R₂)) +
        weightedL1Norm (weightedL1Sub hw_nn (seq R₂) (seq R)) := by
      have heq : weightedL1Sub hw_nn c_lim (seq R) =
          weightedL1Add hw_nn (weightedL1Sub hw_nn c_lim (seq R₂)) (weightedL1Sub hw_nn (seq R₂) (seq R)) :=
        weightedL1_ext fun rs => by simp [weightedL1Add, weightedL1Sub, weightedL1Neg]
      rw [heq]; exact weightedL1Norm_add_le hw_nn _ _
    have h1 : weightedL1Norm (weightedL1Sub hw_nn c_lim (seq R₂)) ≤ ε := by
      rw [hsub_symm]; exact hN R₂ (le_max_right R N)
    have h2 : weightedL1Norm (weightedL1Sub hw_nn (seq R₂) (seq R)) ≤
        kineticCompConst fam.m_op * famKExpConst fam * Real.exp (-(fam.m_op / 4) * (R : ℝ)) := by
      rw [hdiff_eq R R₂]
      exact kineticCompList_cauchy_tail_le fam h R R₂ (le_max_left R N)
    linarith

/-! ### 4. Reversed-`P` Weighted Column Sum Bound & Coupled Coarse-Unit Spanning-Tree Cycle Bound -/

/-- **Reversed-`P` Weighted Column Sum Bound (`≤ L² * fam.C0`):**
splitting fine sites `x = L • a + r` into `L²` residues `r ∈ fineBlockFinset L (0, 0)` and
using `fam_trans_inv` reduces each residue column sum to a row sum, proving
`∑' x, |fam.P h x y| * exp(fam.m_op * siteDistToCoarse L x y) ≤ L² * fam.C0`! -/
public theorem fam_P_col_exp_tsum_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (y : LatticeSite) :
    Summable (fun x : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' x : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤
      (L : ℝ) ^ 2 * fam.C0 := by
  have hLpos : 0 < L := by omega
  have hLz : (0 : ℤ) < (L : ℤ) := by exact_mod_cast hLpos
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos
  -- Bijection `fineBlockFinset L (0, 0) × LatticeSite ≃ LatticeSite` sending `(r, a) ↦ r + L • a`
  let eBlock : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) } × LatticeSite ≃ LatticeSite :=
    { toFun := fun p => latAdd p.1.1 (latScale (L : ℤ) p.2)
      invFun := fun x =>
        (⟨(x.1 % (L : ℤ), x.2 % (L : ℤ)), by
            simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add]
            exact ⟨⟨Int.emod_nonneg _ hLz.ne', Int.emod_lt_of_pos _ hLz⟩,
                   ⟨Int.emod_nonneg _ hLz.ne', Int.emod_lt_of_pos _ hLz⟩⟩⟩,
         (x.1 / (L : ℤ), x.2 / (L : ℤ)))
      left_inv := by
        rintro ⟨⟨⟨r1, r2⟩, hr⟩, ⟨a1, a2⟩⟩
        simp only [fineBlockFinset, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add] at hr
        have hm1 : (r1 + (L : ℤ) * a1) % (L : ℤ) = r1 := by
          rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.1.1 hr.1.2]
        have hm2 : (r2 + (L : ℤ) * a2) % (L : ℤ) = r2 := by
          rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hr.2.1 hr.2.2]
        have hd1 : (r1 + (L : ℤ) * a1) / (L : ℤ) = a1 := by
          rw [Int.add_mul_ediv_left _ _ hLz.ne', Int.ediv_eq_zero_of_lt hr.1.1 hr.1.2, zero_add]
        have hd2 : (r2 + (L : ℤ) * a2) / (L : ℤ) = a2 := by
          rw [Int.add_mul_ediv_left _ _ hLz.ne', Int.ediv_eq_zero_of_lt hr.2.1 hr.2.2, zero_add]
        exact Prod.ext (Subtype.ext (Prod.ext hm1 hm2)) (Prod.ext hd1 hd2)
      right_inv := by
        rintro ⟨x1, x2⟩
        dsimp only [latAdd, latScale]
        exact Prod.ext (Int.emod_add_mul_ediv x1 (L : ℤ)) (Int.emod_add_mul_ediv x2 (L : ℤ)) }
  have hterm_eq : ∀ (r : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) }) (a : LatticeSite),
      |fam.P h (eBlock (r, a)) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock (r, a)) y) =
      |fam.P h r.1 (latAdd y (-a.1, -a.2))| * Real.exp (fam.m_op * siteDistToCoarse L r.1 (latAdd y (-a.1, -a.2))) := by
    intro r a
    have hP : fam.P h (latAdd r.1 (latScale (L : ℤ) a)) y = fam.P h r.1 (latAdd y (-a.1, -a.2)) := by
      have hti := (fam_trans_inv hL fam h).2.2 a r.1 (latAdd y (-a.1, -a.2))
      have hy : latAdd (latAdd y (-a.1, -a.2)) a = y := by cases y; simp [latAdd]
      rw [hy] at hti
      exact hti
    have hd : siteDistToCoarse L (latAdd r.1 (latScale (L : ℤ) a)) y =
        siteDistToCoarse L r.1 (latAdd y (-a.1, -a.2)) := by
      unfold siteDistToCoarse latAdd latScale
      have h1 : (((r.1.1 + (L : ℤ) * a.1 : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.1 : ℝ) =
          ((r.1.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((y.1 + -a.1 : ℤ) : ℝ) := by
        push_cast; field_simp [hLr.ne']; ring
      have h2 : (((r.1.2 + (L : ℤ) * a.2 : ℤ) : ℝ) - blockCenterOffset L) / (L : ℝ) - (y.2 : ℝ) =
          ((r.1.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((y.2 + -a.2 : ℤ) : ℝ) := by
        push_cast; field_simp [hLr.ne']; ring
      rw [h1, h2]
    change |fam.P h (latAdd r.1 (latScale (L : ℤ) a)) y| *
      Real.exp (fam.m_op * siteDistToCoarse L (latAdd r.1 (latScale (L : ℤ) a)) y) = _
    rw [hP, hd]
  have hrow_r : ∀ r : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) },
      Summable (fun a : LatticeSite =>
        |fam.P h (eBlock (r, a)) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock (r, a)) y)) ∧
      ∑' a : LatticeSite,
        |fam.P h (eBlock (r, a)) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock (r, a)) y) ≤ fam.C0 := by
    intro r
    let eNeg : LatticeSite ≃ LatticeSite :=
      { toFun := fun a => latAdd y (-a.1, -a.2)
        invFun := fun z => (y.1 - z.1, y.2 - z.2)
        left_inv := fun ⟨a1, a2⟩ => by simp [latAdd]
        right_inv := fun ⟨z1, z2⟩ => by simp [latAdd] }
    have hP_row : Summable (fun z : LatticeSite => |fam.P h r.1 z| * Real.exp (fam.m_op * siteDistToCoarse L r.1 z)) ∧
        ∑' z : LatticeSite, |fam.P h r.1 z| * Real.exp (fam.m_op * siteDistToCoarse L r.1 z) ≤ fam.C0 :=
      ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 r.1),
       Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 r.1)⟩
    have hsumm : Summable (fun a : LatticeSite =>
        |fam.P h (eBlock (r, a)) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock (r, a)) y)) :=
      (eNeg.summable_iff.mpr hP_row.1).congr fun a => (hterm_eq r a).symm
    refine ⟨hsumm, ?_⟩
    simp_rw [hterm_eq r]
    change ∑' a : LatticeSite, |fam.P h r.1 (eNeg a)| * Real.exp (fam.m_op * siteDistToCoarse L r.1 (eNeg a)) ≤ fam.C0
    rw [eNeg.tsum_eq (fun z : LatticeSite => |fam.P h r.1 z| * Real.exp (fam.m_op * siteDistToCoarse L r.1 z))]
    exact hP_row.2
  have hprod : Summable (fun p : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) } × LatticeSite =>
      |fam.P h (eBlock p) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock p) y)) :=
    (summable_prod_of_nonneg (fun _ => by positivity)).mpr
      ⟨fun r => (hrow_r r).1, hasSum_fintype _ |>.summable⟩
  have hsumm_all : Summable (fun x : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) :=
    eBlock.summable_iff.mp hprod
  refine ⟨hsumm_all, ?_⟩
  rw [← eBlock.tsum_eq, hprod.tsum_prod' (fun r => (hrow_r r).1), tsum_fintype]
  have hcard : (Fintype.card { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) } : ℝ) = (L : ℝ) ^ 2 := by
    rw [Fintype.card_coe]
    unfold fineBlockFinset
    rw [Finset.card_product]
    have hIco : (Finset.Ico ((L : ℤ) * 0) ((L : ℤ) * 0 + (L : ℤ))).card = L := by simp
    rw [hIco]; push_cast; ring
  calc ∑ r : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) },
          ∑' a : LatticeSite, |fam.P h (eBlock (r, a)) y| * Real.exp (fam.m_op * siteDistToCoarse L (eBlock (r, a)) y)
      ≤ ∑ _r : { r : LatticeSite // r ∈ fineBlockFinset L (0, 0) }, fam.C0 :=
        Finset.sum_le_sum fun r _ => (hrow_r r).2
    _ = (L : ℝ) ^ 2 * fam.C0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

private lemma fin_telescope_sum : ∀ (N : ℕ) (f : Fin (N + 1) → ℝ),
    ∑ i : Fin N, (f i.succ - f i.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
      rw [Fin.sum_univ_castSucc]
      have hrew : ∀ i : Fin N, f i.castSucc.succ - f i.castSucc.castSucc =
          f i.succ.castSucc - f i.castSucc.castSucc := fun i => by rw [Fin.succ_castSucc]
      simp_rw [hrew]
      rw [fin_telescope_sum N (fun j => f j.castSucc)]
      have h1 : (Fin.last N).succ = Fin.last (N + 1) := rfl
      have h2 : (0 : Fin (N + 1)).castSucc = 0 := rfl
      rw [h1, h2]; ring

/-- **Coupled Coarse-Unit Spanning-Tree Cycle Bound (`v1.tex:1506–1534`):**
for ANY closed chain of `N` vertices `u : Fin (N + 1) → ℝ × ℝ` in common coarse-unit coordinates
(where fine sites embed as `((x₁ - c_L)/L, (x₂ - c_L)/L)` and coarse sites as `(y₁, y₂)`) whose
endpoints differ by a nonzero integer multiple `m • k` (`k ∈ ℤ² \ {(0, 0)}`) of the coarse period `m`,
the sum of `ℓ¹` edge lengths along the chain is at least `m`! -/
public theorem spanning_tree_inconsistent_edge_cycle_len {N : ℕ} (m : ℕ)
    (u : Fin (N + 1) → ℝ × ℝ) (k : LatticeSite) (hk : k ≠ (0, 0))
    (hshift : (u (Fin.last N)).1 - (u 0).1 = (m : ℝ) * (k.1 : ℝ) ∧
              (u (Fin.last N)).2 - (u 0).2 = (m : ℝ) * (k.2 : ℝ)) :
    (m : ℝ) ≤ ∑ i : Fin N, (|(u i.succ).1 - (u i.castSucc).1| + |(u i.succ).2 - (u i.castSucc).2|) := by
  have htel1 := fin_telescope_sum N (fun j => (u j).1)
  have htel2 := fin_telescope_sum N (fun j => (u j).2)
  have h1 : |(m : ℝ) * (k.1 : ℝ)| ≤ ∑ i : Fin N, |(u i.succ).1 - (u i.castSucc).1| := by
    rw [← hshift.1, ← htel1]; exact Finset.abs_sum_le_sum_abs _ _
  have h2 : |(m : ℝ) * (k.2 : ℝ)| ≤ ∑ i : Fin N, |(u i.succ).2 - (u i.castSucc).2| := by
    rw [← hshift.2, ← htel2]; exact Finset.abs_sum_le_sum_abs _ _
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at h1 h2
  have hknz : (1 : ℝ) ≤ |(k.1 : ℝ)| + |(k.2 : ℝ)| := by
    have hz : (1 : ℤ) ≤ |k.1| + |k.2| := by
      have : k.1 ≠ 0 ∨ k.2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hk (Prod.ext hc.1 hc.2)
      rcases abs_cases k.1 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases k.2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases this with hn | hn <;> omega
    exact_mod_cast hz
  have hmul : (m : ℝ) ≤ (m : ℝ) * (|(k.1 : ℝ)| + |(k.2 : ℝ)|) :=
    le_mul_of_one_le_right (Nat.cast_nonneg m) hknz
  rw [Finset.sum_add_distrib]
  linarith

end PCMMassGap
