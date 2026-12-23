-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Proofs.GaussianWickAndSchur30B
import Mathlib

/-!
# Section 4: the doubled kinetic energy for a given orthonormal frame

`doubled_layer_kinetic_expect_of_frame` is `exact_doubled_layer_kinetic_expect` with the orthonormal
frame `T` as a hypothesis, instead of the full hypothesis that the group is simple and non-Abelian: only
the frame is used. (`v1.tex` lines 1506-1535.)
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

private lemma extendPinnedScalar_zero_zero_sfk {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) :
    extendPinnedScalar v 0 (0 : TorusSite m) = 0 := by
  unfold extendPinnedScalar
  split_ifs with h
  · rfl
  · exact absurd ⟨rfl, rfl⟩ h

/-- Helper: `extendPinnedScalar v 0 Y.1 = v ⟨⟨0, Y.1⟩, ...⟩` for `Y : TopUnpinnedSite m`. -/
private lemma extendPinnedScalar_zero_unpinned_sfk {m L s : ℕ} [NeZero m] [NeZero L]
    (v : MultiLayerUnpinnedSite m L s → ℝ) (Y : TopUnpinnedSite m) :
    extendPinnedScalar v 0 Y.1 = v ⟨⟨0, Y.1⟩, fun hc => Y.2 hc.2⟩ := by
  unfold extendPinnedScalar
  split_ifs with h
  · exact absurd h.2 Y.2
  · rfl

/-- For every layer, four times the expected kinetic energy at period `m`, minus the one at period `2 m`,
is `-3 d` exactly: all volume terms cancel under doubling. -/
public theorem doubled_layer_kinetic_expect_of_frame
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ)
    {Dm D2m : ℕ}
    (eIdx_m : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin Dm)
    (eIdx_2m : MultiLayerUnpinnedSite (2 * m) L s × Fin M.dim ≃ Fin D2m) :
    let Qm := multiLayerFullMatrix spec m s eIdx_m
    let Q2m := multiLayerFullMatrix spec (2 * m) s eIdx_2m
    let kinE : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
        (_e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D')
        (_r : Fin (s + 1)) (_z : Fin D' → ℝ), ℝ :=
      fun m' _ _ e' r z =>
        ∑ a : Fin M.dim,
          let f := extendPinnedScalar (fun p => z (e' (p, a))) r
          ∑ x : TorusSite (torusDim m' L r.val), ∑ y : TorusSite (torusDim m' L r.val),
            f x * torusK fam (s - r.val) (torusDim m' L r.val) x y * f y
    (∀ r : Fin (s + 1),
      4 * (∫ z, kinE m eIdx_m r z ∂(centeredGaussProb Qm)) -
        (∫ z, kinE (2 * m) eIdx_2m r z ∂(centeredGaussProb Q2m)) =
      -3 * (M.dim : ℝ)) := by
  intro Qm Q2m kinE
  -- First prove for general `m'` that:
  -- (a) at `r = 0`: `∫ kinE m' e' 0 = M.dim * (m'^2 - 1)`
  -- (b) for every `r : Fin s`: `∫ kinE m' e' r.succ + M.dim * n_r^2 = ∫ kinE m' e' r.castSucc + M.dim * n_{r+1}^2`
  have hsingle : ∀ (m' : ℕ) [NeZero m'] {D' : ℕ}
      (e' : MultiLayerUnpinnedSite m' L s × Fin M.dim ≃ Fin D'),
      let Q' := multiLayerFullMatrix spec m' s e'
      (∫ z, kinE m' e' 0 z ∂(centeredGaussProb Q')) = (M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) ∧
      (∀ r : Fin s,
        (∫ z, kinE m' e' r.succ z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 =
        (∫ z, kinE m' e' r.castSucc z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2) := by
    intro m' _ D' e' Q'
    obtain ⟨c_min, hc_pos, hQ_lo⟩ := multiLayerFullMatrix_posDef spec m' s e'
    have hQ_herm := multiLayerFullMatrix_isHermitian spec m' s e'
    have hQ_det_pos : 0 < Q'.det := (gaussZ_exact_formula Q' hQ_herm c_min hc_pos hQ_lo).1
    have hQ_inv : Q' * Q'⁻¹ = 1 := Matrix.mul_nonsing_inv Q' (isUnit_iff_ne_zero.mpr hQ_det_pos.ne')
    -- Scalar precision inverse `Q_sc⁻¹`
    obtain ⟨c_sc, hc_sc_pos, hQsc_lo⟩ := multiLayerScalarMatrix_posDef spec m' s
    have hQsc_herm := multiLayerScalarMatrix_isHermitian spec m' s
    let eSc := Fintype.equivFin (MultiLayerUnpinnedSite m' L s)
    let Qsc_fin := Matrix.reindex eSc eSc (multiLayerScalarMatrix spec m' s)
    have hQsc_fin_herm : Qsc_fin.IsHermitian := by
      ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Qsc_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
      have := congrFun (congrFun hQsc_herm (eSc.symm i)) (eSc.symm j)
      simpa [Matrix.conjTranspose_apply] using this
    have hQsc_fin_lo : ∀ v : Fin _ → ℝ, c_sc * (∑ i, v i ^ 2) ≤ dotProduct v (Qsc_fin *ᵥ v) := by
      intro v
      have h1 := hQsc_lo (fun p => v (eSc p))
      have h2 : ∑ i, v i ^ 2 = ∑ p, v (eSc p) ^ 2 := (Equiv.sum_comp eSc (fun i => v i ^ 2)).symm
      have h3 : dotProduct v (Qsc_fin *ᵥ v) = dotProduct (fun p => v (eSc p)) (multiLayerScalarMatrix spec m' s *ᵥ fun p => v (eSc p)) := by
        simp only [dotProduct, Matrix.mulVec, Qsc_fin]
        rw [← Equiv.sum_comp eSc]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1; rw [← Equiv.sum_comp eSc]
        refine Finset.sum_congr rfl fun q _ => by simp [Matrix.reindex_apply]
      rw [h2, h3]; exact h1
    have hQsc_fin_det : 0 < Qsc_fin.det := (gaussZ_exact_formula Qsc_fin hQsc_fin_herm c_sc hc_sc_pos hQsc_fin_lo).1
    let Cov_sc : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
      Matrix.reindex eSc.symm eSc.symm Qsc_fin⁻¹
    have hCov_sc_mul : multiLayerScalarMatrix spec m' s * Cov_sc = 1 := by
      have hinv := Matrix.mul_nonsing_inv Qsc_fin (isUnit_iff_ne_zero.mpr hQsc_fin_det.ne')
      ext p q
      have hij := congrFun (congrFun hinv (eSc p)) (eSc q)
      simp only [Matrix.mul_apply, Matrix.one_apply, Qsc_fin, Cov_sc, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, Equiv.symm_apply_apply] at hij ⊢
      rw [← Equiv.sum_comp eSc] at hij
      simpa [eSc.injective.eq_iff] using hij
    -- Identify `Q'⁻¹` with `Cov_sc ⊗ I_d`.
    have hQinv_tensor : Q'⁻¹ = Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by
      have hmul : Q' * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Q', multiLayerFullMatrix, Matrix.reindex_apply,
          Matrix.submatrix_apply, Matrix.one_apply]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        rcases h1 : e'.symm i with ⟨p, a⟩
        rcases h2 : e'.symm j with ⟨q, b⟩
        simp only [tensorIdMat, Equiv.symm_apply_apply]
        have hinner : ∀ x : MultiLayerUnpinnedSite m' L s,
            (∑ c : Fin M.dim, (if a = c then multiLayerScalarMatrix spec m' s p x else 0) *
              (if c = b then Cov_sc x q else 0)) =
            if a = b then multiLayerScalarMatrix spec m' s p x * Cov_sc x q else 0 := by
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
            have hij : i = j := e'.symm.injective (by rw [h1, h2])
            simp [hij]
          · have hij : i ≠ j := fun hc => hpeq (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.fst this)
            simp [hpeq, hij]
        · simp only [hab, ↓reduceIte, Finset.sum_const_zero]
          have hij : i ≠ j := fun hc => hab (by have := h1.symm.trans (hc ▸ h2); exact congrArg Prod.snd this)
          simp [hij]
      calc Q'⁻¹ = Q'⁻¹ * 1 := (Matrix.mul_one _).symm
        _ = Q'⁻¹ * (Q' * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim)) := by rw [hmul]
        _ = (Q'⁻¹ * Q') * Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by rw [Matrix.mul_assoc]
        _ = Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim) := by
            rw [Matrix.nonsing_inv_mul Q' (isUnit_iff_ne_zero.mpr hQ_det_pos.ne'), Matrix.one_mul]
    -- Schur matrix `S` and its inverse `Sinv` on `MultiLayerSchurIdx`
    let S : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap
    let Sinv : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
      LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap
    have hS_Sinv : S * Sinv = 1 := by
      change LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap *
        LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hSinv_S : Sinv * S = 1 := by
      change LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).symm.toLinearMap *
        LinearMap.toMatrix' (multiLayerSchurEquiv fam m' s).toLinearMap = 1
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]
    have hcong := multiLayerSchur_matrix_congruence M hL fam spec hbwt m' s
    -- Exact Schur block inverse identity: `B_diag * (S * Cov_sc * S^T) = 1`.
    have hB_inv_eq : multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ) = 1 := by
      have h1 : Sᵀ * multiLayerSchurBlockDiag fam m' s * S * Cov_sc = 1 := by
        rw [hcong]; exact hCov_sc_mul
      calc multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ)
          = (Sinvᵀ * Sᵀ) * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ := by
              rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one, Matrix.one_mul]
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * (Sᵀ * multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ := by
              simp only [Matrix.mul_assoc]
        _ = Sinvᵀ * Sᵀ := by rw [h1, Matrix.mul_one]
        _ = 1 := by rw [← Matrix.transpose_mul, hS_Sinv, Matrix.transpose_one]
    -- Helper: for ANY scalar quadratic form `A_sc` on `MultiLayerUnpinnedSite m' L s`,
    -- `∫ z, ∑ a, ⟨z_a, A_sc z_a⟩ ∂γ_{Q'} = M.dim * (A_sc * Cov_sc).trace`.
    have htensor_quad : ∀ A_sc : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ,
        (∫ z : Fin D' → ℝ, ∑ a : Fin M.dim,
          dotProduct (fun p => z (e' (p, a))) (A_sc *ᵥ fun p => z (e' (p, a))) ∂(centeredGaussProb Q')) =
        (M.dim : ℝ) * (A_sc * Cov_sc).trace := by
      intro A_sc
      let A_full : Matrix (Fin D') (Fin D') ℝ := Matrix.reindex e' e' (tensorIdMat A_sc M.dim)
      have hfun : (fun z : Fin D' → ℝ => ∑ a : Fin M.dim,
            dotProduct (fun p => z (e' (p, a))) (A_sc *ᵥ fun p => z (e' (p, a)))) =
          fun z => dotProduct z (A_full *ᵥ z) := by
        ext z
        simp only [dotProduct, Matrix.mulVec, A_full]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, tensorIdMat]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [hfun, centeredGaussProb_quad_expect Q' Q'⁻¹ A_full hQ_herm c_min hc_pos hQ_lo hQ_inv,
        hQinv_tensor]
      unfold Matrix.trace Matrix.diag A_full
      rw [← Equiv.sum_comp e', Fintype.sum_prod_type_right]
      have hdiag_a : ∀ (a : Fin M.dim) (p : MultiLayerUnpinnedSite m' L s),
          (Matrix.reindex e' e' (tensorIdMat A_sc M.dim) *
            Matrix.reindex e' e' (tensorIdMat Cov_sc M.dim)) (e' (p, a)) (e' (p, a)) =
          (A_sc * Cov_sc) p p := by
        intro a p
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
        rw [← Equiv.sum_comp e', Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [Equiv.symm_apply_apply, tensorIdMat]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hdiag_a, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Helper: for ANY diagonal block projection `P_blk` on `MultiLayerSchurIdx`,
    -- `Tr((S^T (P_blk * B_diag) S) * Cov_sc) = Tr(P_blk * (B_diag * S * Cov_sc * S^T)) = Tr(P_blk)`.
    have hblock_trace : ∀ (I_sub : Finset (MultiLayerSchurIdx m' L s)),
        let P_blk : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
          Matrix.diagonal (fun i => if i ∈ I_sub then (1 : ℝ) else 0)
        ((Sᵀ * (P_blk * multiLayerSchurBlockDiag fam m' s) * S) * Cov_sc).trace = (I_sub.card : ℝ) := by
      intro I_sub P_blk
      calc ((Sᵀ * (P_blk * multiLayerSchurBlockDiag fam m' s) * S) * Cov_sc).trace
          = (Sᵀ * (P_blk * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (P_blk * (multiLayerSchurBlockDiag fam m' s * S * Cov_sc) * Sᵀ).trace :=
              Matrix.trace_mul_comm _ _
        _ = (P_blk * (multiLayerSchurBlockDiag fam m' s * (S * Cov_sc * Sᵀ))).trace := by
              simp only [Matrix.mul_assoc]
        _ = P_blk.trace := by rw [hB_inv_eq, Matrix.mul_one]
        _ = (I_sub.card : ℝ) := by
              unfold Matrix.trace Matrix.diag P_blk
              simp
    -- Part (a): Top-layer (`r = 0`) kinetic expectation = `M.dim * (m'^2 - 1)`.
    have htop_exp : (∫ z, kinE m' e' 0 z ∂(centeredGaussProb Q')) = (M.dim : ℝ) * ((m' : ℝ) ^ 2 - 1) := by
      let I_top : Finset (MultiLayerSchurIdx m' L s) := Finset.univ.image Sum.inl
      let P_top : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
        Matrix.diagonal (fun i => if i ∈ I_top then (1 : ℝ) else 0)
      let A_top : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
        Sᵀ * (P_top * multiLayerSchurBlockDiag fam m' s) * S
      have hquad_top : ∀ z : Fin D' → ℝ, kinE m' e' 0 z =
          ∑ a : Fin M.dim, dotProduct (fun p => z (e' (p, a))) (A_top *ᵥ fun p => z (e' (p, a))) := by
        intro z
        refine Finset.sum_congr rfl fun a _ => ?_
        let v : MultiLayerUnpinnedSite m' L s → ℝ := fun p => z (e' (p, a))
        have hSv : S *ᵥ v = multiLayerSchurForward fam m' s v :=
          LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m' s).toLinearMap v
        have hdot : dotProduct v (A_top *ᵥ v) =
            dotProduct (S *ᵥ v) ((P_top * multiLayerSchurBlockDiag fam m' s) *ᵥ (S *ᵥ v)) := by
          dsimp only [A_top]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        rw [hdot, hSv]
        let w := multiLayerSchurForward fam m' s v
        change _ = ∑ i : MultiLayerSchurIdx m' L s, w i *
          ∑ j : MultiLayerSchurIdx m' L s, (P_top * multiLayerSchurBlockDiag fam m' s) i j * w j
        rw [Fintype.sum_sum_type]
        have hinr0 : (∑ rx : Σ r : Fin s, TorusSite (torusDim m' L r.succ.val),
            w (Sum.inr rx) * ∑ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inr rx) j * w j) = 0 := by
          refine Finset.sum_eq_zero fun rx _ => ?_
          have hnot : (Sum.inr rx : MultiLayerSchurIdx m' L s) ∉ I_top := by simp [I_top]
          have hrow0 : ∀ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inr rx) j = 0 := fun j => by
            dsimp only [P_top]; rw [Matrix.diagonal_mul]; simp [hnot]
          simp [hrow0]
        rw [hinr0, add_zero]
        have hinl_j : ∀ Y : TopUnpinnedSite m',
            (∑ j : MultiLayerSchurIdx m' L s,
              (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j * w j) =
            ∑ Z : TorusSite m', torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z := by
          intro Y
          have hmem : (Sum.inl Y : MultiLayerSchurIdx m' L s) ∈ I_top := Finset.mem_image_of_mem _ (Finset.mem_univ Y)
          have hdiag : ∀ j, (P_top * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j =
              multiLayerSchurBlockDiag fam m' s (Sum.inl Y) j := fun j => by
            dsimp only [P_top]; rw [Matrix.diagonal_mul]; simp [hmem]
          simp_rw [hdiag]
          rw [Fintype.sum_sum_type]
          have hz : (∑ rx : Σ r : Fin s, TorusSite (torusDim m' L r.succ.val),
              multiLayerSchurBlockDiag fam m' s (Sum.inl Y) (Sum.inr rx) * w (Sum.inr rx)) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
          rw [hz, add_zero]
          have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m') = 0 := extendPinnedScalar_zero_zero_sfk v
          symm
          rw [← Finset.add_sum_erase Finset.univ
            (fun Z : TorusSite m' => torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z)
            (Finset.mem_univ (0 : TorusSite m')), h0_zero, mul_zero, zero_add]
          symm
          refine Finset.sum_bij (fun Z _ => Z.1) ?_ ?_ ?_ ?_
          · intro Z _; exact Finset.mem_erase.mpr ⟨Z.2, Finset.mem_univ _⟩
          · intro Z₁ _ Z₂ _ heq; exact Subtype.ext heq
          · intro Z hZ; exact ⟨⟨Z, (Finset.mem_erase.mp hZ).1⟩, Finset.mem_univ _, rfl⟩
          · intro Z _; rfl
        simp_rw [hinl_j]
        have h0_zero : extendPinnedScalar v 0 (0 : TorusSite m') = 0 := extendPinnedScalar_zero_zero_sfk v
        change (∑ x : TorusSite m', ∑ y : TorusSite m',
            extendPinnedScalar v 0 x * torusK fam s m' x y * extendPinnedScalar v 0 y) =
          ∑ x : TopUnpinnedSite m', w (Sum.inl x) * ∑ Z : TorusSite m', torusK fam s m' x.1 Z * extendPinnedScalar v 0 Z
        rw [← Finset.add_sum_erase Finset.univ
          (fun x : TorusSite m' => ∑ Z : TorusSite m', extendPinnedScalar v 0 x * torusK fam s m' x Z * extendPinnedScalar v 0 Z)
          (Finset.mem_univ (0 : TorusSite m'))]
        have hzr : ∑ Z : TorusSite m', extendPinnedScalar v 0 (0 : TorusSite m') * torusK fam s m' 0 Z * extendPinnedScalar v 0 Z = 0 := by
          simp [h0_zero]
        rw [hzr, zero_add]
        symm
        refine Finset.sum_bij (fun Y _ => Y.1) ?_ ?_ ?_ ?_
        · intro Y _; exact Finset.mem_erase.mpr ⟨Y.2, Finset.mem_univ _⟩
        · intro Y₁ _ Y₂ _ heq; exact Subtype.ext heq
        · intro Y hY; exact ⟨⟨Y, (Finset.mem_erase.mp hY).1⟩, Finset.mem_univ _, rfl⟩
        · intro Y _
          change extendPinnedScalar v 0 Y.1 * (∑ Z : TorusSite m', torusK fam s m' Y.1 Z * extendPinnedScalar v 0 Z) = _
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Z _ => by ring
      have hcard_top : (I_top.card : ℝ) = (m' : ℝ) ^ 2 - 1 := by
        have hinj : Function.Injective (Sum.inl : TopUnpinnedSite m' → MultiLayerSchurIdx m' L s) :=
          fun _ _ h => Sum.inl.inj h
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        have hc : Fintype.card (TopUnpinnedSite m') + 1 = Fintype.card (TorusSite m') := by
          have hcompl := Fintype.card_subtype_compl (fun Y : TorusSite m' => Y = 0)
          have h1 : Fintype.card { Y : TorusSite m' // Y = 0 } = 1 :=
            Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun ⟨Y, hY⟩ => Subtype.ext hY⟩
          have hle := Fintype.card_subtype_le (fun Y : TorusSite m' => Y = 0)
          rw [h1] at hcompl hle
          change Fintype.card { Y : TorusSite m' // ¬ (Y = 0) } + 1 = _
          omega
        have hall : (Fintype.card (TorusSite m') : ℝ) = (m' : ℝ) ^ 2 := by
          simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
        have hcr : (Fintype.card (TopUnpinnedSite m') : ℝ) + 1 = (m' : ℝ) ^ 2 := by
          rw [← hall]; exact_mod_cast hc
        linarith
      simp_rw [hquad_top]
      rw [htensor_quad A_top, hblock_trace I_top, hcard_top]
    -- Part (b): 1-step Schur expectation recurrence at every `r : Fin s`.
    have hstep_exp : ∀ r : Fin s,
        (∫ z, kinE m' e' r.succ z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 =
        (∫ z, kinE m' e' r.castSucc z ∂(centeredGaussProb Q')) +
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2 := by
      intro r
      let m_c := torusDim m' L r.castSucc.val
      let h_r := s - 1 - r.val
      -- Residual block energy `resE z = ∑ a, ⟨res_r, (K_{h_r} + Q^* Q) res_r⟩` has exact expectation `M.dim * n_{r+1}^2`.
      let I_r : Finset (MultiLayerSchurIdx m' L s) :=
        Finset.univ.image (fun x : TorusSite (torusDim m' L r.succ.val) => Sum.inr ⟨r, x⟩)
      let P_r : Matrix (MultiLayerSchurIdx m' L s) (MultiLayerSchurIdx m' L s) ℝ :=
        Matrix.diagonal (fun i => if i ∈ I_r then (1 : ℝ) else 0)
      let A_r : Matrix (MultiLayerUnpinnedSite m' L s) (MultiLayerUnpinnedSite m' L s) ℝ :=
        Sᵀ * (P_r * multiLayerSchurBlockDiag fam m' s) * S
      let resE : (Fin D' → ℝ) → ℝ := fun z =>
        ∑ a : Fin M.dim, dotProduct (fun p => z (e' (p, a))) (A_r *ᵥ fun p => z (e' (p, a)))
      have hresE_val : (∫ z, resE z ∂(centeredGaussProb Q')) =
          (M.dim : ℝ) * (torusDim m' L r.succ.val : ℝ) ^ 2 := by
        rw [htensor_quad A_r, hblock_trace I_r]
        have hinj : Function.Injective (fun x : TorusSite (torusDim m' L r.succ.val) =>
            (Sum.inr ⟨r, x⟩ : MultiLayerSchurIdx m' L s)) := by
          intro x₁ x₂ h
          have hsig := Sum.inr.inj h
          exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
        simp [TorusSite, Fintype.card_prod, ZMod.card, sq]
      -- Observation layer energy `obsE z = ∑ a, ∑ Y, (obsScalarResid)^2` has exact expectation `M.dim * n_r^2`.
      let obsE : (Fin D' → ℝ) → ℝ := fun z =>
        ∑ a : Fin M.dim, ∑ Y : TorusSite m_c,
          (obsScalarResid spec m' (extendPinnedScalar (fun p => z (e' (p, a)))) r Y) ^ 2
      have hobsE_val : (∫ z, obsE z ∂(centeredGaussProb Q')) =
          (M.dim : ℝ) * (torusDim m' L r.castSucc.val : ℝ) ^ 2 := by
        let X_of : (Fin D' → ℝ) → ∀ r' : Fin (s + 1), TorusSite (torusDim m' L r'.val) →
            Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
          fun z r' x => ∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (e' (p, a))) r' x : ℂ) • T a
        have hparseval : ∀ c : Fin M.dim → ℝ,
            frobNormSq (∑ a : Fin M.dim, (c a : ℂ) • T a) = ∑ a : Fin M.dim, (c a) ^ 2 := by
          intro c
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
            Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
          have hinner : (∑ b : Fin M.dim, ((T a)ᴴ * ((c b : ℂ) • T b)).trace.re) = c a := by
            rw [Finset.sum_eq_single a]
            · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im]
              have h1 := horth a a; unfold frobInner at h1; simp only [↓reduceIte] at h1
              rw [h1]; ring
            · intro b _ hba
              rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im]
              have h0 := horth a b; unfold frobInner at h0
              simp only [hba.symm, ↓reduceIte] at h0; rw [h0]; ring
            · intro h; exact absurd (Finset.mem_univ a) h
          rw [hinner]; ring
        have hobs_eq_quad : ∀ z : Fin D' → ℝ, obsE z = multiLayerObsLayerQuad M spec m' s r (X_of z) := by
          intro z
          dsimp only [obsE, multiLayerObsLayerQuad]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          have hdiff_eq : X_of z r.castSucc Y -
              ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
                X_of z r.succ (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) =
              ∑ a : Fin M.dim,
                ((obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y : ℝ) : ℂ) • T a := by
            dsimp only [X_of, obsScalarResid]
            have h2 : ∑ q : Fin L × Fin L, (spec.b_wt q : ℂ) •
                (∑ a : Fin M.dim, (extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                  (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) : ℂ) • T a) =
                ∑ a : Fin M.dim,
                  ((∑ q : Fin L × Fin L, spec.b_wt q * extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                    (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) : ℝ) : ℂ) • T a := by
              simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Complex.ofReal_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun q _ => by rw [Complex.ofReal_mul]
            rw [h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
          rw [hdiff_eq, hparseval]
        simp_rw [hobs_eq_quad]
        exact multiLayerGauss_obsLayerQuad_expect M spec T horth m' s e' r
      -- Pointwise `torus_one_step_schur_quad`: `kinE r.succ z + obsE z = kinE r.castSucc z + resE z`.
      have hpt_id : ∀ z : Fin D' → ℝ,
          kinE m' e' r.succ z + obsE z = kinE m' e' r.castSucc z + resE z := by
        intro z
        dsimp only [kinE, obsE, resE]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        let v : MultiLayerUnpinnedSite m' L s → ℝ := fun p => z (e' (p, a))
        have hsch := torus_one_step_schur_quad hL fam h_r m_c
          (extendPinnedScalar v r.succ) (extendPinnedScalar v r.castSucc)
        have hhr1 : h_r + 1 = s - r.castSucc.val := by
          dsimp only [h_r]; have := r.isLt; simp only [Fin.val_castSucc]; omega
        have hhr0 : h_r = s - r.succ.val := by
          dsimp only [h_r]; simp only [Fin.val_succ]; omega
        have hobs_eq : (∑ Y : TorusSite m_c,
            (obsScalarResid spec m' (extendPinnedScalar v) r Y) ^ 2) =
            ∑ Y : TorusSite m_c,
              (extendPinnedScalar v r.castSucc Y -
                ∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * extendPinnedScalar v r.succ x) ^ 2 := by
          refine Finset.sum_congr rfl fun Y _ => ?_
          unfold obsScalarResid
          rw [torusQ_apply_eq hL m_c Y (extendPinnedScalar v r.succ)]
          congr 2; refine Finset.sum_congr rfl fun p _ => by rw [hbwt p]; rfl
        have hres_eq : dotProduct v (A_r *ᵥ v) =
            (let res := fun x => extendPinnedScalar v r.succ x -
              ∑ Y : TorusSite m_c, torusP fam h_r m_c x Y * extendPinnedScalar v r.castSucc Y;
             (∑ x : TorusSite (m_c * L), ∑ y : TorusSite (m_c * L),
                res x * torusK fam h_r (m_c * L) x y * res y) +
             (∑ Y : TorusSite m_c,
                (∑ x : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c Y x * res x) ^ 2)) := by
          have hSv : S *ᵥ v = multiLayerSchurForward fam m' s v :=
            LinearMap.toMatrix'_mulVec (multiLayerSchurEquiv fam m' s).toLinearMap v
          have hdot : dotProduct v (A_r *ᵥ v) =
              dotProduct (S *ᵥ v) ((P_r * multiLayerSchurBlockDiag fam m' s) *ᵥ (S *ᵥ v)) := by
            dsimp only [A_r]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
          rw [hdot, hSv]
          let w := multiLayerSchurForward fam m' s v
          change ∑ i, w i * ∑ j, (P_r * multiLayerSchurBlockDiag fam m' s) i j * w j = _
          rw [Fintype.sum_sum_type]
          have hl0 : (∑ Y : TopUnpinnedSite m',
              w (Sum.inl Y) * ∑ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j * w j) = 0 := by
            refine Finset.sum_eq_zero fun Y _ => ?_
            have hnot : (Sum.inl Y : MultiLayerSchurIdx m' L s) ∉ I_r := by simp [I_r]
            have hrow0 : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inl Y) j = 0 := fun j => by
              dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hnot]
            simp [hrow0]
          rw [hl0, zero_add, Fintype.sum_sigma, Finset.sum_eq_single r]
          · have hrow_r : ∀ x : TorusSite (torusDim m' L r.succ.val),
                (∑ j : MultiLayerSchurIdx m' L s,
                  (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r, x⟩) j * w j) =
                (∑ y : TorusSite (torusDim m' L r.succ.val), torusK fam h_r (m_c * L) x y * w (Sum.inr ⟨r, y⟩)) +
                (∑ y : TorusSite (torusDim m' L r.succ.val),
                  (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                    w (Sum.inr ⟨r, y⟩)) := by
              intro x
              have hmem : (Sum.inr ⟨r, x⟩ : MultiLayerSchurIdx m' L s) ∈ I_r :=
                Finset.mem_image_of_mem _ (Finset.mem_univ x)
              have hdiag : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r, x⟩) j =
                  multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) j := fun j => by
                dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hmem]
              simp_rw [hdiag]
              rw [Fintype.sum_sum_type]
              have hz : (∑ Y : TopUnpinnedSite m',
                  multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) (Sum.inl Y) * w (Sum.inl Y)) = 0 :=
                Finset.sum_eq_zero fun _ _ => by simp [multiLayerSchurBlockDiag]
              rw [hz, zero_add, Fintype.sum_sigma, Finset.sum_eq_single r]
              · have hdiag_y : ∀ y : TorusSite (torusDim m' L r.succ.val),
                    multiLayerSchurBlockDiag fam m' s (Sum.inr ⟨r, x⟩) (Sum.inr ⟨r, y⟩) * w (Sum.inr ⟨r, y⟩) =
                    torusK fam h_r (m_c * L) x y * w (Sum.inr ⟨r, y⟩) +
                      (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                        w (Sum.inr ⟨r, y⟩) := by
                  intro y
                  dsimp only [multiLayerSchurBlockDiag]
                  simp only [↓reduceDIte, add_mul]; rfl
                simp_rw [hdiag_y, Finset.sum_add_distrib]
              · intro r₂ _ hr₂
                exact Finset.sum_eq_zero fun y _ => by
                  change (if h : r = r₂ then _ else (0 : ℝ)) * w (Sum.inr ⟨r₂, y⟩) = 0
                  rw [dite_eq_right_iff.mpr (fun h => absurd h.symm hr₂), zero_mul]
              · intro h; exact absurd (Finset.mem_univ r) h
            simp_rw [hrow_r, mul_add, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by
                dsimp only [w, multiLayerSchurForward]; ring
            · have h1 : ∀ x : TorusSite (torusDim m' L r.succ.val),
                  w (Sum.inr ⟨r, x⟩) * ∑ y : TorusSite (torusDim m' L r.succ.val),
                    (∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) *
                      w (Sum.inr ⟨r, y⟩) =
                  ∑ Y : TorusSite m_c, (torusQ smoothL5Profile1D L m_c Y x * w (Sum.inr ⟨r, x⟩)) *
                    (∑ y : TorusSite (torusDim m' L r.succ.val), torusQ smoothL5Profile1D L m_c Y y * w (Sum.inr ⟨r, y⟩)) := by
                intro x; rw [Finset.mul_sum]
                have hsw : (∑ y : TorusSite (torusDim m' L r.succ.val), w (Sum.inr ⟨r, x⟩) *
                    ((∑ Y : TorusSite m_c, torusQ smoothL5Profile1D L m_c Y x * torusQ smoothL5Profile1D L m_c Y y) * w (Sum.inr ⟨r, y⟩))) =
                    ∑ y : TorusSite (torusDim m' L r.succ.val), ∑ Y : TorusSite m_c,
                      (torusQ smoothL5Profile1D L m_c Y x * w (Sum.inr ⟨r, x⟩)) *
                      (torusQ smoothL5Profile1D L m_c Y y * w (Sum.inr ⟨r, y⟩)) := by
                  refine Finset.sum_congr rfl fun y _ => ?_
                  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by ring
                rw [hsw, Finset.sum_comm]
                refine Finset.sum_congr rfl fun Y _ => (Finset.mul_sum _ _ _).symm
              simp_rw [h1]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun Y _ => by rw [← Finset.sum_mul, sq]; rfl
          · intro r₂ _ hr₂
            refine Finset.sum_eq_zero fun x _ => ?_
            have hnot : (Sum.inr ⟨r₂, x⟩ : MultiLayerSchurIdx m' L s) ∉ I_r := by
              intro hm; rcases Finset.mem_image.mp hm with ⟨x', _, heq⟩
              exact hr₂ (congrArg Sigma.fst (Sum.inr.inj heq)).symm
            have hrow0 : ∀ j, (P_r * multiLayerSchurBlockDiag fam m' s) (Sum.inr ⟨r₂, x⟩) j = 0 := fun j => by
              dsimp only [P_r]; rw [Matrix.diagonal_mul]; simp [hnot]
            simp [hrow0]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hobs_eq, hres_eq]
        rw [← hhr1, ← hhr0]
        have hsch' := hsch
        dsimp only [v] at hsch' ⊢
        rw [add_assoc] at hsch'
        exact hsch'
      -- Integrate both sides of `hpt_id`.
      have hint_quad : ∀ (r' : Fin (s + 1)),
          Integrable (fun z => kinE m' e' r' z) (centeredGaussProb Q') := by
        intro r'
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        dsimp only [kinE]
        refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun x _ =>
          integrable_finsetSum _ fun y _ => ?_
        unfold extendPinnedScalar
        by_cases hx : r' = 0 ∧ x = 0
        · simp [hx]
        · by_cases hy : r' = 0 ∧ y = 0
          · simp [hy]
          · simp only [hx, hy, ↓reduceDIte]
            have hmul := (hm2 (e' (⟨⟨r', x⟩, hx⟩, a)) (e' (⟨⟨r', y⟩, hy⟩, a))).1.const_mul
              (torusK fam (s - r'.val) (torusDim m' L r'.val) x y)
            refine hmul.congr (Filter.Eventually.of_forall fun z => by dsimp only []; ring)
      have hint_obs : Integrable obsE (centeredGaussProb Q') := by
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        have hlin : ∀ (a : Fin M.dim) (Y : TorusSite m_c),
            Integrable (fun z => (obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y) ^ 2)
              (centeredGaussProb Q') := by
          intro a Y
          have h1 : ∀ (c : Fin D' → ℝ),
              Integrable (fun z => (∑ i : Fin D', c i * z i) ^ 2) (centeredGaussProb Q') := by
            intro c
            have hexp : (fun z : Fin D' → ℝ => (∑ i : Fin D', c i * z i) ^ 2) =
                fun z => ∑ i : Fin D', ∑ j : Fin D', (c i * c j) * (z i * z j) := by
              ext z; rw [sq, Finset.sum_mul_sum]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [hexp]
            exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hm2 i j).1.const_mul _
          let coeff : Fin D' → ℝ := fun i =>
            if (e'.symm i).2 = a then
              obsScalarResid spec m' (extendPinnedScalar (Pi.single (e'.symm i).1 1)) r Y
            else 0
          refine (h1 coeff).congr (Filter.Eventually.of_forall fun z => ?_)
          dsimp only []
          congr 1
          have hlin_r : obsScalarResid spec m' (extendPinnedScalar fun p => z (e' (p, a))) r Y =
              ∑ p : MultiLayerUnpinnedSite m' L s,
                z (e' (p, a)) * obsScalarResid spec m' (extendPinnedScalar (Pi.single p 1)) r Y := by
            have hext_lin : ∀ (r' : Fin (s + 1)) (x : TorusSite (torusDim m' L r'.val)),
                extendPinnedScalar (fun p => z (e' (p, a))) r' x =
                  ∑ p : MultiLayerUnpinnedSite m' L s,
                    z (e' (p, a)) * extendPinnedScalar (Pi.single p 1) r' x := by
              intro r' x; unfold extendPinnedScalar; split_ifs with h
              · simp
              · rw [Finset.sum_eq_single ⟨⟨r', x⟩, h⟩]
                · simp
                · intro p _ hp; simp [hp.symm]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            unfold obsScalarResid
            rw [hext_lin r.castSucc Y]
            have h2 : ∑ q : Fin L × Fin L, spec.b_wt q *
                  extendPinnedScalar (fun p => z (e' (p, a))) r.succ
                    (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) =
                ∑ p : MultiLayerUnpinnedSite m' L s, z (e' (p, a)) *
                  ∑ q : Fin L × Fin L, spec.b_wt q *
                    extendPinnedScalar (Pi.single p 1) r.succ (obsSubSiteNat m' L r.castSucc.val r.succ.val Y q) := by
              simp_rw [hext_lin r.succ, Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
            rw [h2, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ => by ring
          symm
          rw [hlin_r, ← Equiv.sum_comp e', Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single a]
          · dsimp only [coeff]; simp [mul_comm]
          · intro b _ hba; dsimp only [coeff]; simp [hba]
          · intro h; exact absurd (Finset.mem_univ a) h
        exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun Y _ => hlin a Y
      have hint_res : Integrable resE (centeredGaussProb Q') := by
        have hm2 := (centeredGaussProb_wick_moments Q' Q'⁻¹ hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
        dsimp only [resE]
        refine integrable_finsetSum _ fun a _ => ?_
        have hexp : (fun z : Fin D' → ℝ => dotProduct (fun p => z (e' (p, a))) (A_r *ᵥ fun p => z (e' (p, a)))) =
            fun z => ∑ p, ∑ q, A_r p q * (z (e' (p, a)) * z (e' (q, a))) := by
          ext z; simp only [dotProduct, Matrix.mulVec]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
        rw [hexp]
        exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hm2 _ _).1.const_mul _
      have hint_eq := integral_congr_ae (μ := centeredGaussProb Q') (Filter.Eventually.of_forall hpt_id)
      rw [integral_add (hint_quad r.succ) hint_obs, integral_add (hint_quad r.castSucc) hint_res,
        hobsE_val, hresE_val] at hint_eq
      exact hint_eq
    exact ⟨htop_exp, hstep_exp⟩
  obtain ⟨hm_top, hm_step⟩ := hsingle m eIdx_m
  obtain ⟨h2m_top, h2m_step⟩ := hsingle (2 * m) eIdx_2m
  have hdim2 : ∀ k : ℕ, (torusDim (2 * m) L k : ℝ) = 2 * (torusDim m L k : ℝ) := by
    intro k; induction k with
    | zero => simp [torusDim]
    | succ k ih => simp only [torusDim, Nat.cast_mul, ih]; ring
  intro r
  induction r using Fin.induction with
  | zero =>
    dsimp only [Qm, Q2m]; rw [hm_top, h2m_top]; push_cast; ring
  | succ r ih =>
    dsimp only [Qm, Q2m] at ih ⊢
    have h1 := hm_step r
    have h2 := h2m_step r
    have hd1 := hdim2 r.castSucc.val
    have hd2 := hdim2 r.succ.val
    have hsq1 : (torusDim (2 * m) L r.castSucc.val : ℝ) ^ 2 = 4 * (torusDim m L r.castSucc.val : ℝ) ^ 2 := by
      rw [hd1]; ring
    have hsq2 : (torusDim (2 * m) L r.succ.val : ℝ) ^ 2 = 4 * (torusDim m L r.succ.val : ℝ) ^ 2 := by
      rw [hd2]; ring
    rw [hsq1, hsq2] at h2
    linarith

end PCMMassGap
