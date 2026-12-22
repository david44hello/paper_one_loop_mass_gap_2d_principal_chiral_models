-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.CutoffTrigBounds
public import PCMMassGap.Proofs.DiscreteTrigAndParseval
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteFiveTermBridge29
public import PCMMassGap.Proofs.ConcreteModeAssembly29
public import PCMMassGap.Proofs.ConcreteModeCalculus29

/-!
# Section 2.2 Concrete Physical Contact Vectors, Parseval Synthesis, `eq:covclaim` Contact, `B_3_ward = B_4_ward = 0`, & Term 5 Contact

Proves directly in Lean (pure standard axioms) on the actual physical paired modes `physModeF` /
`physModeG` (`v1.tex:264–283, 540–765`):
1. **Linearity & Frobenius Helpers:**
   - `ringFieldCurrent_zero`, `ringFieldCurrent_smul`, `ringFieldCurrent_sum`,
   - `jointCurrentOfField_zero`, `jointCurrentOfField_sum`,
   - `integral_jointCurrentOfField_eq_ringExpect` (exact mean of Gaussian noise is `0`),
   - `frobInner_matAd_skew_adj` (`⟨X, [Y, Z]⟩ = -⟨[X, Z], Y⟩` for skew-Hermitian matrices),
   - `adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero`: choosing the exact corner bracket anchor
     `cornerBracketCoords M T F_anc U` makes `-(Ac * f_c) - bf_c = 0` IDENTICALLY!
2. **Actual Physical Contact Vectors `physActualU` & `physActualV` (`v1.tex:753`):**
   - `physActualU_parseval_synthesis`: `∑ idx, (∑ i, z i * physActualU i idx)² ≤ (1 + 128π m / M_cut)² * ∑ (z i)²`,
   - `physActualV_norm_sq_le`: `∑ i, ‖physActualV i‖² ≤ I_chi * (M.cG / 2) * T_ann + C_V_0`!
3. **Exact Pointwise Paired-Phase Vanishing (`B_3_ward = B_4_ward = 0` & Term 5 Nested Current = 0):**
   - `paired_bool_double_jointCurrent_eq_zero`: for ANY edge field `(F₁, F₂)` and ANY corner anchor
     `F_anc` independent of `σ`, the `σ ∈ Bool` sum of `J(B_{g_σ} B_{f_σ} F, Bu2F_anc σ)` vanishes
     POINTWISE identically at every `(ω_ring, n)`.
4. **Exact `eq:covclaim` & Term 5 Deterministic Contact Sums:**
   - `covclaim_contact_sum_sub_le`: exact paired-`σ` contact identity yielding
     `∑_i (v I_chi p⁻² ‖[A·k̂, T_a]‖² - c_cov i) ≤ C v M.cG (m T_ann / L + K² / S²)`.
   - `term5_contact_sum_le`: exact skew-adjointness `-⟨dSg_i, [H_j, f_i]⟩ = +⟨H_i, H_j⟩` and
     ordered weight `w i j + w j i = 2` yielding `∑ i j, w i j * (-c_5 i j) ≤ 128 d² v T_ann²`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Linearity, Expectation, & Lie-Algebra Inner-Product Helpers -/

public lemma frobNormSq_nonneg {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq X := by
  unfold frobNormSq frobInner
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact sq_nonneg _

public lemma ringFieldCurrent_zero (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringFieldCurrent M C (fun _ => 0) (fun _ => 0) ω_ring = 0 := by
  unfold ringFieldCurrent
  have h0 : ∀ c : Fin L × Fin L,
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c) (fun _ => 0) (fun _ => 0)) = 0 := fun c => by
    unfold pinnedCellExpect pinnedCellCurrentOfField
    simp
  simp [h0]

public lemma ringFieldCurrent_smul (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (r : ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringFieldCurrent M C (fun p => ((r : ℝ) : ℂ) • F₁ p) (fun p => ((r : ℝ) : ℂ) • F₂ p) ω_ring =
      r * ringFieldCurrent M C F₁ F₂ ω_ring := by
  unfold ringFieldCurrent
  have hcell : ∀ c : Fin L × Fin L,
      pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => ((r : ℝ) : ℂ) • F₁ (subcellShiftSite R c q))
          (fun q => ((r : ℝ) : ℂ) • F₂ (subcellShiftSite R c q))) =
      r * pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q))) := fun c => by
    unfold pinnedCellExpect
    rw [mul_left_comm]; congr 1
    rw [← integral_const_mul]; congr 1; funext η
    have htr : ∀ (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (U * (((r : ℝ) : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun U V A => by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    unfold pinnedCellCurrentOfField
    simp_rw [htr]
    have h1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          (r * ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₁ (subcellShiftSite R c p) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re)) =
        r * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * (restrictSubcell C ω_ring c).horizCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₁ (subcellShiftSite R c p) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have h2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          (r * ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₂ (subcellShiftSite R c p) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re)) =
        r * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * (restrictSubcell C ω_ring c).vertCoupling p *
          ((M.ρ ((restrictSubcell C ω_ring c).extendConfig η p))ᴴ * F₂ (subcellShiftSite R c p) *
            M.ρ ((restrictSubcell C ω_ring c).extendConfig η (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h1, h2]; ring
  simp_rw [hcell, ← Finset.mul_sum]; ring

public lemma ringFieldCurrent_sum {ι : Type*} (s : Finset ι)
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    ringFieldCurrent M C (fun p => ∑ i ∈ s, F₁ i p) (fun p => ∑ i ∈ s, F₂ i p) ω_ring =
      ∑ i ∈ s, ringFieldCurrent M C (F₁ i) (F₂ i) ω_ring := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ringFieldCurrent_zero M C ω_ring
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [ringFieldCurrent_add M C (F₁ a) (F₂ a) (fun p => ∑ i ∈ s, F₁ i p) (fun p => ∑ i ∈ s, F₂ i p) ω_ring, ih]

public lemma jointCurrentOfField_zero (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointCurrentOfField M C h T (fun _ => 0) (fun _ => 0) (fun _ _ => 0) p = 0 := by
  unfold jointCurrentOfField
  rw [ringFieldCurrent_zero]
  have hz : ((fun _ : Fin 2 × Fin M.dim => (0 : ℝ)) ∘ finProdFinEquiv.symm) = (0 : Fin (2 * M.dim) → ℝ) := rfl
  simp [hz]

public lemma jointCurrentOfField_smul (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (r : ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointCurrentOfField M C h T
        (fun q => ((r : ℝ) : ℂ) • F₁ q) (fun q => ((r : ℝ) : ℂ) • F₂ q)
        (fun c j => r * F_anc c j) p =
      r * jointCurrentOfField M C h T F₁ F₂ F_anc p := by
  unfold jointCurrentOfField
  rw [ringFieldCurrent_smul]
  have hsum : (∑ idx : CellNoiseIdx M L,
      ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((fun j => r * F_anc idx.1 j) ∘ finProdFinEquiv.symm)
        (finProdFinEquiv idx.2)) * p.2 idx) =
      r * ∑ idx : CellNoiseIdx M L,
        ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((F_anc idx.1) ∘ finProdFinEquiv.symm)
          (finProdFinEquiv idx.2)) * p.2 idx := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    have hsm : ((fun j => r * F_anc idx.1 j) ∘ finProdFinEquiv.symm) =
        r • ((F_anc idx.1) ∘ finProdFinEquiv.symm) := rfl
    rw [hsm, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; ring

public lemma jointCurrentOfField_sum {ι : Type*} (s : Finset ι)
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F₁ F₂ : ι → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : ι → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    jointCurrentOfField M C h T
        (fun q => ∑ i ∈ s, F₁ i q) (fun q => ∑ i ∈ s, F₂ i q)
        (fun c j => ∑ i ∈ s, F_anc i c j) p =
      ∑ i ∈ s, jointCurrentOfField M C h T (F₁ i) (F₂ i) (F_anc i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using jointCurrentOfField_zero M C h T p
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [jointCurrentOfField_add M C h T (F₁ a) (F₂ a)
      (fun q => ∑ i ∈ s, F₁ i q) (fun q => ∑ i ∈ s, F₂ i q)
      (F_anc a) (fun c j => ∑ i ∈ s, F_anc i c j) p, ih]

/-- Exact mean of `jointCurrentOfField`: the Gaussian noise part has mean `0`, leaving ONLY
`ringExpect M C (ringFieldCurrent M C F₁ F₂)`! -/
public theorem integral_jointCurrentOfField_eq_ringExpect
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ) :
    ∫ p, jointCurrentOfField M C h T F₁ F₂ F_anc p ∂(jointCellMeasure M C) =
      ringExpect M C (ringFieldCurrent M C F₁ F₂) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hsm_J : JointSmoothPoly M R L (jointCurrentOfField M C h T F₁ F₂ F_anc) :=
    jointSmoothPoly_jointCurrentOfField M hM hβ hh hR C T hskew horth hexp hsup F₁ F₂ F_anc
  have hInt_J : Integrable (jointCurrentOfField M C h T F₁ F₂ F_anc) (jointCellMeasure M C) :=
    jointSmoothPoly_integrable M hR hL C hsm_J
  unfold jointCellMeasure
  rw [integral_prod _ hInt_J]
  have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      ∫ n : CellNoiseIdx M L → ℝ, jointCurrentOfField M C h T F₁ F₂ F_anc (ω_ring, n)
        ∂(cellGaussianMeasure M L) = ringFieldCurrent M C F₁ F₂ ω_ring := by
    intro ω_ring
    let cvec : CellNoiseIdx M L → ℝ := fun idx =>
      (subcellSqrtMat M C h T ω_ring idx.1).mulVec ((F_anc idx.1) ∘ finProdFinEquiv.symm)
        (finProdFinEquiv idx.2)
    have hlin_int : Integrable (fun n : CellNoiseIdx M L → ℝ =>
        (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L, cvec idx * n idx) (cellGaussianMeasure M L) :=
      (integrable_finsetSum Finset.univ fun idx _ =>
        (cellGaussian_integrable_coord M L idx).const_mul (cvec idx)).const_mul _
    unfold jointCurrentOfField; dsimp only
    rw [integral_add (integrable_const _) hlin_int, integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_cellGaussian_linear M L cvec, mul_zero, add_zero]
  simp_rw [hinner]
  exact integral_ringProbMeasure_eq_ringExpect M C _

/-- Skew-adjointness of `matAd · Z` under `frobInner`: for skew-Hermitian `X, Z`,
`frobInner X (matAd Y Z) = -frobInner (matAd X Z) Y`! -/
public lemma frobInner_matAd_skew_adj {N : ℕ}
    (X Y Z : Matrix (Fin N) (Fin N) ℂ)
    (hX : Xᴴ = -X) (hZ : Zᴴ = -Z) :
    frobInner X (matAd Y Z) = -frobInner (matAd X Z) Y := by
  unfold frobInner matAd
  rw [hX, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX, hZ]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have h1 : (-(X * (Y * Z - Z * Y))).trace = -(X * Y * Z).trace + (X * Z * Y).trace := by
    rw [Matrix.trace_neg, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    ring
  have h2 : ((Z * X - X * Z) * Y).trace = (X * Y * Z).trace - (X * Z * Y).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    have hcyc : (Z * (X * Y)).trace = (X * Y * Z).trace := Matrix.trace_mul_comm Z (X * Y)
    rw [hcyc]
  rw [h1, h2, Complex.add_re, Complex.neg_re, Complex.sub_re]
  ring

/-- Submultiplicativity of Frobenius norm for `matAd X Y = X Y - Y X`:
`√(frobNormSq (matAd X Y)) ≤ 2 * √(frobNormSq X) * √(frobNormSq Y)`! -/
public lemma sqrt_frobNormSq_matAd_le {N : ℕ} (X Y : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (matAd X Y)) ≤
      2 * Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
  have hmul : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
      frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := fun A B => by
    have hnorm : ∀ M : Matrix (Fin N) (Fin N) ℂ,
        frobNormSq M = ∑ i : Fin N, ∑ j : Fin N, ‖M i j‖ ^ 2 := fun M => by
      unfold frobNormSq frobInner
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm, hnorm, hnorm]
    have hentry : ∀ i j : Fin N,
        ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := fun i j => by
      rw [Matrix.mul_apply]
      have h1 : ‖∑ k : Fin N, A i k * B k j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
        calc _ ≤ ∑ k : Fin N, ‖A i k * B k j‖ := norm_sum_le _ _
          _ = _ := Finset.sum_congr rfl fun k _ => norm_mul _ _
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖A i k‖) (fun k => ‖B k j‖))
    calc ∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N, (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ j : Fin N, ∑ k : Fin N, ‖B k j‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
          congr 1; exact Finset.sum_comm
  have htri : Real.sqrt (frobNormSq (X * Y - Y * X)) ≤
      Real.sqrt (frobNormSq (X * Y)) + Real.sqrt (frobNormSq (Y * X)) := by
    have hnnA : 0 ≤ frobNormSq (X * Y) := frobNormSq_nonneg _
    have hnnB : 0 ≤ frobNormSq (Y * X) := frobNormSq_nonneg _
    have hcs : |frobInner (X * Y) (Y * X)| ≤ Real.sqrt (frobNormSq (X * Y)) * Real.sqrt (frobNormSq (Y * X)) := by
      have hre : ∀ A B : Matrix (Fin N) (Fin N) ℂ,
          frobInner A B = ∑ i : Fin N, ∑ j : Fin N, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
        intro A B; unfold frobInner; rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [Complex.mul_re]
      have hsq_eq : ∀ A : Matrix (Fin N) (Fin N) ℂ,
          frobNormSq A = ∑ i : Fin N, ∑ j : Fin N, ((A i j).re ^ 2 + (A i j).im ^ 2) := by
        intro A; unfold frobNormSq; rw [hre]; refine Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
      rw [hre, hsq_eq, hsq_eq]
      let f : (Fin N × Fin N) × Bool → ℝ := fun p =>
        if p.2 then ((X * Y) p.1.1 p.1.2).im else ((X * Y) p.1.1 p.1.2).re
      let g : (Fin N × Fin N) × Bool → ℝ := fun p =>
        if p.2 then ((Y * X) p.1.1 p.1.2).im else ((Y * X) p.1.1 p.1.2).re
      have hdot : (∑ i : Fin N, ∑ j : Fin N,
            (((X * Y) i j).re * ((Y * X) i j).re + ((X * Y) i j).im * ((Y * X) i j).im)) =
          ∑ p : (Fin N × Fin N) × Bool, f p * g p := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [f, g]; ring
      have hf2 : (∑ i : Fin N, ∑ j : Fin N, (((X * Y) i j).re ^ 2 + ((X * Y) i j).im ^ 2)) =
          ∑ p : (Fin N × Fin N) × Bool, (f p) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [f]; ring
      have hg2 : (∑ i : Fin N, ∑ j : Fin N, (((Y * X) i j).re ^ 2 + ((Y * X) i j).im ^ 2)) =
          ∑ p : (Fin N × Fin N) × Bool, (g p) ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]; simp [g]; ring
      rw [hdot, hf2, hg2, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    have hexp : frobNormSq (X * Y - Y * X) =
        frobNormSq (X * Y) + frobNormSq (Y * X) - 2 * frobInner (X * Y) (Y * X) := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Complex.sub_re, Complex.sub_re, Complex.sub_re]
      have hsym : (((Y * X)ᴴ * (X * Y)).trace).re = (((X * Y)ᴴ * (Y * X)).trace).re := by
        have hct := Matrix.trace_conjTranspose ((X * Y)ᴴ * (Y * X))
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def] using (congrArg Complex.re hct)
      linarith
    have hle : frobNormSq (X * Y - Y * X) ≤
        (Real.sqrt (frobNormSq (X * Y)) + Real.sqrt (frobNormSq (Y * X))) ^ 2 := by
      have h1 := neg_le_of_abs_le hcs
      rw [hexp, add_sq, Real.sq_sqrt hnnA, Real.sq_sqrt hnnB]; linarith
    calc Real.sqrt (frobNormSq (X * Y - Y * X))
        ≤ Real.sqrt ((Real.sqrt (frobNormSq (X * Y)) + Real.sqrt (frobNormSq (Y * X))) ^ 2) :=
          Real.sqrt_le_sqrt hle
      _ = Real.sqrt (frobNormSq (X * Y)) + Real.sqrt (frobNormSq (Y * X)) :=
          Real.sqrt_sq (by positivity)
  have h1 : Real.sqrt (frobNormSq (X * Y)) ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
    rw [← Real.sqrt_mul (frobNormSq_nonneg X)]; exact Real.sqrt_le_sqrt (hmul X Y)
  have h2 : Real.sqrt (frobNormSq (Y * X)) ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
    rw [mul_comm, ← Real.sqrt_mul (frobNormSq_nonneg Y)]; exact Real.sqrt_le_sqrt (hmul Y X)
  unfold matAd; linarith

/-- Uniform Frobenius norm bound `frobNormSq (physModeGColor M T A₁ A₂ i) ≤ 4` for unit `(A₁, A₂)`
and orthonormal `T`! -/
public lemma frobNormSq_physModeGColor_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut)
    (i : OrderedModeIdx M M_cut K_cut) :
    frobNormSq (physModeGColor M T A₁ A₂ i) ≤ 4 := by
  have hkne : i.2.2.1 ≠ 0 := (mem_halfAnnulusInt_ge_M hM_pos.le i.2.2.2).2
  set c₁ : ℝ := (i.2.2.1.1 : ℝ) / Real.sqrt (freqNormSq i.2.2.1)
  set c₂ : ℝ := (i.2.2.1.2 : ℝ) / Real.sqrt (freqNormSq i.2.2.1)
  have hcsum : c₁ ^ 2 + c₂ ^ 2 = 1 := by
    have h := freqUnitDir_sq_sum hkne
    rw [Fin.sum_univ_two] at h
    simpa [freqUnitDir, c₁, c₂] using h
  have hT1 : frobNormSq (T i.1) = 1 := by unfold frobNormSq; simp [horth]
  have hAk_le : frobNormSq (((c₁ : ℝ) : ℂ) • A₁ + ((c₂ : ℝ) : ℂ) • A₂) ≤ 1 := by
    have hcs : |frobInner A₁ A₂| ≤ Real.sqrt (frobNormSq A₁) * Real.sqrt (frobNormSq A₂) := by
      have hre : ∀ X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          frobInner X Y = ∑ r, ∑ s, ((X r s).re * (Y r s).re + (X r s).im * (Y r s).im) := by
        intro X Y; unfold frobInner; rw [Matrix.trace]
        simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        simp [Complex.mul_re]
      have hsq : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          frobNormSq X = ∑ r, ∑ s, ((X r s).re ^ 2 + (X r s).im ^ 2) := by
        intro X; unfold frobNormSq; rw [hre]; refine Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => by ring
      rw [hre, hsq, hsq]
      let f : (Fin M.repDim × Fin M.repDim) × Bool → ℝ := fun p =>
        if p.2 then (A₁ p.1.1 p.1.2).im else (A₁ p.1.1 p.1.2).re
      let g : (Fin M.repDim × Fin M.repDim) × Bool → ℝ := fun p =>
        if p.2 then (A₂ p.1.1 p.1.2).im else (A₂ p.1.1 p.1.2).re
      have h1 : (∑ r, ∑ s, ((A₁ r s).re * (A₂ r s).re + (A₁ r s).im * (A₂ r s).im)) = ∑ p, f p * g p := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_bool]; simp [f, g]; ring
      have h2 : (∑ r, ∑ s, ((A₁ r s).re ^ 2 + (A₁ r s).im ^ 2)) = ∑ p, f p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_bool]; simp [f]; ring
      have h3 : (∑ r, ∑ s, ((A₂ r s).re ^ 2 + (A₂ r s).im ^ 2)) = ∑ p, g p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Fintype.sum_bool]; simp [g]; ring
      rw [h1, h2, h3, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    have hexp : frobNormSq (((c₁ : ℝ) : ℂ) • A₁ + ((c₂ : ℝ) : ℂ) • A₂) =
        c₁ ^ 2 * frobNormSq A₁ + c₂ ^ 2 * frobNormSq A₂ + 2 * c₁ * c₂ * frobInner A₁ A₂ := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
        Complex.add_re, Complex.add_re, Complex.add_re]
      simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]
      have hsym : ((A₂ᴴ * A₁).trace).re = ((A₁ᴴ * A₂).trace).re := by
        have hct := Matrix.trace_conjTranspose (A₁ᴴ * A₂)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def] using (congrArg Complex.re hct)
      rw [hsym]; ring
    have hprod : c₁ * c₂ * frobInner A₁ A₂ ≤ |c₁ * c₂| * (Real.sqrt (frobNormSq A₁) * Real.sqrt (frobNormSq A₂)) := by
      calc c₁ * c₂ * frobInner A₁ A₂ ≤ |c₁ * c₂ * frobInner A₁ A₂| := le_abs_self _
        _ = |c₁ * c₂| * |frobInner A₁ A₂| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have h1 := sq_nonneg (|c₁| * Real.sqrt (frobNormSq A₂) - |c₂| * Real.sqrt (frobNormSq A₁))
    have hsq1 : |c₁| ^ 2 = c₁ ^ 2 := sq_abs c₁
    have hsq2 : |c₂| ^ 2 = c₂ ^ 2 := sq_abs c₂
    have hrt1 : Real.sqrt (frobNormSq A₁) ^ 2 = frobNormSq A₁ := Real.sq_sqrt (frobNormSq_nonneg A₁)
    have hrt2 : Real.sqrt (frobNormSq A₂) ^ 2 = frobNormSq A₂ := Real.sq_sqrt (frobNormSq_nonneg A₂)
    have habs : |c₁ * c₂| = |c₁| * |c₂| := abs_mul c₁ c₂
    have haux : 2 * (|c₁| * |c₂| * (Real.sqrt (frobNormSq A₁) * Real.sqrt (frobNormSq A₂))) ≤
        c₁ ^ 2 * frobNormSq A₂ + c₂ ^ 2 * frobNormSq A₁ := by
      have hsq_exp : (|c₁| * Real.sqrt (frobNormSq A₂) - |c₂| * Real.sqrt (frobNormSq A₁)) ^ 2 =
          |c₁| ^ 2 * Real.sqrt (frobNormSq A₂) ^ 2 + |c₂| ^ 2 * Real.sqrt (frobNormSq A₁) ^ 2 -
          2 * (|c₁| * |c₂| * (Real.sqrt (frobNormSq A₁) * Real.sqrt (frobNormSq A₂))) := by ring
      rw [hsq1, hsq2, hrt1, hrt2] at hsq_exp
      linarith [h1, hsq_exp]
    have htot : c₁ ^ 2 * frobNormSq A₁ + c₂ ^ 2 * frobNormSq A₂ +
        (c₁ ^ 2 * frobNormSq A₂ + c₂ ^ 2 * frobNormSq A₁) = (c₁ ^ 2 + c₂ ^ 2) * (frobNormSq A₁ + frobNormSq A₂) := by ring
    rw [hexp]
    rw [hcsum, hunit, mul_one] at htot
    rw [habs] at hprod
    linarith [hprod, haux, htot]
  have hle := sqrt_frobNormSq_matAd_le (((c₁ : ℝ) : ℂ) • A₁ + ((c₂ : ℝ) : ℂ) • A₂) (T i.1)
  have hsq_le : Real.sqrt (frobNormSq (physModeGColor M T A₁ A₂ i)) ≤ 2 := by
    have h1 : Real.sqrt (frobNormSq (((c₁ : ℝ) : ℂ) • A₁ + ((c₂ : ℝ) : ℂ) • A₂)) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hAk_le
    rw [hT1, Real.sqrt_one, mul_one] at hle
    exact le_trans hle (by linarith)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
  rw [Real.sq_sqrt (frobNormSq_nonneg _)] at h2
  linarith

/-- Orthonormal basis coordinate expansion in `Submodule.span ℝ (Set.range T)`. -/
public lemma eq_sum_frobInner_of_mem_span (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    X = ∑ a : Fin M.dim, ((frobInner (T a) X : ℝ) : ℂ) • T a := by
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
    change (r : ℂ) • ∑ a : Fin M.dim, ((frobInner (T a) x : ℝ) : ℂ) • T a =
      ∑ a : Fin M.dim, ((frobInner (T a) ((r : ℂ) • x) : ℝ) : ℂ) • T a
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsm : frobInner (T a) ((r : ℂ) • x) = r * frobInner (T a) x := by
      unfold frobInner
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hsm, Complex.ofReal_mul, smul_smul]

/-- Exact Parseval inner-product identity in `Submodule.span ℝ (Set.range T)`. -/
public lemma frobInner_eq_sum_coords_of_mem_span (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T))
    (hY : Y ∈ Submodule.span ℝ (Set.range T)) :
    ∑ a : Fin M.dim, frobInner (T a) X * frobInner (T a) Y = frobInner X Y := by
  have htr_im0 : ∀ a b : Fin M.dim, (((T a)ᴴ * T b).trace).im = 0 := by
    intro a b
    have h1' : (((T a)ᴴ * T b).trace).im = -(((T b)ᴴ * T a).trace).im := by
      have hct := Matrix.trace_conjTranspose ((T a)ᴴ * T b)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
      have him := congrArg Complex.im hct
      simp only [Complex.star_def, Complex.conj_im] at him; linarith
    have htr_comm : ((T a)ᴴ * T b).trace = ((T b)ᴴ * T a).trace := by
      rw [hskew a, hskew b, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg,
        Matrix.trace_neg, Matrix.trace_mul_comm]
    linarith [congrArg Complex.im htr_comm]
  symm
  conv_lhs => rw [eq_sum_frobInner_of_mem_span M T horth hX, eq_sum_frobInner_of_mem_span M T horth hY]
  unfold frobInner
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_eq_single a]
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : (((T a)ᴴ * T a).trace).re = 1 := by simpa [frobInner] using horth a a
    rw [Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, h1, htr_im0 a a]; ring
  · intro b _ hba
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    have h1 : (((T a)ᴴ * T b).trace).re = 0 := by
      have := horth a b; simp [frobInner, Ne.symm hba] at this; exact this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, htr_im0 a b]; ring
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Exact corner bracket anchor coordinates `cornerBracketCoords M T F_anc U`:
for ANY `F_anc : Fin 2 × Fin M.dim → ℝ` and `U : Matrix`, returns the orthonormal `T`-coordinates
of `([F_anc_0, U], [F_anc_1, U])`. -/
noncomputable def cornerBracketCoords (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin 2 × Fin M.dim → ℝ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Fin 2 × Fin M.dim → ℝ := fun j =>
  frobInner (T j.2) (matAd (if j.1 = 0 then (linCombPair T F_anc).1 else (linCombPair T F_anc).2) U)

/-- **Exact vanishing of the noise-anchor mismatch `-(Ac * f_c) - bf_c = 0`** when `BuF_anc` is
chosen as `cornerBracketCoords M T F_anc U`! Eliminates the `nd` term from EVERY `R_noise` bound! -/
public lemma adMatrix_mulVec_neg_sub_cornerBracketCoords_eq_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin 2 × Fin M.dim → ℝ)
    (U : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    -((adMatrix M T U).mulVec (F_anc ∘ finProdFinEquiv.symm)) -
      ((cornerBracketCoords M T F_anc U) ∘ finProdFinEquiv.symm) = 0 := by
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Function.comp_apply,
    Matrix.mulVec, dotProduct, adMatrix, Matrix.of_apply, cornerBracketCoords]
  set pi := finProdFinEquiv.symm i
  have hsum : (∑ j : Fin (2 * M.dim),
      (if pi.1 = (finProdFinEquiv.symm j).1 then
        frobInner (T pi.2) (matAd U (T (finProdFinEquiv.symm j).2)) else 0) *
      F_anc (finProdFinEquiv.symm j)) =
      ∑ b : Fin M.dim, frobInner (T pi.2) (matAd U (T b)) * F_anc (pi.1, b) := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single pi.1]
    · simp only [↓reduceIte]
    · intro μ _ hμ; refine Finset.sum_eq_zero fun b _ => ?_; simp [Ne.symm hμ]
    · intro h; exact absurd (Finset.mem_univ pi.1) h
  rw [hsum]
  have hlin : frobInner (T pi.2)
      (matAd (if pi.1 = 0 then (linCombPair T F_anc).1 else (linCombPair T F_anc).2) U) =
      -(∑ b : Fin M.dim, frobInner (T pi.2) (matAd U (T b)) * F_anc (pi.1, b)) := by
    have hcomp : (if pi.1 = 0 then (linCombPair T F_anc).1 else (linCombPair T F_anc).2) =
        ∑ b : Fin M.dim, ((F_anc (pi.1, b) : ℝ) : ℂ) • T b := by
      unfold linCombPair
      by_cases h0 : pi.1 = 0
      · simp [h0]
      · have h1 : pi.1 = 1 := by omega
        simp [h1]
    rw [hcomp]
    have hmat_sum : matAd (∑ b : Fin M.dim, ((F_anc (pi.1, b) : ℝ) : ℂ) • T b) U =
        ∑ b : Fin M.dim, ((F_anc (pi.1, b) : ℝ) : ℂ) • matAd (T b) U := by
      unfold matAd
      rw [Finset.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [hmat_sum]
    have hfrob_sum : ∀ s : Finset (Fin M.dim),
        frobInner (T pi.2) (∑ b ∈ s, ((F_anc (pi.1, b) : ℝ) : ℂ) • matAd (T b) U) =
        ∑ b ∈ s, F_anc (pi.1, b) * frobInner (T pi.2) (matAd (T b) U) := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => unfold frobInner; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold frobInner
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rw [hfrob_sum Finset.univ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hanti : matAd (T b) U = -matAd U (T b) := by unfold matAd; abel
    have hneg : frobInner (T pi.2) (-matAd U (T b)) = -frobInner (T pi.2) (matAd U (T b)) := by
      unfold frobInner; rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
    rw [hanti, hneg]; ring
  rw [hlin]; ring

/-! ### 2. Actual Physical Contact Vectors `physActualU`, `physActualV`, Parseval Synthesis, & `‖V‖²` -/

/-- Exact actual physical contact vector `U_i = L⁻¹ * d_S f_i` at subcell corners (`v1.tex:753`),
so `⟨physActualU i, physActualU j⟩` equals the EXACT contact term of `D_{f_i} Z(f_j)` with ZERO
contact mismatch! -/
noncomputable def physActualU (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (R L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  (L : ℝ)⁻¹ * centeredHalfStepCornerCoords M (R * L) L T (physModeFCont M T m i) idx.1 idx.2

/-- Exact actual physical contact vector `V_i = L⁻¹ * d_S g_i` at subcell corners (`v1.tex:753`),
so `⟨physActualV i, physActualV j⟩` equals the EXACT contact term of `D_{g_i} Z(g_j)` with ZERO
contact mismatch! -/
noncomputable def physActualV (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (R L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  (L : ℝ)⁻¹ * centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m i) idx.1 idx.2

/-- Centered-difference product rule for `modePhaseF`. -/
public lemma centered_diff_prod_modePhaseF (χp χm θ h : ℝ) (σ : Bool) :
    χp * modePhaseF σ (θ + h) - χm * modePhaseF σ (θ - h) =
      ((χp + χm) / 2) * (2 * Real.sin h) * (-modePhaseG σ θ) +
      (χp - χm) * Real.cos h * modePhaseF σ θ := by
  cases σ <;> simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
  · rw [Real.cos_add, Real.cos_sub]; ring
  · rw [Real.sin_add, Real.sin_sub]; ring

/-- Centered-difference product rule for `modePhaseG`. -/
public lemma centered_diff_prod_modePhaseG (χp χm θ h : ℝ) (σ : Bool) :
    χp * modePhaseG σ (θ + h) - χm * modePhaseG σ (θ - h) =
      ((χp + χm) / 2) * (2 * Real.sin h) * modePhaseF σ θ +
      (χp - χm) * Real.cos h * modePhaseG σ θ := by
  cases σ <;> simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
  · rw [Real.sin_add, Real.sin_sub]; ring
  · rw [Real.cos_add, Real.cos_sub]; ring

/-- Exact centered-product-rule formula for `physActualU` at every `(c, μ, b)`! -/
public lemma physActualU_eq_split (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) :
    let S : ℕ := R * L
    let c := idx.1
    let μ := idx.2.1
    let b := idx.2.2
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
    let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
    let k := i.2.2.1
    let kμ : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)
    let hμ : ℝ := Real.pi * kμ / (S : ℝ)
    let p : ℝ := norm2Pi k
    physActualU M T R L m i idx =
      if b = i.1 then
        (L : ℝ)⁻¹ * (
          (((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p)) * (-discreteRealModeOpp L k i.2.1 c) +
          ((S : ℝ) * (χp - χm) * (Real.cos hμ / p)) * discreteRealMode L k i.2.1 c)
      else 0 := by
  intro S c μ b z₁ z₂ δ χp χm k kμ hμ p
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hR hL).ne'
  set θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
  have hθ_eq : 2 * Real.pi * ((k.1 : ℝ) * (c.1 : ℕ) + (k.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) = θ := by
    dsimp only [θ, z₁, z₂]; ring
  have hmodeF : Real.sqrt 2 * modePhaseF i.2.1 θ = discreteRealMode L k i.2.1 c := by
    unfold discreteRealMode modePhaseF; rw [hθ_eq]; cases i.2.1 <;> simp
  have hmodeG : Real.sqrt 2 * modePhaseG i.2.1 θ = discreteRealModeOpp L k i.2.1 c := by
    unfold discreteRealModeOpp modePhaseG; rw [hθ_eq]; cases i.2.1 <;> simp
  have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)
      else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) = θ + hμ := by
    dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_ne] <;> ring
  have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)
      else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) = θ - hμ := by
    dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_ne] <;> ring
  unfold physActualU centeredHalfStepCornerCoords physModeFCont
  dsimp only
  have hcomb : (if μ = 0 then
        ((S : ℝ) : ℂ) • ((((Real.sqrt 2 * p⁻¹ * cutoffChiReal m (z₁ + δ) z₂ *
            modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • T i.1) -
          (((Real.sqrt 2 * p⁻¹ * cutoffChiReal m (z₁ - δ) z₂ *
            modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • T i.1))
      else
        ((S : ℝ) : ℂ) • ((((Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ (z₂ + δ) *
            modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) : ℝ) : ℂ) • T i.1) -
          (((Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ (z₂ - δ) *
            modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) : ℝ) : ℂ) • T i.1))) =
      ((((S : ℝ) * Real.sqrt 2 * p⁻¹ * (χp * modePhaseF i.2.1 (θ + hμ) - χm * modePhaseF i.2.1 (θ - hμ)) : ℝ) : ℂ)) • T i.1 := by
    by_cases hμ0 : μ = 0
    · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
      have hχp : χp = cutoffChiReal m (z₁ + δ) z₂ := by dsimp only [χp]; simp [hμ0]
      have hχm : χm = cutoffChiReal m (z₁ - δ) z₂ := by dsimp only [χm]; simp [hμ0]
      rw [harg_p, harg_m, hχp, hχm, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 2; ring
    · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
      have hχp : χp = cutoffChiReal m z₁ (z₂ + δ) := by dsimp only [χp]; simp [hμ0]
      have hχm : χm = cutoffChiReal m z₁ (z₂ - δ) := by dsimp only [χm]; simp [hμ0]
      rw [harg_p, harg_m, hχp, hχm, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 2; ring
  change (L : ℝ)⁻¹ * frobInner (T b) _ = _
  rw [hcomb]
  have hfrob : frobInner (T b)
      ((((S : ℝ) * Real.sqrt 2 * p⁻¹ * (χp * modePhaseF i.2.1 (θ + hμ) - χm * modePhaseF i.2.1 (θ - hμ)) : ℝ) : ℂ) • T i.1) =
      ((S : ℝ) * Real.sqrt 2 * p⁻¹ * (χp * modePhaseF i.2.1 (θ + hμ) - χm * modePhaseF i.2.1 (θ - hμ))) *
        (if b = i.1 then 1 else 0) := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]
    have ho := horth b i.1; unfold frobInner at ho; rw [ho]; ring
  rw [hfrob, centered_diff_prod_modePhaseF]
  split_ifs
  · rw [mul_one, ← hmodeF, ← hmodeG]; ring
  · ring

/-- Exact centered-product-rule formula for `physActualV` at every `(c, μ, b)`! -/
public lemma physActualV_eq_split (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) :
    let S : ℕ := R * L
    let c := idx.1
    let μ := idx.2.1
    let b := idx.2.2
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
    let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
    let k := i.2.2.1
    let kμ : ℝ := if μ = 0 then (k.1 : ℝ) else (k.2 : ℝ)
    let hμ : ℝ := Real.pi * kμ / (S : ℝ)
    let p : ℝ := norm2Pi k
    physActualV M T A₁ A₂ R L m i idx =
      (L : ℝ)⁻¹ * frobInner (T b) (physModeGColor M T A₁ A₂ i) * (
        (((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) * discreteRealMode L k i.2.1 c +
        ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) * discreteRealModeOpp L k i.2.1 c) := by
  intro S c μ b z₁ z₂ δ χp χm k kμ hμ p
  have hS_ne : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hR hL).ne'
  set θ : ℝ := 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)
  have hθ_eq : 2 * Real.pi * ((k.1 : ℝ) * (c.1 : ℕ) + (k.2 : ℝ) * (c.2 : ℕ)) / (L : ℝ) = θ := by
    dsimp only [θ, z₁, z₂]; ring
  have hmodeF : Real.sqrt 2 * modePhaseF i.2.1 θ = discreteRealMode L k i.2.1 c := by
    unfold discreteRealMode modePhaseF; rw [hθ_eq]; cases i.2.1 <;> simp
  have hmodeG : Real.sqrt 2 * modePhaseG i.2.1 θ = discreteRealModeOpp L k i.2.1 c := by
    unfold discreteRealModeOpp modePhaseG; rw [hθ_eq]; cases i.2.1 <;> simp
  have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)
      else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) = θ + hμ := by
    dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_ne] <;> ring
  have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)
      else 2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) = θ - hμ := by
    dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_ne] <;> ring
  unfold physActualV centeredHalfStepCornerCoords physModeGCont
  dsimp only
  have hcomb : (if μ = 0 then
        ((S : ℝ) : ℂ) • ((((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m (z₁ + δ) z₂ *
            modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ + δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i) -
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m (z₁ - δ) z₂ *
            modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * (z₁ - δ) + (k.2 : ℝ) * z₂)) : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i))
      else
        ((S : ℝ) : ℂ) • ((((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m z₁ (z₂ + δ) *
            modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ + δ))) : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i) -
          (((Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m z₁ (z₂ - δ) *
            modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * (z₂ - δ))) : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i))) =
      ((((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG i.2.1 (θ + hμ) - χm * modePhaseG i.2.1 (θ - hμ)) : ℝ) : ℂ)) •
        physModeGColor M T A₁ A₂ i := by
    by_cases hμ0 : μ = 0
    · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
      have hχp : χp = cutoffChiReal m (z₁ + δ) z₂ := by dsimp only [χp]; simp [hμ0]
      have hχm : χm = cutoffChiReal m (z₁ - δ) z₂ := by dsimp only [χm]; simp [hμ0]
      rw [harg_p, harg_m, hχp, hχm, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 2; ring
    · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
      have hχp : χp = cutoffChiReal m z₁ (z₂ + δ) := by dsimp only [χp]; simp [hμ0]
      have hχm : χm = cutoffChiReal m z₁ (z₂ - δ) := by dsimp only [χm]; simp [hμ0]
      rw [harg_p, harg_m, hχp, hχm, ← sub_smul, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 2; ring
  change (L : ℝ)⁻¹ * frobInner (T b) _ = _
  rw [hcomb]
  have hfrob : frobInner (T b)
      ((((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG i.2.1 (θ + hμ) - χm * modePhaseG i.2.1 (θ - hμ)) : ℝ) : ℂ) •
        physModeGColor M T A₁ A₂ i) =
      ((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG i.2.1 (θ + hμ) - χm * modePhaseG i.2.1 (θ - hμ))) *
        frobInner (T b) (physModeGColor M T A₁ A₂ i) := by
    unfold frobInner
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  rw [hfrob, centered_diff_prod_modePhaseG, ← hmodeF, ← hmodeG]; ring

private lemma cutoffChiReal_bounds_01 (m : ℕ) (x y : ℝ) :
    0 ≤ cutoffChiReal m x y ∧ cutoffChiReal m x y ≤ 1 := by
  unfold cutoffChiReal
  have h1 : 0 ≤ 1 - Real.cos (Real.pi * x) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * x) ^ (2 * m) ≤ 1 := by
    have hc : 0 ≤ Real.cos (Real.pi * x) ^ (2 * m) ∧ Real.cos (Real.pi * x) ^ (2 * m) ≤ 1 := by
      rw [pow_mul]
      exact ⟨pow_nonneg (sq_nonneg _) m,
        pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x), sq_nonneg (Real.sin (Real.pi * x))])⟩
    exact ⟨by linarith, by linarith⟩
  have h2 : 0 ≤ 1 - Real.cos (Real.pi * y) ^ (2 * m) ∧ 1 - Real.cos (Real.pi * y) ^ (2 * m) ≤ 1 := by
    have hc : 0 ≤ Real.cos (Real.pi * y) ^ (2 * m) ∧ Real.cos (Real.pi * y) ^ (2 * m) ≤ 1 := by
      rw [pow_mul]
      exact ⟨pow_nonneg (sq_nonneg _) m,
        pow_le_one₀ (sq_nonneg _) (by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * y), sq_nonneg (Real.sin (Real.pi * y))])⟩
    exact ⟨by linarith, by linarith⟩
  exact ⟨sq_nonneg _, by
    have h12 : (1 - Real.cos (Real.pi * x) ^ (2 * m)) * (1 - Real.cos (Real.pi * y) ^ (2 * m)) ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
        _ = 1 := one_mul 1
    have hnn : 0 ≤ (1 - Real.cos (Real.pi * x) ^ (2 * m)) * (1 - Real.cos (Real.pi * y) ^ (2 * m)) :=
      mul_nonneg h1.1 h2.1
    nlinarith⟩

/-- Exact Parseval synthesis for `physActualU` (`v1.tex:753`):
`∑ idx, (∑ i, z i * physActualU i idx)² ≤ (1 + 128 * π * m / M_cut)² * ∑ i, (z i)²`! -/
public theorem physActualU_parseval_synthesis
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut) (halias : K_cut < Real.pi * (L : ℝ))
    (z : OrderedModeIdx M M_cut K_cut → ℝ) :
    (∑ idx : CellNoiseIdx M L,
      (∑ i : OrderedModeIdx M M_cut K_cut, z i * physActualU M T R L m i idx) ^ 2) ≤
    (1 + 128 * Real.pi * (m : ℝ) / M_cut) ^ 2 *
      ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hS_pos : (0 : ℝ) < ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  let S : ℕ := R * L
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let χ_avg : Fin 2 → Fin L × Fin L → ℝ := fun μ c =>
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    if μ = 0 then (cutoffChiReal m (z₁ + δ) z₂ + cutoffChiReal m (z₁ - δ) z₂) / 2
    else (cutoffChiReal m z₁ (z₂ + δ) + cutoffChiReal m z₁ (z₂ - δ)) / 2
  let χ_diff : Fin 2 → Fin L × Fin L → ℝ := fun μ c =>
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    if μ = 0 then (S : ℝ) * (cutoffChiReal m (z₁ + δ) z₂ - cutoffChiReal m (z₁ - δ) z₂)
    else (S : ℝ) * (cutoffChiReal m z₁ (z₂ + δ) - cutoffChiReal m z₁ (z₂ - δ))
  have hχ_avg_bd : ∀ μ c, |χ_avg μ c| ≤ 1 := fun μ c => by
    dsimp only [χ_avg]; split_ifs
    · have ha := cutoffChiReal_bounds_01 m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have hb := cutoffChiReal_bounds_01 m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
      rw [abs_of_nonneg (by linarith)]; linarith
    · have ha := cutoffChiReal_bounds_01 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have hb := cutoffChiReal_bounds_01 m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
      rw [abs_of_nonneg (by linarith)]; linarith
  have hχ_diff_bd : ∀ μ c, |χ_diff μ c| ≤ 64 * Real.pi * (m : ℝ) := fun μ c => by
    dsimp only [χ_diff]; split_ifs
    · rw [abs_mul, abs_of_pos hS_pos]
      have hlip := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
        ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
      have hd : |((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ)| +
          |(c.2.1 : ℝ) / (L : ℝ) - (c.2.1 : ℝ) / (L : ℝ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, add_zero]
        have h2d : ((c.1.1 : ℝ) / (L : ℝ) + δ) - ((c.1.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
          dsimp only [δ]
          rw [show ((c.1.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) - ((c.1.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) =
            2 * (2 * (S : ℝ))⁻¹ by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        rw [h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hlip
      calc (S : ℝ) * |cutoffChiReal m _ _ - cutoffChiReal m _ _|
          ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hlip hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
    · rw [abs_mul, abs_of_pos hS_pos]
      have hlip := cutoffChiReal_lipschitz m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)
        ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)
      have hd : |(c.1.1 : ℝ) / (L : ℝ) - (c.1.1 : ℝ) / (L : ℝ)| +
          |((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ)| = (S : ℝ)⁻¹ := by
        rw [sub_self, abs_zero, zero_add]
        have h2d : ((c.2.1 : ℝ) / (L : ℝ) + δ) - ((c.2.1 : ℝ) / (L : ℝ) - δ) = (S : ℝ)⁻¹ := by
          dsimp only [δ]
          rw [show ((c.2.1 : ℝ) / (L : ℝ) + (2 * (S : ℝ))⁻¹) - ((c.2.1 : ℝ) / (L : ℝ) - (2 * (S : ℝ))⁻¹) =
            2 * (2 * (S : ℝ))⁻¹ by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
        rw [h2d, abs_of_pos (inv_pos.mpr hS_pos)]
      rw [hd] at hlip
      calc (S : ℝ) * |cutoffChiReal m _ _ - cutoffChiReal m _ _|
          ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hlip hS_pos.le
        _ = 64 * Real.pi * (m : ℝ) := by rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
  let A : CellNoiseIdx M L → ℝ := fun idx =>
    (L : ℝ)⁻¹ * ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
      let kμ : ℝ := if idx.2.1 = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ)
      let mult := 2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)) / norm2Pi p.2.1
      z (idx.2.2, p) * mult * (χ_avg idx.2.1 idx.1 * (-discreteRealModeOpp L p.2.1 p.1 idx.1))
  let B : CellNoiseIdx M L → ℝ := fun idx =>
    (L : ℝ)⁻¹ * ∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
      let kμ : ℝ := if idx.2.1 = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ)
      let mult := Real.cos (Real.pi * kμ / (S : ℝ)) / norm2Pi p.2.1
      z (idx.2.2, p) * mult * (χ_diff idx.2.1 idx.1 * discreteRealMode L p.2.1 p.1 idx.1)
  have hsplit : ∀ idx : CellNoiseIdx M L,
      (∑ i : OrderedModeIdx M M_cut K_cut, z i * physActualU M T R L m i idx) = A idx + B idx := by
    intro idx
    rw [Fintype.sum_prod_type, Finset.sum_eq_single idx.2.2]
    · simp_rw [physActualU_eq_split M T horth hR hL]
      simp only [↓reduceIte]
      dsimp only [A, B, χ_avg, χ_diff, S, δ]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    · intro a _ ha
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [physActualU_eq_split M T horth hR hL]; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ idx.2.2) h
  have hA_sq : ∑ idx : CellNoiseIdx M L, (A idx) ^ 2 ≤ ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
    let zSwap : Fin M.dim → Fin 2 → Bool × {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
      fun b μ p =>
        let kμ : ℝ := if μ = 0 then (p.2.1.1 : ℝ) else (p.2.1.2 : ℝ)
        let mult := 2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)) / norm2Pi p.2.1
        (match p.1 with | false => z (b, (true, p.2)) | true => -z (b, (false, p.2))) * mult
    have hA_rew : ∀ idx : CellNoiseIdx M L, (A idx) ^ 2 = ((L : ℝ) ^ 2)⁻¹ *
        (∑ p : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          zSwap idx.2.2 idx.2.1 p * (χ_avg idx.2.1 idx.1 * discreteRealMode L p.2.1 p.1 idx.1)) ^ 2 := by
      intro idx
      dsimp only [A]; rw [mul_pow, inv_pow]; congr 1; congr 1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Fintype.sum_bool, Fintype.sum_bool]
      simp only [zSwap, discreteRealModeOpp_eq_swap]; ring
    simp_rw [hA_rew]
    rw [Fintype.sum_prod_type]
    have hreord : (∑ c : Fin L × Fin L, ∑ p : Fin 2 × Fin M.dim,
          ((L : ℝ) ^ 2)⁻¹ * (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            zSwap p.2 p.1 q * (χ_avg p.1 c * discreteRealMode L q.2.1 q.1 c)) ^ 2) =
        ∑ b : Fin M.dim, ∑ μ : Fin 2, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            zSwap b μ q * (χ_avg μ c * discreteRealMode L q.2.1 q.1 c)) ^ 2 := by
      rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
    rw [hreord]
    have h1 : (∑ b : Fin M.dim, ∑ μ : Fin 2, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            zSwap b μ q * (χ_avg μ c * discreteRealMode L q.2.1 q.1 c)) ^ 2) ≤
        ∑ b : Fin M.dim, ∑ μ : Fin 2, ∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
          (zSwap b μ q) ^ 2 :=
      Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun μ _ =>
        discrete_cutoff_parseval_synthesis hL_pos halias (χ_avg μ) (hχ_avg_bd μ) (zSwap b μ)
    refine h1.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
        (∑ μ : Fin 2, (zSwap b μ q) ^ 2) ≤
          (match q.1 with | false => z (b, (true, q.2)) | true => -z (b, (false, q.2))) ^ 2 := by
      intro q
      have hkne := (mem_halfAnnulusInt_ge_M hM_pos.le q.2.2).2
      have hpos : 0 < freqNormSq q.2.1 := by
        unfold freqNormSq; by_contra hle; push Not at hle
        have h1 : (q.2.1.1 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (q.2.1.1 : ℝ), sq_nonneg (q.2.1.2 : ℝ)]
        have h2 : (q.2.1.2 : ℝ) ^ 2 = 0 := by nlinarith [sq_nonneg (q.2.1.1 : ℝ), sq_nonneg (q.2.1.2 : ℝ)]
        exact hkne (Prod.ext (by exact_mod_cast sq_eq_zero_iff.mp h1) (by exact_mod_cast sq_eq_zero_iff.mp h2))
      have hsin_sq : ∀ x : ℝ, (2 * (S : ℝ) * Real.sin (Real.pi * x / (S : ℝ))) ^ 2 ≤ (2 * Real.pi * x) ^ 2 := fun x => by
        have h1 : |2 * (S : ℝ) * Real.sin (Real.pi * x / (S : ℝ))| ≤ |2 * Real.pi * x| := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
          calc 2 * (S : ℝ) * |Real.sin (Real.pi * x / (S : ℝ))|
              ≤ 2 * (S : ℝ) * |Real.pi * x / (S : ℝ)| :=
                mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
            _ = |2 * Real.pi * x| := by
                rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos,
                  abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                field_simp [hS_pos.ne']; ring
        have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rwa [sq_abs, sq_abs] at h2
      rw [Fin.sum_univ_two]
      dsimp only [zSwap]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, mul_pow, div_pow]
      have hnp2 : (norm2Pi q.2.1) ^ 2 = (2 * Real.pi) ^ 2 * freqNormSq q.2.1 := by
        unfold norm2Pi freqNormSq; rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hsum_le : (2 * (S : ℝ) * Real.sin (Real.pi * (q.2.1.1 : ℝ) / (S : ℝ))) ^ 2 / (norm2Pi q.2.1) ^ 2 +
          (2 * (S : ℝ) * Real.sin (Real.pi * (q.2.1.2 : ℝ) / (S : ℝ))) ^ 2 / (norm2Pi q.2.1) ^ 2 ≤ 1 := by
        rw [← add_div, div_le_one (by rw [hnp2]; positivity)]
        have hle1 := hsin_sq (q.2.1.1 : ℝ)
        have hle2 := hsin_sq (q.2.1.2 : ℝ)
        rw [hnp2]; unfold freqNormSq
        have hsq_sum : (2 * Real.pi * (q.2.1.1 : ℝ)) ^ 2 + (2 * Real.pi * (q.2.1.2 : ℝ)) ^ 2 =
            (2 * Real.pi) ^ 2 * ((q.2.1.1 : ℝ) ^ 2 + (q.2.1.2 : ℝ) ^ 2) := by ring
        linarith only [hle1, hle2, hsq_sum]
      set z0 := match q.1 with | false => z (b, (true, q.2)) | true => -z (b, (false, q.2))
      rw [← mul_add]
      have hsum_le' : 2 ^ 2 * (S : ℝ) ^ 2 * Real.sin (Real.pi * (q.2.1.1 : ℝ) / (S : ℝ)) ^ 2 / norm2Pi q.2.1 ^ 2 +
          2 ^ 2 * (S : ℝ) ^ 2 * Real.sin (Real.pi * (q.2.1.2 : ℝ) / (S : ℝ)) ^ 2 / norm2Pi q.2.1 ^ 2 ≤ 1 := by
        simpa only [mul_pow] using hsum_le
      exact (mul_le_mul_of_nonneg_left hsum_le' (sq_nonneg z0)).trans_eq (mul_one _)
    refine (Finset.sum_le_sum fun q _ => hinner q).trans_eq ?_
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]; simp only [neg_sq]; ring
  have hB_sq : ∑ idx : CellNoiseIdx M L, (B idx) ^ 2 ≤
      (128 * Real.pi * (m : ℝ) / M_cut) ^ 2 * ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
    by_cases hm0 : m = 0
    · subst hm0
      have hB0 : ∀ idx, B idx = 0 := fun idx => by
        dsimp only [B]
        have hcd0 : χ_diff idx.2.1 idx.1 = 0 := by
          have hb := hχ_diff_bd idx.2.1 idx.1; simp at hb; exact hb
        simp [hcd0]
      simp [hB0]
    · have hcpos : 0 < 64 * Real.pi * (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        positivity
      let χ_d1 : Fin 2 → Fin L × Fin L → ℝ := fun μ c => χ_diff μ c / (64 * Real.pi * (m : ℝ))
      have hχ_d1 : ∀ μ c, |χ_d1 μ c| ≤ 1 := fun μ c => by
        dsimp only [χ_d1]; rw [abs_div, abs_of_pos hcpos, div_le_one hcpos]; exact hχ_diff_bd μ c
      let wB : Fin M.dim → Fin 2 → Bool × {k // k ∈ halfAnnulusInt M_cut K_cut} → ℝ :=
        fun b μ q =>
          let kμ : ℝ := if μ = 0 then (q.2.1.1 : ℝ) else (q.2.1.2 : ℝ)
          z (b, q) * (Real.cos (Real.pi * kμ / (S : ℝ)) / norm2Pi q.2.1)
      have hB_rew : ∀ idx : CellNoiseIdx M L, (B idx) ^ 2 =
          (64 * Real.pi * (m : ℝ)) ^ 2 * (((L : ℝ) ^ 2)⁻¹ *
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB idx.2.2 idx.2.1 q * (χ_d1 idx.2.1 idx.1 * discreteRealMode L q.2.1 q.1 idx.1)) ^ 2) := by
        intro idx
        have hlin : B idx = (64 * Real.pi * (m : ℝ)) * ((L : ℝ)⁻¹ *
            ∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB idx.2.2 idx.2.1 q * (χ_d1 idx.2.1 idx.1 * discreteRealMode L q.2.1 q.1 idx.1)) := by
          dsimp only [B, wB, χ_d1]
          rw [mul_left_comm]; congr 1
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
          field_simp [hcpos.ne']
        rw [hlin]
        rw [mul_pow (64 * Real.pi * (m : ℝ)), mul_pow (L : ℝ)⁻¹, inv_pow]
      simp_rw [hB_rew, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      have hreord : (∑ c : Fin L × Fin L, ∑ p : Fin 2 × Fin M.dim,
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB p.2 p.1 q * (χ_d1 p.1 c * discreteRealMode L q.2.1 q.1 c)) ^ 2) =
          ∑ b : Fin M.dim, ∑ μ : Fin 2, ∑ c : Fin L × Fin L,
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB b μ q * (χ_d1 μ c * discreteRealMode L q.2.1 q.1 c)) ^ 2 := by
        rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_comm]
      have hreord' : ((L : ℝ) ^ 2)⁻¹ * (∑ x : Fin L × Fin L, ∑ y : Fin 2 × Fin M.dim,
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB (x, y).2.2 (x, y).2.1 q * (χ_d1 (x, y).2.1 (x, y).1 * discreteRealMode L q.2.1 q.1 (x, y).1)) ^ 2) =
          ∑ b : Fin M.dim, ∑ μ : Fin 2, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB b μ q * (χ_d1 μ c * discreteRealMode L q.2.1 q.1 c)) ^ 2 := by
        dsimp only; rw [hreord, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.mul_sum _ _ _
      rw [hreord']
      have h1 : (∑ b : Fin M.dim, ∑ μ : Fin 2, ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
            (∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
              wB b μ q * (χ_d1 μ c * discreteRealMode L q.2.1 q.1 c)) ^ 2) ≤
          ∑ b : Fin M.dim, ∑ μ : Fin 2, ∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            (wB b μ q) ^ 2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun μ _ =>
          discrete_cutoff_parseval_synthesis hL_pos halias (χ_d1 μ) (hχ_d1 μ) (wB b μ)
      have h2 : (∑ b : Fin M.dim, ∑ μ : Fin 2, ∑ q : Bool × {k // k ∈ halfAnnulusInt M_cut K_cut},
            (wB b μ q) ^ 2) ≤
          (2 / M_cut ^ 2) * ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun q _ => ?_
        have hp_ge : M_cut ≤ norm2Pi q.2.1 := by
          rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le q.2.2).1
        have hcos_le : ∀ x : ℝ, (Real.cos x / norm2Pi q.2.1) ^ 2 ≤ 1 / M_cut ^ 2 := fun x => by
          rw [div_pow, one_div]
          calc Real.cos x ^ 2 / norm2Pi q.2.1 ^ 2
              ≤ 1 / norm2Pi q.2.1 ^ 2 := div_le_div_of_nonneg_right
                (by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x)]) (sq_nonneg _)
            _ = (norm2Pi q.2.1 ^ 2)⁻¹ := one_div _
            _ ≤ (M_cut ^ 2)⁻¹ := inv_anti₀ (sq_pos_of_pos hM_pos) (pow_le_pow_left₀ hM_pos.le hp_ge 2)
        rw [Fin.sum_univ_two]; dsimp only [wB]
        simp only [mul_pow, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        have hc0 := hcos_le (Real.pi * (q.2.1.1 : ℝ) / (S : ℝ))
        have hc1 := hcos_le (Real.pi * (q.2.1.2 : ℝ) / (S : ℝ))
        have hcomb : (z (b, q)) ^ 2 * (Real.cos (Real.pi * (q.2.1.1 : ℝ) / (S : ℝ)) / norm2Pi q.2.1) ^ 2 +
            (z (b, q)) ^ 2 * (Real.cos (Real.pi * (q.2.1.2 : ℝ) / (S : ℝ)) / norm2Pi q.2.1) ^ 2 ≤
            (z (b, q)) ^ 2 * (1 / M_cut ^ 2) + (z (b, q)) ^ 2 * (1 / M_cut ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hc0 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _))
        exact hcomb.trans_eq (by ring)
      calc (64 * Real.pi * (m : ℝ)) ^ 2 * _
          ≤ (64 * Real.pi * (m : ℝ)) ^ 2 * ((2 / M_cut ^ 2) * ∑ i, (z i) ^ 2) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
        _ ≤ (128 * Real.pi * (m : ℝ) / M_cut) ^ 2 * ∑ i, (z i) ^ 2 := by
            have hconst : (64 * Real.pi * (m : ℝ)) ^ 2 * (2 / M_cut ^ 2) ≤
                (128 * Real.pi * (m : ℝ) / M_cut) ^ 2 := by
              rw [div_pow]; field_simp [hM_pos.ne']; nlinarith [sq_nonneg (64 * Real.pi * (m : ℝ))]
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hconst (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  -- Combine `hA_sq` and `hB_sq` via Cauchy-Schwarz `∑ (A + B)² ≤ (√(∑ A²) + √(∑ B²))²`!
  simp_rw [hsplit]
  set Z2 := ∑ i : OrderedModeIdx M M_cut K_cut, (z i) ^ 2
  have hZ2_nn : 0 ≤ Z2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcs : ∑ idx : CellNoiseIdx M L, A idx * B idx ≤
      Real.sqrt (∑ idx : CellNoiseIdx M L, (A idx) ^ 2) *
      Real.sqrt (∑ idx : CellNoiseIdx M L, (B idx) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    calc ∑ idx, A idx * B idx ≤ |∑ idx, A idx * B idx| := le_abs_self _
      _ = Real.sqrt ((∑ idx, A idx * B idx) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ idx, (A idx) ^ 2) * (∑ idx, (B idx) ^ 2)) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B)
  have hrtA : Real.sqrt (∑ idx : CellNoiseIdx M L, (A idx) ^ 2) ≤ Real.sqrt Z2 :=
    Real.sqrt_le_sqrt hA_sq
  have hrtB : Real.sqrt (∑ idx : CellNoiseIdx M L, (B idx) ^ 2) ≤
      (128 * Real.pi * (m : ℝ) / M_cut) * Real.sqrt Z2 := by
    calc _ ≤ Real.sqrt ((128 * Real.pi * (m : ℝ) / M_cut) ^ 2 * Z2) := Real.sqrt_le_sqrt hB_sq
      _ = (128 * Real.pi * (m : ℝ) / M_cut) * Real.sqrt Z2 := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hAB : ∑ idx : CellNoiseIdx M L, A idx * B idx ≤
      (128 * Real.pi * (m : ℝ) / M_cut) * Z2 := by
    calc _ ≤ Real.sqrt Z2 * ((128 * Real.pi * (m : ℝ) / M_cut) * Real.sqrt Z2) :=
          hcs.trans (mul_le_mul hrtA hrtB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (128 * Real.pi * (m : ℝ) / M_cut) * (Real.sqrt Z2 * Real.sqrt Z2) := by ring
      _ = (128 * Real.pi * (m : ℝ) / M_cut) * Z2 := by rw [Real.mul_self_sqrt hZ2_nn]
  have hexp : (∑ idx : CellNoiseIdx M L, (A idx + B idx) ^ 2) =
      (∑ idx : CellNoiseIdx M L, (A idx) ^ 2) +
      2 * (∑ idx : CellNoiseIdx M L, A idx * B idx) +
      (∑ idx : CellNoiseIdx M L, (B idx) ^ 2) := by
    simp_rw [add_sq, Finset.sum_add_distrib]
    have h2 : (∑ idx : CellNoiseIdx M L, 2 * A idx * B idx) = 2 * ∑ idx : CellNoiseIdx M L, A idx * B idx := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h2]
  rw [hexp]; nlinarith [hA_sq, hB_sq, hAB]

private lemma physActualV_pair_sq_29
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ}
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}) (c : Fin L × Fin L) (μ : Fin 2) :
    let S : ℕ := R * L
    let δ : ℝ := (2 * (S : ℝ))⁻¹
    let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
    let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
    let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
    let hμ : ℝ := Real.pi * kμ / (S : ℝ)
    let p : ℝ := norm2Pi k.1
    (∑ σ : Bool, ∑ b : Fin M.dim, (physActualV M T A₁ A₂ R L m (a, (σ, k)) (c, (μ, b))) ^ 2) =
      ((L : ℝ) ^ 2)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) * 2 *
        ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) ^ 2 +
         ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) ^ 2) := by
  intro S δ z₁ z₂ χp χm kμ hμ p
  have hcross0 : ∑ σ : Bool, discreteRealMode L k.1 σ c * discreteRealModeOpp L k.1 σ c = 0 := by
    rw [Fintype.sum_bool]
    simp only [discreteRealModeOpp_eq_swap]; ring
  have hmem : physModeGColor M T A₁ A₂ (a, (false, k)) ∈ Submodule.span ℝ (Set.range T) := by
    unfold physModeGColor
    exact matAd_mem_span_of_closed T hclosed
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
      (Submodule.subset_span ⟨a, rfl⟩)
  have hsum_b : ∀ σ : Bool,
      (∑ b : Fin M.dim, (physActualV M T A₁ A₂ R L m (a, (σ, k)) (c, (μ, b))) ^ 2) =
      ((L : ℝ) ^ 2)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) *
        ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) * discreteRealMode L k.1 σ c +
         ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) * discreteRealModeOpp L k.1 σ c) ^ 2 := by
    intro σ
    have hV_b : ∀ b : Fin M.dim, physActualV M T A₁ A₂ R L m (a, (σ, k)) (c, (μ, b)) =
        (L : ℝ)⁻¹ * frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, k))) *
          ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) * discreteRealMode L k.1 σ c +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) * discreteRealModeOpp L k.1 σ c) := fun b =>
      physActualV_eq_split M T A₁ A₂ hR hL (a, (σ, k)) (c, (μ, b))
    simp_rw [hV_b]
    have hfactor : ∀ b : Fin M.dim,
        ((L : ℝ)⁻¹ * frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, k))) *
          ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) * discreteRealMode L k.1 σ c +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) * discreteRealModeOpp L k.1 σ c)) ^ 2 =
        (frobInner (T b) (physModeGColor M T A₁ A₂ (a, (false, k)))) ^ 2 *
          (((L : ℝ) ^ 2)⁻¹ * ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) * discreteRealMode L k.1 σ c +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) * discreteRealModeOpp L k.1 σ c) ^ 2) := fun b => by
      rw [← inv_pow]; ring
    simp_rw [hfactor, ← Finset.sum_mul, frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hmem]
    ring
  simp_rw [hsum_b, ← Finset.mul_sum]
  set A1 := ((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)
  set B1 := (S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)
  have hexp : (∑ σ : Bool, (A1 * discreteRealMode L k.1 σ c + B1 * discreteRealModeOpp L k.1 σ c) ^ 2) =
      A1 ^ 2 * (∑ σ : Bool, (discreteRealMode L k.1 σ c) ^ 2) +
      2 * A1 * B1 * (∑ σ : Bool, discreteRealMode L k.1 σ c * discreteRealModeOpp L k.1 σ c) +
      B1 ^ 2 * (∑ σ : Bool, (discreteRealModeOpp L k.1 σ c) ^ 2) := by
    simp_rw [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hmid : (∑ σ : Bool, 2 * (A1 * discreteRealMode L k.1 σ c) * (B1 * discreteRealModeOpp L k.1 σ c)) =
        2 * A1 * B1 * ∑ σ : Bool, discreteRealMode L k.1 σ c * discreteRealModeOpp L k.1 σ c := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
    rw [hmid]
  rw [hexp, discreteRealMode_bool_sq_sum, discreteRealModeOpp_bool_sq_sum, hcross0]; ring

/-- Exact norm bound for `physActualV` (`v1.tex:753–758`):
`∑ i, ∑ idx, (physActualV i idx)² ≤ I_chi * (M.cG / 2) * T_ann + (16 * π * M.cG + 200 * π * M.cG)`
whenever `m * T_ann ≤ L`, `128 * π * m ≤ M_cut`, `2 * π ≤ M_cut`, `0 ≤ K_cut`! -/
public theorem physActualV_norm_sq_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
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
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut : ℝ} (hM_pos : 0 < M_cut)
    (hMmT : (128 * Real.pi * (m : ℝ)) ^ 2 * annulus2PiT M_cut K_cut ≤ M_cut ^ 2)
    (hmT : (m : ℝ) * annulus2PiT M_cut K_cut ≤ (L : ℝ))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ idx : CellNoiseIdx M L,
      (physActualV M T A₁ A₂ R L m i idx) ^ 2) ≤
    cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut +
      (40 * Real.pi * M.cG + M.cG) := by
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hS_pos : (0 : ℝ) < ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hS_ge_L : (L : ℝ) ≤ ((R * L : ℕ) : ℝ) := by
    have : L ≤ R * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (by omega))
    exact_mod_cast this
  let S : ℕ := R * L
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  have hpair_sq := fun a k c μ =>
    physActualV_pair_sq_29 M T hskew horth hclosed (m := m) (M_cut := M_cut) (K_cut := K_cut) hR hL A₁ A₂ hA₁ hA₂ a k c μ
  -- Bound the `(χp + χm)/2` and `S * (χp - χm)` factors at every `(c, μ)`
  have hχ_avg_sq : ∀ (c : Fin L × Fin L) (μ : Fin 2),
      let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
      let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
      let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
      let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
      ((χp + χm) / 2) ^ 2 ≤ (gridCutoff L m c) ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ) := by
    intro c μ z₁ z₂ χp χm
    have hgc : gridCutoff L m c = cutoffChiReal m z₁ z₂ := by
      unfold gridCutoff cutoffChiReal; dsimp only [z₁, z₂]
      rw [mul_div_assoc, mul_div_assoc]
    have h01_c := cutoffChiReal_bounds_01 m z₁ z₂
    have h01_p : 0 ≤ χp ∧ χp ≤ 1 := by
      dsimp only [χp]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
    have h01_m : 0 ≤ χm ∧ χm ≤ 1 := by
      dsimp only [χm]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
    have hdiff : |(χp + χm) / 2 - cutoffChiReal m z₁ z₂| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
      have hp_err : |χp - cutoffChiReal m z₁ z₂| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
        dsimp only [χp]; split_ifs
        · have h := cutoffChiReal_lipschitz m z₁ z₂ (z₁ + δ) z₂
          have hd : |(z₁ + δ) - z₁| + |z₂ - z₂| = (2 * (S : ℝ))⁻¹ := by
            rw [add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)]
          rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
        · have h := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ + δ)
          have hd : |z₁ - z₁| + |(z₂ + δ) - z₂| = (2 * (S : ℝ))⁻¹ := by
            rw [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_of_pos (by positivity)]
          rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
      have hm_err : |χm - cutoffChiReal m z₁ z₂| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
        dsimp only [χm]; split_ifs
        · have h := cutoffChiReal_lipschitz m z₁ z₂ (z₁ - δ) z₂
          have hd : |(z₁ - δ) - z₁| + |z₂ - z₂| = (2 * (S : ℝ))⁻¹ := by
            rw [sub_sub_cancel_left, sub_self, abs_zero, add_zero, abs_neg, abs_of_pos (by positivity)]
          rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
        · have h := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ - δ)
          have hd : |z₁ - z₁| + |(z₂ - δ) - z₂| = (2 * (S : ℝ))⁻¹ := by
            rw [sub_self, abs_zero, zero_add, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
          rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
      have hrew : (χp + χm) / 2 - cutoffChiReal m z₁ z₂ =
          ((χp - cutoffChiReal m z₁ z₂) + (χm - cutoffChiReal m z₁ z₂)) / 2 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (χp - cutoffChiReal m z₁ z₂) (χm - cutoffChiReal m z₁ z₂)]
    have hS_div : 32 * Real.pi * (m : ℝ) / (S : ℝ) ≤ 32 * Real.pi * (m : ℝ) / (L : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hL_rpos hS_ge_L
    have hsq_diff : ((χp + χm) / 2) ^ 2 - (cutoffChiReal m z₁ z₂) ^ 2 =
        ((χp + χm) / 2 + cutoffChiReal m z₁ z₂) * ((χp + χm) / 2 - cutoffChiReal m z₁ z₂) := by ring
    have hsum_le2 : 0 ≤ (χp + χm) / 2 + cutoffChiReal m z₁ z₂ ∧ (χp + χm) / 2 + cutoffChiReal m z₁ z₂ ≤ 2 :=
      ⟨by linarith, by linarith⟩
    have hle_diff : (χp + χm) / 2 - cutoffChiReal m z₁ z₂ ≤ 32 * Real.pi * (m : ℝ) / (L : ℝ) :=
      (le_abs_self _).trans (hdiff.trans hS_div)
    have hmul_le : ((χp + χm) / 2 + cutoffChiReal m z₁ z₂) * ((χp + χm) / 2 - cutoffChiReal m z₁ z₂) ≤
        2 * (32 * Real.pi * (m : ℝ) / (L : ℝ)) := by
      rcases le_total 0 ((χp + χm) / 2 - cutoffChiReal m z₁ z₂) with hpos | hneg
      · exact mul_le_mul hsum_le2.2 hle_diff hpos (by norm_num)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hsum_le2.1 hneg) (by positivity)
    rw [hgc]
    have h64 : 2 * (32 * Real.pi * (m : ℝ) / (L : ℝ)) = 64 * Real.pi * (m : ℝ) / (L : ℝ) := by ring
    linarith only [hsq_diff, hmul_le, h64]
  have hχ_diff_sq : ∀ (c : Fin L × Fin L) (μ : Fin 2),
      let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
      let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
      let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
      let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
      ((S : ℝ) * (χp - χm)) ^ 2 ≤ (64 * Real.pi * (m : ℝ)) ^ 2 := by
    intro c μ z₁ z₂ χp χm
    have h1 : |(S : ℝ) * (χp - χm)| ≤ 64 * Real.pi * (m : ℝ) := by
      rw [abs_mul, abs_of_pos hS_pos]
      dsimp only [χp, χm]; split_ifs
      · have h := cutoffChiReal_lipschitz m (z₁ - δ) z₂ (z₁ + δ) z₂
        have hd : |(z₁ + δ) - (z₁ - δ)| + |z₂ - z₂| = (S : ℝ)⁻¹ := by
          rw [sub_self, abs_zero, add_zero]
          have h2 : (z₁ + δ) - (z₁ - δ) = (S : ℝ)⁻¹ := by
            dsimp only [δ]; rw [show (z₁ + (2 * (S : ℝ))⁻¹) - (z₁ - (2 * (S : ℝ))⁻¹) = 2 * (2 * (S : ℝ))⁻¹ by ring,
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
          rw [h2, abs_of_pos (inv_pos.mpr hS_pos)]
        rw [hd] at h
        calc (S : ℝ) * |cutoffChiReal m _ _ - cutoffChiReal m _ _|
            ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h hS_pos.le
          _ = 64 * Real.pi * (m : ℝ) := by rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
      · have h := cutoffChiReal_lipschitz m z₁ (z₂ - δ) z₁ (z₂ + δ)
        have hd : |z₁ - z₁| + |(z₂ + δ) - (z₂ - δ)| = (S : ℝ)⁻¹ := by
          rw [sub_self, abs_zero, zero_add]
          have h2 : (z₂ + δ) - (z₂ - δ) = (S : ℝ)⁻¹ := by
            dsimp only [δ]; rw [show (z₂ + (2 * (S : ℝ))⁻¹) - (z₂ - (2 * (S : ℝ))⁻¹) = 2 * (2 * (S : ℝ))⁻¹ by ring,
              mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
          rw [h2, abs_of_pos (inv_pos.mpr hS_pos)]
        rw [hd] at h
        calc (S : ℝ) * |cutoffChiReal m _ _ - cutoffChiReal m _ _|
            ≤ (S : ℝ) * (64 * Real.pi * (m : ℝ) * (S : ℝ)⁻¹) := mul_le_mul_of_nonneg_left h hS_pos.le
          _ = 64 * Real.pi * (m : ℝ) := by rw [← mul_assoc, mul_comm (S : ℝ), mul_assoc, mul_inv_cancel₀ hS_pos.ne', mul_one]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  -- Reorder full sum over `(a, (σ, k))` and `(c, (μ, b))`
  have hreord :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ idx : CellNoiseIdx M L, (physActualV M T A₁ A₂ R L m i idx) ^ 2) =
      ∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ c : Fin L × Fin L, ∑ μ : Fin 2,
          ∑ σ : Bool, ∑ b : Fin M.dim, (physActualV M T A₁ A₂ R L m (a, (σ, k)) (c, (μ, b))) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hinner : ∀ σ : Bool, (∑ idx : CellNoiseIdx M L, (physActualV M T A₁ A₂ R L m (a, (σ, k)) idx) ^ 2) =
        ∑ c : Fin L × Fin L, ∑ μ : Fin 2, ∑ b : Fin M.dim, (physActualV M T A₁ A₂ R L m (a, (σ, k)) (c, (μ, b))) ^ 2 := fun σ => by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun c _ => Fintype.sum_prod_type _
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  rw [hreord]
  simp_rw [hpair_sq]
  -- Bound each `(a, k)` term cleanly after summing over `μ` and `c`!
  have hak_le : ∀ (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      (∑ c : Fin L × Fin L, ∑ μ : Fin 2,
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
        let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
        let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
        let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
        let hμ : ℝ := Real.pi * kμ / (S : ℝ)
        let p : ℝ := norm2Pi k.1
        ((L : ℝ) ^ 2)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) * 2 *
          ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) ^ 2 +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) ^ 2)) ≤
      2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) *
        ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
          64 * Real.pi * (m : ℝ) / (L : ℝ) +
          2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2) := by
    intro a k
    have hkne := (mem_halfAnnulusInt_ge_M hM_pos.le k.2).2
    have hp_pos : 0 < norm2Pi k.1 := by
      rw [← freq2PiNorm_eq_norm2Pi]; exact lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
    have hnp2 : (norm2Pi k.1) ^ 2 = freq2PiNormSq k.1 := by
      rw [← freq2PiNorm_eq_norm2Pi]; unfold freq2PiNorm
      exact Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
    have hsin_sq : ∀ x : ℝ, (2 * (S : ℝ) * Real.sin (Real.pi * x / (S : ℝ))) ^ 2 ≤ (2 * Real.pi * x) ^ 2 := fun x => by
      have h1 : |2 * (S : ℝ) * Real.sin (Real.pi * x / (S : ℝ))| ≤ |2 * Real.pi * x| := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
        calc 2 * (S : ℝ) * |Real.sin (Real.pi * x / (S : ℝ))|
            ≤ 2 * (S : ℝ) * |Real.pi * x / (S : ℝ)| :=
              mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
          _ = |2 * Real.pi * x| := by
              rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos,
                abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              field_simp [hS_pos.ne']; ring
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, sq_abs] at h2
    have hcell : ∀ c : Fin L × Fin L,
        (∑ μ : Fin 2,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
          let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
          let hμ : ℝ := Real.pi * kμ / (S : ℝ)
          let p : ℝ := norm2Pi k.1
          ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) ^ 2 +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) ^ 2)) ≤
        (freq2PiNormSq k.1)⁻¹ *
          ((gridCutoff L m c) ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ) +
            2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2) := by
      intro c
      have hμ_bd : ∀ μ : Fin 2,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
          let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
          let hμ : ℝ := Real.pi * kμ / (S : ℝ)
          let p : ℝ := norm2Pi k.1
          ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) ^ 2 +
           ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) ^ 2) ≤
          ((gridCutoff L m c) ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ)) *
            ((2 * Real.pi * kμ) ^ 2 / p ^ 4) +
          (64 * Real.pi * (m : ℝ)) ^ 2 / p ^ 4 := fun μ => by
        dsimp only
        have h1 := hχ_avg_sq c μ
        have h2 := hχ_diff_sq c μ
        have h3 := hsin_sq (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ))
        have hcos1 : Real.cos (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)) ^ 2 ≤ 1 := by
          nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)),
            sq_nonneg (Real.sin (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)))]
        have hp4 : (norm2Pi k.1 ^ 2) ^ 2 = norm2Pi k.1 ^ 4 := by ring
        rw [mul_pow, mul_pow]
        have hd1 : (2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)) / norm2Pi k.1 ^ 2) ^ 2 =
            (2 * (S : ℝ) * Real.sin (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ))) ^ 2 / norm2Pi k.1 ^ 4 := by
          rw [div_pow, hp4]
        have hd2 : (Real.cos (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)) / norm2Pi k.1 ^ 2) ^ 2 =
            Real.cos (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ)) ^ 2 / norm2Pi k.1 ^ 4 := by
          rw [div_pow, hp4]
        rw [hd1, hd2]
        refine add_le_add ?_ ?_
        · exact mul_le_mul h1 (div_le_div_of_nonneg_right h3 (by positivity))
            (by positivity) (by positivity)
        · calc ((S : ℝ) * ((if μ = 0 then cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) + δ) ((c.2.1 : ℝ) / (L : ℝ))
                else cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) + δ)) -
              (if μ = 0 then cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ) - δ) ((c.2.1 : ℝ) / (L : ℝ))
                else cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ) - δ)))) ^ 2 *
                (Real.cos _ ^ 2 / norm2Pi k.1 ^ 4)
              ≤ (64 * Real.pi * (m : ℝ)) ^ 2 * (1 / norm2Pi k.1 ^ 4) :=
                mul_le_mul h2 (div_le_div_of_nonneg_right hcos1 (by positivity)) (by positivity) (by positivity)
            _ = (64 * Real.pi * (m : ℝ)) ^ 2 / norm2Pi k.1 ^ 4 := by ring
      refine (Finset.sum_le_sum fun μ _ => hμ_bd μ).trans_eq ?_
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have hsum_k : (2 * Real.pi * (k.1.1 : ℝ)) ^ 2 + (2 * Real.pi * (k.1.2 : ℝ)) ^ 2 = norm2Pi k.1 ^ 2 := by
        rw [hnp2]; unfold freq2PiNormSq freqNormSq; ring
      rw [← hnp2]
      have hlhs_eq :
          (gridCutoff L m c ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ)) * ((2 * Real.pi * (k.1.1 : ℝ)) ^ 2 / norm2Pi k.1 ^ 4) +
            (64 * Real.pi * (m : ℝ)) ^ 2 / norm2Pi k.1 ^ 4 +
          ((gridCutoff L m c ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ)) * ((2 * Real.pi * (k.1.2 : ℝ)) ^ 2 / norm2Pi k.1 ^ 4) +
            (64 * Real.pi * (m : ℝ)) ^ 2 / norm2Pi k.1 ^ 4) =
          ((gridCutoff L m c ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ)) *
              ((2 * Real.pi * (k.1.1 : ℝ)) ^ 2 + (2 * Real.pi * (k.1.2 : ℝ)) ^ 2) +
            2 * (64 * Real.pi * (m : ℝ)) ^ 2) / norm2Pi k.1 ^ 4 := by ring
      rw [hlhs_eq, hsum_k]; field_simp [hp_pos.ne']
    have hsum_le : (∑ c : Fin L × Fin L, ∑ μ : Fin 2,
          let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
          let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
          let hμ : ℝ := Real.pi * kμ / (S : ℝ)
          let p : ℝ := norm2Pi k.1
          ((L : ℝ) ^ 2)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) * 2 *
            ((((χp + χm) / 2) * (2 * (S : ℝ) * Real.sin hμ / p ^ 2)) ^ 2 +
             ((S : ℝ) * (χp - χm) * (Real.cos hμ / p ^ 2)) ^ 2)) ≤
        ∑ c : Fin L × Fin L, ((L : ℝ) ^ 2)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) * 2 *
          ((freq2PiNormSq k.1)⁻¹ * ((gridCutoff L m c) ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ) +
            2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2)) := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hcell c)
        (by have := frobNormSq_nonneg (physModeGColor M T A₁ A₂ (a, (false, k))); positivity)
    refine hsum_le.trans_eq ?_
    rw [← Finset.mul_sum]
    have hL2 : (∑ c : Fin L × Fin L, ((freq2PiNormSq k.1)⁻¹ *
          ((gridCutoff L m c) ^ 2 + 64 * Real.pi * (m : ℝ) / (L : ℝ) +
            2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2))) =
        (freq2PiNormSq k.1)⁻¹ * ((∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
          (L : ℝ) ^ 2 * (64 * Real.pi * (m : ℝ) / (L : ℝ) +
            2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2)) := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hL2]; field_simp [hL_rpos.ne']; ring
  -- Sum `hak_le` over `(a, k)` using `hT_cas` and `halfAnnulus_inv_cube_sum_le`!
  have hsum_ak := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hak_le a k
  -- Pull the uniform `2 * (64π m)² / M_cut²` factor outside the `(a, k)` sum!
  have hterm_split : ∀ (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) *
        ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
          64 * Real.pi * (m : ℝ) / (L : ℝ) +
          2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2) ≤
      ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
        64 * Real.pi * (m : ℝ) / (L : ℝ) +
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
        (2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k)))) := by
    intro a k
    have hp_ge : M_cut ≤ norm2Pi k.1 := by
      rw [← freq2PiNorm_eq_norm2Pi]; exact (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
    have hdiv : 2 * (64 * Real.pi * (m : ℝ)) ^ 2 / (norm2Pi k.1) ^ 2 ≤
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hM_pos) (pow_le_pow_left₀ hM_pos.le hp_ge 2)
    have hnn : 0 ≤ 2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))) := by
      have := frobNormSq_nonneg (physModeGColor M T A₁ A₂ (a, (false, k)))
      unfold freq2PiNormSq freqNormSq; positivity
    have hm := mul_le_mul_of_nonneg_left hdiv hnn
    linarith
  have h1 := hsum_ak.trans (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => hterm_split a k)
  have h1_rhs :
      (∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
          64 * Real.pi * (m : ℝ) / (L : ℝ) +
          2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
          (2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k))))) =
      ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
        64 * Real.pi * (m : ℝ) / (L : ℝ) +
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
        (∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k)))) := by
    simp_rw [← Finset.mul_sum]
  rw [h1_rhs] at h1
  have hcas_eval :
      (∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        2 * (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (false, k)))) =
      (M.cG / 2) * annulus2PiT M_cut K_cut := by
    have hc := hT_cas M_cut K_cut A₁ A₂ hA₁ hA₂
    rw [hunit, mul_one] at hc
    rw [← hc, Finset.sum_comm]
    rw [← Finset.sum_attach (halfAnnulusInt M_cut K_cut)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => by unfold physModeGColor; ring
  rw [hcas_eval] at h1
  have hgrid := gridCutoff_avg_sq_sub_cutoffIntegral hL_pos m
  have hgrid_hi : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2 ≤
      cutoffIntegral m + 16 * Real.pi * (m : ℝ) / (L : ℝ) := by
    linarith [(abs_le.mp hgrid).2]
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hcG_pos : 0 < M.cG := M.cG_pos
  have hstep2 :
      ((((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
        64 * Real.pi * (m : ℝ) / (L : ℝ) +
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
        ((M.cG / 2) * annulus2PiT M_cut K_cut) ≤
      (cutoffIntegral m + 80 * Real.pi * (m : ℝ) / (L : ℝ) +
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
        ((M.cG / 2) * annulus2PiT M_cut K_cut) := by
    have hadd : (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) +
        64 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2 ≤
        cutoffIntegral m + 80 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2 := by
      have h80 : 16 * Real.pi * (m : ℝ) / (L : ℝ) + 64 * Real.pi * (m : ℝ) / (L : ℝ) =
          80 * Real.pi * (m : ℝ) / (L : ℝ) := by ring
      linarith only [hgrid_hi, h80]
    exact mul_le_mul_of_nonneg_right hadd (by positivity)
  have herr1 : (80 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) ≤
      40 * Real.pi * M.cG := by
    have hrew : (80 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) =
        (40 * Real.pi * M.cG) * ((m : ℝ) * annulus2PiT M_cut K_cut / (L : ℝ)) := by ring
    rw [hrew]
    have hdiv1 : (m : ℝ) * annulus2PiT M_cut K_cut / (L : ℝ) ≤ 1 := (div_le_one hL_rpos).mpr hmT
    have h40 : 0 ≤ 40 * Real.pi * M.cG := by have := Real.pi_pos; positivity
    nlinarith
  have herr2 : (2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) * ((M.cG / 2) * annulus2PiT M_cut K_cut) ≤
      M.cG := by
    have hrew : (2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) * ((M.cG / 2) * annulus2PiT M_cut K_cut) =
        (M.cG / 4) * ((128 * Real.pi * (m : ℝ)) ^ 2 * annulus2PiT M_cut K_cut / M_cut ^ 2) := by ring
    rw [hrew]
    have hdiv1 : (128 * Real.pi * (m : ℝ)) ^ 2 * annulus2PiT M_cut K_cut / M_cut ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hM_pos)).mpr hMmT
    have hcG : 0 < M.cG := M.cG_pos
    nlinarith
  have hexp_rhs :
      (cutoffIntegral m + 80 * Real.pi * (m : ℝ) / (L : ℝ) +
        2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) *
        ((M.cG / 2) * annulus2PiT M_cut K_cut) =
      cutoffIntegral m * (M.cG / 2) * annulus2PiT M_cut K_cut +
      (80 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) +
      (2 * (64 * Real.pi * (m : ℝ)) ^ 2 / M_cut ^ 2) * ((M.cG / 2) * annulus2PiT M_cut K_cut) := by ring
  exact h1.trans (hstep2.trans (by linarith only [herr1, herr2, hexp_rhs]))

/-! ### 3. Exact Pointwise Paired-Phase Vanishing (`B_3_ward = B_4_ward = 0` & Term 5 Nested Current = 0) -/

/-- For ANY edge field `(F₁, F₂)` and ANY corner coordinates `F_anc` independent of `σ : Bool`,
the nested double-bracket joint current
`∑ σ : Bool, J(B_{g_σ} B_{f_σ} F, cornerBracketCoords (cornerBracketCoords F_anc f_σ(z_c)) g_σ(z_c))`
vanishes **POINTWISE IDENTICALLY** at every `(ω_ring, n)`!
Discharges `B_3_ward = 0`, `B_4_ward = 0`, the `eq:covclaim` nested current, AND Term 5's nested
current in one stroke! -/
public theorem paired_bool_double_jointCurrent_eq_zero
    (M : PCMGroupRep) {β : ℝ} {R L m : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ}
    (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut})
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    let idx : Bool → OrderedModeIdx M M_cut K_cut := fun σ => (a, (σ, k))
    let f_u : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun σ => physModeF M T (R * L) m (idx σ)
    let g_u : Bool → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun σ => physModeG M T A₁ A₂ (R * L) m (idx σ)
    let BF : Bool → (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) ×
        (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
      fun σ => endpointAvgBracketField (f_u σ) F₁ F₂
    let B2F : Bool → (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) ×
        (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :=
      fun σ => endpointAvgBracketField (g_u σ) (BF σ).1 (BF σ).2
    let BuF_anc : Bool → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun σ c =>
      cornerBracketCoords M T (F_anc c) (f_u σ (subcellShiftSite R c (0, 0)))
    let Bu2F_anc : Bool → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ := fun σ c =>
      cornerBracketCoords M T (BuF_anc σ c) (g_u σ (subcellShiftSite R c (0, 0)))
    ∑ σ : Bool, jointCurrentOfField M C h T (B2F σ).1 (B2F σ).2 (Bu2F_anc σ) p = 0 := by
  intro idx f_u g_u BF B2F BuF_anc Bu2F_anc
  rw [← jointCurrentOfField_sum Finset.univ M C h T (fun σ => (B2F σ).1) (fun σ => (B2F σ).2) Bu2F_anc p]
  have h1 : (fun q => ∑ σ : Bool, (B2F σ).1 q) = fun _ => 0 := funext fun q =>
    (paired_bool_double_endpointAvgBracket_eq_zero M T A₁ A₂ F₁ F₂ (R * L) m a k q).1
  have h2 : (fun q => ∑ σ : Bool, (B2F σ).2 q) = fun _ => 0 := funext fun q =>
    (paired_bool_double_endpointAvgBracket_eq_zero M T A₁ A₂ F₁ F₂ (R * L) m a k q).2
  have h3 : (fun c j => ∑ σ : Bool, Bu2F_anc σ c j) = fun _ _ => 0 := by
    funext c j
    have hlc_in : ∀ μ : Fin 2, (if μ = 0 then (linCombPair T (F_anc c)).1 else (linCombPair T (F_anc c)).2) ∈
        Submodule.span ℝ (Set.range T) := fun μ => by
      unfold linCombPair
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte]
        exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (F_anc c (0, b)) (Submodule.subset_span (Set.mem_range_self b))
      · simp only [hμ, ↓reduceIte]
        exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (F_anc c (1, b)) (Submodule.subset_span (Set.mem_range_self b))
    have hf_in : ∀ σ : Bool, f_u σ (subcellShiftSite R c (0, 0)) ∈ Submodule.span ℝ (Set.range T) := fun σ => by
      dsimp only [f_u]; unfold physModeF physModeFCont
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hBu_eq : ∀ σ : Bool,
        (if j.1 = 0 then (linCombPair T (BuF_anc σ c)).1 else (linCombPair T (BuF_anc σ c)).2) =
        matAd (if j.1 = 0 then (linCombPair T (F_anc c)).1 else (linCombPair T (F_anc c)).2)
          (f_u σ (subcellShiftSite R c (0, 0))) := fun σ => by
      have hmem := matAd_mem_span_of_closed T hclosed (hlc_in j.1) (hf_in σ)
      have hexp := eq_sum_frobInner_of_mem_span M T horth hmem
      unfold linCombPair
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceIte] at hexp ⊢; exact hexp.symm
      · simp only [hj, ↓reduceIte] at hexp ⊢; exact hexp.symm
    have hmatAd_smul_r : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd X (((α : ℝ) : ℂ) • Y) = (((α : ℝ) : ℂ)) • matAd X Y := fun α X Y => by
      unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hmatAd_smul_l : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        matAd (((α : ℝ) : ℂ) • X) Y = (((α : ℝ) : ℂ)) • matAd X Y := fun α X Y => by
      unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    have hfrob_smul : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        frobInner X (((α : ℝ) : ℂ) • Y) = α * frobInner X Y := fun α X Y => by
      unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im]; ring
    set z₁ : ℝ := ((subcellShiftSite R c (0, 0)).1 : ℝ) / ((R * L : ℕ) : ℝ)
    set z₂ : ℝ := ((subcellShiftSite R c (0, 0)).2 : ℝ) / ((R * L : ℕ) : ℝ)
    set θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * z₂)
    set χc : ℝ := cutoffChiReal m z₁ z₂
    set q_p : ℝ := norm2Pi k.1
    set col : ℝ := frobInner (T j.2) (matAd
      (matAd (if j.1 = 0 then (linCombPair T (F_anc c)).1 else (linCombPair T (F_anc c)).2) (T a))
      (physModeGColor M T A₁ A₂ (idx false)))
    have hterm : ∀ σ : Bool, Bu2F_anc σ c j =
        (Real.sqrt 2 * q_p⁻¹ * χc * modePhaseF σ θ) *
        (Real.sqrt 2 * (q_p ^ 2)⁻¹ * χc * modePhaseG σ θ) * col := fun σ => by
      dsimp only [Bu2F_anc, cornerBracketCoords]
      rw [hBu_eq σ]
      dsimp only [f_u, g_u]
      unfold physModeF physModeG physModeFCont physModeGCont
      dsimp only
      have hcol_indep : physModeGColor M T A₁ A₂ (idx σ) = physModeGColor M T A₁ A₂ (idx false) := rfl
      rw [hcol_indep, hmatAd_smul_r, hmatAd_smul_r, hmatAd_smul_l, smul_smul, ← Complex.ofReal_mul,
        hfrob_smul]
      dsimp only [col, q_p, χc, θ, z₁, z₂]; ring
    simp_rw [hterm]
    rw [Fintype.sum_bool]
    simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]; ring
  rw [h1, h2, h3]
  exact jointCurrentOfField_zero M C h T p

/-! ### 4. Exact `eq:covclaim` Deterministic Contact Sum (`v1.tex:570–585`) -/

/-- Exact paired-`σ` `eq:covclaim` contact sum bound:
with `BuA_anc i c := cornerBracketCoords M T A_coords (f_i(z_c))` and
`c_cov i := v * L⁻² ∑_c ⟨dSg_anc i c, BuA_anc i c⟩`,
`∑ i, (v * I_chi * p⁻² * ‖[A·k̂, T_a]‖² - c_cov i) ≤
  v * (8 * π * M.cG * m / L + 256 * π * M.dim * m / L + 4 * M.dim * K_cut² / (24 * S²)) * T_ann`! -/
public theorem covclaim_contact_sum_sub_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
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
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut v : ℝ} (hM_pos : 0 < M_cut) (hK : 0 ≤ K_cut) (hv : 0 ≤ v)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    let A_coords : Fin 2 × Fin M.dim → ℝ := fun j =>
      frobInner (T j.2) (if j.1 = 0 then A₁ else A₂)
    let c_cov : OrderedModeIdx M M_cut K_cut → ℝ := fun i =>
      v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct
          ((centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m i) c) ∘ finProdFinEquiv.symm)
          ((cornerBracketCoords M T A_coords (physModeF M T (R * L) m i (subcellShiftSite R c (0, 0)))) ∘ finProdFinEquiv.symm))
    ∑ i : OrderedModeIdx M M_cut K_cut,
      (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ *
        frobNormSq (physModeGColor M T A₁ A₂ i) - c_cov i) ≤
      v * (8 * Real.pi * M.cG * (m : ℝ) / (L : ℝ) +
        256 * Real.pi * (M.dim : ℝ) * (m : ℝ) / (L : ℝ) +
        (M.dim : ℝ) * K_cut ^ 2 / (3 * ((R * L : ℕ) : ℝ) ^ 2)) *
        annulus2PiT M_cut K_cut := by
  intro A_coords c_cov
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hS_pos : (0 : ℝ) < ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  have hS_ge_L : (L : ℝ) ≤ ((R * L : ℕ) : ℝ) := by
    have : L ≤ R * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero (by omega))
    exact_mod_cast this
  let S : ℕ := R * L
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  have hlc_A : (linCombPair T A_coords).1 = A₁ ∧ (linCombPair T A_coords).2 = A₂ := by
    unfold linCombPair A_coords
    exact ⟨(eq_sum_frobInner_of_mem_span M T horth hA₁).symm,
      (eq_sum_frobInner_of_mem_span M T horth hA₂).symm⟩
  have htrig_pair : ∀ (χc χp χm θ hμ : ℝ),
      ∑ σ : Bool, (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) *
        (χc * modePhaseF σ θ) = χc * (χp + χm) * Real.sin hμ := fun χc χp χm θ hμ => by
    rw [Fintype.sum_bool]
    simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
    rw [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hring :
        (χp * -(Real.cos θ * Real.cos hμ - Real.sin θ * Real.sin hμ) -
          χm * -(Real.cos θ * Real.cos hμ + Real.sin θ * Real.sin hμ)) * (χc * Real.sin θ) +
        (χp * (Real.sin θ * Real.cos hμ + Real.cos θ * Real.sin hμ) -
          χm * (Real.sin θ * Real.cos hμ - Real.cos θ * Real.sin hμ)) * (χc * Real.cos θ) =
        χc * (χp + χm) * Real.sin hμ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    rw [hring, hsc, mul_one]
  have hcov_pair : ∀ (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      (∑ σ : Bool, c_cov (a, (σ, k))) =
      v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
        let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χc : ℝ := cutoffChiReal m z₁ z₂
        let p : ℝ := norm2Pi k.1
        let d := physModeGColor M T A₁ A₂ (a, (false, k))
        ∑ μ : Fin 2,
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
          let hμ : ℝ := Real.pi * kμ / (S : ℝ)
          (2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin hμ) *
            frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))) := by
    intro a k
    set d := physModeGColor M T A₁ A₂ (a, (false, k))
    have hd_in : d ∈ Submodule.span ℝ (Set.range T) := by
      dsimp only [d]; unfold physModeGColor
      exact matAd_mem_span_of_closed T hclosed
        (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
        (Submodule.subset_span ⟨a, rfl⟩)
    have hAT_in : ∀ μ : Fin 2, matAd (if μ = 0 then A₁ else A₂) (T a) ∈ Submodule.span ℝ (Set.range T) := fun μ => by
      refine matAd_mem_span_of_closed T hclosed ?_ (Submodule.subset_span ⟨a, rfl⟩)
      split_ifs; exact hA₁; exact hA₂
    have hdot_eval : ∀ (σ : Bool) (c : Fin L × Fin L),
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
        let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χc : ℝ := cutoffChiReal m z₁ z₂
        let θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * z₂)
        let p : ℝ := norm2Pi k.1
        dotProduct
          ((centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m (a, (σ, k))) c) ∘ finProdFinEquiv.symm)
          ((cornerBracketCoords M T A_coords (physModeF M T (R * L) m (a, (σ, k)) (subcellShiftSite R c (0, 0)))) ∘ finProdFinEquiv.symm) =
        ∑ μ : Fin 2,
          let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
          let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
          let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
          let hμ : ℝ := Real.pi * kμ / (S : ℝ)
          (2 * (S : ℝ) * (p ^ 3)⁻¹ *
            ((χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) * (χc * modePhaseF σ θ))) *
            frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) := by
      intro σ c z₁ z₂ χc θ p
      unfold dotProduct
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun μ _ => ?_
      set χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
      set χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
      set kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
      set hμ : ℝ := Real.pi * kμ / (S : ℝ)
      have hz_shift : ((subcellShiftSite R c (0, 0)).1 : ℝ) / (S : ℝ) = z₁ ∧
          ((subcellShiftSite R c (0, 0)).2 : ℝ) / (S : ℝ) = z₂ := by
        unfold subcellShiftSite; dsimp only [z₁, z₂, S]
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        constructor <;> (push_cast; field_simp [hR_ne, hL_rpos.ne']; ring)
      have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1.1 : ℝ) * (z₁ + δ) + (k.1.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * (z₂ + δ))) = θ + hμ := by
        dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1.1 : ℝ) * (z₁ - δ) + (k.1.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * (z₂ - δ))) = θ - hμ := by
        dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have hfrob_smul : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          frobInner X (((α : ℝ) : ℂ) • Y) = α * frobInner X Y := fun α X Y => by
        unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      have hmatAd_smul_r : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          matAd X (((α : ℝ) : ℂ) • Y) = (((α : ℝ) : ℂ)) • matAd X Y := fun α X Y => by
        unfold matAd; rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      have h1_b : ∀ b : Fin M.dim,
          centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m (a, (σ, k))) c (μ, b) =
          ((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ))) *
            frobInner (T b) d := fun b => by
        unfold centeredHalfStepCornerCoords physModeGCont
        dsimp only
        have hcol : physModeGColor M T A₁ A₂ (a, (σ, k)) = d := rfl
        rw [hcol]
        by_cases hμ0 : μ = 0
        · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
          have hxp : χp = cutoffChiReal m (z₁ + δ) z₂ := by dsimp only [χp]; simp only [hμ0, ↓reduceIte]
          have hxm : χm = cutoffChiReal m (z₁ - δ) z₂ := by dsimp only [χm]; simp only [hμ0, ↓reduceIte]
          rw [harg_p, harg_m, hxp, hxm, ← sub_smul, smul_smul, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, hfrob_smul]
          congr 1; ring
        · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
          have hxp : χp = cutoffChiReal m z₁ (z₂ + δ) := by dsimp only [χp]; simp only [hμ0, ↓reduceIte]
          have hxm : χm = cutoffChiReal m z₁ (z₂ - δ) := by dsimp only [χm]; simp only [hμ0, ↓reduceIte]
          rw [harg_p, harg_m, hxp, hxm, ← sub_smul, smul_smul, ← Complex.ofReal_sub,
            ← Complex.ofReal_mul, hfrob_smul]
          congr 1; ring
      have h2_b : ∀ b : Fin M.dim,
          cornerBracketCoords M T A_coords (physModeF M T (R * L) m (a, (σ, k)) (subcellShiftSite R c (0, 0))) (μ, b) =
          (Real.sqrt 2 * p⁻¹ * χc * modePhaseF σ θ) * frobInner (T b) (matAd (if μ = 0 then A₁ else A₂) (T a)) := fun b => by
        unfold cornerBracketCoords physModeF physModeFCont
        dsimp only
        rw [hlc_A.1, hlc_A.2, hz_shift.1, hz_shift.2, hmatAd_smul_r, hfrob_smul]
      simp_rw [h1_b, h2_b]
      have hpull : (∑ b : Fin M.dim,
          (((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ))) *
            frobInner (T b) d) *
          ((Real.sqrt 2 * p⁻¹ * χc * modePhaseF σ θ) *
            frobInner (T b) (matAd (if μ = 0 then A₁ else A₂) (T a)))) =
          (2 * (S : ℝ) * (p ^ 3)⁻¹ *
            ((χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) * (χc * modePhaseF σ θ))) *
          ∑ b : Fin M.dim, frobInner (T b) d * frobInner (T b) (matAd (if μ = 0 then A₁ else A₂) (T a)) := by
        rw [Finset.mul_sum]
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        refine Finset.sum_congr rfl fun b _ => ?_
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (S : ℝ) * ((p ^ 2)⁻¹ * p⁻¹) *
              ((χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) * (χc * modePhaseF σ θ)) *
              (frobInner (T b) d * frobInner (T b) (matAd (if μ = 0 then A₁ else A₂) (T a))) := by ring
          _ = _ := by rw [hsq2]; have hp3 : (p ^ 2)⁻¹ * p⁻¹ = (p ^ 3)⁻¹ := by rw [← mul_inv]; ring
                      rw [hp3]
      rw [hpull, frobInner_eq_sum_coords_of_mem_span M T hskew horth hd_in (hAT_in μ)]
    dsimp only [c_cov]
    simp_rw [hdot_eval, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, htrig_pair]; ring
  -- Bound the difference between the grid-cutoff target and `c_cov` per `(a, k)`!
  have hak_diff : ∀ (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}),
      (∑ σ : Bool, (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
          (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (σ, k))) - c_cov (a, (σ, k)))) ≤
      v * (freq2PiNormSq k.1)⁻¹ * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) := by
    intro a k
    rw [Finset.sum_sub_distrib, hcov_pair a k]
    set d := physModeGColor M T A₁ A₂ (a, (false, k))
    have hp_pos : 0 < norm2Pi k.1 := by
      rw [← freq2PiNorm_eq_norm2Pi]; exact lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
    have hp_le : norm2Pi k.1 ≤ K_cut := by
      rw [← freq2PiNorm_eq_norm2Pi]; exact mem_halfAnnulusInt_le_K hK k.2
    have hnp2 : (norm2Pi k.1) ^ 2 = freq2PiNormSq k.1 := by
      rw [← freq2PiNorm_eq_norm2Pi]; unfold freq2PiNorm
      exact Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
    have hdot_d : (∑ μ : Fin 2, (2 * Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / norm2Pi k.1) *
        frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))) = frobNormSq d := by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have h1 : 2 * Real.pi * (k.1.1 : ℝ) / norm2Pi k.1 = (k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) := by
        unfold norm2Pi freqNormSq; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hrt : Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) ≠ 0 := by
          intro h0; have := hp_pos; unfold norm2Pi at this; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
        field_simp [hpi, hrt]
      have h2 : 2 * Real.pi * (k.1.2 : ℝ) / norm2Pi k.1 = (k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) := by
        unfold norm2Pi freqNormSq; have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hrt : Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) ≠ 0 := by
          intro h0; have := hp_pos; unfold norm2Pi at this; rw [h0, mul_zero] at this; exact lt_irrefl 0 this
        field_simp [hpi, hrt]
      rw [h1, h2]
      have hlin : d = ((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • matAd A₁ (T a)) +
          ((((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • matAd A₂ (T a)) := by
        dsimp only [d]; unfold physModeGColor; dsimp only; unfold matAd
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_sub]; abel
      have hdot_eq : frobInner d d = frobInner d
          (((((k.1.1 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • matAd A₁ (T a)) +
           ((((k.1.2 : ℝ) / Real.sqrt (freqNormSq k.1) : ℝ) : ℂ) • matAd A₂ (T a))) :=
        congrArg (frobInner d) hlin
      unfold frobNormSq; rw [hdot_eq]
      unfold frobInner
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        Complex.mul_re, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im]; ring
    have htarget : (∑ σ : Bool, v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
          (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (σ, k)))) =
        v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          2 * (cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ))) ^ 2 *
            (norm2Pi k.1 ^ 2)⁻¹ * frobNormSq d) := by
      have hgc : ∀ c : Fin L × Fin L, gridCutoff L m c = cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) := fun c => by
        unfold gridCutoff cutoffChiReal
        have e1 : Real.pi * ((c.1 : ℕ) : ℝ) / (L : ℝ) = Real.pi * (((c.1 : ℕ) : ℝ) / (L : ℝ)) := mul_div_assoc _ _ _
        have e2 : Real.pi * ((c.2 : ℕ) : ℝ) / (L : ℝ) = Real.pi * (((c.2 : ℕ) : ℝ) / (L : ℝ)) := mul_div_assoc _ _ _
        rw [e1, e2]
      rw [Fintype.sum_bool, ← hnp2]
      have hcol : physModeGColor M T A₁ A₂ (a, (true, k)) = d := rfl
      have hcol2 : physModeGColor M T A₁ A₂ (a, (false, k)) = d := rfl
      rw [hcol, hcol2]
      simp_rw [hgc]
      have hpull_c : ∑ c : Fin L × Fin L,
          2 * cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) ^ 2 * (norm2Pi k.1 ^ 2)⁻¹ * frobNormSq d =
          (∑ c : Fin L × Fin L, cutoffChiReal m ((c.1.1 : ℝ) / (L : ℝ)) ((c.2.1 : ℝ) / (L : ℝ)) ^ 2) *
            (2 * (norm2Pi k.1 ^ 2)⁻¹ * frobNormSq d) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => by ring
      rw [hpull_c]; ring
    rw [htarget, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, ← hnp2]
    have hinner_bd : ∀ μ : Fin 2, |frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))| ≤ 4 := fun μ => by
      have hd_bd : Real.sqrt (frobNormSq d) ≤ 2 := by
        have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a, (false, k))
        calc Real.sqrt (frobNormSq d) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
          _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hAT_bd : Real.sqrt (frobNormSq (matAd (if μ = 0 then A₁ else A₂) (T a))) ≤ 2 := by
        have hT1 : frobNormSq (T a) = 1 := by unfold frobNormSq; simp [horth]
        have hA_le : frobNormSq (if μ = 0 then A₁ else A₂) ≤ 1 := by
          split_ifs <;> linarith [frobNormSq_nonneg A₁, frobNormSq_nonneg A₂, hunit]
        have hle := sqrt_frobNormSq_matAd_le (if μ = 0 then A₁ else A₂) (T a)
        rw [hT1, Real.sqrt_one, mul_one] at hle
        have h1 : Real.sqrt (frobNormSq (if μ = 0 then A₁ else A₂)) ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hA_le
        linarith
      have hd_in : d ∈ Submodule.span ℝ (Set.range T) := by
        dsimp only [d]; unfold physModeGColor
        exact matAd_mem_span_of_closed T hclosed
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span ⟨a, rfl⟩)
      have hAT_in : matAd (if μ = 0 then A₁ else A₂) (T a) ∈ Submodule.span ℝ (Set.range T) := by
        refine matAd_mem_span_of_closed T hclosed ?_ (Submodule.subset_span ⟨a, rfl⟩)
        split_ifs; exact hA₁; exact hA₂
      have hcs : |frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))| ≤
          Real.sqrt (frobNormSq d) * Real.sqrt (frobNormSq (matAd (if μ = 0 then A₁ else A₂) (T a))) := by
        rw [← frobInner_eq_sum_coords_of_mem_span M T hskew horth hd_in hAT_in,
          ← frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hd_in,
          ← frobNormSq_eq_sum_frobInner_sq M T hskew horth _ hAT_in,
          ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
      exact (hcs.trans (mul_le_mul hd_bd hAT_bd (Real.sqrt_nonneg _) (by norm_num))).trans_eq (by norm_num)
    have hcell : ∀ c : Fin L × Fin L,
        let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
        let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
        let χc : ℝ := cutoffChiReal m z₁ z₂
        let p : ℝ := norm2Pi k.1
        2 * χc ^ 2 * (p ^ 2)⁻¹ * frobNormSq d -
          (∑ μ : Fin 2,
            let χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
            let χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
            let kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
            let hμ : ℝ := Real.pi * kμ / (S : ℝ)
            (2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin hμ) *
              frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))) ≤
        (p ^ 2)⁻¹ * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) := by
      intro c z₁ z₂ χc p
      have hT_rew : 2 * χc ^ 2 * (p ^ 2)⁻¹ * frobNormSq d =
          ∑ μ : Fin 2, (2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)))) *
            frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) := by
        rw [← hdot_d, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hp_eq : norm2Pi k.1 = p := rfl
        rw [hp_eq]; field_simp [hp_pos.ne']
      rw [hT_rew, ← Finset.sum_sub_distrib]
      have hμ_le : ∀ μ : Fin 2,
          (2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)))) *
            frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) -
          (2 * (S : ℝ) * (p ^ 3)⁻¹ * χc *
            ((if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)) +
             (if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ))) *
            Real.sin (Real.pi * (if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)) / (S : ℝ))) *
            frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) ≤
          (p ^ 2)⁻¹ * (256 * Real.pi * (m : ℝ) / (L : ℝ) + K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) := by
        intro μ
        set χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
        set χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
        set kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
        have h01c := cutoffChiReal_bounds_01 m z₁ z₂
        have h01p : 0 ≤ χp ∧ χp ≤ 1 := by dsimp only [χp]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
        have h01m : 0 ≤ χm ∧ χm ≤ 1 := by dsimp only [χm]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
        have hk_le : |2 * Real.pi * kμ| ≤ p := by
          dsimp only [p, kμ]; unfold norm2Pi
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          split_ifs
          · calc |(k.1.1 : ℝ)| = Real.sqrt ((k.1.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.2 : ℝ)])
          · calc |(k.1.2 : ℝ)| = Real.sqrt ((k.1.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.1 : ℝ)])
        have hsinc := abs_centered_sinc_sub_le hS_pos (2 * Real.pi * kμ)
        have harg_eq : 2 * Real.pi * kμ / (2 * (S : ℝ)) = Real.pi * kμ / (S : ℝ) := by ring
        rw [harg_eq] at hsinc
        have hsin_bd : |2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ))| ≤ p := by
          rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
          calc 2 * (S : ℝ) * |Real.sin (Real.pi * kμ / (S : ℝ))|
              ≤ 2 * (S : ℝ) * |Real.pi * kμ / (S : ℝ)| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
            _ = |2 * Real.pi * kμ| := by
                rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos,
                  abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
                field_simp [hS_pos.ne']; ring
            _ ≤ p := hk_le
        have hχ_err : |(χp + χm) - 2 * χc| ≤ 64 * Real.pi * (m : ℝ) / (L : ℝ) := by
          have hp_e : |χp - χc| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
            dsimp only [χp, χc]; split_ifs
            · have h := cutoffChiReal_lipschitz m z₁ z₂ (z₁ + δ) z₂
              have hd : |(z₁ + δ) - z₁| + |z₂ - z₂| = (2 * (S : ℝ))⁻¹ := by
                rw [add_sub_cancel_left, sub_self, abs_zero, add_zero, abs_of_pos (by positivity)]
              rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
            · have h := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ + δ)
              have hd : |z₁ - z₁| + |(z₂ + δ) - z₂| = (2 * (S : ℝ))⁻¹ := by
                rw [sub_self, abs_zero, zero_add, add_sub_cancel_left, abs_of_pos (by positivity)]
              rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
          have hm_e : |χm - χc| ≤ 32 * Real.pi * (m : ℝ) / (S : ℝ) := by
            dsimp only [χm, χc]; split_ifs
            · have h := cutoffChiReal_lipschitz m z₁ z₂ (z₁ - δ) z₂
              have hd : |(z₁ - δ) - z₁| + |z₂ - z₂| = (2 * (S : ℝ))⁻¹ := by
                rw [sub_sub_cancel_left, sub_self, abs_zero, add_zero, abs_neg, abs_of_pos (by positivity)]
              rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
            · have h := cutoffChiReal_lipschitz m z₁ z₂ z₁ (z₂ - δ)
              have hd : |z₁ - z₁| + |(z₂ - δ) - z₂| = (2 * (S : ℝ))⁻¹ := by
                rw [sub_self, abs_zero, zero_add, sub_sub_cancel_left, abs_neg, abs_of_pos (by positivity)]
              rw [hd] at h; linarith [show 64 * Real.pi * (m : ℝ) * (2 * (S : ℝ))⁻¹ = 32 * Real.pi * (m : ℝ) / (S : ℝ) by ring]
          have htri : |(χp + χm) - 2 * χc| ≤ |χp - χc| + |χm - χc| := by
            have : (χp + χm) - 2 * χc = (χp - χc) + (χm - χc) := by ring
            rw [this]; exact abs_add_le _ _
          have hdiv : 64 * Real.pi * (m : ℝ) / (S : ℝ) ≤ 64 * Real.pi * (m : ℝ) / (L : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hL_rpos hS_ge_L
          have h32 : 32 * Real.pi * (m : ℝ) / (S : ℝ) + 32 * Real.pi * (m : ℝ) / (S : ℝ) =
              64 * Real.pi * (m : ℝ) / (S : ℝ) := by ring
          linarith only [htri, hp_e, hm_e, h32, hdiv]
        -- Factor out `frobInner d [A_μ, T_a]` and split into `(2 χc - (χp + χm))` + `(2π k_μ - 2 S sin)`!
        have hdiff_id :
            2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * kμ) -
              2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin (Real.pi * kμ / (S : ℝ)) =
            (p ^ 3)⁻¹ * χc * (
              (2 * χc - (χp + χm)) * (2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ))) +
              (2 * χc) * (2 * Real.pi * kμ - 2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)))) := by ring
        have hsc_abs : |2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * kμ) -
            2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin (Real.pi * kμ / (S : ℝ))| ≤
            (p ^ 2)⁻¹ * (64 * Real.pi * (m : ℝ) / (L : ℝ) + K_cut ^ 2 / (12 * (S : ℝ) ^ 2)) := by
          rw [hdiff_id, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp_pos.le 3)),
            abs_of_nonneg h01c.1]
          have ht1 : |(2 * χc - (χp + χm)) * (2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)))| ≤
              (64 * Real.pi * (m : ℝ) / (L : ℝ)) * p := by
            rw [abs_mul, abs_sub_comm]
            exact mul_le_mul hχ_err hsin_bd (abs_nonneg _) (by positivity)
          have ht2 : |(2 * χc) * (2 * Real.pi * kμ - 2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)))| ≤
              2 * (p * K_cut ^ 2 / (24 * (S : ℝ) ^ 2)) := by
            rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * χc), abs_sub_comm]
            have hcub : |2 * Real.pi * kμ| ^ 3 ≤ p * K_cut ^ 2 := by
              have h1 : |2 * Real.pi * kμ| ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hk_le 3
              have h2 : p ^ 2 ≤ K_cut ^ 2 := pow_le_pow_left₀ hp_pos.le hp_le 2
              calc |2 * Real.pi * kμ| ^ 3 ≤ p * p ^ 2 := by linarith [show p ^ 3 = p * p ^ 2 by ring]
                _ ≤ p * K_cut ^ 2 := mul_le_mul_of_nonneg_left h2 hp_pos.le
            have hs2 : |2 * (S : ℝ) * Real.sin (Real.pi * kμ / (S : ℝ)) - 2 * Real.pi * kμ| ≤
                p * K_cut ^ 2 / (24 * (S : ℝ) ^ 2) :=
              hsinc.trans (div_le_div_of_nonneg_right hcub (by positivity))
            exact mul_le_mul (by linarith) hs2 (abs_nonneg _) (by positivity)
          have htri := (abs_add_le _ _).trans (add_le_add ht1 ht2)
          calc (p ^ 3)⁻¹ * χc * |_ + _|
              ≤ (p ^ 3)⁻¹ * 1 * ((64 * Real.pi * (m : ℝ) / (L : ℝ)) * p + 2 * (p * K_cut ^ 2 / (24 * (S : ℝ) ^ 2))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left h01c.2 (by positivity)) htri (abs_nonneg _) (by positivity)
            _ = (p ^ 2)⁻¹ * (64 * Real.pi * (m : ℝ) / (L : ℝ) + K_cut ^ 2 / (12 * (S : ℝ) ^ 2)) := by
                field_simp [hp_pos.ne', hS_pos.ne', hL_rpos.ne']; ring
        have hrew_sub : (2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * kμ)) *
              frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) -
            (2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin (Real.pi * kμ / (S : ℝ))) *
              frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) =
            (2 * χc ^ 2 * (p ^ 3)⁻¹ * (2 * Real.pi * kμ) -
              2 * (S : ℝ) * (p ^ 3)⁻¹ * χc * (χp + χm) * Real.sin (Real.pi * kμ / (S : ℝ))) *
              frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a)) := by ring
        rw [hrew_sub]
        calc _ ≤ |_| := le_abs_self _
          _ = |_| * |frobInner d (matAd (if μ = 0 then A₁ else A₂) (T a))| := abs_mul _ _
          _ ≤ ((p ^ 2)⁻¹ * (64 * Real.pi * (m : ℝ) / (L : ℝ) + K_cut ^ 2 / (12 * (S : ℝ) ^ 2))) * 4 :=
              mul_le_mul hsc_abs (hinner_bd μ) (abs_nonneg _) (by positivity)
          _ = (p ^ 2)⁻¹ * (256 * Real.pi * (m : ℝ) / (L : ℝ) + K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) := by ring
      refine (Finset.sum_le_sum fun μ _ => hμ_le μ).trans_eq ?_
      rw [Fin.sum_univ_two]; ring
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hv
    calc ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, _
        ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L,
            ((norm2Pi k.1 ^ 2)⁻¹ * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hcell c) (by positivity)
      _ = (norm2Pi k.1 ^ 2)⁻¹ * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; field_simp [hL_rpos.ne']
  -- Finally, combine `gridCutoff_avg_sq_sub_cutoffIntegral` (using `hT_cas`) with `hak_diff`!
  have hgrid := gridCutoff_avg_sq_sub_cutoffIntegral hL_pos m
  have hgrid_lo : cutoffIntegral m - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2 ≤
      16 * Real.pi * (m : ℝ) / (L : ℝ) := by
    linarith [(abs_le.mp hgrid).1]
  have hsplit_all :
      (∑ i : OrderedModeIdx M M_cut K_cut,
        (v * cutoffIntegral m * (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i) - c_cov i)) =
      (v * (cutoffIntegral m - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2)) *
        (∑ i : OrderedModeIdx M M_cut K_cut, (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i)) +
      ∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ σ : Bool, (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
          (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (σ, k))) - c_cov (a, (σ, k))) := by
    have hreord2 : (∑ i : OrderedModeIdx M M_cut K_cut,
          (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
            (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i) - c_cov i)) =
        ∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          ∑ σ : Bool, (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
            (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (σ, k))) - c_cov (a, (σ, k))) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [← hreord2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit_all]
  have hcas_tot :
      (∑ i : OrderedModeIdx M M_cut K_cut, (freq2PiNormSq i.2.2.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ i)) =
      (M.cG / 2) * annulus2PiT M_cut K_cut := by
    have hc := hT_cas M_cut K_cut A₁ A₂ hA₁ hA₂
    rw [hunit, mul_one] at hc
    rw [← hc, Fintype.sum_prod_type]
    conv_lhs => arg 2; ext a; rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
    rw [Finset.sum_comm, ← Finset.sum_attach (halfAnnulusInt M_cut K_cut)]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ => rfl
  have hT_half : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) =
      annulus2PiT M_cut K_cut / 2 := by
    have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
      unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
    have hsum := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut)
      (fun k => (freq2PiNormSq k)⁻¹) heven
    have hattach : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) =
        ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹ :=
      Finset.sum_attach (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)
    unfold annulus2PiT; linarith
  have hT_nn : 0 ≤ annulus2PiT M_cut K_cut :=
    Finset.sum_nonneg fun k _ => by unfold freq2PiNormSq freqNormSq; positivity
  have hpart1 :
      (v * (cutoffIntegral m - ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2)) *
        ((M.cG / 2) * annulus2PiT M_cut K_cut) ≤
      v * (8 * Real.pi * M.cG * (m : ℝ) / (L : ℝ)) * annulus2PiT M_cut K_cut := by
    have h1 := mul_le_mul_of_nonneg_left hgrid_lo hv
    have h2 := mul_le_mul_of_nonneg_right h1 (by have := M.cG_pos; positivity : 0 ≤ (M.cG / 2) * annulus2PiT M_cut K_cut)
    linarith [show v * (16 * Real.pi * (m : ℝ) / (L : ℝ)) * ((M.cG / 2) * annulus2PiT M_cut K_cut) =
      v * (8 * Real.pi * M.cG * (m : ℝ) / (L : ℝ)) * annulus2PiT M_cut K_cut by ring]
  have hpart2 :
      (∑ a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
        ∑ σ : Bool, (v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, (gridCutoff L m c) ^ 2) *
          (freq2PiNormSq k.1)⁻¹ * frobNormSq (physModeGColor M T A₁ A₂ (a, (σ, k))) - c_cov (a, (σ, k)))) ≤
      v * (256 * Real.pi * (M.dim : ℝ) * (m : ℝ) / (L : ℝ) +
        (M.dim : ℝ) * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) * annulus2PiT M_cut K_cut := by
    calc _ ≤ ∑ _a : Fin M.dim, ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut},
          v * (freq2PiNormSq k.1)⁻¹ * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => hak_diff a k
      _ = (M.dim : ℝ) * (v * (512 * Real.pi * (m : ℝ) / (L : ℝ) + 2 * K_cut ^ 2 / (3 * (S : ℝ) ^ 2)) *
            ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [hT_half]; ring
  rw [hcas_tot]; linarith

/-! ### 5. Exact Term 5 Deterministic Contact Sum (`v1.tex:660–675`) -/

private lemma sum4_swap_29 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (f : α → β → γ → δ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, ∑ d : δ, f a b c d) =
    ∑ c : γ, ∑ d : δ, ∑ a : α, ∑ b : β, f a b c d := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma term5_sym_frob_sum_29 {ι γ : Type*} [Fintype ι] [Fintype γ] {n : ℕ}
    (w : ι → ι → ℝ) (hw_sym : ∀ i j, w i j + w j i = 2)
    (H : ι → γ → Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (hH_sym : ∀ c μ i j, frobInner (H i c μ) (H j c μ) = frobInner (H j c μ) (H i c μ))
    (s : ℝ) :
    (∑ i : ι, ∑ j : ι, w i j * (s * ∑ c : γ, ∑ μ : Fin 2, frobInner (H i c μ) (H j c μ))) =
    s * ∑ c : γ, ∑ μ : Fin 2, frobNormSq (∑ i : ι, H i c μ) := by
  let M_ij : ι → ι → ℝ := fun i j => s * ∑ c : γ, ∑ μ : Fin 2, frobInner (H i c μ) (H j c μ)
  have hM_sym : ∀ i j, M_ij i j = M_ij j i := fun i j => by
    dsimp only [M_ij]; congr 1
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun μ _ => hH_sym c μ i j
  have hsym : (∑ i : ι, ∑ j : ι, w i j * M_ij i j) = ∑ i : ι, ∑ j : ι, M_ij i j := by
    have hswap : (∑ i : ι, ∑ j : ι, w i j * M_ij i j) = ∑ i : ι, ∑ j : ι, w j i * M_ij i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hM_sym j i]
    have h2 : 2 * (∑ i : ι, ∑ j : ι, w i j * M_ij i j) = ∑ i : ι, ∑ j : ι, (w i j + w j i) * M_ij i j := by
      calc 2 * (∑ i, ∑ j, w i j * M_ij i j)
          = (∑ i, ∑ j, w i j * M_ij i j) + ∑ i, ∑ j, w i j * M_ij i j := two_mul _
        _ = (∑ i, ∑ j, w i j * M_ij i j) + ∑ i, ∑ j, w j i * M_ij i j := by rw [← hswap]
        _ = _ := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [hw_sym] at h2
    have h2r : (∑ i : ι, ∑ j : ι, (2 : ℝ) * M_ij i j) = 2 * ∑ i : ι, ∑ j : ι, M_ij i j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    linarith
  change (∑ i : ι, ∑ j : ι, w i j * M_ij i j) = _
  rw [hsym]
  dsimp only [M_ij]
  have hnorm_sum : ∀ c μ, frobNormSq (∑ i : ι, H i c μ) =
      ∑ i : ι, ∑ j : ι, frobInner (H i c μ) (H j c μ) := fun c μ => by
    have hfrob_l : ∀ (s : Finset ι) (Y : Matrix (Fin n) (Fin n) ℂ),
        frobInner (∑ i ∈ s, H i c μ) Y = ∑ i ∈ s, frobInner (H i c μ) Y := fun s Y => by
      classical
      induction s using Finset.induction_on with
      | empty => unfold frobInner; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    have hfrob_r : ∀ (X : Matrix (Fin n) (Fin n) ℂ) (s : Finset ι),
        frobInner X (∑ j ∈ s, H j c μ) = ∑ j ∈ s, frobInner X (H j c μ) := fun X s => by
      classical
      induction s using Finset.induction_on with
      | empty => unfold frobInner; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    unfold frobNormSq; rw [hfrob_l]
    exact Finset.sum_congr rfl fun i _ => hfrob_r _ Finset.univ
  simp_rw [hnorm_sum, ← Finset.mul_sum]
  congr 1
  exact sum4_swap_29 (fun i j c μ => frobInner (H i c μ) (H j c μ))

private lemma sqrt_frobNormSq_sum_le_29 {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (frobNormSq (∑ i ∈ s, F i)) ≤ ∑ i ∈ s, Real.sqrt (frobNormSq (F i)) := by
  classical
  have hadd : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      Real.sqrt (frobNormSq (X + Y)) ≤ Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y) := fun X Y => by
    have hre : ∀ A B : Matrix (Fin n) (Fin n) ℂ,
        frobInner A B = ∑ r, ∑ c, ((A r c).re * (B r c).re + (A r c).im * (B r c).im) := fun A B => by
      unfold frobInner; rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
      simp [Complex.mul_re]
    have hsq : ∀ A : Matrix (Fin n) (Fin n) ℂ,
        frobNormSq A = ∑ r, ∑ c, ((A r c).re ^ 2 + (A r c).im ^ 2) := fun A => by
      unfold frobNormSq; rw [hre]
      exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    have hcs : |frobInner X Y| ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
      rw [hre, hsq, hsq]
      let f : (Fin n × Fin n) × Bool → ℝ := fun p => if p.2 then (X p.1.1 p.1.2).im else (X p.1.1 p.1.2).re
      let g : (Fin n × Fin n) × Bool → ℝ := fun p => if p.2 then (Y p.1.1 p.1.2).im else (Y p.1.1 p.1.2).re
      have h1 : (∑ r, ∑ c, ((X r c).re * (Y r c).re + (X r c).im * (Y r c).im)) = ∑ p, f p * g p := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_bool]; simp [f, g]; ring
      have h2 : (∑ r, ∑ c, ((X r c).re ^ 2 + (X r c).im ^ 2)) = ∑ p, f p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_bool]; simp [f]; ring
      have h3 : (∑ r, ∑ c, ((Y r c).re ^ 2 + (Y r c).im ^ 2)) = ∑ p, g p ^ 2 := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
        rw [Fintype.sum_bool]; simp [g]; ring
      rw [h1, h2, h3, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
    have hexp : frobNormSq (X + Y) = frobNormSq X + frobNormSq Y + 2 * frobInner X Y := by
      unfold frobNormSq frobInner
      rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Complex.add_re, Complex.add_re, Complex.add_re]
      have hsym : ((Yᴴ * X).trace).re = ((Xᴴ * Y).trace).re := by
        have hct := Matrix.trace_conjTranspose (Xᴴ * Y)
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at hct
        simpa [Complex.star_def] using congrArg Complex.re hct
      linarith
    have hle : frobNormSq (X + Y) ≤ (Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2 := by
      rw [hexp, add_sq, Real.sq_sqrt (frobNormSq_nonneg X), Real.sq_sqrt (frobNormSq_nonneg Y)]
      linarith [le_abs_self (frobInner X Y)]
    calc Real.sqrt (frobNormSq (X + Y))
        ≤ Real.sqrt ((Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y)) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (frobNormSq X) + Real.sqrt (frobNormSq Y) := Real.sqrt_sq (by positivity)
  induction s using Finset.induction_on with
  | empty => simp [frobNormSq, frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hadd _ _).trans (add_le_add le_rfl ih)

/-- Exact Term 5 deterministic contact bound (`-⟨dSg_i, [H_j, f_i]⟩ = +⟨H_i, H_j⟩`, ordered
weight `w i j + w j i = 2` → `v * L⁻² ∑_c ∑_μ ‖∑_i H_i(c, μ)‖² ≤ 128 d² v T_ann²`)! -/
public theorem term5_contact_sum_le
    (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    {M_cut K_cut v : ℝ} (hM_pos : 0 < M_cut) (hv : 0 ≤ v)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    (hunit : frobNormSq A₁ + frobNormSq A₂ = 1) :
    let dSg_anc : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i c => centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m i) c
    let BuF_j : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun j c => cornerBracketCoords M T (dSg_anc j c) (physModeF M T (R * L) m j (subcellShiftSite R c (0, 0)))
    let Bu2F_ij : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 × Fin M.dim → ℝ :=
      fun i j c => cornerBracketCoords M T (BuF_j j c) (physModeF M T (R * L) m i (subcellShiftSite R c (0, 0)))
    let w : OrderedModeIdx M M_cut K_cut → OrderedModeIdx M M_cut K_cut → ℝ := fun i j =>
      if orderedModeFreq j < orderedModeFreq i then 2
      else if orderedModeFreq i = orderedModeFreq j then 1 else 0
    (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
      w i j * (-(v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct ((dSg_anc i c) ∘ finProdFinEquiv.symm) ((Bu2F_ij i j c) ∘ finProdFinEquiv.symm))))) ≤
      128 * (M.dim : ℝ) ^ 2 * v * (annulus2PiT M_cut K_cut) ^ 2 := by
  intro dSg_anc BuF_j Bu2F_ij w
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one hL
  have hL_rpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hS_pos : (0 : ℝ) < ((R * L : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hR hL
  let S : ℕ := R * L
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let Hmat : OrderedModeIdx M M_cut K_cut → Fin L × Fin L → Fin 2 → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i c μ =>
      matAd (if μ = 0 then (linCombPair T (dSg_anc i c)).1 else (linCombPair T (dSg_anc i c)).2)
        (physModeF M T S m i (subcellShiftSite R c (0, 0)))
  have hlc_in : ∀ (a : Fin 2 × Fin M.dim → ℝ) (μ : Fin 2),
      (if μ = 0 then (linCombPair T a).1 else (linCombPair T a).2) ∈ Submodule.span ℝ (Set.range T) := fun a μ => by
    unfold linCombPair
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (0, b)) (Submodule.subset_span (Set.mem_range_self b))
    · simp only [hμ, ↓reduceIte]
      exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ (a (1, b)) (Submodule.subset_span (Set.mem_range_self b))
  have hspan_skew : ∀ X ∈ Submodule.span ℝ (Set.range T), Xᴴ = -X := fun X hX => by
    refine Submodule.span_induction (p := fun A _ => Aᴴ = -A) ?_ ?_ ?_ ?_ hX
    · rintro _ ⟨b, rfl⟩; exact hskew b
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add, hx, hy]; abel
    · intro r x _ hx
      change (((r : ℂ) • x)ᴴ) = -((r : ℂ) • x)
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hx, smul_neg]
  have hf_in : ∀ (i : OrderedModeIdx M M_cut K_cut) (c : Fin L × Fin L),
      physModeF M T S m i (subcellShiftSite R c (0, 0)) ∈ Submodule.span ℝ (Set.range T) := fun i c => by
    unfold physModeF physModeFCont
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i.1))
  have hH_in : ∀ i c μ, Hmat i c μ ∈ Submodule.span ℝ (Set.range T) := fun i c μ =>
    matAd_mem_span_of_closed T hclosed (hlc_in (dSg_anc i c) μ) (hf_in i c)
  -- Step 1: Skew-adjointness `-⟨dSg_anc i c, Bu2F_ij i j c⟩ = +∑_μ frobInner (Hmat i c μ) (Hmat j c μ)`!
  have hdot_eq : ∀ i j c,
      -dotProduct ((dSg_anc i c) ∘ finProdFinEquiv.symm) ((Bu2F_ij i j c) ∘ finProdFinEquiv.symm) =
        ∑ μ : Fin 2, frobInner (Hmat i c μ) (Hmat j c μ) := by
    intro i j c
    unfold dotProduct
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have hBuF_lc : (if μ = 0 then (linCombPair T (BuF_j j c)).1 else (linCombPair T (BuF_j j c)).2) = Hmat j c μ := by
      have hexp := eq_sum_frobInner_of_mem_span M T horth (hH_in j c μ)
      dsimp only [BuF_j, cornerBracketCoords, Hmat] at hexp ⊢
      unfold linCombPair
      by_cases hμ : μ = 0
      · simp only [hμ, ↓reduceIte] at hexp ⊢; exact hexp.symm
      · have hμ1 : μ = 1 := by omega
        simp only [hμ1, Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hexp ⊢; exact hexp.symm
    have hcoord_i : ∀ b : Fin M.dim, dSg_anc i c (μ, b) =
        frobInner (T b) (if μ = 0 then (linCombPair T (dSg_anc i c)).1 else (linCombPair T (dSg_anc i c)).2) := fun b => by
      have hX := hlc_in (dSg_anc i c) μ
      have hlin : (if μ = 0 then (linCombPair T (dSg_anc i c)).1 else (linCombPair T (dSg_anc i c)).2) =
          ∑ a : Fin M.dim, ((dSg_anc i c (μ, a) : ℝ) : ℂ) • T a := by
        unfold linCombPair
        by_cases hμ : μ = 0
        · simp [hμ]
        · have hμ1 : μ = 1 := by omega
          simp [hμ1]
      rw [hlin]
      have hsum : ∀ s : Finset (Fin M.dim),
          frobInner (T b) (∑ a ∈ s, ((dSg_anc i c (μ, a) : ℝ) : ℂ) • T a) =
          ∑ a ∈ s, dSg_anc i c (μ, a) * frobInner (T b) (T a) := fun s => by
        classical
        induction s using Finset.induction_on with
        | empty => unfold frobInner; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
          unfold frobInner
          rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hsum Finset.univ, Finset.sum_eq_single b]
      · simp [horth b b]
      · intro a _ hab; simp [horth b a, Ne.symm hab]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hcoord_2 : ∀ b : Fin M.dim, Bu2F_ij i j c (μ, b) =
        frobInner (T b) (matAd (Hmat j c μ) (physModeF M T S m i (subcellShiftSite R c (0, 0)))) := fun b => by
      dsimp only [Bu2F_ij, cornerBracketCoords]; rw [hBuF_lc]
    simp_rw [hcoord_i, hcoord_2]
    rw [frobInner_eq_sum_coords_of_mem_span M T hskew horth (hlc_in (dSg_anc i c) μ)
        (matAd_mem_span_of_closed T hclosed (hH_in j c μ) (hf_in i c))]
    rw [frobInner_matAd_skew_adj _ _ _ (hspan_skew _ (hlc_in (dSg_anc i c) μ)) (hspan_skew _ (hf_in i c))]
    simp [Hmat]
  -- Step 2: Symmetrize `w i j + w j i = 2` → `v * L⁻² ∑_c ∑_μ frobNormSq (∑_i Hmat i c μ)`!
  have hw_sym : ∀ i j, w i j + w j i = 2 := fun i j => by
    dsimp only [w]
    rcases lt_trichotomy (orderedModeFreq j) (orderedModeFreq i) with hlt | heq | hgt
    · simp [hlt, not_lt.mpr hlt.le, hlt.ne]
    · simp [heq]; norm_num
    · simp [hgt, not_lt.mpr hgt.le, hgt.ne]
  have hfrob_sym : ∀ c μ i j, frobInner (Hmat i c μ) (Hmat j c μ) = frobInner (Hmat j c μ) (Hmat i c μ) := fun c μ i j => by
    rw [← frobInner_eq_sum_coords_of_mem_span M T hskew horth (hH_in i c μ) (hH_in j c μ),
      ← frobInner_eq_sum_coords_of_mem_span M T hskew horth (hH_in j c μ) (hH_in i c μ)]
    refine Finset.sum_congr rfl fun b _ => mul_comm _ _
  have hLHS_eq :
      (∑ i : OrderedModeIdx M M_cut K_cut, ∑ j : OrderedModeIdx M M_cut K_cut,
        w i j * (-(v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          dotProduct ((dSg_anc i c) ∘ finProdFinEquiv.symm) ((Bu2F_ij i j c) ∘ finProdFinEquiv.symm))))) =
      v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ μ : Fin 2,
        frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut, Hmat i c μ)) := by
    have hstep1 : ∀ i j,
        -(v * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          dotProduct ((dSg_anc i c) ∘ finProdFinEquiv.symm) ((Bu2F_ij i j c) ∘ finProdFinEquiv.symm))) =
        (v * ((L : ℝ) ^ 2)⁻¹) * ∑ c : Fin L × Fin L, ∑ μ : Fin 2, frobInner (Hmat i c μ) (Hmat j c μ) := fun i j => by
      simp_rw [← hdot_eq i j, Finset.sum_neg_distrib]; ring
    simp_rw [hstep1]
    rw [term5_sym_frob_sum_29 w hw_sym Hmat hfrob_sym (v * ((L : ℝ) ^ 2)⁻¹), mul_assoc]
  rw [hLHS_eq]
  -- Step 3: For each `(c, μ)`, sum `Hmat (a, σ, k) c μ` over `σ : Bool` FIRST, then bound `‖∑_{a, k}‖ ≤ 8 d T_ann`!
  have htrig_pair : ∀ (χc χp χm θ hμ : ℝ),
      ∑ σ : Bool, (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) *
        (χc * modePhaseF σ θ) = χc * (χp + χm) * Real.sin hμ := fun χc χp χm θ hμ => by
    rw [Fintype.sum_bool]
    simp only [modePhaseF, modePhaseG, Bool.false_eq_true, ↓reduceIte]
    rw [Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
    calc _ = χc * (χp + χm) * Real.sin hμ * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = χc * (χp + χm) * Real.sin hμ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hcell_norm : ∀ (c : Fin L × Fin L) (μ : Fin 2),
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut, Hmat i c μ) ≤
        64 * (M.dim : ℝ) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2 := by
    intro c μ
    set z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
    set z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
    set χc : ℝ := cutoffChiReal m z₁ z₂
    set χp : ℝ := if μ = 0 then cutoffChiReal m (z₁ + δ) z₂ else cutoffChiReal m z₁ (z₂ + δ)
    set χm : ℝ := if μ = 0 then cutoffChiReal m (z₁ - δ) z₂ else cutoffChiReal m z₁ (z₂ - δ)
    have h01c := cutoffChiReal_bounds_01 m z₁ z₂
    have h01p : 0 ≤ χp ∧ χp ≤ 1 := by dsimp only [χp]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
    have h01m : 0 ≤ χm ∧ χm ≤ 1 := by dsimp only [χm]; split_ifs <;> exact cutoffChiReal_bounds_01 m _ _
    -- Evaluate `∑ σ, Hmat (a, σ, k) c μ` cleanly!
    have hpair_H : ∀ (a : Fin M.dim) (k : {k // k ∈ halfAnnulusInt M_cut K_cut}),
        Real.sqrt (frobNormSq (∑ σ : Bool, Hmat (a, (σ, k)) c μ)) ≤ 16 * (freq2PiNormSq k.1)⁻¹ := by
      intro a k
      set d := physModeGColor M T A₁ A₂ (a, (false, k))
      set p : ℝ := norm2Pi k.1
      set kμ : ℝ := if μ = 0 then (k.1.1 : ℝ) else (k.1.2 : ℝ)
      set hμ : ℝ := Real.pi * kμ / (S : ℝ)
      set θ : ℝ := 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * z₂)
      have hp_pos : 0 < p := by
        dsimp only [p]; rw [← freq2PiNorm_eq_norm2Pi]; exact lt_of_lt_of_le hM_pos (mem_halfAnnulusInt_ge_M hM_pos.le k.2).1
      have hnp2 : p ^ 2 = freq2PiNormSq k.1 := by
        dsimp only [p]; rw [← freq2PiNorm_eq_norm2Pi]; unfold freq2PiNorm
        exact Real.sq_sqrt (by unfold freq2PiNormSq freqNormSq; positivity)
      have hz_shift : ((subcellShiftSite R c (0, 0)).1 : ℝ) / (S : ℝ) = z₁ ∧
          ((subcellShiftSite R c (0, 0)).2 : ℝ) / (S : ℝ) = z₂ := by
        unfold subcellShiftSite; dsimp only [z₁, z₂, S]
        have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        constructor <;> (push_cast; field_simp [hR_ne, hL_rpos.ne']; ring)
      have harg_p : (if μ = 0 then 2 * Real.pi * ((k.1.1 : ℝ) * (z₁ + δ) + (k.1.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * (z₂ + δ))) = θ + hμ := by
        dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have harg_m : (if μ = 0 then 2 * Real.pi * ((k.1.1 : ℝ) * (z₁ - δ) + (k.1.2 : ℝ) * z₂)
          else 2 * Real.pi * ((k.1.1 : ℝ) * z₁ + (k.1.2 : ℝ) * (z₂ - δ))) = θ - hμ := by
        dsimp only [θ, hμ, kμ, δ]; split_ifs <;> field_simp [hS_pos.ne'] <;> ring
      have hd_in : d ∈ Submodule.span ℝ (Set.range T) := by
        dsimp only [d]; unfold physModeGColor
        exact matAd_mem_span_of_closed T hclosed
          (Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂))
          (Submodule.subset_span ⟨a, rfl⟩)
      have hmat_eq : ∀ σ : Bool,
          Hmat (a, (σ, k)) c μ =
            (((2 * (S : ℝ) * (p ^ 3)⁻¹ * ((χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) *
              (χc * modePhaseF σ θ)) : ℝ) : ℂ)) • matAd d (T a) := fun σ => by
        -- Compute `(linCombPair T (dSg_anc (a, σ, k) c)).μ = ((S * √2 * p⁻² * (χp φ_g(θ+h) - χm φ_g(θ-h))) : ℂ) • d`!
        have hlc_dSg : (if μ = 0 then (linCombPair T (dSg_anc (a, (σ, k)) c)).1
            else (linCombPair T (dSg_anc (a, (σ, k)) c)).2) =
            ((((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ *
              (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) : ℝ) : ℂ)) • d := by
          have hfrob_smul : ∀ (α : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
              frobInner X (((α : ℝ) : ℂ) • Y) = α * frobInner X Y := fun α X Y => by
            unfold frobInner; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im]; ring
          have hcoord : ∀ b : Fin M.dim, dSg_anc (a, (σ, k)) c (μ, b) =
              ((S : ℝ) * Real.sqrt 2 * (p ^ 2)⁻¹ * (χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ))) *
                frobInner (T b) d := fun b => by
            dsimp only [dSg_anc]; unfold centeredHalfStepCornerCoords physModeGCont
            dsimp only
            have hcol : physModeGColor M T A₁ A₂ (a, (σ, k)) = d := rfl
            rw [hcol]
            by_cases hμ0 : μ = 0
            · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
              have hxp : χp = cutoffChiReal m (z₁ + δ) z₂ := by dsimp only [χp]; simp [hμ0]
              have hxm : χm = cutoffChiReal m (z₁ - δ) z₂ := by dsimp only [χm]; simp [hμ0]
              rw [harg_p, harg_m, hxp, hxm, ← sub_smul, smul_smul, ← Complex.ofReal_sub,
                ← Complex.ofReal_mul, hfrob_smul]; congr 1; ring
            · simp only [hμ0, ↓reduceIte] at harg_p harg_m ⊢
              have hxp : χp = cutoffChiReal m z₁ (z₂ + δ) := by dsimp only [χp]; simp [hμ0]
              have hxm : χm = cutoffChiReal m z₁ (z₂ - δ) := by dsimp only [χm]; simp [hμ0]
              rw [harg_p, harg_m, hxp, hxm, ← sub_smul, smul_smul, ← Complex.ofReal_sub,
                ← Complex.ofReal_mul, hfrob_smul]; congr 1; ring
          have hlin : (if μ = 0 then (linCombPair T (dSg_anc (a, (σ, k)) c)).1
              else (linCombPair T (dSg_anc (a, (σ, k)) c)).2) =
              ∑ b : Fin M.dim, ((dSg_anc (a, (σ, k)) c (μ, b) : ℝ) : ℂ) • T b := by
            unfold linCombPair
            by_cases hμ : μ = 0
            · simp [hμ]
            · have hμ1 : μ = 1 := by omega
              simp [hμ1]
          rw [hlin]
          simp_rw [hcoord, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum, ← eq_sum_frobInner_of_mem_span M T horth hd_in]
        dsimp only [Hmat]; rw [hlc_dSg]
        unfold physModeF physModeFCont; dsimp only
        rw [hz_shift.1, hz_shift.2]
        have hmatAd_smul : ∀ (α β : ℝ) (X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
            matAd (((α : ℝ) : ℂ) • X) (((β : ℝ) : ℂ) • Y) = (((α * β : ℝ) : ℂ)) • matAd X Y := fun α β X Y => by
          unfold matAd; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            smul_smul, smul_smul, mul_comm (β : ℂ) (α : ℂ), ← smul_sub, ← Complex.ofReal_mul]
        rw [hmatAd_smul]
        congr 2
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hp3 : (p ^ 2)⁻¹ * p⁻¹ = (p ^ 3)⁻¹ := by rw [← mul_inv]; ring
        calc _ = (Real.sqrt 2 * Real.sqrt 2) * (S : ℝ) * ((p ^ 2)⁻¹ * p⁻¹) *
              ((χp * modePhaseG σ (θ + hμ) - χm * modePhaseG σ (θ - hμ)) * (χc * modePhaseF σ θ)) := by ring
          _ = _ := by rw [hsq2, hp3]
      simp_rw [hmat_eq, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum, htrig_pair]
      have hfrob_sc : ∀ (α : ℝ) (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
          Real.sqrt (frobNormSq (((α : ℝ) : ℂ) • X)) = |α| * Real.sqrt (frobNormSq X) := fun α X => by
        have hsq : frobNormSq (((α : ℝ) : ℂ) • X) = α ^ 2 * frobNormSq X := by
          unfold frobNormSq frobInner
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
            Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal,
            ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hsq, Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq_eq_abs]
      rw [hfrob_sc]
      have hcol_bd : Real.sqrt (frobNormSq (matAd d (T a))) ≤ 4 := by
        have hT1 : frobNormSq (T a) = 1 := by unfold frobNormSq; simp [horth]
        have hd_bd : Real.sqrt (frobNormSq d) ≤ 2 := by
          have h4 := frobNormSq_physModeGColor_le M T horth A₁ A₂ hunit hM_pos (a, (false, k))
          calc _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
            _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have hle := sqrt_frobNormSq_matAd_le d (T a)
        rw [hT1, Real.sqrt_one, mul_one] at hle; linarith
      have hsin_bd : |2 * (S : ℝ) * Real.sin hμ| ≤ p := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * (S : ℝ))]
        calc 2 * (S : ℝ) * |Real.sin hμ| ≤ 2 * (S : ℝ) * |hμ| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)
          _ = |2 * Real.pi * kμ| := by
              dsimp only [hμ]
              rw [abs_div, abs_of_pos hS_pos, abs_mul, abs_of_pos Real.pi_pos,
                abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              field_simp [hS_pos.ne']; ring
          _ ≤ p := by
              dsimp only [p, kμ]; unfold norm2Pi
              rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              split_ifs
              · calc |(k.1.1 : ℝ)| = Real.sqrt ((k.1.1 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                  _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.2 : ℝ)])
              · calc |(k.1.2 : ℝ)| = Real.sqrt ((k.1.2 : ℝ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                  _ ≤ Real.sqrt ((k.1.1 : ℝ) ^ 2 + (k.1.2 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (k.1.1 : ℝ)])
      have hcoef_bd : |2 * (S : ℝ) * (p ^ 3)⁻¹ * (χc * (χp + χm) * Real.sin hμ)| ≤ 2 * (p ^ 2)⁻¹ := by
        have hrew : 2 * (S : ℝ) * (p ^ 3)⁻¹ * (χc * (χp + χm) * Real.sin hμ) =
            (p ^ 3)⁻¹ * (χc * (χp + χm)) * (2 * (S : ℝ) * Real.sin hμ) := by ring
        rw [hrew, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp_pos.le 3)),
          abs_of_nonneg (mul_nonneg h01c.1 (by linarith))]
        calc (p ^ 3)⁻¹ * (χc * (χp + χm)) * |2 * (S : ℝ) * Real.sin hμ|
            ≤ (p ^ 3)⁻¹ * 2 * p := mul_le_mul
              (mul_le_mul_of_nonneg_left (by nlinarith [h01c.1, h01c.2, h01p.2, h01m.2]) (by positivity))
              hsin_bd (abs_nonneg _) (by positivity)
          _ = 2 * (p ^ 2)⁻¹ := by field_simp [hp_pos.ne']
      rw [← hnp2]
      calc _ ≤ (2 * (p ^ 2)⁻¹) * 4 := mul_le_mul hcoef_bd hcol_bd (Real.sqrt_nonneg _) (by positivity)
        _ ≤ 16 * (p ^ 2)⁻¹ := by linarith [inv_nonneg.mpr (sq_nonneg p)]
    -- Triangle inequality for `Real.sqrt (frobNormSq (∑_{a, k} ...))`!
    have hreord_sum : (∑ i : OrderedModeIdx M M_cut K_cut, Hmat i c μ) =
        ∑ p : Fin M.dim × {k // k ∈ halfAnnulusInt M_cut K_cut}, ∑ σ : Bool, Hmat (p.1, (σ, p.2)) c μ := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hT_half : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) =
        annulus2PiT M_cut K_cut / 2 := by
      have heven : ∀ k : ℤ × ℤ, (freq2PiNormSq (-k.1, -k.2))⁻¹ = (freq2PiNormSq k)⁻¹ := fun k => by
        unfold freq2PiNormSq freqNormSq; push_cast; rw [neg_sq, neg_sq]
      have hsum := sum_annulusInt_eq_two_mul_half (M := M_cut) (K := K_cut)
        (fun k => (freq2PiNormSq k)⁻¹) heven
      have hattach : (∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) =
          ∑ k ∈ halfAnnulusInt M_cut K_cut, (freq2PiNormSq k)⁻¹ :=
        Finset.sum_attach (halfAnnulusInt M_cut K_cut) (fun k => (freq2PiNormSq k)⁻¹)
      unfold annulus2PiT; linarith
    have hrt : Real.sqrt (frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut, Hmat i c μ)) ≤
        8 * (M.dim : ℝ) * annulus2PiT M_cut K_cut := by
      rw [hreord_sum]
      calc Real.sqrt (frobNormSq _)
          ≤ ∑ p : Fin M.dim × {k // k ∈ halfAnnulusInt M_cut K_cut},
              Real.sqrt (frobNormSq (∑ σ : Bool, Hmat (p.1, (σ, p.2)) c μ)) := sqrt_frobNormSq_sum_le_29 Finset.univ _
        _ ≤ ∑ p : Fin M.dim × {k // k ∈ halfAnnulusInt M_cut K_cut}, 16 * (freq2PiNormSq p.2.1)⁻¹ :=
            Finset.sum_le_sum fun p _ => hpair_H p.1 p.2
        _ = (M.dim : ℝ) * (16 * ∑ k : {k // k ∈ halfAnnulusInt M_cut K_cut}, (freq2PiNormSq k.1)⁻¹) := by
            rw [Fintype.sum_prod_type]; dsimp only
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        _ = 8 * (M.dim : ℝ) * annulus2PiT M_cut K_cut := by rw [hT_half]; ring
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rw [Real.sq_sqrt (frobNormSq_nonneg _)] at hsq
    linarith [show (8 * (M.dim : ℝ) * annulus2PiT M_cut K_cut) ^ 2 =
      64 * (M.dim : ℝ) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2 by ring]
  -- Average over `c` and sum `μ : Fin 2`!
  have havg : ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, ∑ μ : Fin 2,
      frobNormSq (∑ i : OrderedModeIdx M M_cut K_cut, Hmat i c μ) ≤
      128 * (M.dim : ℝ) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2 := by
    calc _ ≤ ((L : ℝ) ^ 2)⁻¹ * ∑ _c : Fin L × Fin L, ∑ _μ : Fin 2,
          (64 * (M.dim : ℝ) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun μ _ => hcell_norm c μ) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hL_rpos.ne']; ring
  calc v * (((L : ℝ) ^ 2)⁻¹ * ∑ c, ∑ μ, frobNormSq _)
      ≤ v * (128 * (M.dim : ℝ) ^ 2 * (annulus2PiT M_cut K_cut) ^ 2) := mul_le_mul_of_nonneg_left havg hv
    _ = 128 * (M.dim : ℝ) ^ 2 * v * (annulus2PiT M_cut K_cut) ^ 2 := by ring

end PCMMassGap
