-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TransverseBoundInput
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff

/-!
# Section 2.1–2.2 Orthogonal Equivariance of `symmPosDefSqrt`, Exact `eq:deriv` Ring Variation & `[Liu, Prop. 5.1]` Cell Form Bounds

Proves directly in Lean:
1. **`symmPosDefSqrt_conj`**: exact orthogonal conjugation equivariance of the canonical measurable
   symmetric square root `symmPosDefSqrt M_hi (O * M * Oᵀ) = O * symmPosDefSqrt M_hi M * Oᵀ`
   for every orthogonal matrix `O` (`Oᵀ * O = 1`, `O * Oᵀ = 1`), yielding the constant-rotation
   identity `∂_{U₀} C_c = [A_c, C_c]` (`v1.tex:397–405`).
2. **`pinnedCellFieldContactBilin` & `pinnedCellFieldHessianBilin`**: exact bilinear subcell
   contact and Hessian forms for arbitrary staggered edge fields `(F₁, F₂)` and `(G₁, G₂)`.
3. **`abs_pinnedCellFieldHessianBilin_le_of_liu_5_1`**: concrete `0`-th order cell bilinear form
   bound `|H_c(F, G)| ≤ (β + (C_2 * (1 + β * M.repDim) * log(2 + R))²) * N₁(F) * N₁(G)` deduced
   directly from `LiuPinnedCellInputs.liu_prop_5_1` (`p = 2`) + Cauchy–Schwarz + unitary contact bound!
4. **`hasDerivAt_subcellFieldCurrentExpect_ringRot` & `hasDerivAt_ringFieldCurrent_ringRot`**:
   exact concrete `eq:deriv` ring derivative (`v1.tex:386–395`):
   `∂_u (ringFieldCurrent M C F₁ F₂) = ringFieldCurrent M C (B_u F₁) (B_u F₂) + L⁻² ∑_c H_c(d_S u, F)`.
5. **`joint_eq_deriv_exact_split`**: exact cancellation of `H_c((d_S u)_c, F_c)` between the ring
   derivative and the Gaussian translation `L⁻¹ C_c² (d_S u)_c` (using `C_c² = (h + 1) I - H_c`
   from `ConcreteJointScore.subcellSqrtMat_spec`), giving the exact `eq:deriv` formula (`v1.tex:360`):
   `D_u J(F) = (h + 1) * (L⁻² ∑_c ⟨(d_S u)_c, F_c⟩) + J(B_u F) + R_det(u, F) + R_noise(u, F)`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Orthogonal Equivariance of `symmPosDefSqrt` (`v1.tex:397–405`) -/

private lemma sqrtPolyMat_conj_orth {n : ℕ} (O X : Matrix (Fin n) (Fin n) ℝ)
    (hO1 : Oᵀ * O = 1) (k : ℕ) :
    sqrtPolyMat k (O * X * Oᵀ) = O * sqrtPolyMat k X * Oᵀ := by
  induction k with
  | zero => simp [sqrtPolyMat]
  | succ k ih =>
    unfold sqrtPolyMat
    rw [ih]
    have hsq : (O * sqrtPolyMat k X * Oᵀ) * (O * sqrtPolyMat k X * Oᵀ) =
        O * (sqrtPolyMat k X * sqrtPolyMat k X) * Oᵀ := by
      calc (O * sqrtPolyMat k X * Oᵀ) * (O * sqrtPolyMat k X * Oᵀ)
          = O * sqrtPolyMat k X * (Oᵀ * O) * sqrtPolyMat k X * Oᵀ := by simp only [Matrix.mul_assoc]
        _ = O * (sqrtPolyMat k X * sqrtPolyMat k X) * Oᵀ := by
            rw [hO1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsq]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact orthogonal conjugation equivariance of `symmPosDefSqrt` (`v1.tex:401`):
for any symmetric `M` with `I ≤ M ≤ M_hi • I` and any orthogonal `O` (`Oᵀ O = 1`, `O Oᵀ = 1`),
`symmPosDefSqrt M_hi (O * M * Oᵀ) = O * symmPosDefSqrt M_hi M * Oᵀ`! -/
public theorem symmPosDefSqrt_conj {n : ℕ} (M_hi : ℝ) (hMhi : 1 ≤ M_hi)
    (M O : Matrix (Fin n) (Fin n) ℝ)
    (hMsym : M.IsHermitian)
    (hMlo : ∀ v, dotProduct v v ≤ dotProduct v (M.mulVec v))
    (hMhi_le : ∀ v, dotProduct v (M.mulVec v) ≤ M_hi * dotProduct v v)
    (hO1 : Oᵀ * O = 1) (hO2 : O * Oᵀ = 1) :
    symmPosDefSqrt M_hi (O * M * Oᵀ) = O * symmPosDefSqrt M_hi M * Oᵀ := by
  have hconj_approx : ∀ k : ℕ,
      symmSqrtApprox M_hi k (O * M * Oᵀ) = O * symmSqrtApprox M_hi k M * Oᵀ := by
    intro k
    unfold symmSqrtApprox
    have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) - M_hi⁻¹ • (O * M * Oᵀ) =
        O * ((1 : Matrix (Fin n) (Fin n) ℝ) - M_hi⁻¹ • M) * Oᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hO2, Matrix.mul_smul, Matrix.smul_mul]
    rw [h1, sqrtPolyMat_conj_orth O _ hO1 k]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hO2, Matrix.mul_smul, Matrix.smul_mul]
  have hOM_sym : (O * M * Oᵀ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    have hMT : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMsym
    rw [hMT, Matrix.mul_assoc]
  have htr_dot : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
      dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
    intro A a b
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hquad_O : ∀ v : Fin n → ℝ,
      dotProduct v ((O * M * Oᵀ).mulVec v) = dotProduct (Oᵀ.mulVec v) (M.mulVec (Oᵀ.mulVec v)) ∧
      dotProduct (Oᵀ.mulVec v) (Oᵀ.mulVec v) = dotProduct v v := by
    intro v
    have h1 : dotProduct v ((O * M * Oᵀ).mulVec v) =
        dotProduct (Oᵀ.mulVec v) (M.mulVec (Oᵀ.mulVec v)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, htr_dot O v]
    have h2 : dotProduct (Oᵀ.mulVec v) (Oᵀ.mulVec v) = dotProduct v v := by
      rw [dotProduct_comm, htr_dot Oᵀ (Oᵀ.mulVec v) v, Matrix.transpose_transpose,
        Matrix.mulVec_mulVec, hO2, Matrix.one_mulVec, dotProduct_comm]
    exact ⟨h1, h2⟩
  have hOM_lo : ∀ v, dotProduct v v ≤ dotProduct v ((O * M * Oᵀ).mulVec v) := fun v => by
    rw [(hquad_O v).1, ← (hquad_O v).2]; exact hMlo _
  have hOM_hi : ∀ v, dotProduct v ((O * M * Oᵀ).mulVec v) ≤ M_hi * dotProduct v v := fun v => by
    rw [(hquad_O v).1, ← (hquad_O v).2]; exact hMhi_le _
  have ht1 := (tendsto_symmSqrtApprox_and_spec M_hi hMhi M hMsym hMlo hMhi_le).1
  have ht2 := (tendsto_symmSqrtApprox_and_spec M_hi hMhi (O * M * Oᵀ) hOM_sym hOM_lo hOM_hi).1
  ext i j
  have hlimL : Filter.Tendsto (fun k => symmSqrtApprox M_hi k (O * M * Oᵀ) i j) Filter.atTop
      (nhds (symmPosDefSqrt M_hi (O * M * Oᵀ) i j)) := ht2 i j
  have hlimR : Filter.Tendsto (fun k => (O * symmSqrtApprox M_hi k M * Oᵀ) i j) Filter.atTop
      (nhds ((O * symmPosDefSqrt M_hi M * Oᵀ) i j)) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine tendsto_finsetSum Finset.univ fun l _ =>
      (tendsto_finsetSum Finset.univ fun m _ => (ht1 m l).const_mul (O i m)).mul_const (O j l)
  simp_rw [hconj_approx] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

/-! ### 2. Generalized Bilinear Field Contact & Hessian Forms + `[Liu, Prop. 5.1]` Cell Bound -/

/-- Exact bilinear subcell contact form for arbitrary staggered edge fields `(F₁, F₂)` and
`(G₁, G₂)` (`v1.tex:389, 446`). -/
noncomputable def pinnedCellFieldContactBilin (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (2 * (R : ℝ) ^ 2)) * (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re))

/-- Exact bilinear subcell Hessian form `H_c(F, G) = E_c[K_c(F, G)] - Cov_c(X_c(F), X_c(G))`
for arbitrary staggered edge fields `(F₁, F₂)` and `(G₁, G₂)` (`v1.tex:387`). -/
noncomputable def pinnedCellFieldHessianBilin (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂) -
  pinnedCellExpect M C₀ (fun ω =>
    (pinnedCellCurrentOfField M C₀ F₁ F₂ ω -
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁ F₂)) *
    (pinnedCellCurrentOfField M C₀ G₁ G₂ ω -
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ G₁ G₂)))

/-- On constant fields, `pinnedCellFieldHessianBilin` equals `pinnedCellHessianBilin`! -/
public lemma pinnedCellFieldHessianBilin_const (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellFieldHessianBilin M C₀ (fun _ => A₁) (fun _ => A₂) (fun _ => B₁) (fun _ => B₂) =
      pinnedCellHessianBilin M C₀ A₁ A₂ B₁ B₂ := by
  rw [pinnedCellHessianBilin_eq]
  rfl

private lemma abs_re_trace_sym_contact_le {N : ℕ}
    (A B U V : Matrix (Fin N) (Fin N) ℂ)
    (hA : Aᴴ = -A) (hB : Bᴴ = -B) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    |(Uᴴ * (A * B + B * A) * V).trace.re| ≤
      2 * Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  have hterm : ∀ (X Y : Matrix (Fin N) (Fin N) ℂ), Xᴴ = -X →
      |(Uᴴ * (X * Y) * V).trace.re| ≤ Real.sqrt (frobNormSq X) * Real.sqrt (frobNormSq Y) := by
    intro X Y hX
    have hident : (Uᴴ * (X * Y) * V).trace.re = -frobInner (X * U) (Y * V) := by
      unfold frobInner
      have hmat : (X * U)ᴴ * (Y * V) = -(Uᴴ * (X * Y) * V) := by
        rw [Matrix.conjTranspose_mul, hX, Matrix.mul_neg, Matrix.neg_mul,
          Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc X Y V, ← Matrix.mul_assoc Uᴴ]
      rw [hmat, Matrix.trace_neg, Complex.neg_re, neg_neg]
    rw [hident, abs_neg]
    -- Cauchy-Schwarz + unitary invariance of Frobenius norm
    have hUmem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hU
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hUmem
    have hVmem : V ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hV
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVmem
    have hXU : frobNormSq (X * U) = frobNormSq X := by
      unfold frobNormSq frobInner
      have htr : ((X * U)ᴴ * (X * U)).trace = (Xᴴ * X).trace := by
        calc ((X * U)ᴴ * (X * U)).trace
            = (Uᴴ * (Xᴴ * X * U)).trace := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ((Xᴴ * X * U) * Uᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (Xᴴ * X * (U * Uᴴ)).trace := by rw [Matrix.mul_assoc]
          _ = (Xᴴ * X).trace := by rw [hUU, Matrix.mul_one]
      rw [htr]
    have hYV : frobNormSq (Y * V) = frobNormSq Y := by
      unfold frobNormSq frobInner
      have htr : ((Y * V)ᴴ * (Y * V)).trace = (Yᴴ * Y).trace := by
        calc ((Y * V)ᴴ * (Y * V)).trace
            = (Vᴴ * (Yᴴ * Y * V)).trace := by rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ((Yᴴ * Y * V) * Vᴴ).trace := Matrix.trace_mul_comm _ _
          _ = (Yᴴ * Y * (V * Vᴴ)).trace := by rw [Matrix.mul_assoc]
          _ = (Yᴴ * Y).trace := by rw [hVV, Matrix.mul_one]
      rw [htr]
    have hcs : (frobInner (X * U) (Y * V)) ^ 2 ≤ frobNormSq (X * U) * frobNormSq (Y * V) := by
      have hnn : ∀ t : ℝ, 0 ≤ frobNormSq ((t : ℂ) • (X * U) + Y * V) := fun t => by
        unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg (((t : ℂ) • (X * U) + Y * V) k i).re,
          sq_nonneg (((t : ℂ) • (X * U) + Y * V) k i).im]
      have hcomm : frobInner (Y * V) (X * U) = frobInner (X * U) (Y * V) := by
        unfold frobInner
        have h : ((Y * V)ᴴ * (X * U)).trace = star ((X * U)ᴴ * (Y * V)).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul (X * U)ᴴ (Y * V),
            Matrix.conjTranspose_conjTranspose]
        rw [h, Complex.star_def, Complex.conj_re]
      have hexp : ∀ t : ℝ, frobNormSq ((t : ℂ) • (X * U) + Y * V) =
          frobNormSq (X * U) * t ^ 2 + 2 * frobInner (X * U) (Y * V) * t + frobNormSq (Y * V) := fun t => by
        unfold frobNormSq
        have hL : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner (P + Q) R = frobInner P R + frobInner Q R := by
          intro P Q R; unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        have hR : ∀ P Q R : Matrix (Fin N) (Fin N) ℂ, frobInner P (Q + R) = frobInner P Q + frobInner P R := by
          intro P Q R; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
        have hSL : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner ((r : ℂ) • P) Q = r * frobInner P Q := by
          intro r P Q; unfold frobInner
          rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
            Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        have hSR : ∀ (r : ℝ) (P Q : Matrix (Fin N) (Fin N) ℂ), frobInner P ((r : ℂ) • Q) = r * frobInner P Q := by
          intro r P Q; unfold frobInner
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
        rw [hL, hR, hR, hSL, hSL, hSR, hSR, hcomm]; ring
      have hXUnn : 0 ≤ frobNormSq (X * U) := by
        unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun k _ => ?_
        simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        nlinarith [sq_nonneg ((X * U) k i).re, sq_nonneg ((X * U) k i).im]
      by_cases h0 : frobNormSq (X * U) = 0
      · have hlin : ∀ t : ℝ, 0 ≤ 2 * frobInner (X * U) (Y * V) * t + frobNormSq (Y * V) := fun t => by
          have := hnn t; rw [hexp t, h0] at this; linarith
        have hf0 : frobInner (X * U) (Y * V) = 0 := by
          by_contra hne
          have h1 := hlin (-(frobNormSq (Y * V) + 1) / (2 * frobInner (X * U) (Y * V)))
          have h2 : 2 * frobInner (X * U) (Y * V) *
              (-(frobNormSq (Y * V) + 1) / (2 * frobInner (X * U) (Y * V))) =
              -(frobNormSq (Y * V) + 1) := by field_simp [hne]
          linarith
        rw [hf0, h0]; norm_num
      · have hpos : 0 < frobNormSq (X * U) := lt_of_le_of_ne hXUnn (Ne.symm h0)
        have hmin := hnn (-frobInner (X * U) (Y * V) / frobNormSq (X * U))
        rw [hexp] at hmin
        have hrew : frobNormSq (X * U) * (-frobInner (X * U) (Y * V) / frobNormSq (X * U)) ^ 2 +
            2 * frobInner (X * U) (Y * V) * (-frobInner (X * U) (Y * V) / frobNormSq (X * U)) +
            frobNormSq (Y * V) =
            (frobNormSq (X * U) * frobNormSq (Y * V) - frobInner (X * U) (Y * V) ^ 2) /
              frobNormSq (X * U) := by field_simp [hpos.ne']; ring
        rw [hrew] at hmin
        have := mul_nonneg hmin hpos.le
        rw [div_mul_cancel₀ _ hpos.ne'] at this
        linarith
    have hnnX : 0 ≤ frobNormSq X := by
      unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (X k i).re, sq_nonneg (X k i).im]
    rw [hXU, hYV] at hcs
    have hsq : |frobInner (X * U) (Y * V)| ≤ Real.sqrt (frobNormSq X * frobNormSq Y) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_mul hnnX] at hsq
  have hsplit : (Uᴴ * (A * B + B * A) * V).trace.re =
      (Uᴴ * (A * B) * V).trace.re + (Uᴴ * (B * A) * V).trace.re := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
  rw [hsplit]
  have h1 := hterm A B hA
  have h2 := hterm B A hB
  have := le_trans (abs_add_le _ _) (add_le_add h1 h2)
  linarith

/-- Concrete `0`-th order cell bilinear form bound directly from `LiuPinnedCellInputs.liu_prop_5_1`
(`p = 2`) + Cauchy–Schwarz + unitary contact bound (`v1.tex:445`):
`|pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂|`
`  ≤ (β + (C_2 * (1 + β * M.repDim) * Real.log (2 + R)) ^ 2) * staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂`! -/
public theorem abs_pinnedCellFieldHessianBilin_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    (hLiu : LiuMomentBound) :
    ∃ C_2 : ℝ, 0 < C_2 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R : ℕ), 1 ≤ R →
      ∀ (C₀ : PinnedCellData M β R)
        (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (∀ e, IsInLieAlg M (F₁ e)) → (∀ e, IsInLieAlg M (F₂ e)) →
        (∀ e, IsInLieAlg M (G₁ e)) → (∀ e, IsInLieAlg M (G₂ e)) →
        |pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂| ≤
          (β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2) *
            staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂ := by
  obtain ⟨C_2, hC2_pos, h51⟩ := hLiu M hM 2 (by omega)
  refine ⟨C_2, hC2_pos, fun β hβ R hR C₀ F₁ F₂ G₁ G₂ hF₁ hF₂ hG₁ hG₂ => ?_⟩
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hZpos : 0 < pinnedCellZ M C₀ := pinnedCellZ_pos M C₀
  have hNF_nn : 0 ≤ staggeredCellC1Norm R F₁ F₂ := staggeredCellC1Norm_nonneg R F₁ F₂
  have hNG_nn : 0 ≤ staggeredCellC1Norm R G₁ G₂ := staggeredCellC1Norm_nonneg R G₁ G₂
  -- Helper: expectation of a continuous observable bounded in abs by `B` has abs `≤ B`
  have hexp_abs : ∀ (f : LatticeConfig M.G → ℝ) (B : ℝ),
      Continuous (fun η => f (C₀.extendConfig η)) → (∀ ω, |f ω| ≤ B) →
      |pinnedCellExpect M C₀ f| ≤ B := by
    intro f B hf hle
    have hB_cont : Continuous (pinnedCellBoltzmann M C₀) := by
      refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
        (fun e => continuous_const (y := C₀.horizCoupling e))
        (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
      intro p; unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, dite_false]; exact continuous_const
    unfold pinnedCellExpect
    rw [abs_mul, abs_inv, abs_of_pos hZpos]
    have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIB : Integrable (fun η => pinnedCellBoltzmann M C₀ η * B)
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : |∫ η, pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)
          ∂(M.productHaar {x // x ∈ cellInterior R})| ≤ pinnedCellZ M C₀ * B := by
      calc |∫ η, pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)
              ∂(M.productHaar {x // x ∈ cellInterior R})|
          ≤ ∫ η, |pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)|
              ∂(M.productHaar {x // x ∈ cellInterior R}) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
        _ ≤ ∫ η, pinnedCellBoltzmann M C₀ η * B ∂(M.productHaar {x // x ∈ cellInterior R}) :=
            integral_mono hIf.abs hIB fun η => by
              have hbp : 0 < pinnedCellBoltzmann M C₀ η := by unfold pinnedCellBoltzmann; exact Real.exp_pos _
              rw [abs_mul, abs_of_pos hbp]
              exact mul_le_mul_of_nonneg_left (hle _) hbp.le
        _ = pinnedCellZ M C₀ * B := integral_mul_const _ _
    calc (pinnedCellZ M C₀)⁻¹ * |∫ η, pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)
            ∂(M.productHaar {x // x ∈ cellInterior R})|
        ≤ (pinnedCellZ M C₀)⁻¹ * (pinnedCellZ M C₀ * B) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZpos.le)
      _ = B := by field_simp [hZpos.ne']
  -- Step 1: Contact bilinear bound `|E[K_c(F, G)]| ≤ β * N₁(F) * N₁(G)`
  have hK_cont : Continuous (fun η => pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂ (C₀.extendConfig η)) := by
    have htr_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp htr
    have hct_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hext : ∀ p, Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
      unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, dite_false]; exact continuous_const
    unfold pinnedCellFieldContactBilin
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
  have hF1_le : ∀ p ∈ cellHorizEdges R,
      Real.sqrt (frobNormSq (F₁ p)) ≤ staggeredCellC1Norm R F₁ F₂ := fun p hp => by
    unfold staggeredCellC1Norm
    have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁ q))) hp
    have h2 := finsetSupNonneg_nonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (F₂ q)))
    have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (F₁ (q.1 + 1, q.2) - F₁ q)))
    have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (F₁ (q.1, q.2 + 1) - F₁ q)))
    have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (F₂ (q.1 + 1, q.2) - F₂ q)))
    have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (F₂ (q.1, q.2 + 1) - F₂ q)))
    have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hF2_le : ∀ p ∈ cellVertEdges R,
      Real.sqrt (frobNormSq (F₂ p)) ≤ staggeredCellC1Norm R F₁ F₂ := fun p hp => by
    unfold staggeredCellC1Norm
    have h1 := finsetSupNonneg_nonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (F₁ q)))
    have h2 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂ q))) hp
    have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (F₁ (q.1 + 1, q.2) - F₁ q)))
    have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (F₁ (q.1, q.2 + 1) - F₁ q)))
    have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (F₂ (q.1 + 1, q.2) - F₂ q)))
    have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (F₂ (q.1, q.2 + 1) - F₂ q)))
    have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hG1_le : ∀ p ∈ cellHorizEdges R,
      Real.sqrt (frobNormSq (G₁ p)) ≤ staggeredCellC1Norm R G₁ G₂ := fun p hp => by
    unfold staggeredCellC1Norm
    have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (G₁ q))) hp
    have h2 := finsetSupNonneg_nonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (G₂ q)))
    have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (G₁ (q.1 + 1, q.2) - G₁ q)))
    have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (G₁ (q.1, q.2 + 1) - G₁ q)))
    have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (G₂ (q.1 + 1, q.2) - G₂ q)))
    have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (G₂ (q.1, q.2 + 1) - G₂ q)))
    have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hG2_le : ∀ p ∈ cellVertEdges R,
      Real.sqrt (frobNormSq (G₂ p)) ≤ staggeredCellC1Norm R G₁ G₂ := fun p hp => by
    unfold staggeredCellC1Norm
    have h1 := finsetSupNonneg_nonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (G₁ q)))
    have h2 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (G₂ q))) hp
    have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (G₁ (q.1 + 1, q.2) - G₁ q)))
    have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (G₁ (q.1, q.2 + 1) - G₁ q)))
    have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun q => Real.sqrt (frobNormSq (G₂ (q.1 + 1, q.2) - G₂ q)))
    have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun q => Real.sqrt (frobNormSq (G₂ (q.1, q.2 + 1) - G₂ q)))
    have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    nlinarith
  have hhw : ∀ p, 0 ≤ horizEdgeWeight R p := fun p => by unfold horizEdgeWeight; split_ifs <;> norm_num
  have hvw : ∀ p, 0 ≤ vertEdgeWeight R p := fun p => by unfold vertEdgeWeight; split_ifs <;> norm_num
  have hsumH : ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p = (R : ℝ) ^ 2 := by
    have hIcc : ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if y = 0 ∨ y = (R : ℤ) then (1 / 2 : ℝ) else 1) = (R : ℝ) := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
      have hRm : (R : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
      have hne : (0 : ℤ) ≠ (R : ℤ) := by omega
      have hRn : R ≠ 0 := by omega
      have hsplit : ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
          (if y = 0 ∨ y = (R : ℤ) then (1 / 2 : ℝ) else 1) =
        ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
          ((1 : ℝ) - (if y = 0 then (1 / 2 : ℝ) else 0) - (if y = (R : ℤ) then (1 / 2 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy0 : y = 0
        · subst hy0; simp [hne]; ring
        · by_cases hyR : y = (R : ℤ)
          · subst hyR; simp [hRn]; ring
          · simp [hy0, hyR]
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [h0, hRm, ↓reduceIte]
      have hcard : (Finset.Icc (0 : ℤ) (R : ℤ)).card = R + 1 := by rw [Int.card_Icc]; omega
      rw [hcard]; push_cast; ring
    unfold cellHorizEdges horizEdgeWeight; rw [Finset.sum_product]
    have h1 : (∑ x ∈ Finset.Ico (0 : ℤ) (R : ℤ), ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if (x, y).2 = 0 ∨ (x, y).2 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
        ∑ _x ∈ Finset.Ico (0 : ℤ) (R : ℤ), (R : ℝ) := Finset.sum_congr rfl fun _ _ => hIcc
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by rw [Int.card_Ico]; omega
    rw [hcard]; ring
  have hsumV : ∑ p ∈ cellVertEdges R, vertEdgeWeight R p = (R : ℝ) ^ 2 := by
    have hIcc : ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) = (R : ℝ) := by
      have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
      have hRm : (R : ℤ) ∈ Finset.Icc (0 : ℤ) (R : ℤ) := by simp
      have hne : (0 : ℤ) ≠ (R : ℤ) := by omega
      have hRn : R ≠ 0 := by omega
      have hsplit : ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
          (if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) =
        ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
          ((1 : ℝ) - (if x = 0 then (1 / 2 : ℝ) else 0) - (if x = (R : ℤ) then (1 / 2 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : x = 0
        · subst hx0; simp [hne]; ring
        · by_cases hxR : x = (R : ℤ)
          · subst hxR; simp [hRn]; ring
          · simp [hx0, hxR]
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [h0, hRm, ↓reduceIte]
      have hcard : (Finset.Icc (0 : ℤ) (R : ℤ)).card = R + 1 := by rw [Int.card_Icc]; omega
      rw [hcard]; push_cast; ring
    unfold cellVertEdges vertEdgeWeight; rw [Finset.sum_product]
    have h1 : (∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ), ∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ),
        (if (x, _y).1 = 0 ∨ (x, _y).1 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
        ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ), (R : ℝ) * (if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change (∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ), if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) = _
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by rw [Int.card_Ico]; omega
      rw [hcard]
    rw [h1, ← Finset.mul_sum, hIcc]; ring
  have hK_pt_tight : ∀ ω, |pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂ ω| ≤
      β * staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂ := by
    intro ω
    unfold pinnedCellFieldContactBilin
    rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos (by positivity : (0 : ℝ) < 2 * (R : ℝ) ^ 2)]
    set a1 := finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (F₁ p)))
    set a2 := finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (F₂ p)))
    set b1 := finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (G₁ p)))
    set b2 := finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (G₂ p)))
    have ha1 : 0 ≤ a1 := finsetSupNonneg_nonneg _ _
    have ha2 : 0 ≤ a2 := finsetSupNonneg_nonneg _ _
    have hb1 : 0 ≤ b1 := finsetSupNonneg_nonneg _ _
    have hb2 : 0 ≤ b2 := finsetSupNonneg_nonneg _ _
    have ha_sum : a1 + a2 ≤ staggeredCellC1Norm R F₁ F₂ := by
      unfold staggeredCellC1Norm
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (F₁ (q.1 + 1, q.2) - F₁ q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (F₁ (q.1, q.2 + 1) - F₁ q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (F₂ (q.1 + 1, q.2) - F₂ q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (F₂ (q.1, q.2 + 1) - F₂ q)))
      have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    have hb_sum : b1 + b2 ≤ staggeredCellC1Norm R G₁ G₂ := by
      unfold staggeredCellC1Norm
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (G₁ (q.1 + 1, q.2) - G₁ q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (G₁ (q.1, q.2 + 1) - G₁ q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (G₂ (q.1 + 1, q.2) - G₂ q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (G₂ (q.1, q.2 + 1) - G₂ q)))
      have hRn : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
      nlinarith
    have hs1 : |∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
        (R : ℝ) ^ 2 * β * (2 * a1 * b1) := by
      calc _ ≤ ∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p *
              ((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * β * (2 * a1 * b1) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hhw p)]
            have htr : |((M.ρ (ω p))ᴴ * (F₁ p * G₁ p + G₁ p * F₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
                2 * a1 * b1 :=
              le_trans (abs_re_trace_sym_contact_le (F₁ p) (G₁ p)
                (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2))) (hF₁ p).1 (hG₁ p).1
                (M.ρ_unitary _) (M.ρ_unitary _)) (by
                have hmul : Real.sqrt (frobNormSq (F₁ p)) * Real.sqrt (frobNormSq (G₁ p)) ≤ a1 * b1 :=
                  mul_le_mul
                    (le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁ q))) hp)
                    (le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (G₁ q))) hp)
                    (Real.sqrt_nonneg _) ha1
                linarith)
            have h1 := mul_le_mul (C₀.horiz_bound p) htr (abs_nonneg _) hβ.le
            have h2 := mul_le_mul_of_nonneg_left h1 (hhw p)
            linarith
        _ = (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p) * (β * (2 * a1 * b1)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = _ := by rw [hsumH]; ring
    have hs2 : |∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
        (R : ℝ) ^ 2 * β * (2 * a2 * b2) := by
      calc _ ≤ ∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p *
              ((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * β * (2 * a2 * b2) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hvw p)]
            have htr : |((M.ρ (ω p))ᴴ * (F₂ p * G₂ p + G₂ p * F₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
                2 * a2 * b2 :=
              le_trans (abs_re_trace_sym_contact_le (F₂ p) (G₂ p)
                (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1))) (hF₂ p).1 (hG₂ p).1
                (M.ρ_unitary _) (M.ρ_unitary _)) (by
                have hmul : Real.sqrt (frobNormSq (F₂ p)) * Real.sqrt (frobNormSq (G₂ p)) ≤ a2 * b2 :=
                  mul_le_mul
                    (le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂ q))) hp)
                    (le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (G₂ q))) hp)
                    (Real.sqrt_nonneg _) ha2
                linarith)
            have h1 := mul_le_mul (C₀.vert_bound p) htr (abs_nonneg _) hβ.le
            have h2 := mul_le_mul_of_nonneg_left h1 (hvw p)
            linarith
        _ = (∑ p ∈ cellVertEdges R, vertEdgeWeight R p) * (β * (2 * a2 * b2)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = _ := by rw [hsumV]; ring
    have hprod_le : a1 * b1 + a2 * b2 ≤ staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂ := by
      have h1 : a1 * b1 + a2 * b2 ≤ (a1 + a2) * (b1 + b2) := by nlinarith
      exact le_trans h1 (mul_le_mul ha_sum hb_sum (by linarith) hNF_nn)
    have hsum := le_trans (abs_add_le _ _) (add_le_add hs1 hs2)
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 2 * (R : ℝ) ^ 2))
    have hfin : 1 / (2 * (R : ℝ) ^ 2) * ((R : ℝ) ^ 2 * β * (2 * a1 * b1) + (R : ℝ) ^ 2 * β * (2 * a2 * b2)) =
        β * (a1 * b1 + a2 * b2) := by field_simp [hRpos.ne']
    have hmul_b := mul_le_mul_of_nonneg_left hprod_le hβ.le
    linarith
  have hK_exp_le : |pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂)| ≤
      β * staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂ :=
    hexp_abs _ _ hK_cont hK_pt_tight
  -- Step 2: Covariance bound `|Cov_c(X_c(F), X_c(G))| ≤ √(E[X_c(F)²]) * √(E[X_c(G)²])`
  -- using `liu_prop_5_1` at `p = 2`!
  have hF_L2 := h51 β hβ R hR C₀ F₁ F₂ hF₁ hF₂
  have hG_L2 := h51 β hβ R hR C₀ G₁ G₂ hG₁ hG₂
  set XF := pinnedCellCurrentOfField M C₀ F₁ F₂
  set XG := pinnedCellCurrentOfField M C₀ G₁ G₂
  set mF := pinnedCellExpect M C₀ XF
  set mG := pinnedCellExpect M C₀ XG
  have hcont_cur : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      Continuous (fun η => pinnedCellCurrentOfField M C₀ H₁ H₂ (C₀.extendConfig η)) := by
    intro H₁ H₂
    have htr_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
      have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
        unfold Matrix.trace Matrix.diag
        exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp htr
    have hct_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    have hext : ∀ p, Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
      unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, dite_false]; exact continuous_const
    unfold pinnedCellCurrentOfField
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1 + 1, p.2))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hext p))).matrix_mul
        continuous_const).matrix_mul (M.ρ_continuous.comp (hext (p.1, p.2 + 1))))
  have hB_cont : Continuous (pinnedCellBoltzmann M C₀) := by
    refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
      (fun e => continuous_const (y := C₀.horizCoupling e))
      (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
    intro p; unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
    · simp only [hp, dite_false]; exact continuous_const
  -- Elementary Cauchy-Schwarz for `pinnedCellExpect M C₀`: `Cov(XF, XG)² ≤ Var(XF) * Var(XG) ≤ E[XF²] * E[XG²]`
  have hcov_cs : (pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG))) ^ 2 ≤
      pinnedCellExpect M C₀ (fun ω => (XF ω - mF) ^ 2) *
      pinnedCellExpect M C₀ (fun ω => (XG ω - mG) ^ 2) := by
    have hdisc : ∀ t : ℝ, 0 ≤ pinnedCellExpect M C₀ (fun ω => (t * (XF ω - mF) + (XG ω - mG)) ^ 2) := fun t => by
      unfold pinnedCellExpect
      exact mul_nonneg (inv_nonneg.mpr hZpos.le)
        (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hcont_dF : Continuous (fun η => XF (C₀.extendConfig η) - mF) := (hcont_cur F₁ F₂).sub continuous_const
    have hcont_dG : Continuous (fun η => XG (C₀.extendConfig η) - mG) := (hcont_cur G₁ G₂).sub continuous_const
    have hexp_q : ∀ t : ℝ, pinnedCellExpect M C₀ (fun ω => (t * (XF ω - mF) + (XG ω - mG)) ^ 2) =
        t ^ 2 * pinnedCellExpect M C₀ (fun ω => (XF ω - mF) ^ 2) +
        2 * t * pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG)) +
        pinnedCellExpect M C₀ (fun ω => (XG ω - mG) ^ 2) := by
      intro t
      unfold pinnedCellExpect
      have hI1 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) - mF) ^ 2)
          (M.productHaar {x // x ∈ cellInterior R}) :=
        (hB_cont.mul (hcont_dF.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
          ((XF (C₀.extendConfig η) - mF) * (XG (C₀.extendConfig η) - mG)))
          (M.productHaar {x // x ∈ cellInterior R}) :=
        (hB_cont.mul (hcont_dF.mul hcont_dG)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI3 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XG (C₀.extendConfig η) - mG) ^ 2)
          (M.productHaar {x // x ∈ cellInterior R}) :=
        (hB_cont.mul (hcont_dG.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrew : (fun η => pinnedCellBoltzmann M C₀ η *
            (t * (XF (C₀.extendConfig η) - mF) + (XG (C₀.extendConfig η) - mG)) ^ 2) =
          fun η => (t ^ 2 * (pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) - mF) ^ 2) +
            (2 * t) * (pinnedCellBoltzmann M C₀ η * ((XF (C₀.extendConfig η) - mF) * (XG (C₀.extendConfig η) - mG)))) +
            pinnedCellBoltzmann M C₀ η * (XG (C₀.extendConfig η) - mG) ^ 2 := by
        funext η; ring
      have hI12 : Integrable (fun η => t ^ 2 * (pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) - mF) ^ 2) +
          (2 * t) * (pinnedCellBoltzmann M C₀ η * ((XF (C₀.extendConfig η) - mF) * (XG (C₀.extendConfig η) - mG))))
          (M.productHaar {x // x ∈ cellInterior R}) := (hI1.const_mul _).add (hI2.const_mul _)
      rw [hrew, integral_add hI12 hI3,
        integral_add (hI1.const_mul _) (hI2.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    set a := pinnedCellExpect M C₀ (fun ω => (XF ω - mF) ^ 2)
    set b := pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG))
    set c := pinnedCellExpect M C₀ (fun ω => (XG ω - mG) ^ 2)
    have ha_nn : 0 ≤ a := mul_nonneg (inv_nonneg.mpr hZpos.le)
      (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    by_cases ha0 : a = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t => by
        have := hdisc t; rw [hexp_q t, ha0] at this; linarith
      have hb0 : b = 0 := by
        by_contra hne
        have h1 := hlin (-(c + 1) / (2 * b))
        have h2 : 2 * (-(c + 1) / (2 * b)) * b = -(c + 1) := by field_simp [hne]
        linarith
      rw [hb0, ha0]; norm_num
    · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      have hmin := hdisc (-b / a)
      rw [hexp_q] at hmin
      have hrew : (-b / a) ^ 2 * a + 2 * (-b / a) * b + c = (a * c - b ^ 2) / a := by
        field_simp [hapos.ne']; ring
      rw [hrew] at hmin
      have := mul_nonneg hmin hapos.le
      rw [div_mul_cancel₀ _ hapos.ne'] at this
      linarith
  have hvar_le_sq : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ H₁ H₂ ω -
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ H₁ H₂)) ^ 2) ≤
      pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω| ^ 2) := by
    intro H₁ H₂
    set X := pinnedCellCurrentOfField M C₀ H₁ H₂
    set m := pinnedCellExpect M C₀ X
    have hX_cont := hcont_cur H₁ H₂
    have hI_W : Integrable (pinnedCellBoltzmann M C₀) (M.productHaar {x // x ∈ cellInterior R}) :=
      hB_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI_WX : Integrable (fun η => pinnedCellBoltzmann M C₀ η * X (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul hX_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI_WX2 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (X (C₀.extendConfig η)) ^ 2)
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB_cont.mul (hX_cont.pow 2)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew_abs : (fun ω => |X ω| ^ 2) = fun ω => (X ω) ^ 2 := funext fun ω => sq_abs (X ω)
    rw [hrew_abs]
    have hvar_eq : pinnedCellExpect M C₀ (fun ω => (X ω - m) ^ 2) =
        pinnedCellExpect M C₀ (fun ω => (X ω) ^ 2) - m ^ 2 := by
      unfold pinnedCellExpect
      have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (X (C₀.extendConfig η) - m) ^ 2) =
          fun η => (pinnedCellBoltzmann M C₀ η * (X (C₀.extendConfig η)) ^ 2 -
            (2 * m) * (pinnedCellBoltzmann M C₀ η * X (C₀.extendConfig η))) +
            m ^ 2 * pinnedCellBoltzmann M C₀ η := by funext η; ring
      have hI_sub : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (X (C₀.extendConfig η)) ^ 2 -
          (2 * m) * (pinnedCellBoltzmann M C₀ η * X (C₀.extendConfig η)))
          (M.productHaar {x // x ∈ cellInterior R}) := hI_WX2.sub (hI_WX.const_mul _)
      rw [hrew, integral_add hI_sub (hI_W.const_mul _),
        integral_sub hI_WX2 (hI_WX.const_mul _), integral_const_mul, integral_const_mul]
      have hm_eq : ∫ η, pinnedCellBoltzmann M C₀ η * X (C₀.extendConfig η)
            ∂(M.productHaar {x // x ∈ cellInterior R}) = pinnedCellZ M C₀ * m := by
        dsimp only [m, pinnedCellExpect]; field_simp [hZpos.ne']
      have hZ_eq : ∫ η, pinnedCellBoltzmann M C₀ η
            ∂(M.productHaar {x // x ∈ cellInterior R}) = pinnedCellZ M C₀ := rfl
      rw [hm_eq, hZ_eq]
      field_simp [hZpos.ne']; ring
    linarith [hvar_eq, sq_nonneg m]
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith)
  have hF_sq : pinnedCellExpect M C₀ (fun ω => |XF ω| ^ 2) ≤
      (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) * staggeredCellC1Norm R F₁ F₂) ^ 2 := by
    have hnn : 0 ≤ pinnedCellExpect M C₀ (fun ω => |XF ω| ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hZpos.le)
        (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hF_L2 2
    have hcancel : ((pinnedCellExpect M C₀ (fun ω => |XF ω| ^ 2)) ^ (1 / (2 : ℝ))) ^ 2 =
        pinnedCellExpect M C₀ (fun ω => |XF ω| ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    simpa only [Nat.cast_ofNat, hcancel] using hpow
  have hG_sq : pinnedCellExpect M C₀ (fun ω => |XG ω| ^ 2) ≤
      (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) * staggeredCellC1Norm R G₁ G₂) ^ 2 := by
    have hnn : 0 ≤ pinnedCellExpect M C₀ (fun ω => |XG ω| ^ 2) :=
      mul_nonneg (inv_nonneg.mpr hZpos.le)
        (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) hG_L2 2
    have hcancel : ((pinnedCellExpect M C₀ (fun ω => |XG ω| ^ 2)) ^ (1 / (2 : ℝ))) ^ 2 =
        pinnedCellExpect M C₀ (fun ω => |XG ω| ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
      norm_num
    simpa only [Nat.cast_ofNat, hcancel] using hpow
  have hV_F_nn : 0 ≤ pinnedCellExpect M C₀ (fun ω => (XF ω - mF) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hZpos.le)
      (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hV_G_nn : 0 ≤ pinnedCellExpect M C₀ (fun ω => (XG ω - mG) ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hZpos.le)
      (integral_nonneg fun η => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  have hcov_abs : |pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG))| ≤
      (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 *
        staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂ := by
    set R_bd := (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2 *
      staggeredCellC1Norm R F₁ F₂ * staggeredCellC1Norm R G₁ G₂
    have hRbd_nn : 0 ≤ R_bd := by positivity
    have hsq_le : (pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG))) ^ 2 ≤ R_bd ^ 2 := by
      have h1 := le_trans hcov_cs (mul_le_mul (le_trans (hvar_le_sq F₁ F₂) hF_sq)
        (le_trans (hvar_le_sq G₁ G₂) hG_sq) hV_G_nn (sq_nonneg _))
      have hrew : (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) * staggeredCellC1Norm R F₁ F₂) ^ 2 *
          (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ)) * staggeredCellC1Norm R G₁ G₂) ^ 2 = R_bd ^ 2 := by
        dsimp only [R_bd]; ring
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hRbd_nn] at hsqrt
  -- Combine contact + covariance
  unfold pinnedCellFieldHessianBilin
  have htri := le_trans (abs_sub _ _) (add_le_add hK_exp_le hcov_abs)
  linarith

/-! ### 3. Exact `eq:deriv` Cancellation Identity on `jointCurrentOfField` (`v1.tex:360, 386–410`) -/

/-- Exact `eq:deriv` algebraic cancellation on `jointCurrentOfField` (`v1.tex:360, 386–410`):
given the ring derivative
`∂_u j(F) = j(B_u F) + L⁻² ∑_c H_c(d_S u, F)`
and the matrix square-root derivative residual `E_c(u) := ∂_u C_c - [A_c, C_c]`,
the joint derivative `D_u J(F)` cancels `H_c((d_S u)_c, F_c)` EXACTLY via `C_c² = (h + 1) I - H_c`
and equals:
`(h + 1) * (L⁻² ∑_c ⟨(d_S u)_c, F_c⟩) + J(B_u F) + R_det(u, F) + R_noise(u, F)`! -/
public theorem joint_eq_deriv_exact_split
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (n : CellNoiseIdx M L → ℝ)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_anc_skew : ∀ c, (u_anc c)ᴴ = -u_anc c)
    (dSu_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (dC : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ)
    (j_BuF : ℝ) (Hc_full : Fin L × Fin L → ℝ) :
    let v_mat : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => subcellSqrtMat M C h T ω_ring c
    let Ac : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => adMatrix M T (u_anc c)
    let Ec : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => dC c - (Ac c * v_mat c - v_mat c * Ac c)
    let n_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c i => n (c, finProdFinEquiv.symm i)
    let f_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (F_anc c) ∘ finProdFinEquiv.symm
    let du_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (dSu_anc c) ∘ finProdFinEquiv.symm
    let bf_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (BuF_anc c) ∘ finProdFinEquiv.symm
    -- Left side: ring derivative `j(B_u F) + L⁻² ∑_c H_c(d_S u, F)` + noise derivative `L⁻¹ ∑_c ⟨f_c, (∂_u C_c) n_c + C_c (A_c n_c + L⁻¹ C_c (d_S u)_c)⟩`
    (j_BuF + ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, Hc_full c) +
    (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
      dotProduct (f_c c) ((dC c).mulVec (n_c c) +
        (v_mat c).mulVec ((Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c))) =
    -- Right side: `(h + 1) L⁻² ∑_c ⟨(d_S u)_c, F_c⟩ + (j(B_u F) + L⁻¹ ∑_c ⟨bf_c, C_c n_c⟩) + R_det + R_noise`
    (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (du_c c) (f_c c)) +
    (j_BuF + (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (bf_c c) ((v_mat c).mulVec (n_c c))) +
    (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
      (Hc_full c - dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec (du_c c)))) +
    ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
      (dotProduct (f_c c) ((Ec c).mulVec (n_c c)) +
       dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c)))) := by
  intro v_mat Ac Ec n_c f_c du_c bf_c
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hcell : ∀ c : Fin L × Fin L,
      ((L : ℝ) ^ 2)⁻¹ * Hc_full c +
      (L : ℝ)⁻¹ * dotProduct (f_c c) ((dC c).mulVec (n_c c) +
        (v_mat c).mulVec ((Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c))) =
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * dotProduct (du_c c) (f_c c)) +
      (L : ℝ)⁻¹ * dotProduct (bf_c c) ((v_mat c).mulVec (n_c c)) +
      ((L : ℝ) ^ 2)⁻¹ * (Hc_full c -
        dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec (du_c c))) +
      (L : ℝ)⁻¹ * (dotProduct (f_c c) ((Ec c).mulVec (n_c c)) +
        dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c))) := by
    intro c
    -- Key 1: `C_c * C_c = (h + 1) • 1 - H_c`
    have hCsq : v_mat c * v_mat c = subcellCovMat M C h T ω_ring c := (hspec c).2.1 ω_ring
    have htrans : dotProduct (f_c c) ((v_mat c).mulVec ((v_mat c).mulVec (du_c c))) =
        (h + 1) * dotProduct (du_c c) (f_c c) -
        dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec (du_c c)) := by
      rw [Matrix.mulVec_mulVec, hCsq]
      unfold subcellCovMat
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct_comm (f_c c) (du_c c)]
    -- Key 2: Skew-symmetry of `Ac c`: `⟨f, Ac (C n)⟩ = ⟨-(Ac f), C n⟩`
    have hAskew : ∀ i j, Ac c i j = -Ac c j i :=
      adMatrix_skew M T hskew (u_anc c) (hu_anc_skew c)
    have hrot_move : dotProduct (f_c c) ((Ac c).mulVec ((v_mat c).mulVec (n_c c))) =
        dotProduct (-((Ac c).mulVec (f_c c))) ((v_mat c).mulVec (n_c c)) := by
      set w : Fin (2 * M.dim) → ℝ := (v_mat c).mulVec (n_c c)
      simp only [dotProduct, Matrix.mulVec]
      change (∑ i, f_c c i * ∑ j, Ac c i j * w j) =
        ∑ j, (-(∑ i, Ac c j i * f_c c i)) * w j
      simp_rw [Finset.mul_sum, neg_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAskew i j]; ring
    -- Key 3: `dC = Ec + Ac * C - C * Ac`, so `dC n + C (Ac n) = Ec n + Ac (C n)`!
    have hdC_cancel : (dC c).mulVec (n_c c) + (v_mat c).mulVec ((Ac c).mulVec (n_c c)) =
        (Ec c).mulVec (n_c c) + (Ac c).mulVec ((v_mat c).mulVec (n_c c)) := by
      dsimp only [Ec]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
    have hlin : (v_mat c).mulVec ((Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c)) =
        (v_mat c).mulVec ((Ac c).mulVec (n_c c)) +
          (L : ℝ)⁻¹ • (v_mat c).mulVec ((v_mat c).mulVec (du_c c)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hlin, ← add_assoc, hdC_cancel, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hrot_move, htrans]
    have hsub_bf : dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c)) =
        dotProduct (-((Ac c).mulVec (f_c c))) ((v_mat c).mulVec (n_c c)) -
        dotProduct (bf_c c) ((v_mat c).mulVec (n_c c)) := by
      rw [sub_dotProduct]
    rw [hsub_bf]
    ring
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin L × Fin L))) rfl fun c _ => hcell c
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hRHS_eq :
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (du_c c) (f_c c)) +
      (j_BuF + (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (bf_c c) ((v_mat c).mulVec (n_c c))) +
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (Hc_full c - dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec (du_c c)))) +
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        (dotProduct (f_c c) ((Ec c).mulVec (n_c c)) +
         dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c)))) =
      j_BuF + ((h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (du_c c) (f_c c)) +
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (bf_c c) ((v_mat c).mulVec (n_c c)) +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (Hc_full c - dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C ω_ring c) T).mulVec (du_c c))) +
      (L : ℝ)⁻¹ * (∑ c : Fin L × Fin L, dotProduct (f_c c) ((Ec c).mulVec (n_c c)) +
        ∑ c : Fin L × Fin L, dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c)))) := by
    rw [← Finset.sum_add_distrib]; ring
  rw [hRHS_eq, ← hsum]
  ring

/-- Exact derivative of `t ↦ Re Tr((exp(t U) ρ(g))ᴴ F (exp(t V) ρ(h)))` at EVERY `t₀ : ℝ`:
equals `Re Tr((exp(t₀ U) ρ(g))ᴴ (F V - U F) (exp(t₀ V) ρ(h)))`! -/
public theorem hasDerivAt_edgeTest_leftRot_at (M : PCMGroupRep)
    (F U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hU : Uᴴ = -U) (g h : M.G) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        ((NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ * F *
         (NormedSpace.exp ((t : ℂ) • V) * M.ρ h)).trace.re)
      (((NormedSpace.exp ((t₀ : ℂ) • U) * M.ρ g)ᴴ * (F * V - U * F) *
        (NormedSpace.exp ((t₀ : ℂ) • V) * M.ρ h)).trace.re) t₀ := by
  have hexp_shift : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (t : ℝ),
      NormedSpace.exp ((t : ℂ) • X) =
        NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • X) * NormedSpace.exp ((t₀ : ℂ) • X) := by
    intro X t
    have hcomm : Commute (((t - t₀ : ℝ) : ℂ) • X) ((t₀ : ℂ) • X) :=
      (Commute.refl X).smul_left _ |>.smul_right _
    have hadd : (t - t₀ : ℝ) + t₀ = t := by ring
    rw [← Matrix.exp_add_of_commute (((t - t₀ : ℝ) : ℂ) • X) ((t₀ : ℂ) • X) hcomm,
      ← add_smul, ← Complex.ofReal_add, hadd]
  have hexp_deriv : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X)) X 0 := by
    intro X
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at hd
    have hfun : (fun s : ℝ => NormedSpace.exp (s • X)) =
        (fun s : ℝ => NormedSpace.exp ((s : ℂ) • X)) := funext fun s => by congr 1
    rwa [← hfun]
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • (-U)) * F) (-U * F) 0 :=
    (hexp_deriv (-U)).mul_const F
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp ((s : ℂ) • V)) V 0 := hexp_deriv V
  have hprod : HasDerivAt
      (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • (-U)) * F) * NormedSpace.exp ((s : ℂ) • V))
      (F * V - U * F) 0 := by
    have hp := h1.mul h2
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one,
      Matrix.neg_mul] at hp
    have hsum' : -(U * F) + F * V = F * V - U * F := by rw [sub_eq_add_neg, add_comm]
    rw [hsum'] at hp
    exact hp
  set A₀ := NormedSpace.exp ((t₀ : ℂ) • U) * M.ρ g
  set B₀ := NormedSpace.exp ((t₀ : ℂ) • V) * M.ρ h
  have hmat0 : HasDerivAt
      (fun s : ℝ => A₀ᴴ * ((NormedSpace.exp ((s : ℂ) • (-U)) * F) * NormedSpace.exp ((s : ℂ) • V)) * B₀)
      (A₀ᴴ * (F * V - U * F) * B₀) 0 :=
    (hprod.const_mul A₀ᴴ).mul_const B₀
  let L : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] ℝ :=
    Complex.reCLM.comp ((Matrix.traceLinearMap (Fin M.repDim) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
  have htr0 : HasDerivAt
      (fun s : ℝ => (A₀ᴴ * ((NormedSpace.exp ((s : ℂ) • (-U)) * F) * NormedSpace.exp ((s : ℂ) • V)) * B₀).trace.re)
      ((A₀ᴴ * (F * V - U * F) * B₀).trace.re) 0 :=
    L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmat0
  have htr0' : HasDerivAt
      (fun s : ℝ => (A₀ᴴ * ((NormedSpace.exp ((s : ℂ) • (-U)) * F) * NormedSpace.exp ((s : ℂ) • V)) * B₀).trace.re)
      ((A₀ᴴ * (F * V - U * F) * B₀).trace.re) (t₀ - t₀) := by rwa [sub_self]
  have hshift_deriv : HasDerivAt (fun t : ℝ => t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - t₀) t₀ htr0' hshift_deriv
  simp only [mul_one] at hcomp
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only [Function.comp_apply]
  have hconj : (NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • U))ᴴ =
      NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • (-U)) := by
    have harg : (((t - t₀ : ℝ) : ℂ) • U)ᴴ = (((t - t₀ : ℝ) : ℂ) • (-U)) := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hU]
    rw [← harg]
    exact (Matrix.exp_conjTranspose _).symm
  have hmat_eq : (NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ * F * (NormedSpace.exp ((t : ℂ) • V) * M.ρ h) =
      A₀ᴴ * ((NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • (-U)) * F) * NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • V)) * B₀ := by
    rw [hexp_shift U t, hexp_shift V t]
    dsimp only [A₀, B₀]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hconj]
    simp only [Matrix.mul_assoc]
  rw [hmat_eq]

/-- Exact ring derivative of a single subcell conditional current `E_c[X_c(F)]` along
`ringRotFlow M u hu t ω_ring` at `t = 0` (`v1.tex:386–390`):
`∂_u (E_c[X_c(F)]) = E_c[X_c(B_u F)] + L⁻¹ * H_c(d_S u, F)`! -/
public theorem hasDerivAt_subcellFieldCurrentExpect_ringRot
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
        (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q))))
      (pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q))) +
       (L : ℝ)⁻¹ * pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
         (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
         (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
         (fun q => F₁ (subcellShiftSite R c q))
         (fun q => F₂ (subcellShiftSite R c q)))
      0 := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let C₀ := restrictSubcell C ω_ring c
  let F₁c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q => F₁ (subcellShiftSite R c q)
  let F₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun q => F₂ (subcellShiftSite R c q)
  let dSu₁c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
  let dSu₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
  let BuF₁c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
  let BuF₂c : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
  let bRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    Real.exp (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let bRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    bRot t η * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let xRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * F₁c p *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * F₂c p *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let xRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
            M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
           (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
           (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
            M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let Num : ℝ → ℝ := fun t =>
    ∫ η, pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) η *
      pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c
        ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig η) ∂μI
  have hNum_eq : ∀ t : ℝ, Num t = ∫ η, bRot t η * xRot t η ∂μI := by
    intro t
    dsimp only [Num]
    let e : ({q // q ∈ cellInterior R} → M.G) ≃ᵐ ({q // q ∈ cellInterior R} → M.G) :=
      MeasurableEquiv.piCongrRight fun q =>
        MeasurableEquiv.mulLeft (expGroupElem M (u (subcellShiftSite R c q.1)) (hu (subcellShiftSite R c q.1)) t)
    have hmp : MeasurePreserving e μI μI := measurePreserving_subcellRotFlow M (R := R) (L := L) c u hu t
    rw [← hmp.integral_comp' (g := fun η =>
      pinnedCellBoltzmann M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) η *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c
          ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig η))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    dsimp only
    have he_eq : e η = subcellRotFlow M c u hu t η := rfl
    rw [he_eq]
    have hH_sites : ∀ p ∈ cellHorizEdges R, p ∈ cellSites R ∧ (p.1 + 1, p.2) ∈ cellSites R := fun p hp => by
      unfold cellHorizEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h1 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a, by omega⟩, h2⟩,
             Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, h2⟩⟩
    have hV_sites : ∀ p ∈ cellVertEdges R, p ∈ cellSites R ∧ (p.1, p.2 + 1) ∈ cellSites R := fun p hp => by
      unfold cellVertEdges at hp; unfold cellSites
      rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
      rcases Finset.mem_Ico.mp h2 with ⟨a, b⟩
      exact ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨a, by omega⟩⟩,
             Finset.mem_product.mpr ⟨h1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩⟩
    congr 1
    · unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
      dsimp only [bRot, C₀]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p (hH_sites p hp).1,
            rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
        rfl
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p (hV_sites p hp).1,
            rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
        rfl
    · unfold pinnedCellCurrentOfField
      dsimp only [xRot, C₀]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p (hH_sites p hp).1,
            rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
        rfl
      · refine Finset.sum_congr rfl fun p hp => ?_
        rw [rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η p (hV_sites p hp).1,
            rho_restrictSubcell_rot M C c u hu hbdry t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
        rfl
  have hb_deriv : ∀ η t, HasDerivAt (fun s => bRot s η) (bRot' t η) t := fun η t => by
    let fH : LatticeSite → ℝ → ℝ := fun p s => horizEdgeWeight R p * C₀.horizCoupling p *
      ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
        M.ρ (C₀.extendConfig η (p.1 + 1, p.2)))).trace.re
    let fH' : LatticeSite → ℝ := fun p => horizEdgeWeight R p * C₀.horizCoupling p *
      ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
       (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
        M.ρ (C₀.extendConfig η (p.1 + 1, p.2)))).trace.re
    have hH : HasDerivAt (fun s => ∑ p ∈ cellHorizEdges R, fH p s) (∑ p ∈ cellHorizEdges R, fH' p) t :=
      HasDerivAt.fun_sum fun p _ => (hasDerivAt_interaction_leftRot_at M _ _ (hu _).1 _ _ t).const_mul _
    let fV : LatticeSite → ℝ → ℝ := fun p s => vertEdgeWeight R p * C₀.vertCoupling p *
      ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
        M.ρ (C₀.extendConfig η (p.1, p.2 + 1)))).trace.re
    let fV' : LatticeSite → ℝ := fun p => vertEdgeWeight R p * C₀.vertCoupling p *
      ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
       (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
        M.ρ (C₀.extendConfig η (p.1, p.2 + 1)))).trace.re
    have hV : HasDerivAt (fun s => ∑ p ∈ cellVertEdges R, fV p s) (∑ p ∈ cellVertEdges R, fV' p) t :=
      HasDerivAt.fun_sum fun p _ => (hasDerivAt_interaction_leftRot_at M _ _ (hu _).1 _ _ t).const_mul _
    exact (hH.add hV).exp
  have hx_deriv : ∀ η t, HasDerivAt (fun s => xRot s η) (xRot' t η) t := fun η t => by
    let fH : LatticeSite → ℝ → ℝ := fun p s => horizEdgeWeight R p * C₀.horizCoupling p *
      ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ * F₁c p *
       (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
        M.ρ (C₀.extendConfig η (p.1 + 1, p.2)))).trace.re
    let fH' : LatticeSite → ℝ := fun p => horizEdgeWeight R p * C₀.horizCoupling p *
      ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
       (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
        M.ρ (C₀.extendConfig η (p.1 + 1, p.2)))).trace.re
    have hH : HasDerivAt (fun s => ∑ p ∈ cellHorizEdges R, fH p s) (∑ p ∈ cellHorizEdges R, fH' p) t :=
      HasDerivAt.fun_sum fun p _ => (hasDerivAt_edgeTest_leftRot_at M (F₁c p) _ _ (hu _).1 _ _ t).const_mul _
    let fV : LatticeSite → ℝ → ℝ := fun p s => vertEdgeWeight R p * C₀.vertCoupling p *
      ((NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ * F₂c p *
       (NormedSpace.exp ((s : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
        M.ρ (C₀.extendConfig η (p.1, p.2 + 1)))).trace.re
    let fV' : LatticeSite → ℝ := fun p => vertEdgeWeight R p * C₀.vertCoupling p *
      ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (C₀.extendConfig η p))ᴴ *
       (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
       (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
        M.ρ (C₀.extendConfig η (p.1, p.2 + 1)))).trace.re
    have hV : HasDerivAt (fun s => ∑ p ∈ cellVertEdges R, fV p s) (∑ p ∈ cellVertEdges R, fV' p) t :=
      HasDerivAt.fun_sum fun p _ => (hasDerivAt_edgeTest_leftRot_at M (F₂c p) _ _ (hu _).1 _ _ t).const_mul _
    exact (hH.add hV).const_mul _
  -- Uniform constant bounds from unitarity of `exp(t u)`
  have huniv_unitary : ∀ (x : LatticeSite) (t : ℝ) (g0 : M.G),
      (NormedSpace.exp ((t : ℂ) • u x) * M.ρ g0)ᴴ * (NormedSpace.exp ((t : ℂ) • u x) * M.ρ g0) = 1 := fun x t g0 => by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp _)ᴴ,
      exp_skew_unitary (u x) (hu x).1 t, Matrix.one_mul, M.ρ_unitary g0]
  set B_exp : ℝ :=
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ))))
  set B_b' : ℝ :=
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)))))
  set B_x : ℝ := ((1 : ℝ) / (R : ℝ)) * (
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (F₁c p)))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (F₂c p)))))
  set B_x' : ℝ := ((1 : ℝ) / (R : ℝ)) * (
    (∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p)))) +
    (∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p| *
      (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p)))))
  have hb_le : ∀ t η, |bRot t η| ≤ Real.exp B_exp := fun t η => by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr (add_le_add ?_ ?_)
    · refine Finset.sum_le_sum fun p _ => ?_
      have htr := abs_re_trace_unitary_bound (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) _ _
        (huniv_unitary (subcellShiftSite R c p) t (C₀.extendConfig η p))
        (huniv_unitary (subcellShiftSite R c (p.1 + 1, p.2)) t (C₀.extendConfig η (p.1 + 1, p.2)))
      rw [Matrix.mul_one] at htr
      calc _ ≤ |horizEdgeWeight R p * C₀.horizCoupling p * _| := le_abs_self _
        _ = |horizEdgeWeight R p * C₀.horizCoupling p| * |_| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left htr (abs_nonneg _)
    · refine Finset.sum_le_sum fun p _ => ?_
      have htr := abs_re_trace_unitary_bound (1 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) _ _
        (huniv_unitary (subcellShiftSite R c p) t (C₀.extendConfig η p))
        (huniv_unitary (subcellShiftSite R c (p.1, p.2 + 1)) t (C₀.extendConfig η (p.1, p.2 + 1)))
      rw [Matrix.mul_one] at htr
      calc _ ≤ |vertEdgeWeight R p * C₀.vertCoupling p * _| := le_abs_self _
        _ = |vertEdgeWeight R p * C₀.vertCoupling p| * |_| := abs_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left htr (abs_nonneg _)
  have hb'_le : ∀ t η, |bRot' t η| ≤ Real.exp B_exp * B_b' := fun t η => by
    dsimp only [bRot']; rw [abs_mul]
    refine mul_le_mul (hb_le t η) (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) (abs_nonneg _) (Real.exp_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
  have hx_le : ∀ t η, |xRot t η| ≤ B_x := fun t η => by
    dsimp only [xRot, B_x]; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) (by positivity)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
  have hx'_le : ∀ t η, |xRot' t η| ≤ B_x' := fun t η => by
    dsimp only [xRot', B_x']; rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) (add_le_add ?_ ?_)) (by positivity)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
    · refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_re_trace_unitary_bound _ _ _ (huniv_unitary _ t _) (huniv_unitary _ t _)) (abs_nonneg _)
  -- Continuity of slices for measurability & integrability on compact `cellInterior R`
  have hcont_ext : ∀ p : LatticeSite, Continuous (fun η : {q // q ∈ cellInterior R} → M.G => C₀.extendConfig η p) := fun p => by
    unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {q // q ∈ cellInterior R})
    · simp only [hp, dite_false]; exact continuous_const
  have htr_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace.re) := by
    have htr : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => A.trace) := by
      unfold Matrix.trace Matrix.diag
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact Complex.continuous_re.comp htr
  have hct_cont : Continuous (fun A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ => Aᴴ) :=
    continuous_pi fun i => continuous_pi fun j =>
      continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
  have hb_cont : ∀ t : ℝ, Continuous (bRot t) := fun t => by
    dsimp only [bRot]; refine Real.continuous_exp.comp (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp ((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp ((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hx_cont : ∀ t : ℝ, Continuous (xRot t) := fun t => by
    dsimp only [xRot]; refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hb'_cont : Continuous (bRot' 0) := by
    dsimp only [bRot']; refine (hb_cont 0).mul (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hx'_cont : Continuous (xRot' 0) := by
    dsimp only [xRot']; refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2)))))
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact htr_cont.comp (((hct_cont.comp (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext p)))).matrix_mul
        continuous_const).matrix_mul (continuous_const.matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1)))))
  have hNum_deriv_raw := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μI)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 zero_lt_one)
    (F := fun t η => bRot t η * xRot t η)
    (F' := fun t η => bRot' t η * xRot t η + bRot t η * xRot' t η)
    (bound := fun _ => (Real.exp B_exp * B_b') * B_x + Real.exp B_exp * B_x')
    (Filter.Eventually.of_forall fun t => ((hb_cont t).mul (hx_cont t)).aestronglyMeasurable)
    (((hb_cont 0).mul (hx_cont 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hb'_cont.mul (hx_cont 0)).add ((hb_cont 0).mul hx'_cont)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun η t _ => by
      rw [Real.norm_eq_abs]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (hb'_le t η) (hx_le t η) (abs_nonneg _) (by positivity)
      · rw [abs_mul]; exact mul_le_mul (hb_le t η) (hx'_le t η) (abs_nonneg _) (Real.exp_nonneg _))
    (integrable_const (μ := μI) _)
    (Filter.Eventually.of_forall fun η t _ => (hb_deriv η t).mul (hx_deriv η t))).2
  have hNum_deriv : HasDerivAt Num (∫ η, (bRot' 0 η * xRot 0 η + bRot 0 η * xRot' 0 η) ∂μI) 0 :=
    hNum_deriv_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall hNum_eq)
  -- Identify `bRot' 0` and `xRot' 0` pointwise!
  have hR_ne : (R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hshH : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) := fun p => by
    unfold subcellShiftSite; exact Prod.ext (by dsimp only; omega) rfl
  have hshV : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) := fun p => by
    unfold subcellShiftSite; exact Prod.ext rfl (by dsimp only; omega)
  have htrS : ∀ (s : ℝ) (A B X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (A * ((s : ℂ) • X) * B).trace.re = s * (A * X * B).trace.re := fun s A B X => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have hb0_eq : ∀ η, bRot 0 η = pinnedCellBoltzmann M C₀ η := fun η => by
    dsimp only [bRot, pinnedCellBoltzmann, PCMGroupRep.interaction, frobInner]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hx0_eq : ∀ η, xRot 0 η = pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η) := fun η => by
    dsimp only [xRot, pinnedCellCurrentOfField]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
  have hb'0_eq : ∀ η, bRot' 0 η =
      -(L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
        pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η)) := fun η => by
    dsimp only [bRot', pinnedCellCurrentOfField, dSu₁c, dSu₂c, discreteGradField]
    rw [hb0_eq η]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    have hs1 : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p))) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshH p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
    have hs2 : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p))) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re) =
        ((R : ℝ) * (L : ℝ)) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshV p, htrS ((R * L : ℕ) : ℝ)]; push_cast; ring
    rw [hs1, hs2]; field_simp [hR_ne, hL_ne]
  have hx'0_eq : ∀ η, xRot' 0 η =
      pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c (C₀.extendConfig η) +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c (C₀.extendConfig η) := fun η => by
    dsimp only [xRot', pinnedCellCurrentOfField, pinnedCellFieldContactBilin, BuF₁c, BuF₂c,
      endpointAvgBracketField, dSu₁c, dSu₂c, discreteGradField]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    have hsplitH : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re) =
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         matAd (F₁c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2))) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re) +
      ((1 / 2 : ℝ) / ((R : ℝ) * (L : ℝ))) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p))) * F₁c p +
          F₁c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p)))) *
         M.ρ (C₀.extendConfig η (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshH p, bond_leftRot_comm_contact_split (F₁c p) (u (subcellShiftSite R c p))
        (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)),
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, htrS (1 / 2 : ℝ)]
      have hcomm_mat : ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p))) * F₁c p +
          F₁c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p))) =
          (((R * L : ℕ) : ℝ) : ℂ) • (F₁c p * (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p)) +
          (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) - u (subcellShiftSite R c p)) * F₁c p) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, add_comm]
      rw [hcomm_mat, htrS ((R * L : ℕ) : ℝ)]
      push_cast; field_simp [hR_ne, hL_ne]
    have hsplitV : (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re) =
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         matAd (F₂c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1))) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re) +
      ((1 / 2 : ℝ) / ((R : ℝ) * (L : ℝ))) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (C₀.extendConfig η p))ᴴ *
         (((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p))) * F₂c p +
          F₂c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p)))) *
         M.ρ (C₀.extendConfig η (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hshV p, bond_leftRot_comm_contact_split (F₂c p) (u (subcellShiftSite R c p))
        (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)),
        Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re, htrS (1 / 2 : ℝ)]
      have hcomm_mat : ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p))) * F₂c p +
          F₂c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p))) =
          (((R * L : ℕ) : ℝ) : ℂ) • (F₂c p * (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p)) +
          (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) - u (subcellShiftSite R c p)) * F₂c p) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, add_comm]
      rw [hcomm_mat, htrS ((R * L : ℕ) : ℝ)]
      push_cast; field_simp [hR_ne, hL_ne]
    rw [hsplitH, hsplitV]; field_simp [hR_ne, hL_ne]; ring
  -- Combine `Z_c(t)⁻¹ * Num(t)` via product rule (`HasDerivAt.inv` + `.mul`)!
  have hZc_pos : 0 < pinnedCellZ M C₀ := pinnedCellZ_pos M C₀
  have hZ_deriv := hasDerivAt_subcellZ_ringRot M hR hL C c u hu hbdry ω_ring
  have hZ_inv_deriv := hZ_deriv.inv (by rw [ringRotFlow_zero]; exact hZc_pos.ne')
  have hprod_deriv := hZ_inv_deriv.mul hNum_deriv
  -- Evaluate the resulting derivative algebraically to `E_c[X_c(B_u F)] + L⁻¹ * H_c(d_S u, F)`!
  have hI_Bu : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
      pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c (C₀.extendConfig η)) μI := by
    have hc : Continuous (fun η => pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c (C₀.extendConfig η)) := by
      unfold pinnedCellCurrentOfField
      refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2))))
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1))))
    have hb0 : Continuous (pinnedCellBoltzmann M C₀) := by
      have hfun : pinnedCellBoltzmann M C₀ = bRot 0 := funext fun η => (hb0_eq η).symm
      rw [hfun]; exact hb_cont 0
    exact (hb0.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_K : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
      pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c (C₀.extendConfig η)) μI := by
    have hc : Continuous (fun η => pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c (C₀.extendConfig η)) := by
      unfold pinnedCellFieldContactBilin
      refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2))))
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1))))
    have hb0 : Continuous (pinnedCellBoltzmann M C₀) := by
      have hfun : pinnedCellBoltzmann M C₀ = bRot 0 := funext fun η => (hb0_eq η).symm
      rw [hfun]; exact hb_cont 0
    exact (hb0.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_dX : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
      pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η)) μI := by
    have hc : Continuous (fun η => pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η)) := by
      unfold pinnedCellCurrentOfField
      refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1 + 1, p.2))))
      · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
        exact htr_cont.comp (((hct_cont.comp (M.ρ_continuous.comp (hcont_ext p))).matrix_mul
          continuous_const).matrix_mul (M.ρ_continuous.comp (hcont_ext (p.1, p.2 + 1))))
    have hb0 : Continuous (pinnedCellBoltzmann M C₀) := by
      have hfun : pinnedCellBoltzmann M C₀ = bRot 0 := funext fun η => (hb0_eq η).symm
      rw [hfun]; exact hb_cont 0
    exact (hb0.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_XF : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
      pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) μI := by
    have hfun : (fun η => pinnedCellBoltzmann M C₀ η *
        pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) = fun η => bRot 0 η * xRot 0 η :=
      funext fun η => by rw [hb0_eq, hx0_eq]
    rw [hfun]; exact ((hb_cont 0).mul (hx_cont 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_dX_XF : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
      (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
       pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η))) μI := by
    have hfun : (fun η => pinnedCellBoltzmann M C₀ η *
        (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
         pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η))) =
        fun η => (-(L : ℝ)) * (bRot' 0 η * xRot 0 η) := funext fun η => by
      rw [hb'0_eq, hx0_eq]; field_simp [hL_ne]
    rw [hfun]; exact ((hb'_cont.mul (hx_cont 0)).const_mul _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_W : Integrable (pinnedCellBoltzmann M C₀) μI := by
    have hfun : pinnedCellBoltzmann M C₀ = bRot 0 := funext fun η => (hb0_eq η).symm
    rw [hfun]; exact (hb_cont 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hNum'_val : (∫ η, (bRot' 0 η * xRot 0 η + bRot 0 η * xRot' 0 η) ∂μI) =
      pinnedCellZ M C₀ * (
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c) +
        (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c) -
        (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω =>
          pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω)) := by
    have hrew : (fun η => bRot' 0 η * xRot 0 η + bRot 0 η * xRot' 0 η) =
        fun η => (-(L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
            (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
             pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)))) +
          (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c (C₀.extendConfig η) +
           (L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
            pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c (C₀.extendConfig η))) := by
      funext η; rw [hb'0_eq, hx0_eq, hb0_eq, hx'0_eq]; ring
    have hI_BuK : Integrable (fun η =>
        pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c (C₀.extendConfig η) +
        (L : ℝ)⁻¹ * (pinnedCellBoltzmann M C₀ η *
          pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c (C₀.extendConfig η))) μI :=
      hI_Bu.add (hI_K.const_mul _)
    rw [hrew, integral_add (hI_dX_XF.const_mul _) hI_BuK,
      integral_add hI_Bu (hI_K.const_mul _), integral_const_mul, integral_const_mul]
    unfold pinnedCellExpect
    field_simp [hZc_pos.ne']
    ring
  have hCov_exp : pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω -
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)) *
      (pinnedCellCurrentOfField M C₀ F₁c F₂c ω -
        pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c))) =
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω * pinnedCellCurrentOfField M C₀ F₁c F₂c ω) -
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) := by
    set m1 := pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)
    set m2 := pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c)
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η *
        ((pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) - m1) *
         (pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η) - m2))) =
        fun η => ((pinnedCellBoltzmann M C₀ η *
            (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
             pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) -
          m1 * (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η))) -
          m2 * (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η))) +
          (m1 * m2) * pinnedCellBoltzmann M C₀ η := by funext η; ring
    unfold pinnedCellExpect
    have hI_s1 : Integrable (fun η => pinnedCellBoltzmann M C₀ η *
        (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
         pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) -
        m1 * (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η))) μI :=
      hI_dX_XF.sub (hI_XF.const_mul _)
    have hI_s2 : Integrable (fun η => (pinnedCellBoltzmann M C₀ η *
        (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) *
         pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η)) -
        m1 * (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η))) -
        m2 * (pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η))) μI :=
      hI_s1.sub (hI_dX.const_mul _)
    rw [hrew, integral_add hI_s2 (hI_W.const_mul _),
      integral_sub hI_s1 (hI_dX.const_mul _),
      integral_sub hI_dX_XF (hI_XF.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    have hm1 : ∫ η, pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c (C₀.extendConfig η) ∂μI =
        pinnedCellZ M C₀ * m1 := by dsimp only [m1, pinnedCellExpect, μI]; field_simp [hZc_pos.ne']
    have hm2 : ∫ η, pinnedCellBoltzmann M C₀ η * pinnedCellCurrentOfField M C₀ F₁c F₂c (C₀.extendConfig η) ∂μI =
        pinnedCellZ M C₀ * m2 := by dsimp only [m2, pinnedCellExpect, μI]; field_simp [hZc_pos.ne']
    have hZ0 : ∫ η, pinnedCellBoltzmann M C₀ η ∂μI = pinnedCellZ M C₀ := rfl
    rw [hm1, hm2, hZ0]
    field_simp [hZc_pos.ne']
    ring
  have hval_eq :
      -(-(L : ℝ)⁻¹ * pinnedCellZ M C₀ * pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)) /
          pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu 0 ω_ring) c) ^ 2 * Num 0 +
      (pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu 0 ω_ring) c))⁻¹ *
        ∫ η, (bRot' 0 η * xRot 0 η + bRot 0 η * xRot' 0 η) ∂μI =
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c) +
      (L : ℝ)⁻¹ * pinnedCellFieldHessianBilin M C₀ dSu₁c dSu₂c F₁c F₂c := by
    rw [ringRotFlow_zero, hNum'_val]
    have hNum0 : Num 0 = pinnedCellZ M C₀ * pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) := by
      have hZ_ne : pinnedCellZ M (restrictSubcell C ω_ring c) ≠ 0 := hZc_pos.ne'
      dsimp only [Num, pinnedCellExpect, C₀, μI]
      rw [ringRotFlow_zero]; field_simp [hZ_ne]
    rw [hNum0]
    unfold pinnedCellFieldHessianBilin
    rw [hCov_exp]
    have h1 : pinnedCellZ M (restrictSubcell C ω_ring c) = pinnedCellZ M C₀ := rfl
    rw [h1]
    field_simp [hZc_pos.ne']
    ring
  simp only [Pi.inv_apply] at hprod_deriv
  have hprod_deriv' : HasDerivAt
      (fun t => (pinnedCellZ M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c))⁻¹ * Num t)
      (pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c) +
        (L : ℝ)⁻¹ * pinnedCellFieldHessianBilin M C₀ dSu₁c dSu₂c F₁c F₂c) 0 := by
    rw [hval_eq] at hprod_deriv
    exact hprod_deriv
  exact hprod_deriv'

/-- Exact ring derivative of `ringFieldCurrent M C F₁ F₂` along `ringRotFlow M u hu t ω_ring` at
`t = 0` (`v1.tex:386–390`):
`∂_u (ringFieldCurrent M C F₁ F₂) = ringFieldCurrent M C (B_u F₁) (B_u F₂) + L⁻² ∑_c H_c(d_S u, F)`! -/
public theorem hasDerivAt_ringFieldCurrent_ringRot
    (M : PCMGroupRep) {β : ℝ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    HasDerivAt
      (fun t : ℝ => ringFieldCurrent M C F₁ F₂ (ringRotFlow M u hu t ω_ring))
      (ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 ω_ring +
       ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
         pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
           (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
           (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
           (fun q => F₁ (subcellShiftSite R c q))
           (fun q => F₂ (subcellShiftSite R c q)))
      0 := by
  have hsum := (HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin L × Fin L)))
    fun (c : Fin L × Fin L) _ =>
      hasDerivAt_subcellFieldCurrentExpect_ringRot M hR hL C c u F₁ F₂ hu hbdry ω_ring).const_mul (L : ℝ)⁻¹
  have hval : (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
      (pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q))
          (fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q))) +
       (L : ℝ)⁻¹ * pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
         (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
         (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
         (fun q => F₁ (subcellShiftSite R c q))
         (fun q => F₂ (subcellShiftSite R c q))) =
      ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 ω_ring +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        pinnedCellFieldHessianBilin M (restrictSubcell C ω_ring c)
          (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
          (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q)) := by
    unfold ringFieldCurrent
    rw [Finset.sum_add_distrib, mul_add, ← Finset.mul_sum]
    ring
  rw [hval] at hsum
  exact hsum

end PCMMassGap
