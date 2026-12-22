-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Proofs.OrderedAnnulusScore

/-!
# Section 2.1–2.2 Cell Square-Root Derivatives, One-Noise Equivalence, and `eq:deriv` Cancellation

Proves directly in Lean the concrete finite-dimensional linear-algebra and probability deductions
of Sections 2.1–2.2 (with `H_c ≤ h I` only and NO `0 ≤ H_c` assumption):
1. **`sylvester_sqrt_deriv_bound`**: For ANY real symmetric matrix `C` with `C ≥ I`
   (coming solely from `H_c ≤ h I` and `v = h + 1`, with NO false `0 ≤ H_c` assumption!)
   and ANY real symmetric matrix `E` solving `C * E + E * C = R`,
   `‖E‖_HS² ≤ (1 / 4) * ‖R‖_HS²` (proved via `IsHermitian.eigenvectorBasis` since `λ_i + λ_j ≥ 2`).
2. **`sqrt_deriv_comm_split`**: From `C² = v I - H_c` and skew-symmetric `A_c` (`A_cᵀ = -A_c`),
   `C * (A_c * C - C * A_c) + (A_c * C - C * A_c) * C = -(A_c * H_c - H_c * A_c)`, so the
   residual `E_c = ∂_u C - [A_c, C]` satisfies `C * E_c + E_c * C = -(∂_u H_c - [A_c, H_c])` and
   obeys `‖E_c‖_HS² ≤ (1 / 4) * ‖∂_u H_c - [A_c, H_c]‖_HS²`.
3. **`one_noise_eq_two_noise_cov`**: Exact conditional covariance equivalence between Liu's
   two-noise augmentation `(v I - H_c - c₀ P_a)^{1/2} n_c + n_{0,c}` (`[Liu, (6.4)–(6.5)]`) and
   the single square-root noise `(v I - H_c)^{1/2} n_c` (`v1.tex §2.1`), yielding the exact
   total-variance identity `H_Q(A, A) = v |A|² - Var J(A)` (`eq:totalvar`).
4. **`joint_deriv_current_identity`**: Exact algebraic cancellation of `D_u J(F)` (`v1.tex:412–450`),
   yielding `D_u J(F) = v * (L⁻² ∑_c ⟨(d_S u)_c, F_c⟩) + J(B_u F) + R_det + R_noise`.
5. **`hessian_from_ordered_score_moments`**: Combining `eq:totalvar` with
   `prob_zero_mean_cauchy_schwarz` and explicit `0 ≤ v Λ - ε` positivity before squaring.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Real Frobenius Norm & Sylvester Square-Root Derivative Bound -/

/-- Real Frobenius inner product `∑_{i,j} A i j * B i j = Tr(Aᵀ * B)` on `M_n(ℝ)`. -/
def realFrobInner {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, A i j * B i j

/-- Real squared Frobenius norm `‖A‖_HS² = ∑_{i,j} (A i j)²` on `M_n(ℝ)`. -/
def realFrobNormSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  realFrobInner A A

lemma realFrobNormSq_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ realFrobNormSq A := by
  unfold realFrobNormSq realFrobInner
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

lemma realFrobNormSq_eq_trace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    realFrobNormSq A = (Aᵀ * A).trace := by
  unfold realFrobNormSq realFrobInner
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

private lemma realFrobNormSq_conj_orth {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℝ)
    (hU2 : U * Uᵀ = 1) :
    realFrobNormSq (Uᵀ * A * U) = realFrobNormSq A := by
  rw [realFrobNormSq_eq_trace, realFrobNormSq_eq_trace]
  have hT : (Uᵀ * A * U)ᵀ = Uᵀ * Aᵀ * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT]
  calc (Uᵀ * Aᵀ * U * (Uᵀ * A * U)).trace
      = (Uᵀ * Aᵀ * (U * Uᵀ) * A * U).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Uᵀ * Aᵀ * A * U).trace := by rw [hU2, Matrix.mul_one]
    _ = (U * (Uᵀ * Aᵀ * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * Uᵀ) * (Aᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hU2, Matrix.one_mul]

/-- Exact finite-dimensional Sylvester derivative bound for `C ≥ I` (`v1.tex:472–477`):
if `C : Matrix (Fin n) (Fin n) ℝ` is symmetric with `∀ v, ∑ i, (v i)² ≤ ∑ i, v i * (C.mulVec v i)`
(all eigenvalues `λ_i ≥ 1`, requiring ONLY `H_c ≤ h I` and `v = h + 1`), and `E` solves
`C * E + E * C = R`, then `4 * ‖E‖_HS² ≤ ‖R‖_HS²`. -/
public theorem sylvester_sqrt_deriv_bound {n : ℕ}
    (C E R : Matrix (Fin n) (Fin n) ℝ)
    (hCsym : C.IsHermitian)
    (hCge : ∀ v : Fin n → ℝ, (∑ i : Fin n, v i ^ 2) ≤ ∑ i : Fin n, v i * (C.mulVec v i))
    (hsylv : C * E + E * C = R) :
    4 * realFrobNormSq E ≤ realFrobNormSq R := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hCsym.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hCsym.eigenvectorUnitary.2
  have hU1 : Uᵀ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU2 : U * Uᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Uᵀ * C * U = Matrix.diagonal hCsym.eigenvalues := by
    have hspec := hCsym.spectral_theorem
    -- `C = U * diagonal (eigenvalues) * Uᵀ`
    have hCeq : C = U * Matrix.diagonal (RCLike.ofReal ∘ hCsym.eigenvalues) * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    have hCeq' : C = U * Matrix.diagonal hCsym.eigenvalues * Uᵀ := by
      simpa [Function.comp] using hCeq
    calc Uᵀ * C * U
        = Uᵀ * (U * Matrix.diagonal hCsym.eigenvalues * Uᵀ) * U :=
          congrArg (fun M => Uᵀ * M * U) hCeq'
      _ = (Uᵀ * U) * Matrix.diagonal hCsym.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hCsym.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  -- Every eigenvalue `λ_i ≥ 1`
  have heig_ge1 : ∀ i : Fin n, 1 ≤ hCsym.eigenvalues i := by
    intro i
    let v : Fin n → ℝ := fun k => U k i
    have hv_norm : ∑ k : Fin n, v k ^ 2 = 1 := by
      have h1 := congrFun (congrFun hU1 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun k _ => by dsimp only [v]; ring
    have hv_quad : ∑ k : Fin n, v k * (C.mulVec v k) = hCsym.eigenvalues i := by
      have h1 := congrFun (congrFun hdiag i) i
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [v]
      ring
    have hge := hCge v
    linarith
  -- Conjugate the Sylvester equation by `U`
  let Et : Matrix (Fin n) (Fin n) ℝ := Uᵀ * E * U
  let Rt : Matrix (Fin n) (Fin n) ℝ := Uᵀ * R * U
  have hsylv_t : Matrix.diagonal hCsym.eigenvalues * Et + Et * Matrix.diagonal hCsym.eigenvalues = Rt := by
    calc Matrix.diagonal hCsym.eigenvalues * Et + Et * Matrix.diagonal hCsym.eigenvalues
        = (Uᵀ * C * U) * (Uᵀ * E * U) + (Uᵀ * E * U) * (Uᵀ * C * U) := by rw [hdiag]
      _ = Uᵀ * C * (U * Uᵀ) * E * U + Uᵀ * E * (U * Uᵀ) * C * U := by
          simp only [Matrix.mul_assoc]
      _ = Uᵀ * (C * E + E * C) * U := by
          rw [hU2, Matrix.mul_one, Matrix.mul_one, Matrix.mul_add, Matrix.add_mul]
          simp only [Matrix.mul_assoc]
      _ = Rt := by rw [hsylv]
  have hentry : ∀ i j : Fin n,
      (hCsym.eigenvalues i + hCsym.eigenvalues j) * Et i j = Rt i j := by
    intro i j
    have h := congrFun (congrFun hsylv_t i) j
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    linarith
  rw [← realFrobNormSq_conj_orth U E hU2, ← realFrobNormSq_conj_orth U R hU2]
  change 4 * realFrobNormSq Et ≤ realFrobNormSq Rt
  unfold realFrobNormSq realFrobInner
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hlam : 2 ≤ hCsym.eigenvalues i + hCsym.eigenvalues j := by
    linarith [heig_ge1 i, heig_ge1 j]
  have hsq : 4 ≤ (hCsym.eigenvalues i + hCsym.eigenvalues j) ^ 2 := by nlinarith
  have hrew : Rt i j * Rt i j =
      (hCsym.eigenvalues i + hCsym.eigenvalues j) ^ 2 * (Et i j * Et i j) := by
    rw [← hentry i j]; ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_right hsq (mul_self_nonneg (Et i j))

/-- Exact commutator-invariant Sylvester splitting for `C² = v I - H_c` (`v1.tex:430–440`):
if `C * C = v • 1 - H_c` and `C * dC + dC * C = -dH`, then the residual
`E_c := dC - (A_c * C - C * A_c)` solves `C * E_c + E_c * C = -(dH - (A_c * H_c - H_c * A_c))`
and therefore obeys `4 * ‖E_c‖_HS² ≤ ‖dH - [A_c, H_c]‖_HS²` whenever `C ≥ I`! -/
public theorem sqrt_deriv_comm_split {n : ℕ} (v : ℝ)
    (C H_c A_c dC dH : Matrix (Fin n) (Fin n) ℝ)
    (hCsym : C.IsHermitian)
    (hCge : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n, x i * (C.mulVec x i))
    (hCsq : C * C = v • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c)
    (hdC : C * dC + dC * C = -dH) :
    let Ec := dC - (A_c * C - C * A_c)
    let RH := dH - (A_c * H_c - H_c * A_c)
    C * Ec + Ec * C = -RH ∧ 4 * realFrobNormSq Ec ≤ realFrobNormSq RH := by
  have hcomm : C * (A_c * C - C * A_c) + (A_c * C - C * A_c) * C = -(A_c * H_c - H_c * A_c) := by
    have h1 : C * (A_c * C - C * A_c) + (A_c * C - C * A_c) * C = A_c * (C * C) - (C * C) * A_c := by
      noncomm_ring
    rw [h1, hCsq]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
    abel
  have hsylv : C * (dC - (A_c * C - C * A_c)) + (dC - (A_c * C - C * A_c)) * C =
      -(dH - (A_c * H_c - H_c * A_c)) := by
    calc C * (dC - (A_c * C - C * A_c)) + (dC - (A_c * C - C * A_c)) * C
        = (C * dC + dC * C) - (C * (A_c * C - C * A_c) + (A_c * C - C * A_c) * C) := by
          noncomm_ring
      _ = -dH - -(A_c * H_c - H_c * A_c) := by rw [hdC, hcomm]
      _ = -(dH - (A_c * H_c - H_c * A_c)) := by abel
  refine ⟨hsylv, ?_⟩
  have hb := sylvester_sqrt_deriv_bound C (dC - (A_c * C - C * A_c))
    (-(dH - (A_c * H_c - H_c * A_c))) hCsym hCge hsylv
  have hneg : realFrobNormSq (-(dH - (A_c * H_c - H_c * A_c))) =
      realFrobNormSq (dH - (A_c * H_c - H_c * A_c)) := by
    unfold realFrobNormSq realFrobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.neg_apply]; ring
  rwa [hneg] at hb

/-! ### 2. One-Noise vs Two-Noise Conditional Covariance Equivalence (`[Liu, (6.4)–(6.6)]`) -/

private lemma dotProduct_mulVec_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x y : Fin n → ℝ) :
    dotProduct x (A.mulVec y) = dotProduct (Aᵀ.mulVec x) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

/-- Exact conditional covariance equivalence between `[Liu, (6.4)–(6.5)]` two-noise Gaussian
augmentation `C₂ n + n₀` (with `C₂² = v I - H_c - c₀ P_a`, `Cov(n) = I`, `Cov(n₀) = c₀ P_a`)
and `v1.tex §2.1` single-noise augmentation `C₁ n` (with `C₁² = v I - H_c`):
for EVERY test vector `F`, their conditional variance quadratic forms are IDENTICAL and equal
`v ‖F‖² - ⟨F, H_c F⟩` (using ONLY `C₁ᵀ = C₁`, `C₂ᵀ = C₂`, `C₁² = v I - H_c`, `C₂² + c₀ P_a = v I - H_c`
— NO `0 ≤ H_c` needed!). -/
public theorem one_noise_eq_two_noise_cov {n : ℕ} (v c0 : ℝ)
    (H_c P_a C1 C2 : Matrix (Fin n) (Fin n) ℝ)
    (hC1sym : C1ᵀ = C1) (hC2sym : C2ᵀ = C2)
    (hC1sq : C1 * C1 = v • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c)
    (hC2sq : C2 * C2 + c0 • P_a = v • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c)
    (F : Fin n → ℝ) :
    dotProduct (C1.mulVec F) (C1.mulVec F) =
      dotProduct (C2.mulVec F) (C2.mulVec F) + c0 * dotProduct F (P_a.mulVec F) ∧
    dotProduct (C1.mulVec F) (C1.mulVec F) =
      v * dotProduct F F - dotProduct F (H_c.mulVec F) := by
  have h1 : dotProduct (C1.mulVec F) (C1.mulVec F) = dotProduct F ((C1 * C1).mulVec F) := by
    rw [dotProduct_comm (C1.mulVec F), dotProduct_mulVec_transpose, hC1sym,
      dotProduct_comm, Matrix.mulVec_mulVec]
  have h2 : dotProduct (C2.mulVec F) (C2.mulVec F) = dotProduct F ((C2 * C2).mulVec F) := by
    rw [dotProduct_comm (C2.mulVec F), dotProduct_mulVec_transpose, hC2sym,
      dotProduct_comm, Matrix.mulVec_mulVec]
  have hRHS : dotProduct F ((v • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c).mulVec F) =
      v * dotProduct F F - dotProduct F (H_c.mulVec F) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hA : dotProduct (C1.mulVec F) (C1.mulVec F) =
      v * dotProduct F F - dotProduct F (H_c.mulVec F) := by
    rw [h1, hC1sq, hRHS]
  have hB : dotProduct (C2.mulVec F) (C2.mulVec F) + c0 * dotProduct F (P_a.mulVec F) =
      v * dotProduct F F - dotProduct F (H_c.mulVec F) := by
    rw [h2, ← hRHS, ← hC2sq, Matrix.add_mulVec, dotProduct_add,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact ⟨by linarith, hA⟩

/-- Exact total-variance identity (`[Liu, (6.3), (6.6)]`, `v1.tex (eq:totalvar)`):
if `H_Q(A, A) = L⁻² ∑_c E[H_c(A, A)] - Var(j(A))` and `Var(J(A)) = Var(j(A)) + L⁻² ∑_c E[v |A|² - H_c(A, A)]`
over `L²` cells, then `H_Q(A, A) = v |A|² - Var(J(A))`. -/
public theorem total_variance_hessian_eq {Cell : Type*} [Fintype Cell]
    (L : ℕ) (hL : Fintype.card Cell = L ^ 2) (hLpos : 0 < L)
    (v normAsq H_Q var_j var_J : ℝ)
    (EH_c : Cell → ℝ)
    (h_law_total_cov : H_Q = ((L : ℝ) ^ 2)⁻¹ * (∑ c : Cell, EH_c c) - var_j)
    (h_var_J : var_J = var_j + ((L : ℝ) ^ 2)⁻¹ * (∑ c : Cell, (v * normAsq - EH_c c))) :
    H_Q = v * normAsq - var_J := by
  have hLne : ((L : ℝ) ^ 2) ≠ 0 := by positivity
  have hcard : (∑ _c : Cell, (v * normAsq)) = ((L : ℝ) ^ 2) * (v * normAsq) := by
    rw [Finset.sum_const, Finset.card_univ, hL, nsmul_eq_mul]
    push_cast; rfl
  have hsum : (∑ c : Cell, (v * normAsq - EH_c c)) =
      ((L : ℝ) ^ 2) * (v * normAsq) - ∑ c : Cell, EH_c c := by
    rw [Finset.sum_sub_distrib, hcard]
  rw [h_var_J, hsum, mul_sub, inv_mul_cancel_left₀ hLne]
  linarith

/-! ### 3. Exact `eq:deriv` Algebraic Cancellation (`v1.tex:412–450`) -/

/-- Exact algebraic cancellation in `D_u J(F)` (`v1.tex:412–450`):
summing the ring derivative `∂_u j(F) = j(B_u F) + L⁻² ∑_c H_c(d_S u, F)` with the
ring-and-noise derivative of `L⁻¹ ∑_c ⟨F_c, C_c n_c⟩` (where `C_c² = v I - H_c`,
`∂_u C_c = [A_c, C_c] + E_c`, skew-symmetric `A_cᵀ = -A_c`, and noise velocity
`ṅ_c = A_c n_c + L⁻¹ C_c (d_S u)_c`) cancels `H_c` on anchors and `C_c A_c` in the bracket,
leaving `v L⁻² ∑_c ⟨(d_S u)_c, F_c⟩ + J(B_u F) + R_det + R_noise` identically! -/
public theorem joint_deriv_current_identity {Cell : Type*} [Fintype Cell] {n : ℕ}
    (L v : ℝ) (hL : L ≠ 0)
    (j_BuF : ℝ)
    (H_c_form : Cell → ℝ)
    (H_c C_c A_c E_c : Cell → Matrix (Fin n) (Fin n) ℝ)
    (F_c dSu_c BuF_c n_c : Cell → Fin n → ℝ)
    (hCsq : ∀ c, C_c c * C_c c = v • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c c)
    (hAskew : ∀ c, (A_c c)ᵀ = -A_c c) :
    let J_BuF := j_BuF + L⁻¹ * ∑ c : Cell, dotProduct (BuF_c c) ((C_c c).mulVec (n_c c))
    let R_det := (L ^ 2)⁻¹ * ∑ c : Cell, (H_c_form c - dotProduct (F_c c) ((H_c c).mulVec (dSu_c c)))
    let R_noise := L⁻¹ * ∑ c : Cell,
      (dotProduct (F_c c) ((E_c c).mulVec (n_c c)) +
       dotProduct (-(A_c c).mulVec (F_c c) - BuF_c c) ((C_c c).mulVec (n_c c)))
    (j_BuF + (L ^ 2)⁻¹ * ∑ c : Cell, H_c_form c) +
      L⁻¹ * ∑ c : Cell,
        (dotProduct (F_c c) (((A_c c * C_c c - C_c c * A_c c) + E_c c).mulVec (n_c c)) +
         dotProduct (F_c c) ((C_c c).mulVec ((A_c c).mulVec (n_c c) +
           L⁻¹ • (C_c c).mulVec (dSu_c c)))) =
      v * ((L ^ 2)⁻¹ * ∑ c : Cell, dotProduct (F_c c) (dSu_c c)) +
        J_BuF + R_det + R_noise := by
  intro J_BuF R_det R_noise
  have hcell : ∀ c : Cell,
      dotProduct (F_c c) (((A_c c * C_c c - C_c c * A_c c) + E_c c).mulVec (n_c c)) +
      dotProduct (F_c c) ((C_c c).mulVec ((A_c c).mulVec (n_c c) +
        L⁻¹ • (C_c c).mulVec (dSu_c c))) =
      L⁻¹ * (v * dotProduct (F_c c) (dSu_c c) - dotProduct (F_c c) ((H_c c).mulVec (dSu_c c))) +
      dotProduct (BuF_c c) ((C_c c).mulVec (n_c c)) +
      (dotProduct (F_c c) ((E_c c).mulVec (n_c c)) +
       dotProduct (-(A_c c).mulVec (F_c c) - BuF_c c) ((C_c c).mulVec (n_c c))) := by
    intro c
    have hrot_cancel :
        dotProduct (F_c c) (((A_c c * C_c c - C_c c * A_c c)).mulVec (n_c c)) +
        dotProduct (F_c c) ((C_c c).mulVec ((A_c c).mulVec (n_c c))) =
        dotProduct (-(A_c c).mulVec (F_c c)) ((C_c c).mulVec (n_c c)) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : dotProduct (F_c c) ((A_c c).mulVec ((C_c c).mulVec (n_c c))) =
          dotProduct (-(A_c c).mulVec (F_c c)) ((C_c c).mulVec (n_c c)) := by
        rw [dotProduct_mulVec_transpose, hAskew c, Matrix.neg_mulVec]
      linarith
    have hsq_term :
        dotProduct (F_c c) ((C_c c).mulVec (L⁻¹ • (C_c c).mulVec (dSu_c c))) =
        L⁻¹ * (v * dotProduct (F_c c) (dSu_c c) - dotProduct (F_c c) ((H_c c).mulVec (dSu_c c))) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, Matrix.mulVec_mulVec, hCsq c,
        Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hsplit_BuF :
        dotProduct (BuF_c c) ((C_c c).mulVec (n_c c)) +
        dotProduct (-(A_c c).mulVec (F_c c) - BuF_c c) ((C_c c).mulVec (n_c c)) =
        dotProduct (-(A_c c).mulVec (F_c c)) ((C_c c).mulVec (n_c c)) := by
      rw [sub_dotProduct]; ring
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.mulVec_add, dotProduct_add]
    linarith
  simp_rw [hcell, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  dsimp only [J_BuF, R_det, R_noise]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hL2 : L⁻¹ * L⁻¹ = (L ^ 2)⁻¹ := by field_simp [hL]
  linear_combination
    (v * (∑ c : Cell, dotProduct (F_c c) (dSu_c c)) -
      ∑ c : Cell, dotProduct (F_c c) ((H_c c).mulVec (dSu_c c))) * hL2

/-! ### 4. Concrete Variance-Gain Bound with Explicit `0 ≤ v Λ - ε` Positivity Check -/

/-- Exact Cauchy–Schwarz Hessian reduction (Section 2.3, with explicit `0 ≤ v Λ - ε` hypothesis):
on any probability space `(Ω, P)` where `H_Q = v - Var_P(J)`, `S₀` has mean zero,
`v Λ - ε ≤ E[S₀ J]` with `0 ≤ v Λ - ε`, and `E[S₀²] ≤ 2 v² Λ + Cvar (v T² + v²)`, we obtain
`H_Q ≤ v - (v Λ - ε)² / (2 v² Λ + Cvar (v T² + v²))`. -/
public theorem hessian_from_ordered_score_moments
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S0 J : Ω → ℝ)
    (hS0_L2 : MemLp S0 2 P) (hJ_L2 : MemLp J 2 P)
    (hS0_zero : ∫ ω, S0 ω ∂P = 0)
    (H_Q v Λ T eps Cvar : ℝ)
    (hv : 0 < v) (hΛ : 0 < Λ) (hCvar : 1 ≤ Cvar)
    (hnum_nn : 0 ≤ v * Λ - eps)
    (htotal : H_Q = v - ∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P)
    (hcov : v * Λ - eps ≤ ∫ ω, S0 ω * J ω ∂P)
    (hvar : ∫ ω, S0 ω ^ 2 ∂P ≤ 2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) :
    H_Q ≤ v - (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) := by
  have hcs := prob_zero_mean_cauchy_schwarz P S0 J hS0_L2 hJ_L2 hS0_zero
  have hden_pos : 0 < 2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2) := by
    have h1 : 0 < 2 * v ^ 2 * Λ := by positivity
    have h2 : 0 ≤ Cvar * (v * T ^ 2 + v ^ 2) := by positivity
    linarith
  have hnum_sq : (v * Λ - eps) ^ 2 ≤ (∫ ω, S0 ω * J ω ∂P) ^ 2 :=
    pow_le_pow_left₀ hnum_nn hcov 2
  have hvarJ_nn : 0 ≤ ∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have hprod_le :
      (∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P) * (∫ ω, S0 ω ^ 2 ∂P) ≤
      (∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P) * (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) :=
    mul_le_mul_of_nonneg_left hvar hvarJ_nn
  have hkey : (v * Λ - eps) ^ 2 ≤
      (∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P) * (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) :=
    le_trans hnum_sq (le_trans hcs hprod_le)
  have hdiv : (v * Λ - eps) ^ 2 / (2 * v ^ 2 * Λ + Cvar * (v * T ^ 2 + v ^ 2)) ≤
      ∫ ω, (J ω - ∫ ω', J ω' ∂P) ^ 2 ∂P :=
    (div_le_iff₀ hden_pos).mpr hkey
  linarith

end PCMMassGap
