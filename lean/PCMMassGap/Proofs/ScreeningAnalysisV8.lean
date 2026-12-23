-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import PCMMassGap.Proofs.OrderedScoreDerivations
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.AnnulusShellBounds

/-!
# Section 2.1–2.3 Concrete Matrix Square Root, Higher Sylvester Bounds, Riesz Duality, & Moment Assembly

Proves directly in Lean the remaining concrete analytical/algebraic deductions needed to
instantiate `ScreeningExternalInputs M` from `[Liu, §§4–7]` without circularity:
1. **`exists_symm_sqrt_ge_one`**: From ONLY the upper bound `H_c ≤ h I` (NO false `0 ≤ H_c`!)
   and `v = h + 1`, explicitly constructs the symmetric matrix `C_c = (v I - H_c)^{1/2}` via
   `IsHermitian.eigenvectorUnitary` + `Real.sqrt`, proving `C_cᵀ = C_c`, `C_c * C_c = v • 1 - H_c`,
   and `C_c ≥ I` (`∀ x, ∑ i, (x i)² ≤ ⟨x, C_c x⟩`).
2. **`realFrobNormSq_mul_le` & `sylvester_sqrt_second_deriv_bound`**: Submultiplicativity of
   the real Frobenius norm and 2nd-order Sylvester bound for `C * E₂ + E₂ * C = -H₂ - (E₁ₐ E₁_b + E₁_b E₁ₐ)`.
3. **`riesz_sum_sq_le`**: Exact finite-dimensional Riesz duality (`(∀ d, ∑ dᵢ² ≤ 1 → |∑ dᵢ rᵢ| ≤ M) → ∑ rᵢ² ≤ M²`)
   used for the deterministic part of `eq:res2` (`v1.tex:520–535`).
4. **`indep_cell_gaussian_L2`**: Exact `L²` identity for a linear combination of independent
   centered unit-covariance cell Gaussian vectors (`E[(L⁻¹ ∑_c ⟨a_c, n_c⟩)²] = L⁻² ∑_c ‖a_c‖²`),
   yielding the `L⁻¹` noise gain in `eq:res1`–`eq:res2` (`v1.tex:515–537`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory

/-! ### 1. Explicit Symmetric Square Root `C_c = (v I - H_c)^{1/2} ≥ I` from `H_c ≤ h I` ONLY -/

/-- Explicit construction of the symmetric square root `C_c = (v I - H_c)^{1/2} ≥ I` using
ONLY the upper bound `H_c ≤ h I` and `v = h + 1` (NO `0 ≤ H_c` assumed!). -/
public theorem exists_symm_sqrt_ge_one {n : ℕ} (h : ℝ)
    (H_c : Matrix (Fin n) (Fin n) ℝ)
    (hHsym : H_c.IsHermitian)
    (hHle : ∀ x : Fin n → ℝ, dotProduct x (H_c.mulVec x) ≤ h * dotProduct x x) :
    ∃ C_c : Matrix (Fin n) (Fin n) ℝ,
      C_c.IsHermitian ∧
      C_c * C_c = (h + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c ∧
      (∀ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n, x i * (C_c.mulVec x i)) := by
  let M : Matrix (Fin n) (Fin n) ℝ := (h + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - H_c
  have hMsym : M.IsHermitian := by
    dsimp only [M]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hHsym.eq]
    simp
  let U : Matrix (Fin n) (Fin n) ℝ := (hMsym.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU_mem := hMsym.eigenvectorUnitary.2
  have hU1 : Uᵀ * U = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hU2 : U * Uᵀ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hMeq : M = U * Matrix.diagonal hMsym.eigenvalues * Uᵀ := by
    have hspec := hMsym.spectral_theorem
    have h1 : M = U * Matrix.diagonal (RCLike.ofReal ∘ hMsym.eigenvalues) * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hspec
    simpa [Function.comp] using h1
  have hMdiag : Uᵀ * M * U = Matrix.diagonal hMsym.eigenvalues := by
    calc Uᵀ * M * U
        = Uᵀ * (U * Matrix.diagonal hMsym.eigenvalues * Uᵀ) * U :=
          congrArg (fun A => Uᵀ * A * U) hMeq
      _ = (Uᵀ * U) * Matrix.diagonal hMsym.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal hMsym.eigenvalues := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  -- Every eigenvalue of `M = (h + 1) I - H_c` is `≥ 1`
  have heig_ge1 : ∀ i : Fin n, 1 ≤ hMsym.eigenvalues i := by
    intro i
    let x : Fin n → ℝ := fun k => U k i
    have hx_norm : dotProduct x x = 1 := by
      have h1 := congrFun (congrFun hU1 i) i
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
      simpa [dotProduct, x] using h1
    have hx_M : dotProduct x (M.mulVec x) = hMsym.eigenvalues i := by
      have h1 := congrFun (congrFun hMdiag i) i
      simp only [Matrix.diagonal_apply_eq] at h1
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      dsimp only [x]; ring
    have hx_M_exp : dotProduct x (M.mulVec x) = (h + 1) * dotProduct x x - dotProduct x (H_c.mulVec x) := by
      dsimp only [M]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hle := hHle x
    linarith
  let lamSqrt : Fin n → ℝ := fun i => Real.sqrt (hMsym.eigenvalues i)
  let C_c : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal lamSqrt * Uᵀ
  refine ⟨C_c, ?_, ?_, ?_⟩
  · -- Symmetry of `C_c`
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [C_c]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  · -- `C_c * C_c = M`
    dsimp only [C_c]
    have hdiag_sq : Matrix.diagonal lamSqrt * Matrix.diagonal lamSqrt =
        Matrix.diagonal hMsym.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      dsimp only [lamSqrt]
      exact Real.mul_self_sqrt (by linarith [heig_ge1 i])
    calc (U * Matrix.diagonal lamSqrt * Uᵀ) * (U * Matrix.diagonal lamSqrt * Uᵀ)
        = U * Matrix.diagonal lamSqrt * (Uᵀ * U) * Matrix.diagonal lamSqrt * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lamSqrt * Matrix.diagonal lamSqrt) * Uᵀ := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal hMsym.eigenvalues * Uᵀ := by rw [hdiag_sq]
      _ = M := hMeq.symm
  · -- `C_c ≥ I`
    intro x
    let y : Fin n → ℝ := Uᵀ.mulVec x
    have hy_norm : ∑ i : Fin n, y i ^ 2 = ∑ i : Fin n, x i ^ 2 := by
      have h1 : dotProduct y y = dotProduct x ((U * Uᵀ).mulVec x) := by
        dsimp only [y]
        have htr : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
            dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
          intro A a b
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
        rw [htr Uᵀ (Uᵀ.mulVec x) x, Matrix.transpose_transpose, Matrix.mulVec_mulVec, dotProduct_comm]
      rw [hU2, Matrix.one_mulVec] at h1
      simpa [dotProduct, sq] using h1
    have hx_quad : (∑ i : Fin n, x i * (C_c.mulVec x i)) = ∑ i : Fin n, lamSqrt i * y i ^ 2 := by
      have htr : ∀ (A : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
          dotProduct a (A.mulVec b) = dotProduct (Aᵀ.mulVec a) b := by
        intro A a b
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have h1 : dotProduct x (C_c.mulVec x) = dotProduct y ((Matrix.diagonal lamSqrt).mulVec y) := by
        dsimp only [C_c, y]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, htr U x, ← Matrix.mulVec_mulVec]
      have h2 : dotProduct y ((Matrix.diagonal lamSqrt).mulVec y) =
          ∑ i : Fin n, lamSqrt i * y i ^ 2 := by
        simp only [dotProduct, Matrix.mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
      simpa [dotProduct] using h1.trans h2
    rw [hx_quad, ← hy_norm]
    refine Finset.sum_le_sum fun i _ => ?_
    have hlam : 1 ≤ lamSqrt i := by
      dsimp only [lamSqrt]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (hMsym.eigenvalues i) := Real.sqrt_le_sqrt (heig_ge1 i)
    nlinarith [sq_nonneg (y i)]

/-! ### 2. Frobenius Submultiplicativity & Higher Sylvester Square-Root Derivative Bounds -/

/-- Submultiplicativity of the real squared Frobenius norm:
`‖A * B‖_HS² ≤ ‖A‖_HS² * ‖B‖_HS²`. -/
public lemma realFrobNormSq_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    realFrobNormSq (A * B) ≤ realFrobNormSq A * realFrobNormSq B := by
  unfold realFrobNormSq realFrobInner
  have hentry : ∀ i j : Fin n,
      ((A * B) i j) ^ 2 ≤ (∑ k : Fin n, (A i k) ^ 2) * (∑ k : Fin n, (B k j) ^ 2) := by
    intro i j
    rw [Matrix.mul_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
  calc (∑ i : Fin n, ∑ j : Fin n, (A * B) i j * (A * B) i j)
      = ∑ i : Fin n, ∑ j : Fin n, ((A * B) i j) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq _).symm
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
          (∑ k : Fin n, (A i k) ^ 2) * (∑ k : Fin n, (B k j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin n, ∑ k : Fin n, (A i k) ^ 2) *
        (∑ j : Fin n, ∑ k : Fin n, (B k j) ^ 2) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ i : Fin n, ∑ k : Fin n, A i k * A i k) *
        (∑ k : Fin n, ∑ j : Fin n, B k j * B k j) := by
        congr 1
        · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => sq _
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => sq _

/-- Triangle inequality for real Frobenius norm `√(realFrobNormSq (A + B)) ≤ √(‖A‖²) + √(‖B‖²)`. -/
public lemma realFrobNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt (realFrobNormSq (A + B)) ≤
      Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B) := by
  have hnnA := realFrobNormSq_nonneg A
  have hnnB := realFrobNormSq_nonneg B
  have hcs : |realFrobInner A B| ≤ Real.sqrt (realFrobNormSq A) * Real.sqrt (realFrobNormSq B) := by
    have hsq : (realFrobInner A B) ^ 2 ≤ realFrobNormSq A * realFrobNormSq B := by
      unfold realFrobNormSq realFrobInner
      have hflat : (∑ i : Fin n, ∑ j : Fin n, A i j * B i j) =
          ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n => A p.1 p.2 * B p.1 p.2)).symm
      have hflatA : (∑ i : Fin n, ∑ j : Fin n, A i j * A i j) =
          ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => A p.1 p.2 * A p.1 p.2)]
        exact Finset.sum_congr rfl fun p _ => (sq (A p.1 p.2)).symm
      have hflatB : (∑ i : Fin n, ∑ j : Fin n, B i j * B i j) =
          ∑ p : Fin n × Fin n, (B p.1 p.2) ^ 2 := by
        rw [← Fintype.sum_prod_type (fun p : Fin n × Fin n => B p.1 p.2 * B p.1 p.2)]
        exact Finset.sum_congr rfl fun p _ => (sq (B p.1 p.2)).symm
      rw [hflat, hflatA, hflatB]
      exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
        (fun p : Fin n × Fin n => A p.1 p.2) (fun p : Fin n × Fin n => B p.1 p.2)
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hnnA] at h1
  have hexp : realFrobNormSq (A + B) =
      realFrobNormSq A + 2 * realFrobInner A B + realFrobNormSq B := by
    unfold realFrobNormSq realFrobInner
    simp only [Matrix.add_apply]
    have hpt : ∀ i j : Fin n,
        (A i j + B i j) * (A i j + B i j) = A i j * A i j + 2 * (A i j * B i j) + B i j * B i j :=
      fun i j => by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : realFrobNormSq (A + B) ≤
      (Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B)) ^ 2 := by
    have hsqA : Real.sqrt (realFrobNormSq A) ^ 2 = realFrobNormSq A := Real.sq_sqrt hnnA
    have hsqB : Real.sqrt (realFrobNormSq B) ^ 2 = realFrobNormSq B := Real.sq_sqrt hnnB
    have hinner := (abs_le.mp hcs).2
    nlinarith
  calc Real.sqrt (realFrobNormSq (A + B))
      ≤ Real.sqrt ((Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B)) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (realFrobNormSq A) + Real.sqrt (realFrobNormSq B) :=
        Real.sqrt_sq (by positivity)

/-- 2nd-order Sylvester square-root derivative bound (`v1.tex:472–477`):
if `C ≥ I` is symmetric and `C * E₂ + E₂ * C = -(H₂ + E₁ₐ * E₁_b + E₁_b * E₁ₐ)`, then
`‖E₂‖_HS ≤ (1 / 2) * (‖H₂‖_HS + 2 * ‖E₁ₐ‖_HS * ‖E₁_b‖_HS)`. -/
public theorem sylvester_sqrt_second_deriv_bound {n : ℕ}
    (C E2 H2 E1a E1b : Matrix (Fin n) (Fin n) ℝ)
    (hCsym : C.IsHermitian)
    (hCge : ∀ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) ≤ ∑ i : Fin n, x i * (C.mulVec x i))
    (hsylv : C * E2 + E2 * C = -(H2 + E1a * E1b + E1b * E1a)) :
    Real.sqrt (realFrobNormSq E2) ≤
      (1 / 2 : ℝ) * (Real.sqrt (realFrobNormSq H2) +
        2 * Real.sqrt (realFrobNormSq E1a) * Real.sqrt (realFrobNormSq E1b)) := by
  have hb := sylvester_sqrt_deriv_bound C E2 (-(H2 + E1a * E1b + E1b * E1a)) hCsym hCge hsylv
  have hneg : realFrobNormSq (-(H2 + E1a * E1b + E1b * E1a)) =
      realFrobNormSq (H2 + E1a * E1b + E1b * E1a) := by
    unfold realFrobNormSq realFrobInner
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [Matrix.neg_apply]; ring
  rw [hneg] at hb
  have hsqrt : 2 * Real.sqrt (realFrobNormSq E2) ≤ Real.sqrt (realFrobNormSq (H2 + E1a * E1b + E1b * E1a)) := by
    have h1 := Real.sqrt_le_sqrt hb
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
    exact h1
  have htri1 := realFrobNorm_add_le (H2 + E1a * E1b) (E1b * E1a)
  have htri2 := realFrobNorm_add_le H2 (E1a * E1b)
  have hmul1 : Real.sqrt (realFrobNormSq (E1a * E1b)) ≤
      Real.sqrt (realFrobNormSq E1a) * Real.sqrt (realFrobNormSq E1b) := by
    rw [← Real.sqrt_mul (realFrobNormSq_nonneg E1a)]
    exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le E1a E1b)
  have hmul2 : Real.sqrt (realFrobNormSq (E1b * E1a)) ≤
      Real.sqrt (realFrobNormSq E1a) * Real.sqrt (realFrobNormSq E1b) := by
    rw [mul_comm (Real.sqrt (realFrobNormSq E1a)), ← Real.sqrt_mul (realFrobNormSq_nonneg E1b)]
    exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le E1b E1a)
  linarith

/-! ### 3. Finite-Dimensional Riesz Duality (`eq:res2` deterministic part, `v1.tex:520–535`) -/

/-- Exact finite-dimensional Riesz duality: if `|∑_i d_i r_i| ≤ M` for every `d : ι → ℝ` with
`∑_i d_i² ≤ 1` (and `0 ≤ M`), then `∑_i r_i² ≤ M²`. -/
public theorem riesz_sum_sq_le {ι : Type*} [Fintype ι] (r : ι → ℝ) (M : ℝ)
    (hbound : ∀ d : ι → ℝ, (∑ i : ι, d i ^ 2) ≤ 1 → |∑ i : ι, d i * r i| ≤ M) :
    (∑ i : ι, r i ^ 2) ≤ M ^ 2 := by
  set S := ∑ i : ι, r i ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg (r i)
  by_cases hS0 : S = 0
  · rw [hS0]; positivity
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    let d : ι → ℝ := fun i => r i / Real.sqrt S
    have hd_unit : ∑ i : ι, d i ^ 2 ≤ 1 := by
      have heq : ∑ i : ι, d i ^ 2 = S / S := by
        dsimp only [d]
        simp_rw [div_pow, Real.sq_sqrt hS_nn, ← Finset.sum_div]
        rfl
      rw [heq, div_self hS_pos.ne']
    have hval : ∑ i : ι, d i * r i = Real.sqrt S := by
      dsimp only [d]
      have h1 : ∑ i : ι, (r i / Real.sqrt S) * r i = S / Real.sqrt S := by
        simp_rw [div_mul_eq_mul_div, ← sq, ← Finset.sum_div]
        rfl
      rw [h1, Real.div_sqrt]
    have hle := hbound d hd_unit
    rw [hval, abs_of_pos hsqrt_pos] at hle
    have hsq := pow_le_pow_left₀ hsqrt_pos.le hle 2
    rwa [Real.sq_sqrt hS_nn] at hsq

/-! ### 4. Independent-Cell Gaussian Conditional `L²` Identity (`v1.tex:515–537`) -/

/-- Exact `L²` norm identity for a linear functional `L⁻¹ ∑_c ⟨a_c, n_c⟩` of independent
zero-mean unit-covariance cell Gaussian vectors `n_c`:
`E[(L⁻¹ ∑_c ∑_α a_c α * n_c α)²] = (L²)⁻¹ ∑_c ∑_α (a_c α)²`. -/
public theorem indep_cell_gaussian_L2
    {Ω_gauss Cell : Type*} [MeasurableSpace Ω_gauss] [Fintype Cell] [DecidableEq Cell]
    (P_gauss : Measure Ω_gauss) {d : ℕ}
    (n : Cell → Fin d → Ω_gauss → ℝ)
    (hint : ∀ c1 c2 α1 α2, Integrable (fun ω => n c1 α1 ω * n c2 α2 ω) P_gauss)
    (horth : ∀ c1 c2 α1 α2,
      (∫ ω, n c1 α1 ω * n c2 α2 ω ∂P_gauss) = if c1 = c2 ∧ α1 = α2 then 1 else 0)
    (L : ℝ) (a : Cell → Fin d → ℝ) :
    (∫ ω, (L⁻¹ * ∑ c : Cell, ∑ α : Fin d, a c α * n c α ω) ^ 2 ∂P_gauss) =
      (L ^ 2)⁻¹ * ∑ c : Cell, ∑ α : Fin d, (a c α) ^ 2 := by
  have hexp : (fun ω => (L⁻¹ * ∑ c : Cell, ∑ α : Fin d, a c α * n c α ω) ^ 2) =
      fun ω => (L ^ 2)⁻¹ * ∑ c1 : Cell, ∑ c2 : Cell, ∑ α1 : Fin d, ∑ α2 : Fin d,
        (a c1 α1 * a c2 α2) * (n c1 α1 ω * n c2 α2 ω) := by
    ext ω
    rw [mul_pow, inv_pow, sq (∑ c : Cell, ∑ α : Fin d, a c α * n c α ω), Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun α1 _ => Finset.sum_congr rfl fun α2 _ => by ring
  rw [hexp, integral_const_mul]
  congr 1
  have hint_term : ∀ c1 c2 α1 α2,
      Integrable (fun ω => (a c1 α1 * a c2 α2) * (n c1 α1 ω * n c2 α2 ω)) P_gauss :=
    fun c1 c2 α1 α2 => (hint c1 c2 α1 α2).const_mul _
  rw [integral_finsetSum Finset.univ (fun c1 _ =>
    integrable_finsetSum Finset.univ (fun c2 _ =>
      integrable_finsetSum Finset.univ (fun α1 _ =>
        integrable_finsetSum Finset.univ (fun α2 _ => hint_term c1 c2 α1 α2))))]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [integral_finsetSum Finset.univ (fun c2 _ =>
    integrable_finsetSum Finset.univ (fun α1 _ =>
      integrable_finsetSum Finset.univ (fun α2 _ => hint_term c1 c2 α1 α2)))]
  have hc2 : ∀ c2 : Cell,
      (∫ ω, ∑ α1 : Fin d, ∑ α2 : Fin d,
        (a c1 α1 * a c2 α2) * (n c1 α1 ω * n c2 α2 ω) ∂P_gauss) =
      if c1 = c2 then ∑ α : Fin d, (a c1 α) ^ 2 else 0 := by
    intro c2
    rw [integral_finsetSum Finset.univ (fun α1 _ =>
      integrable_finsetSum Finset.univ (fun α2 _ => hint_term c1 c2 α1 α2))]
    have hα1 : ∀ α1 : Fin d,
        (∫ ω, ∑ α2 : Fin d, (a c1 α1 * a c2 α2) * (n c1 α1 ω * n c2 α2 ω) ∂P_gauss) =
        if c1 = c2 then (a c1 α1) ^ 2 else 0 := by
      intro α1
      rw [integral_finsetSum Finset.univ (fun α2 _ => hint_term c1 c2 α1 α2)]
      have hα2 : ∀ α2 : Fin d,
          (∫ ω, (a c1 α1 * a c2 α2) * (n c1 α1 ω * n c2 α2 ω) ∂P_gauss) =
          if c1 = c2 ∧ α1 = α2 then (a c1 α1) ^ 2 else 0 := by
        intro α2
        rw [integral_const_mul, horth c1 c2 α1 α2]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩; ring
        · ring
      simp_rw [hα2]
      by_cases hc : c1 = c2
      · simp [hc]
      · simp [hc]
    simp_rw [hα1]
    by_cases hc : c1 = c2
    · simp [hc]
    · simp [hc]
  simp_rw [hc2]
  simp

end PCMMassGap
