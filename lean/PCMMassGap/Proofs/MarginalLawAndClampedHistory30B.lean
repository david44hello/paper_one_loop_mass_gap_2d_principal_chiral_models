-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.ProtectedGaussianIBP30B
public import PCMMassGap.Proofs.LocalMarginalAndCovScore30B
public import PCMMassGap.Proofs.TorusPolymerClusterCover30B
public import PCMMassGap.Proofs.BlockDensityRenewal30B
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Gaussian Marginal Identification, Protected-Chart Log-Density Derivative, Actual Two-Stage Weighted-Set Cover Renewal & Clamped-History Full-Band Extension

Pure-Lean formalization (standard axioms `propext`, `Classical.choice`, `Quot.sound`) closing four
analytical interfaces needed for Section 3 (`[SharpO4 §5.2–5.8]`):

1. **Exact Gaussian Marginal Identification & Block-Diagonal Factorization (`centeredGaussProb_marginal_eq`,
   `centeredGaussProb_block_diag_marginal_prod`):**
   - For ANY symmetric positive-definite precision `Q : Matrix (Fin N) (Fin N) ℝ` with inverse
     `Cov = Q⁻¹` and ANY read subset `I : Finset (Fin N)` (`eI : I ≃ Fin k`), proves via
     `Measure.ext_of_charFunDual` that the coordinate projection of `centeredGaussProb Q` onto `I`
     equals `centeredGaussProb Cov_I⁻¹` (where `Cov_I` is the principal submatrix of `Cov` on `I`).
   - Whenever `Cov` vanishes between two read sets `I₁, I₂`, proves exact product factorization of
     the joint marginal via `charFunDual_eq_prod_iff`.
2. **Protected-Chart Log-Density Derivative (`[SharpO4 (5.28)]`) & Quadratic-Score `L⁴` Bound
   (`protected_chart_log_density_deriv`, `gaussian_quad_score_L4_bound`):**
   - Computes the exact derivative of the transformed Gaussian-plus-Haar-chart log-density at fixed
     physical coordinates `(q_P, z_free)` without differentiating hard measurable factors.
   - Proves the correlation-free convexity `L⁴` bound for quadratic Gaussian scores
     `|score ω| ≤ K * (1 + ∑ i, X_i²)` using only one-coordinate Gaussian moments (`E[Z^8] = 105 σ^8`).
3. **Actual Two-Stage Weighted-Set Cover Renewal & Cover Volume Cap
   (`two_stage_weighted_cover_renewal_sets`, `cover_upper_of_site_hit_sum`):**
   - Applies `connected_subset_weight_sum_le` twice on actual finite weighted polymer sets (Stage 1
     at `B + 2` with compulsory multiplier `Y = exp(p_j^{3/10})` on seeded primitives, and Stage 2
     at `B` on the tagged union `Seeded ⊕ Corr` after singleton-root removal at `B + 1`), yielding
     the renewed site-hit bound `≤ exp(-p_j^{3/10}) ≤ exp(-p_{j-1}^{1/4})`.
   - Proves `∑_{F compatible} ∏_{γ ∈ F} |w γ| ≤ exp(w_max * m²)` directly from nonempty supports
     and the site-hit bound `∀ x, ∑_{γ : x ∈ supp γ} |w γ| ≤ w_max`.
4. **Clamped-History Full-Band Extension, `h = 0` Derivative Bound & Period Transfer
   (`slow_variation_step_invariant`, `clamped_interval_inverse_extension`,
   `h0_cover_deriv_exp_bound`, `isAdmittedPeriodAt_step_transfer`):**
   - Formalizes the equal-history slow-variation invariant `u ≤ r |λ|`, two-sided Lipschitz
     monotonicity `(1 - θ) (b₂ - b₁) ≤ F(b₂) - F(b₁) ≤ (1 + θ) (b₂ - b₁)`, nonexpansive clamped
     interval inverse `F_clampedInv` covering all `y ∈ ℝ` while exactly reproducing every actual
     output `y = F(b)`, the uniform `h = 0` bound `D exp(-b D) ≤ (4 / (e T)) exp(-T D / 4)`, and
     the admitted-period transfer `IsAdmittedPeriodAt C_adm S m → IsAdmittedPeriodAt C_adm (S + γ) (m * L)`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal NNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Gaussian Marginal Identification & Block-Diagonal Factorization -/

/-- Exact principal submatrix `Cov_I` of `Cov : Matrix (Fin N) (Fin N) ℝ` indexed by `eI : I ≃ Fin k`. -/
def submatrixByEquiv {N k : ℕ} (Cov : Matrix (Fin N) (Fin N) ℝ)
    (I : Finset (Fin N)) (eI : I ≃ Fin k) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => Cov (eI.symm i).1 (eI.symm j).1

/-- Zero-extension of `w : Fin k → ℝ` to `Fin N → ℝ` along `eI : I ≃ Fin k`. -/
def zeroExtendByEquiv {N k : ℕ} (I : Finset (Fin N)) (eI : I ≃ Fin k)
    (w : Fin k → ℝ) : Fin N → ℝ :=
  fun x => if hx : x ∈ I then w (eI ⟨x, hx⟩) else 0

private lemma sum_zeroExtend_mul {N k : ℕ} (I : Finset (Fin N)) (eI : I ≃ Fin k)
    (w : Fin k → ℝ) (z : Fin N → ℝ) :
    ∑ x : Fin N, zeroExtendByEquiv I eI w x * z x = ∑ i : Fin k, w i * z (eI.symm i).1 := by
  unfold zeroExtendByEquiv
  have h2 : (∑ x ∈ I, if hx : x ∈ I then w (eI ⟨x, hx⟩) * z x else 0) =
      ∑ x : I, w (eI x) * z x.1 := by
    rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  have h0 : (∑ x : Fin N, (if hx : x ∈ I then w (eI ⟨x, hx⟩) else 0) * z x) =
      ∑ x : Fin N, if hx : x ∈ I then w (eI ⟨x, hx⟩) * z x else 0 :=
    Finset.sum_congr rfl fun x _ => by by_cases hx : x ∈ I <;> simp [hx]
  rw [h0]
  have h3 : (∑ x : Fin N, if hx : x ∈ I then w (eI ⟨x, hx⟩) * z x else 0) =
      ∑ x ∈ I, if hx : x ∈ I then w (eI ⟨x, hx⟩) * z x else 0 :=
    (Finset.sum_subset (Finset.subset_univ I) (fun x _ hx => by simp [hx])).symm
  rw [h3, h2]
  exact Fintype.sum_equiv eI (fun x : I => w (eI x) * z x.1) (fun i => w i * z (eI.symm i).1)
    (fun x => by simp)

private lemma dotProduct_zeroExtend_cross {N k₁ k₂ : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I₁ : Finset (Fin N)) (e₁ : I₁ ≃ Fin k₁)
    (I₂ : Finset (Fin N)) (e₂ : I₂ ≃ Fin k₂)
    (u : Fin k₁ → ℝ) (v : Fin k₂ → ℝ) :
    dotProduct (zeroExtendByEquiv I₁ e₁ u) (A *ᵥ zeroExtendByEquiv I₂ e₂ v) =
      ∑ i : Fin k₁, ∑ j : Fin k₂, u i * A (e₁.symm i).1 (e₂.symm j).1 * v j := by
  unfold dotProduct Matrix.mulVec dotProduct
  rw [sum_zeroExtend_mul I₁ e₁ u (fun x => ∑ y : Fin N, A x y * zeroExtendByEquiv I₂ e₂ v y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : (∑ y : Fin N, A (e₁.symm i).1 y * zeroExtendByEquiv I₂ e₂ v y) =
      ∑ j : Fin k₂, v j * A (e₁.symm i).1 (e₂.symm j).1 := by
    have hcomm : (∑ y : Fin N, A (e₁.symm i).1 y * zeroExtendByEquiv I₂ e₂ v y) =
        ∑ y : Fin N, zeroExtendByEquiv I₂ e₂ v y * A (e₁.symm i).1 y :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [hcomm, sum_zeroExtend_mul I₂ e₂ v (fun y => A (e₁.symm i).1 y)]
  rw [hinner, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma dotProduct_zeroExtend {N k : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (I : Finset (Fin N)) (eI : I ≃ Fin k) (u v : Fin k → ℝ) :
    dotProduct (zeroExtendByEquiv I eI u) (A *ᵥ zeroExtendByEquiv I eI v) =
      dotProduct u (submatrixByEquiv A I eI *ᵥ v) := by
  rw [dotProduct_zeroExtend_cross A I eI I eI u v]
  unfold dotProduct Matrix.mulVec dotProduct submatrixByEquiv
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma sum_sq_zeroExtend {N k : ℕ} (I : Finset (Fin N)) (eI : I ≃ Fin k)
    (w : Fin k → ℝ) :
    ∑ x : Fin N, (zeroExtendByEquiv I eI w x) ^ 2 = ∑ i : Fin k, (w i) ^ 2 := by
  have h1 := dotProduct_zeroExtend (1 : Matrix (Fin N) (Fin N) ℝ) I eI w w
  have hsub : submatrixByEquiv (1 : Matrix (Fin N) (Fin N) ℝ) I eI = 1 := by
    ext i j
    unfold submatrixByEquiv
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (eI.symm i).1 ≠ (eI.symm j).1 := fun h => hij (eI.symm.injective (Subtype.ext h))
      simp [hij, hne]
  rw [hsub, Matrix.one_mulVec, Matrix.one_mulVec] at h1
  simpa [dotProduct, sq] using h1

private lemma symm_pd_bounds_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) {a_min a_max : ℝ} (ha_min : 0 < a_min)
    (hlo : ∀ v : Fin n → ℝ, a_min * (∑ i : Fin n, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hhi : ∀ v : Fin n → ℝ, dotProduct v (A *ᵥ v) ≤ a_max * (∑ i : Fin n, v i ^ 2)) :
    A⁻¹.IsHermitian ∧ A⁻¹ * A = 1 ∧ A * A⁻¹ = 1 ∧
    (∀ v : Fin n → ℝ, a_max⁻¹ * (∑ i : Fin n, v i ^ 2) ≤ dotProduct v (A⁻¹ *ᵥ v) ∧
      dotProduct v (A⁻¹ *ᵥ v) ≤ a_min⁻¹ * (∑ i : Fin n, v i ^ 2)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let lam : Fin n → ℝ := hA.eigenvalues
  have hstarU : star U = Uᵀ := rfl
  have hspec : A = U * Matrix.diagonal lam * Uᵀ := by
    rw [← hstarU]
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Function.comp_def] using hA.spectral_theorem
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, hstarU] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUT_mul : Uᵀ * U = 1 := by
    simpa [U, hstarU] using Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have heig : ∀ i : Fin n, a_min ≤ lam i ∧ lam i ≤ a_max := by
    intro i
    let u : Fin n → ℝ := hA.eigenvectorBasis i
    have hu_norm : ∑ x : Fin n, u x ^ 2 = 1 := by
      have h1 := hA.eigenvectorBasis.orthonormal.1 i
      rw [EuclideanSpace.norm_eq] at h1
      have hsq : Real.sqrt (∑ x : Fin n, ‖u x‖ ^ 2) ^ 2 = 1 ^ 2 := congrArg (· ^ 2) h1
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    have heq : lam i = dotProduct u (A *ᵥ u) := by
      simpa [lam, RCLike.re_to_real, star_trivial] using hA.eigenvalues_eq i
    have h1 := hlo u; have h2 := hhi u
    rw [hu_norm, mul_one] at h1 h2
    exact ⟨by linarith only [h1, heq], by linarith only [h2, heq]⟩
  have hlam_pos : ∀ i : Fin n, 0 < lam i := fun i => lt_of_lt_of_le ha_min (heig i).1
  let B : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ
  have hBA : B * A = 1 := by
    dsimp only [B]; rw [hspec]
    calc U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ * (U * Matrix.diagonal lam * Uᵀ)
        = U * (Matrix.diagonal (fun i => (lam i)⁻¹) * (Uᵀ * U) * Matrix.diagonal lam) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (lam i)⁻¹) * Matrix.diagonal lam) * Uᵀ := by
          rw [hUT_mul, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [(hlam_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hAB : A * B = 1 := by
    dsimp only [B]; rw [hspec]
    calc U * Matrix.diagonal lam * Uᵀ * (U * Matrix.diagonal (fun i => (lam i)⁻¹) * Uᵀ)
        = U * (Matrix.diagonal lam * (Uᵀ * U) * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal lam * Matrix.diagonal (fun i => (lam i)⁻¹)) * Uᵀ := by
          rw [hUT_mul, Matrix.mul_one]
      _ = U * 1 * Uᵀ := by
          congr 2; rw [Matrix.diagonal_mul_diagonal]
          ext i j; by_cases hij : i = j
          · subst hij; simp [(hlam_pos i).ne']
          · simp [hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  have hinv_eq : A⁻¹ = B := by
    have hdet_ne : A.det ≠ 0 := by
      have hdet_eq : A.det = ∏ i : Fin n, lam i := by simpa [lam] using hA.det_eq_prod_eigenvalues
      rw [hdet_eq]; exact (Finset.prod_pos fun i _ => hlam_pos i).ne'
    have hleft : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet_ne)
    calc A⁻¹ = A⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = A⁻¹ * (A * B) := by rw [hAB]
      _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [hleft, Matrix.one_mul]
  have hB_herm : B.IsHermitian := by
    change Bᵀ = B
    dsimp only [B]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hquad : ∀ v : Fin n → ℝ,
      a_max⁻¹ * (∑ i : Fin n, v i ^ 2) ≤ dotProduct v (B *ᵥ v) ∧
      dotProduct v (B *ᵥ v) ≤ a_min⁻¹ * (∑ i : Fin n, v i ^ 2) := by
    intro v
    let w : Fin n → ℝ := Uᵀ *ᵥ v
    have hw_sq : ∑ i : Fin n, w i ^ 2 = ∑ i : Fin n, v i ^ 2 := by
      have h1 : dotProduct w w = dotProduct v v := by
        dsimp only [w]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
          Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
      simpa [dotProduct, sq] using h1
    have hdot : dotProduct v (B *ᵥ v) = ∑ i : Fin n, (lam i)⁻¹ * w i ^ 2 := by
      dsimp only [B]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      change dotProduct w (Matrix.diagonal (fun i => (lam i)⁻¹) *ᵥ w) = _
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mulVec_diagonal]; ring
    rw [hdot, ← hw_sq, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (inv_anti₀ (hlam_pos i) (heig i).2) (sq_nonneg _)
    · refine Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (inv_anti₀ ha_min (heig i).1) (sq_nonneg _)
  rw [hinv_eq]
  exact ⟨hB_herm, hBA, hAB, hquad⟩

private lemma dual_eq_sum_single {k : ℕ} (L : StrongDual ℝ (Fin k → ℝ)) (z : Fin k → ℝ) :
    L z = ∑ i : Fin k, L (Pi.single i (1 : ℝ)) * z i := by
  have hz : z = ∑ i : Fin k, z i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private noncomputable def projCLMByEquiv {N k : ℕ} (I : Finset (Fin N)) (eI : I ≃ Fin k) :
    (Fin N → ℝ) →L[ℝ] (Fin k → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z i => z (eI.symm i).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- **Exact Gaussian Marginal Identification (`Measure.ext_of_charFunDual`):**
for ANY symmetric positive-definite precision `Q : Matrix (Fin N) (Fin N) ℝ` with
`c_min I ≤ Q ≤ c_max I` (`0 < c_min`, `0 < c_max`) and inverse `Cov` (`Q * Cov = 1`), and ANY read
subset `I : Finset (Fin N)` reindexed by `eI : I ≃ Fin k`:
1. The principal submatrix `Cov_I = submatrixByEquiv Cov I eI` is symmetric PD with
   `c_max⁻¹ I ≤ Cov_I ≤ c_min⁻¹ I` and `Q_I := Cov_I⁻¹` obeys `c_min I ≤ Q_I ≤ c_max I`;
2. The coordinate projection `projI : (Fin N → ℝ) → (Fin k → ℝ)` pushes `centeredGaussProb Q`
   forward to the EXACT local Gaussian `centeredGaussProb Q_I`! -/
public theorem centeredGaussProb_marginal_eq {N k : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    {c_min c_max : ℝ} (hc_min : 0 < c_min) (hc_max : 0 < c_max)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (Q *ᵥ v) ≤ c_max * (∑ i : Fin N, v i ^ 2))
    (hCov : Q * Cov = 1)
    (I : Finset (Fin N)) (eI : I ≃ Fin k) :
    let Cov_I := submatrixByEquiv Cov I eI
    let Q_I := Cov_I⁻¹
    let projI : (Fin N → ℝ) → (Fin k → ℝ) := fun z i => z (eI.symm i).1
    Cov_I.IsHermitian ∧ Q_I.IsHermitian ∧ Q_I * Cov_I = 1 ∧
    (∀ w : Fin k → ℝ, c_min * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (Q_I *ᵥ w) ∧
      dotProduct w (Q_I *ᵥ w) ≤ c_max * (∑ i : Fin k, w i ^ 2)) ∧
    (centeredGaussProb Q).map projI = centeredGaussProb Q_I := by
  intro Cov_I Q_I projI
  have ⟨hQinv_herm, hQinv_l, _, hQinv_bd⟩ := symm_pd_bounds_inv Q hQ hc_min hlo hhi
  have hCov_eq : Cov = Q⁻¹ := by
    calc Cov = 1 * Cov := (Matrix.one_mul _).symm
      _ = (Q⁻¹ * Q) * Cov := by rw [hQinv_l]
      _ = Q⁻¹ * (Q * Cov) := Matrix.mul_assoc _ _ _
      _ = Q⁻¹ := by rw [hCov, Matrix.mul_one]
  have hCov_herm : Cov.IsHermitian := hCov_eq ▸ hQinv_herm
  have hCovI_herm : Cov_I.IsHermitian := by
    change Cov_Iᵀ = Cov_I
    ext i j
    change Cov (eI.symm j).1 (eI.symm i).1 = Cov (eI.symm i).1 (eI.symm j).1
    exact congrFun (congrFun hCov_herm (eI.symm i).1) (eI.symm j).1
  have hCovI_lo : ∀ w : Fin k → ℝ,
      c_max⁻¹ * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (Cov_I *ᵥ w) := fun w => by
    rw [← dotProduct_zeroExtend, ← sum_sq_zeroExtend I eI w, hCov_eq]
    exact (hQinv_bd (zeroExtendByEquiv I eI w)).1
  have hCovI_hi : ∀ w : Fin k → ℝ,
      dotProduct w (Cov_I *ᵥ w) ≤ c_min⁻¹ * (∑ i : Fin k, w i ^ 2) := fun w => by
    rw [← dotProduct_zeroExtend, ← sum_sq_zeroExtend I eI w, hCov_eq]
    exact (hQinv_bd (zeroExtendByEquiv I eI w)).2
  have ⟨hQI_herm, hQI_l, _, hQI_bd'⟩ :=
    symm_pd_bounds_inv Cov_I hCovI_herm (inv_pos.mpr hc_max) hCovI_lo hCovI_hi
  have hQI_bd : ∀ w : Fin k → ℝ,
      c_min * (∑ i : Fin k, w i ^ 2) ≤ dotProduct w (Q_I *ᵥ w) ∧
      dotProduct w (Q_I *ᵥ w) ≤ c_max * (∑ i : Fin k, w i ^ 2) := fun w => by
    simpa only [inv_inv] using hQI_bd' w
  refine ⟨hCovI_herm, hQI_herm, hQI_l, hQI_bd, ?_⟩
  have : IsProbabilityMeasure (centeredGaussProb Q) :=
    centeredGaussProb_isProb Q hQ c_min hc_min hlo
  have : IsProbabilityMeasure (centeredGaussProb Q_I) :=
    centeredGaussProb_isProb Q_I hQI_herm c_min hc_min (fun w => (hQI_bd w).1)
  have : IsFiniteMeasure ((centeredGaussProb Q).map projI) :=
    Measure.isFiniteMeasure_map (centeredGaussProb Q) projI
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have hproj_eq : projI = (projCLMByEquiv I eI : (Fin N → ℝ) → (Fin k → ℝ)) := rfl
  rw [hproj_eq, charFunDual_map (projCLMByEquiv I eI) L,
    charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  let w : Fin k → ℝ := fun i => L (Pi.single i (1 : ℝ))
  let v : Fin N → ℝ := zeroExtendByEquiv I eI w
  have hL_eq : (L : (Fin k → ℝ) → ℝ) = fun y => ∑ i : Fin k, w i * y i :=
    funext fun y => dual_eq_sum_single L y
  have hLcomp_eq : ((L.comp (projCLMByEquiv I eI)) : (Fin N → ℝ) → ℝ) =
      fun z => ∑ x : Fin N, v x * z x := by
    funext z
    change L (fun i => z (eI.symm i).1) = _
    rw [dual_eq_sum_single L, sum_zeroExtend_mul I eI w z]
  rw [hL_eq, hLcomp_eq]
  obtain ⟨σ₁, hσ₁_eq, _, hLaw₁⟩ := centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_min hlo hCov v
  obtain ⟨σ₂, hσ₂_eq, _, hLaw₂⟩ :=
    centeredGaussProb_linear_hasLaw Q_I Cov_I hQI_herm c_min hc_min (fun u => (hQI_bd u).1) hQI_l w
  have hσ_eq : σ₁ = σ₂ := by
    apply NNReal.coe_injective
    rw [hσ₁_eq, hσ₂_eq]
    exact dotProduct_zeroExtend Cov I eI w w
  rw [hLaw₁.map_eq, hLaw₂.map_eq, hσ_eq]

/-- **Exact Block-Diagonal Marginal Product Factorization (`charFunDual_eq_prod_iff`):**
if `Cov` vanishes between two read sets `I₁, I₂`, then the joint marginal of `centeredGaussProb Q`
on `(I₁, I₂)` equals the exact product `(centeredGaussProb Q₁).prod (centeredGaussProb Q₂)`! -/
public theorem centeredGaussProb_block_diag_marginal_prod {N k₁ k₂ : ℕ}
    (Q Cov : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.IsHermitian)
    {c_min c_max : ℝ} (hc_min : 0 < c_min) (hc_max : 0 < c_max)
    (hlo : ∀ v : Fin N → ℝ, c_min * (∑ i : Fin N, v i ^ 2) ≤ dotProduct v (Q *ᵥ v))
    (hhi : ∀ v : Fin N → ℝ, dotProduct v (Q *ᵥ v) ≤ c_max * (∑ i : Fin N, v i ^ 2))
    (hCov : Q * Cov = 1)
    (I₁ : Finset (Fin N)) (e₁ : I₁ ≃ Fin k₁)
    (I₂ : Finset (Fin N)) (e₂ : I₂ ≃ Fin k₂)
    (hzero : ∀ (i : Fin k₁) (j : Fin k₂), Cov (e₁.symm i).1 (e₂.symm j).1 = 0) :
    let Q₁ := (submatrixByEquiv Cov I₁ e₁)⁻¹
    let Q₂ := (submatrixByEquiv Cov I₂ e₂)⁻¹
    let projPair : (Fin N → ℝ) → (Fin k₁ → ℝ) × (Fin k₂ → ℝ) :=
      fun z => (fun i => z (e₁.symm i).1, fun j => z (e₂.symm j).1)
    (centeredGaussProb Q).map projPair =
      (centeredGaussProb Q₁).prod (centeredGaussProb Q₂) := by
  intro Q₁ Q₂ projPair
  have hm₁ := centeredGaussProb_marginal_eq Q Cov hQ hc_min hc_max hlo hhi hCov I₁ e₁
  have hm₂ := centeredGaussProb_marginal_eq Q Cov hQ hc_min hc_max hlo hhi hCov I₂ e₂
  have ⟨hQinv_herm, hQinv_l, _, _⟩ := symm_pd_bounds_inv Q hQ hc_min hlo hhi
  have hCov_herm : Cov.IsHermitian := by
    have hCov_eq : Cov = Q⁻¹ := by
      calc Cov = 1 * Cov := (Matrix.one_mul _).symm
        _ = (Q⁻¹ * Q) * Cov := by rw [hQinv_l]
        _ = Q⁻¹ * (Q * Cov) := Matrix.mul_assoc _ _ _
        _ = Q⁻¹ := by rw [hCov, Matrix.mul_one]
    exact hCov_eq ▸ hQinv_herm
  have : IsProbabilityMeasure (centeredGaussProb Q) :=
    centeredGaussProb_isProb Q hQ c_min hc_min hlo
  have : IsProbabilityMeasure (centeredGaussProb Q₁) :=
    centeredGaussProb_isProb Q₁ hm₁.2.1 c_min hc_min (fun w => (hm₁.2.2.2.1 w).1)
  have : IsProbabilityMeasure (centeredGaussProb Q₂) :=
    centeredGaussProb_isProb Q₂ hm₂.2.1 c_min hc_min (fun w => (hm₂.2.2.2.1 w).1)
  have : IsFiniteMeasure ((centeredGaussProb Q).map projPair) :=
    Measure.isFiniteMeasure_map (centeredGaussProb Q) projPair
  refine charFunDual_eq_prod_iff.mp fun L => ?_
  let projCLM : (Fin N → ℝ) →L[ℝ] (Fin k₁ → ℝ) × (Fin k₂ → ℝ) :=
    (projCLMByEquiv I₁ e₁).prod (projCLMByEquiv I₂ e₂)
  have hpair_eq : projPair = (projCLM : (Fin N → ℝ) → (Fin k₁ → ℝ) × (Fin k₂ → ℝ)) := rfl
  let L₁ : StrongDual ℝ (Fin k₁ → ℝ) := L.comp (.inl ℝ (Fin k₁ → ℝ) (Fin k₂ → ℝ))
  let L₂ : StrongDual ℝ (Fin k₂ → ℝ) := L.comp (.inr ℝ (Fin k₁ → ℝ) (Fin k₂ → ℝ))
  let w₁ : Fin k₁ → ℝ := fun i => L₁ (Pi.single i (1 : ℝ))
  let w₂ : Fin k₂ → ℝ := fun j => L₂ (Pi.single j (1 : ℝ))
  let v₁ : Fin N → ℝ := zeroExtendByEquiv I₁ e₁ w₁
  let v₂ : Fin N → ℝ := zeroExtendByEquiv I₂ e₂ w₂
  rw [hpair_eq, charFunDual_map projCLM L,
    charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one]
  have hL₁_eq : (L₁ : (Fin k₁ → ℝ) → ℝ) = fun y => ∑ i : Fin k₁, w₁ i * y i :=
    funext fun y => dual_eq_sum_single L₁ y
  have hL₂_eq : (L₂ : (Fin k₂ → ℝ) → ℝ) = fun y => ∑ j : Fin k₂, w₂ j * y j :=
    funext fun y => dual_eq_sum_single L₂ y
  have hLcomp_eq : ((L.comp projCLM) : (Fin N → ℝ) → ℝ) =
      fun z => ∑ x : Fin N, (v₁ x + v₂ x) * z x := by
    funext z
    change L (projCLMByEquiv I₁ e₁ z, projCLMByEquiv I₂ e₂ z) = _
    have hsplit : (projCLMByEquiv I₁ e₁ z, projCLMByEquiv I₂ e₂ z) =
        (projCLMByEquiv I₁ e₁ z, 0) + (0, projCLMByEquiv I₂ e₂ z) := by ext <;> simp
    rw [hsplit, map_add]
    change L₁ (fun i => z (e₁.symm i).1) + L₂ (fun j => z (e₂.symm j).1) = _
    rw [dual_eq_sum_single L₁, dual_eq_sum_single L₂,
      ← sum_zeroExtend_mul I₁ e₁ w₁ z, ← sum_zeroExtend_mul I₂ e₂ w₂ z, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hLcomp_eq, hL₁_eq, hL₂_eq]
  obtain ⟨σtot, hσtot, _, hLawTot⟩ :=
    centeredGaussProb_linear_hasLaw Q Cov hQ c_min hc_min hlo hCov (fun x => v₁ x + v₂ x)
  obtain ⟨σ₁, hσ₁, _, hLaw₁⟩ :=
    centeredGaussProb_linear_hasLaw Q₁ (submatrixByEquiv Cov I₁ e₁) hm₁.2.1
      c_min hc_min (fun w => (hm₁.2.2.2.1 w).1) hm₁.2.2.1 w₁
  obtain ⟨σ₂, hσ₂, _, hLaw₂⟩ :=
    centeredGaussProb_linear_hasLaw Q₂ (submatrixByEquiv Cov I₂ e₂) hm₂.2.1
      c_min hc_min (fun w => (hm₂.2.2.2.1 w).1) hm₂.2.2.1 w₂
  have hcross12 : dotProduct v₁ (Cov *ᵥ v₂) = 0 := by
    rw [dotProduct_zeroExtend_cross Cov I₁ e₁ I₂ e₂ w₁ w₂]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [hzero i j]
  have hcross21 : dotProduct v₂ (Cov *ᵥ v₁) = 0 := by
    rw [dotProduct_zeroExtend_cross Cov I₂ e₂ I₁ e₁ w₂ w₁]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    have hsym : Cov (e₂.symm j).1 (e₁.symm i).1 = Cov (e₁.symm i).1 (e₂.symm j).1 :=
      congrFun (congrFun hCov_herm (e₁.symm i).1) (e₂.symm j).1
    simp [hsym, hzero i j]
  have hvar_add : (σtot : ℝ) = (σ₁ : ℝ) + (σ₂ : ℝ) := by
    rw [hσtot, hσ₁, hσ₂, ← dotProduct_zeroExtend Cov I₁ e₁ w₁ w₁,
      ← dotProduct_zeroExtend Cov I₂ e₂ w₂ w₂]
    have hlin : dotProduct (v₁ + v₂) (Cov *ᵥ (v₁ + v₂)) =
        dotProduct v₁ (Cov *ᵥ v₁) + dotProduct v₁ (Cov *ᵥ v₂) +
        dotProduct v₂ (Cov *ᵥ v₁) + dotProduct v₂ (Cov *ᵥ v₂) := by
      rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
    change dotProduct (v₁ + v₂) (Cov *ᵥ (v₁ + v₂)) = _
    rw [hlin, hcross12, hcross21]; ring
  rw [hLawTot.map_eq, hLaw₁.map_eq, hLaw₂.map_eq,
    charFun_gaussianReal, charFun_gaussianReal, charFun_gaussianReal]
  rw [← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [hvar_add]
  push_cast
  ring

/-! ### 2. Protected-Chart Log-Density Derivative (`[SharpO4 (5.28)]`) & Quadratic-Score `L⁴` Bound -/

/-- **Exact Moving-Coordinate Protected-Chart Log-Density Derivative (`[SharpO4 (5.28)]`):**
at fixed physical coordinates `(q_P, z_free)` where `z(t) ∈ ℝ^k` moves along the chart
`q_x = exp(μ_x(t) + g(t) z_x(t)) V_x(t)` with symmetric precision `B(t)`, determinant `detΣ(t) > 0`,
scale `g(t) > 0`, and Haar Jacobian factors `J_x(ξ_x(t)) > 0` on protected sites `P`, the derivative
of the log-density
`ℓ(t) = -(1/2) ⟨z(t), B(t) z(t)⟩ - (1/2) log (detΣ t) - ∑ x ∈ P, (d * log (g t) + log (J_x (ξ_x t)))`
equals
`-(B(t) z(t)) · z'(t) - (1/2) (⟨z(t), B'(t) z(t)⟩ + detΣ'(t) / detΣ(t)) - ∑ x ∈ P, (d * g'(t) / g(t) + J_x'(ξ_x t) * ξ_x'(t) / J_x (ξ_x t))`
(differentiating ONLY the smooth Gaussian and Haar-chart factors, NEVER the measurable hard factor!). -/
public theorem protected_chart_log_density_deriv {k : ℕ} {P_type : Type*}
    (P : Finset P_type) (d : ℝ) (t : ℝ)
    (z z' : ℝ → Fin k → ℝ) (B B' : ℝ → Matrix (Fin k) (Fin k) ℝ)
    (hB_symm : (B t).IsHermitian)
    (detS : ℝ → ℝ) (detS' : ℝ) (hdet_ne : detS t ≠ 0)
    (g : ℝ → ℝ) (g' : ℝ) (hg_ne : g t ≠ 0)
    (ξ : P_type → ℝ → ℝ) (ξ' : P_type → ℝ)
    (J : P_type → ℝ → ℝ) (J' : P_type → ℝ)
    (hJ_ne : ∀ x ∈ P, J x (ξ x t) ≠ 0)
    (hz : ∀ i : Fin k, HasDerivAt (fun s => z s i) (z' t i) t)
    (hB : ∀ i j : Fin k, HasDerivAt (fun s => B s i j) (B' t i j) t)
    (hdet : HasDerivAt detS detS' t)
    (hg : HasDerivAt g g' t)
    (hJ : ∀ x ∈ P, HasDerivAt (fun s => J x (ξ x s)) (J' x * ξ' x) t) :
    HasDerivAt
      (fun s => -(1 / 2 : ℝ) * dotProduct (z s) (B s *ᵥ z s) -
        (1 / 2 : ℝ) * Real.log (detS s) -
        ∑ x ∈ P, (d * Real.log (g s) + Real.log (J x (ξ x s))))
      (-dotProduct (B t *ᵥ z t) (z' t) -
        (1 / 2 : ℝ) * (dotProduct (z t) (B' t *ᵥ z t) + detS' / detS t) -
        ∑ x ∈ P, (d * (g' / g t) + (J' x * ξ' x) / J x (ξ x t))) t := by
  have hquad_d : HasDerivAt (fun s => dotProduct (z s) (B s *ᵥ z s))
      (2 * dotProduct (B t *ᵥ z t) (z' t) + dotProduct (z t) (B' t *ᵥ z t)) t := by
    have hsum : HasDerivAt (fun s => ∑ i : Fin k, ∑ j : Fin k, z s i * B s i j * z s j)
        (∑ i : Fin k, ∑ j : Fin k,
          ((z' t i * B t i j + z t i * B' t i j) * z t j + (z t i * B t i j) * z' t j)) t := by
      refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
      exact ((hz i).mul (hB i j)).mul (hz j)
    have hfun_eq : (fun s => dotProduct (z s) (B s *ᵥ z s)) =
        fun s => ∑ i : Fin k, ∑ j : Fin k, z s i * B s i j * z s j := by
      funext s
      unfold dotProduct Matrix.mulVec dotProduct
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hval_eq :
        (∑ i : Fin k, ∑ j : Fin k,
          ((z' t i * B t i j + z t i * B' t i j) * z t j + (z t i * B t i j) * z' t j)) =
        2 * dotProduct (B t *ᵥ z t) (z' t) + dotProduct (z t) (B' t *ᵥ z t) := by
      have h1 : (∑ i : Fin k, ∑ j : Fin k, z' t i * B t i j * z t j) =
          dotProduct (B t *ᵥ z t) (z' t) := by
        unfold dotProduct Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h2 : (∑ i : Fin k, ∑ j : Fin k, z t i * B t i j * z' t j) =
          dotProduct (B t *ᵥ z t) (z' t) := by
        rw [Finset.sum_comm]
        unfold dotProduct Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsym : B t i j = B t j i := congrFun (congrFun hB_symm j) i
        rw [hsym]; ring
      have h3 : (∑ i : Fin k, ∑ j : Fin k, z t i * B' t i j * z t j) =
          dotProduct (z t) (B' t *ᵥ z t) := by
        unfold dotProduct Matrix.mulVec dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have hsplit : (∑ i : Fin k, ∑ j : Fin k,
            ((z' t i * B t i j + z t i * B' t i j) * z t j + (z t i * B t i j) * z' t j)) =
          (∑ i : Fin k, ∑ j : Fin k, z' t i * B t i j * z t j) +
          (∑ i : Fin k, ∑ j : Fin k, z t i * B t i j * z' t j) +
          (∑ i : Fin k, ∑ j : Fin k, z t i * B' t i j * z t j) := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, h1, h2, h3]; ring
    rw [hfun_eq, ← hval_eq]
    exact hsum
  have hlog_det : HasDerivAt (fun s => Real.log (detS s)) (detS' / detS t) t :=
    hdet.log hdet_ne
  have hjac_sum : HasDerivAt
      (fun s => ∑ x ∈ P, (d * Real.log (g s) + Real.log (J x (ξ x s))))
      (∑ x ∈ P, (d * (g' / g t) + (J' x * ξ' x) / J x (ξ x t))) t := by
    refine HasDerivAt.fun_sum fun x hx => ?_
    exact ((hg.log hg_ne).const_mul d).add ((hJ x hx).log (hJ_ne x hx))
  have htot := ((hquad_d.const_mul (-(1 / 2 : ℝ))).sub (hlog_det.const_mul (1 / 2 : ℝ))).sub hjac_sum
  convert htot using 1
  ring

private lemma eighth_moment_gaussianReal_le (σsq : NNReal) :
    Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 σsq) ∧
    ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 σsq) = 105 * (σsq : ℝ) ^ 4 := by
  by_cases h0 : σsq = 0
  · subst h0
    simp only [gaussianReal_zero_var, NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
    exact ⟨integrable_dirac (by norm_num), by simp⟩
  · have hv_pos : (0 : ℝ) < (σsq : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
    let Q1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (σsq : ℝ)⁻¹
    let C1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => (σsq : ℝ)
    have hQ1 : Q1.IsHermitian := by ext i j; fin_cases i; fin_cases j; rfl
    have hlo1 : ∀ v : Fin 1 → ℝ, (σsq : ℝ)⁻¹ * (∑ i : Fin 1, v i ^ 2) ≤ dotProduct v (Q1 *ᵥ v) := by
      intro v; simp [Q1, dotProduct, Matrix.mulVec]; linarith
    have hC1 : Q1 * C1 = 1 := by
      ext i j; fin_cases i; fin_cases j
      rw [Matrix.mul_apply]
      simp [Q1, C1, hv_pos.ne']
    have h8 := centeredGaussProb_linear_eighth_moment Q1 C1 hQ1 (σsq : ℝ)⁻¹ (inv_pos.mpr hv_pos)
      hlo1 hC1 (fun _ => 1)
    obtain ⟨σ₁, hσ₁_eq, _, hLaw₁⟩ :=
      centeredGaussProb_linear_hasLaw Q1 C1 hQ1 (σsq : ℝ)⁻¹ (inv_pos.mpr hv_pos) hlo1 hC1 (fun _ => 1)
    have hσ₁ : σ₁ = σsq := by
      apply NNReal.coe_injective
      rw [hσ₁_eq]; simp [C1, dotProduct, Matrix.mulVec]
    rw [hσ₁] at hLaw₁
    have hmap_eq : (centeredGaussProb Q1).map (fun z : Fin 1 → ℝ => ∑ i : Fin 1, (1 : ℝ) * z i) =
        gaussianReal 0 σsq := hLaw₁.map_eq
    have hcont : Continuous (fun z : Fin 1 → ℝ => ∑ i : Fin 1, (1 : ℝ) * z i) :=
      continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
    have hmeas_pow : AEStronglyMeasurable (fun x : ℝ => x ^ 8) (gaussianReal 0 σsq) :=
      (continuous_pow 8).aestronglyMeasurable
    have hint : Integrable (fun x : ℝ => x ^ 8) (gaussianReal 0 σsq) := by
      rw [← hmap_eq]
      exact (integrable_map_measure (hmap_eq ▸ hmeas_pow) hcont.measurable.aemeasurable).mpr h8.1
    refine ⟨hint, ?_⟩
    rw [← hmap_eq, integral_map hcont.measurable.aemeasurable (hmap_eq ▸ hmeas_pow)]
    have hval := h8.2
    have hC_val : dotProduct (fun _ : Fin 1 => (1 : ℝ)) (C1 *ᵥ fun _ => 1) = (σsq : ℝ) := by
      simp [C1, dotProduct, Matrix.mulVec]
    rw [hC_val] at hval
    exact hval

private lemma sq_sum_le_card_mul_sum_sq_ml {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ a : α, f a) ^ 2 ≤ (Fintype.card α : ℝ) * ∑ a : α, (f a) ^ 2 := by
  have hnn : 0 ≤ ∑ a : α, ∑ b : α, (f a - f b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ a : α, ∑ b : α, (f a - f b) ^ 2 =
      2 * ((Fintype.card α : ℝ) * ∑ a : α, (f a) ^ 2 - (∑ a : α, f a) ^ 2) := by
    have h1 : ∀ a b : α, (f a - f b) ^ 2 = (f a) ^ 2 - 2 * (f a * f b) + (f b) ^ 2 := fun a b => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith only [hnn, hexp]

private lemma one_add_sum_pow_four_le {n : ℕ} (a : Fin n → ℝ) (_ha : ∀ i, 0 ≤ a i) :
    (1 + ∑ i : Fin n, a i) ^ 4 ≤ ((1 + (n : ℝ)) ^ 3) * (1 + ∑ i : Fin n, (a i) ^ 4) := by
  let u : Option (Fin n) → ℝ := fun o => match o with | none => 1 | some i => a i
  have hsum_u : ∑ o : Option (Fin n), u o = 1 + ∑ i : Fin n, a i := by
    simp [u]
  have hsum_u4 : ∑ o : Option (Fin n), (u o) ^ 4 = 1 + ∑ i : Fin n, (a i) ^ 4 := by
    simp [u]
  have hcard : (Fintype.card (Option (Fin n)) : ℝ) = 1 + (n : ℝ) := by
    simp [add_comm]
  have hcs1 : (∑ o : Option (Fin n), u o) ^ 2 ≤
      (Fintype.card (Option (Fin n)) : ℝ) * ∑ o : Option (Fin n), (u o) ^ 2 :=
    sq_sum_le_card_mul_sum_sq_ml u
  have hcs2 : (∑ o : Option (Fin n), (u o) ^ 2) ^ 2 ≤
      (Fintype.card (Option (Fin n)) : ℝ) * ∑ o : Option (Fin n), ((u o) ^ 2) ^ 2 :=
    sq_sum_le_card_mul_sum_sq_ml (fun o => (u o) ^ 2)
  have hpow4 : (∑ o : Option (Fin n), u o) ^ 4 = ((∑ o : Option (Fin n), u o) ^ 2) ^ 2 := by ring
  have hnn1 : 0 ≤ (∑ o : Option (Fin n), u o) ^ 2 := sq_nonneg _
  have h4eq : ∑ o : Option (Fin n), ((u o) ^ 2) ^ 2 = ∑ o : Option (Fin n), (u o) ^ 4 :=
    Finset.sum_congr rfl fun o _ => by ring
  rw [← hsum_u, ← hsum_u4, ← hcard, hpow4]
  calc ((∑ o : Option (Fin n), u o) ^ 2) ^ 2
      ≤ ((Fintype.card (Option (Fin n)) : ℝ) * ∑ o : Option (Fin n), (u o) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hnn1 hcs1 2
    _ = (Fintype.card (Option (Fin n)) : ℝ) ^ 2 * (∑ o : Option (Fin n), (u o) ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card (Option (Fin n)) : ℝ) ^ 2 *
          ((Fintype.card (Option (Fin n)) : ℝ) * ∑ o : Option (Fin n), ((u o) ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    _ = (Fintype.card (Option (Fin n)) : ℝ) ^ 3 * ∑ o : Option (Fin n), (u o) ^ 4 := by
        rw [h4eq]; ring

/-- **Correlation-Free Quadratic-Score `L⁴` Convexity Bound:**
for ANY centered joint Gaussian `X : Ω → (Fin n → ℝ)` with covariance ceiling `C > 0` and ANY
measurable score obeying `|score ω| ≤ K * (1 + ∑ i : Fin n, X ω i ^ 2)` (`K ≥ 0`), proves
`Integrable (fun ω => (score ω) ^ 4) P` and
`(∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤ K * (1 + n)^{3/4} * (1 + 105 * n * C^4)^{1/4}`
using ONLY one-coordinate Gaussian moments (zero correlation blow-up)! -/
public theorem gaussian_quad_score_L4_bound {n : ℕ} {C K : ℝ} (hC : 0 < C) (hK : 0 ≤ K)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → (Fin n → ℝ))
    (hX_meas : ∀ i : Fin n, Measurable (fun ω => X ω i))
    (hX : ∀ v : Fin n → ℝ, ∃ σsq : NNReal, (σsq : ℝ) ≤ C * ∑ i : Fin n, (v i) ^ 2 ∧
      HasLaw (fun ω => ∑ i : Fin n, v i * X ω i) (gaussianReal 0 σsq) P)
    (score : Ω → ℝ) (hscore_meas : Measurable score)
    (hscore_bd : ∀ ω, |score ω| ≤ K * (1 + ∑ i : Fin n, (X ω i) ^ 2)) :
    Integrable (fun ω => (score ω) ^ 4) P ∧
    ∫ ω, (score ω) ^ 4 ∂P ≤ K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + 105 * (n : ℝ) * C ^ 4) ∧
    (∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ) ≤
      K * (1 + (n : ℝ)) ^ (3 / 4 : ℝ) * (1 + 105 * (n : ℝ) * C ^ 4) ^ (1 / 4 : ℝ) := by
  have hcoord8 : ∀ i : Fin n, Integrable (fun ω => (X ω i) ^ 8) P ∧
      ∫ ω, (X ω i) ^ 8 ∂P ≤ 105 * C ^ 4 := by
    intro i
    obtain ⟨σsq, hσ_le, hLaw⟩ := hX (Pi.single i (1 : ℝ))
    have hfun_eq : (fun ω => ∑ j : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) j * X ω j) =
        fun ω => X ω i := by
      funext ω; simp [Pi.single_apply]
    rw [hfun_eq] at hLaw
    have hσ_leC : (σsq : ℝ) ≤ C := by
      have hsum1 : ∑ j : Fin n, ((Pi.single i (1 : ℝ) : Fin n → ℝ) j) ^ 2 = 1 := by
        simp [Pi.single_apply]
      rw [hsum1, mul_one] at hσ_le; exact hσ_le
    obtain ⟨hint8, hval8⟩ := eighth_moment_gaussianReal_le σsq
    have hmap : P.map (fun ω => X ω i) = gaussianReal 0 σsq := hLaw.map_eq
    have hint_P : Integrable (fun ω => (X ω i) ^ 8) P := by
      rw [← hmap] at hint8
      exact (integrable_map_measure hint8.aestronglyMeasurable (hX_meas i).aemeasurable).mp hint8
    refine ⟨hint_P, ?_⟩
    have heq_int : ∫ ω, (X ω i) ^ 8 ∂P = ∫ x : ℝ, x ^ 8 ∂(gaussianReal 0 σsq) := by
      rw [← hmap, integral_map (hX_meas i).aemeasurable
        ((continuous_pow 8).aestronglyMeasurable)]
    rw [heq_int, hval8]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ σsq.2 hσ_leC 4) (by norm_num)
  let dom : Ω → ℝ := fun ω => K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + ∑ i : Fin n, (X ω i) ^ 8)
  have hdom_int : Integrable dom P := by
    refine ((integrable_const (1 : ℝ)).add
      (integrable_finsetSum _ fun i _ => (hcoord8 i).1)).const_mul _
  have hpt : ∀ ω, (score ω) ^ 4 ≤ dom ω := fun ω => by
    have h1 : (score ω) ^ 4 = |score ω| ^ 4 := by
      have : (score ω) ^ 2 = |score ω| ^ 2 := (sq_abs _).symm
      calc (score ω) ^ 4 = ((score ω) ^ 2) ^ 2 := by ring
        _ = (|score ω| ^ 2) ^ 2 := by rw [this]
        _ = |score ω| ^ 4 := by ring
    have h2 : |score ω| ^ 4 ≤ (K * (1 + ∑ i : Fin n, (X ω i) ^ 2)) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) (hscore_bd ω) 4
    have h3 := one_add_sum_pow_four_le (fun i => (X ω i) ^ 2) (fun i => sq_nonneg _)
    have h8eq : ∑ i : Fin n, ((X ω i) ^ 2) ^ 4 = ∑ i : Fin n, (X ω i) ^ 8 :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [h8eq] at h3
    rw [h1]
    calc |score ω| ^ 4 ≤ K ^ 4 * (1 + ∑ i : Fin n, (X ω i) ^ 2) ^ 4 := by
          simpa [mul_pow] using h2
      _ ≤ K ^ 4 * ((1 + (n : ℝ)) ^ 3 * (1 + ∑ i : Fin n, (X ω i) ^ 8)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = dom ω := by dsimp only [dom]; ring
  have hscore4_int : Integrable (fun ω => (score ω) ^ 4) P := by
    refine hdom_int.mono' (hscore_meas.pow_const 4).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ (score ω) ^ 4 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hpt ω
  have hint_le : ∫ ω, (score ω) ^ 4 ∂P ≤
      K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + 105 * (n : ℝ) * C ^ 4) := by
    calc ∫ ω, (score ω) ^ 4 ∂P ≤ ∫ ω, dom ω ∂P := integral_mono hscore4_int hdom_int hpt
      _ = K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + ∑ i : Fin n, ∫ ω, (X ω i) ^ 8 ∂P) := by
          dsimp only [dom]
          rw [integral_const_mul, integral_add (integrable_const 1)
            (integrable_finsetSum _ fun i _ => (hcoord8 i).1), integral_const]
          simp only [probReal_univ, one_smul]
          rw [integral_finsetSum _ fun i _ => (hcoord8 i).1]
      _ ≤ K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + ∑ _i : Fin n, (105 * C ^ 4)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (Finset.sum_le_sum fun i _ => (hcoord8 i).2)) (by positivity)
      _ = K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + 105 * (n : ℝ) * C ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨hscore4_int, hint_le, ?_⟩
  have hnn_int : 0 ≤ ∫ ω, (score ω) ^ 4 ∂P := integral_nonneg fun _ => by positivity
  calc (∫ ω, (score ω) ^ 4 ∂P) ^ (1 / 4 : ℝ)
      ≤ (K ^ 4 * (1 + (n : ℝ)) ^ 3 * (1 + 105 * (n : ℝ) * C ^ 4)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hnn_int hint_le (by norm_num)
    _ = (K ^ 4) ^ (1 / 4 : ℝ) * ((1 + (n : ℝ)) ^ 3) ^ (1 / 4 : ℝ) *
          (1 + 105 * (n : ℝ) * C ^ 4) ^ (1 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity)]
    _ = K * (1 + (n : ℝ)) ^ (3 / 4 : ℝ) * (1 + 105 * (n : ℝ) * C ^ 4) ^ (1 / 4 : ℝ) := by
        have hK4 : (K ^ 4) ^ (1 / 4 : ℝ) = K := by
          rw [← Real.rpow_natCast K 4, ← Real.rpow_mul hK]; norm_num
        have hn3 : ((1 + (n : ℝ)) ^ 3) ^ (1 / 4 : ℝ) = (1 + (n : ℝ)) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast (1 + (n : ℝ)) 3, ← Real.rpow_mul (by positivity)]; norm_num
        rw [hK4, hn3]

/-! ### 3. Actual Two-Stage Weighted-Set Cover Renewal & Cover Volume Cap -/

/-- Sum over all connected subsets `C ⊆ V` containing `i` AND containing at least one seeded vertex
(`∃ j ∈ C, isSeeded j = true`). -/
noncomputable def seededConnSubsetWeightSum {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (supp : ι → Finset σ) (isSeeded : ι → Bool) (a : ι → ℝ)
    (V : Finset ι) (i : ι) : ℝ := by
  classical
  exact ∑ C ∈ V.powerset.filter (fun C =>
      i ∈ C ∧ IsSuppConnected supp C ∧ ∃ j ∈ C, isSeeded j = true),
    ∏ k ∈ C, a k

/-- **Actual Two-Stage Weighted-Set Cover Renewal (`connected_subset_weight_sum_le` applied twice
on actual finite catalogues!):**
1. **Stage 1 (at exponent `B + 2`):** given ANY finite marked primitive catalogue `V_prim : Finset ι`
   with supports `supp : ι → Finset (TorusSite m)`, loads `s ≥ 0`, `|(supp i)| ≤ K * s i`,
   flag `isSeeded : ι → Bool`, nonnegative majorants `m_prim`, and compulsory multiplier
   `Y = exp(p_j^{3/10})` obeying the `(B + 3)` site-hit bound `≤ ε` (`K * ε ≤ 1/4`):
   - Every background connected cluster sum at `B + 2` obeys site-hit sum `≤ ε`;
   - Every seeded connected cluster sum (even hit at a site far from the mandatory seed!) at `B + 2`
     obeys unweighted site-hit sum `≤ ε / Y`!
2. **Stage 2 (at exponent `B` on tagged union `Seeded ⊕ Corr`):** given ANY finite seeded catalogue
   `V_seed : Finset ι_s` obeying the `(B + 1)` unweighted site-hit bound `≤ ε / Y` AND ANY finite
   removal-correction catalogue `V_corr : Finset κ` obeying the `(B + 1)` site-hit bound
   `≤ exp(ε) * ε` (from `torus_kp_zero_weight_root_removal_bound`), applying
   `connected_subset_weight_sum_le` a SECOND time on `ι_s ⊕ κ` (with `K * q ≤ 7/12 ≤ 1`) proves
   that the ACTUAL unweighted seeded-plus-corrections connected-cluster site-hit sum at exponent `B`
   is `≤ q / Y ≤ exp(-p_j^{3/10}) ≤ exp(-p_{j-1}^{1/4})` for EVERY torus site `x`! -/
public theorem two_stage_weighted_cover_renewal_sets
    {m : ℕ} {ι ι_s κ : Type*} [Fintype ι] [Fintype ι_s] [Fintype κ]
    [DecidableEq ι] [DecidableEq ι_s] [DecidableEq κ]
    {K ε P γ Hprev B : ℝ}
    (hK : 1 ≤ K) (hε : 0 ≤ ε) (hKε : K * ε ≤ 1 / 4)
    (hP : 2 ≤ P) (hγ : 0 < γ) (hHprev : 8 ≤ Hprev)
    -- Stage 1 catalogue: marked primitives `V_prim`
    (V_prim : Finset ι) (supp : ι → Finset (TorusSite m))
    (s : ι → ℝ) (isSeeded : ι → Bool) (m_prim : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i)
    (hcard : ∀ i, ((supp i).card : ℝ) ≤ K * s i)
    (hm_prim : ∀ i, 0 ≤ m_prim i)
    (hhit1 : ∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
        (if isSeeded i then Real.exp (((Real.log (Hprev + γ)) ^ P) ^ (3 / 10 : ℝ)) else 1) *
          m_prim i * Real.exp ((B + 3) * s i) ≤ ε)
    -- Stage 2 catalogues: integrated seeded polymers `V_seed` & removal corrections `V_corr`
    (V_seed : Finset ι_s) (supp_s : ι_s → Finset (TorusSite m))
    (s_s : ι_s → ℝ) (w_seed : ι_s → ℝ)
    (hss : ∀ i, 0 ≤ s_s i)
    (hcards : ∀ i, ((supp_s i).card : ℝ) ≤ K * s_s i)
    (hw_seed : ∀ i, 0 ≤ w_seed i)
    (hhit_seed : ∀ x : TorusSite m,
      ∑ i ∈ V_seed.filter (fun i => x ∈ supp_s i),
        w_seed i * Real.exp ((B + 1) * s_s i) ≤
          ε / Real.exp (((Real.log (Hprev + γ)) ^ P) ^ (3 / 10 : ℝ)))
    (V_corr : Finset κ) (supp_c : κ → Finset (TorusSite m))
    (s_c : κ → ℝ) (w_corr : κ → ℝ)
    (hsc : ∀ j, 0 ≤ s_c j)
    (hcardc : ∀ j, ((supp_c j).card : ℝ) ≤ K * s_c j)
    (hw_corr : ∀ j, 0 ≤ w_corr j)
    (hhit_corr : ∀ x : TorusSite m,
      ∑ j ∈ V_corr.filter (fun j => x ∈ supp_c j),
        w_corr j * Real.exp ((B + 1) * s_c j) ≤ Real.exp ε * ε) :
    let H_j := Hprev + γ
    let p_prev := (Real.log Hprev) ^ P
    let p_j := (Real.log H_j) ^ P
    let Y := Real.exp (p_j ^ (3 / 10 : ℝ))
    let w1_unw : ι → ℝ := fun i => m_prim i * Real.exp ((B + 2) * s i)
    let V_tot : Finset (ι_s ⊕ κ) := V_seed.map Function.Embedding.inl ∪ V_corr.map Function.Embedding.inr
    let supp_tot : (ι_s ⊕ κ) → Finset (TorusSite m) := Sum.elim supp_s supp_c
    let isSeed2 : (ι_s ⊕ κ) → Bool := Sum.elim (fun _ => true) (fun _ => false)
    let w2_unw : (ι_s ⊕ κ) → ℝ :=
      Sum.elim (fun i => w_seed i * Real.exp (B * s_s i)) (fun j => w_corr j * Real.exp (B * s_c j))
    -- Stage 1 conclusions (background `≤ ε` and seeded `≤ ε / Y` at exponent `B + 2`)
    (∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i), connSubsetWeightSum supp w1_unw V_prim i ≤ ε) ∧
    (∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
        seededConnSubsetWeightSum supp isSeeded w1_unw V_prim i ≤ ε / Y) ∧
    -- Stage 2 conclusion (actual renewed seeded+corrections site-hit sum at exponent `B`!)
    (∀ x : TorusSite m,
      ∑ u ∈ V_tot.filter (fun u => x ∈ supp_tot u),
        seededConnSubsetWeightSum supp_tot isSeed2 w2_unw V_tot u ≤ Real.exp (-(p_j ^ (3 / 10 : ℝ))) ∧
      ∑ u ∈ V_tot.filter (fun u => x ∈ supp_tot u),
        seededConnSubsetWeightSum supp_tot isSeed2 w2_unw V_tot u ≤ Real.exp (-(p_prev ^ (1 / 4 : ℝ)))) := by
  classical
  intro H_j p_prev p_j Y w1_unw V_tot supp_tot isSeed2 w2_unw
  have hHj_ge8 : 8 ≤ H_j := by linarith only [hHprev, hγ]
  have hpj_nn : 0 ≤ p_j := by
    have hlog : 0 ≤ Real.log H_j := Real.log_nonneg (by linarith only [hHj_ge8])
    exact Real.rpow_nonneg hlog P
  have hY_ge1 : 1 ≤ Y := Real.one_le_exp (Real.rpow_nonneg hpj_nn _)
  have hY_pos : 0 < Y := by linarith only [hY_ge1]
  -- Stage 1: apply `connected_subset_weight_sum_le` to marked primitive weights `a1`
  let mult1 : ι → ℝ := fun i => if isSeeded i then Y else 1
  have hmult1_ge1 : ∀ i, 1 ≤ mult1 i := fun i => by
    dsimp only [mult1]; split_ifs <;> linarith only [hY_ge1]
  let a1 : ι → ℝ := fun i => mult1 i * w1_unw i
  have ha1_nn : ∀ i, 0 ≤ a1 i := fun i =>
    mul_nonneg (by linarith only [hmult1_ge1 i]) (mul_nonneg (hm_prim i) (Real.exp_pos _).le)
  have hhit_a1 : ∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i), a1 i * Real.exp (s i) ≤ ε := fun x => by
    have hrew : ∀ i, a1 i * Real.exp (s i) =
        mult1 i * m_prim i * Real.exp ((B + 3) * s i) := fun i => by
      dsimp only [a1, w1_unw]
      calc mult1 i * (m_prim i * Real.exp ((B + 2) * s i)) * Real.exp (s i)
          = mult1 i * m_prim i * (Real.exp ((B + 2) * s i) * Real.exp (s i)) := by ring
        _ = mult1 i * m_prim i * Real.exp ((B + 3) * s i) := by
            rw [← Real.exp_add]; congr 2; ring
    simp_rw [hrew]
    exact hhit1 x
  have hstage1 := connected_subset_weight_sum_le supp s a1
    (by linarith only [hK]) hε (by linarith only [hKε]) hs ha1_nn hcard V_prim hhit_a1
  have hbg_le : ∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i), connSubsetWeightSum supp w1_unw V_prim i ≤ ε := by
    intro x
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hstage1.2 x)
    unfold connSubsetWeightSum
    refine Finset.sum_le_sum fun C _ => ?_
    refine Finset.prod_le_prod₀ (fun k _ => mul_nonneg (hm_prim k) (Real.exp_pos _).le)
      (fun k _ => ?_)
    have hw_nn : 0 ≤ w1_unw k := mul_nonneg (hm_prim k) (Real.exp_pos _).le
    calc w1_unw k = 1 * w1_unw k := (one_mul _).symm
      _ ≤ mult1 k * w1_unw k := mul_le_mul_of_nonneg_right (hmult1_ge1 k) hw_nn
  have hseed1_le : ∀ x : TorusSite m,
      ∑ i ∈ V_prim.filter (fun i => x ∈ supp i),
        seededConnSubsetWeightSum supp isSeeded w1_unw V_prim i ≤ ε / Y := by
    intro x
    rw [le_div_iff₀ hY_pos, mul_comm, Finset.mul_sum]
    refine le_trans ?_ (hstage1.2 x)
    refine Finset.sum_le_sum fun i _ => ?_
    unfold seededConnSubsetWeightSum connSubsetWeightSum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun C hC => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun C hC => by simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1, hC.2.2.1⟩)
        (fun C _ _ => Finset.prod_nonneg fun k _ => ha1_nn k))
    obtain ⟨j₀, hj₀C, hj₀S⟩ := (Finset.mem_filter.mp hC).2.2.2
    have hprod_factor : ∏ k ∈ C, a1 k = (∏ k ∈ C, mult1 k) * ∏ k ∈ C, w1_unw k :=
      Finset.prod_mul_distrib
    rw [hprod_factor]
    have hY_le_prod : Y ≤ ∏ k ∈ C, mult1 k := by
      rw [← Finset.mul_prod_erase C mult1 hj₀C]
      have hmj : mult1 j₀ = Y := by dsimp only [mult1]; simp [hj₀S]
      have hrest : 1 ≤ ∏ k ∈ C.erase j₀, mult1 k := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (s := C.erase j₀) (f := fun _ => (1 : ℝ)) (g := mult1)
            (fun _ _ => zero_le_one) (fun k _ => hmult1_ge1 k)
      rw [hmj]
      nlinarith only [hY_pos, hrest]
    exact mul_le_mul_of_nonneg_right hY_le_prod
      (Finset.prod_nonneg fun k _ => mul_nonneg (hm_prim k) (Real.exp_pos _).le)
  -- Stage 2: apply `connected_subset_weight_sum_le` on `V_tot : Finset (ι_s ⊕ κ)`
  have hcap := two_stage_connected_cover_renewal_cap hK hε hKε hP hγ hHprev
  let q : ℝ := ε * (1 + Real.exp ε)
  let s_tot : (ι_s ⊕ κ) → ℝ := Sum.elim s_s s_c
  let mult2 : (ι_s ⊕ κ) → ℝ := fun u => if isSeed2 u then Y else 1
  have hmult2_ge1 : ∀ u, 1 ≤ mult2 u := fun u => by
    dsimp only [mult2]; split_ifs <;> linarith only [hY_ge1]
  let a2 : (ι_s ⊕ κ) → ℝ := fun u => mult2 u * w2_unw u
  have hs_tot : ∀ u, 0 ≤ s_tot u := fun u => by
    cases u with
    | inl i => exact hss i
    | inr j => exact hsc j
  have hcard_tot : ∀ u, ((supp_tot u).card : ℝ) ≤ K * s_tot u := fun u => by
    cases u with
    | inl i => exact hcards i
    | inr j => exact hcardc j
  have hw2_nn : ∀ u, 0 ≤ w2_unw u := fun u => by
    cases u with
    | inl i => exact mul_nonneg (hw_seed i) (Real.exp_pos _).le
    | inr j => exact mul_nonneg (hw_corr j) (Real.exp_pos _).le
  have ha2_nn : ∀ u, 0 ≤ a2 u := fun u =>
    mul_nonneg (by linarith only [hmult2_ge1 u]) (hw2_nn u)
  have hdisj_tot : Disjoint (V_seed.map Function.Embedding.inl) (V_corr.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    rcases Finset.mem_map.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨j, _, h⟩
    simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply] at h
    cases h
  have hhit_a2 : ∀ x : TorusSite m,
      ∑ u ∈ V_tot.filter (fun u => x ∈ supp_tot u), a2 u * Real.exp (s_tot u) ≤ q := by
    intro x
    have hfilt : V_tot.filter (fun u => x ∈ supp_tot u) =
        (V_seed.filter (fun i => x ∈ supp_s i)).map Function.Embedding.inl ∪
        (V_corr.filter (fun j => x ∈ supp_c j)).map Function.Embedding.inr := by
      ext u; cases u with
      | inl i => simp [V_tot, supp_tot]
      | inr j => simp [V_tot, supp_tot]
    have hdisj_f : Disjoint ((V_seed.filter (fun i => x ∈ supp_s i)).map Function.Embedding.inl)
        ((V_corr.filter (fun j => x ∈ supp_c j)).map Function.Embedding.inr) :=
      Disjoint.mono (Finset.map_subset_map.mpr (Finset.filter_subset _ _))
        (Finset.map_subset_map.mpr (Finset.filter_subset _ _)) hdisj_tot
    rw [hfilt, Finset.sum_union hdisj_f, Finset.sum_map, Finset.sum_map]
    have hleft : ∑ i ∈ V_seed.filter (fun i => x ∈ supp_s i),
        a2 (Sum.inl i) * Real.exp (s_tot (Sum.inl i)) ≤ ε := by
      have hrew : ∀ i, a2 (Sum.inl i) * Real.exp (s_tot (Sum.inl i)) =
          Y * (w_seed i * Real.exp ((B + 1) * s_s i)) := fun i => by
        dsimp only [a2, mult2, isSeed2, w2_unw, s_tot]
        simp only [Sum.elim_inl, ↓reduceIte]
        calc Y * (w_seed i * Real.exp (B * s_s i)) * Real.exp (s_s i)
            = Y * (w_seed i * (Real.exp (B * s_s i) * Real.exp (s_s i))) := by ring
          _ = Y * (w_seed i * Real.exp ((B + 1) * s_s i)) := by
              rw [← Real.exp_add]; congr 3; ring
      simp_rw [hrew]
      rw [← Finset.mul_sum]
      have h1 := mul_le_mul_of_nonneg_left (hhit_seed x) hY_pos.le
      rwa [mul_div_cancel₀ _ hY_pos.ne'] at h1
    have hright : ∑ j ∈ V_corr.filter (fun j => x ∈ supp_c j),
        a2 (Sum.inr j) * Real.exp (s_tot (Sum.inr j)) ≤ Real.exp ε * ε := by
      have hrew : ∀ j, a2 (Sum.inr j) * Real.exp (s_tot (Sum.inr j)) =
          w_corr j * Real.exp ((B + 1) * s_c j) := fun j => by
        dsimp only [a2, mult2, isSeed2, w2_unw, s_tot]
        simp only [Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, one_mul]
        rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
      simp_rw [hrew]
      exact hhit_corr x
    have hq_eq : ε + Real.exp ε * ε = q := by dsimp only [q]; ring
    simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply]
    linarith only [hleft, hright, hq_eq]
  have hstage2 := connected_subset_weight_sum_le supp_tot s_tot a2
    (by linarith only [hK]) (mul_nonneg hε (by positivity)) hcap.2.1 hs_tot ha2_nn hcard_tot V_tot hhit_a2
  refine ⟨hbg_le, hseed1_le, fun x => ?_⟩
  have hseed2_qY : ∑ u ∈ V_tot.filter (fun u => x ∈ supp_tot u),
      seededConnSubsetWeightSum supp_tot isSeed2 w2_unw V_tot u ≤ q / Y := by
    rw [le_div_iff₀ hY_pos, mul_comm, Finset.mul_sum]
    refine le_trans ?_ (hstage2.2 x)
    refine Finset.sum_le_sum fun u _ => ?_
    unfold seededConnSubsetWeightSum connSubsetWeightSum
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun C hC => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun C hC => by simp only [Finset.mem_filter] at hC ⊢; exact ⟨hC.1, hC.2.1, hC.2.2.1⟩)
        (fun C _ _ => Finset.prod_nonneg fun k _ => ha2_nn k))
    obtain ⟨v₀, hv₀C, hv₀S⟩ := (Finset.mem_filter.mp hC).2.2.2
    have hprod_factor : ∏ k ∈ C, a2 k = (∏ k ∈ C, mult2 k) * ∏ k ∈ C, w2_unw k :=
      Finset.prod_mul_distrib
    rw [hprod_factor]
    have hY_le_prod : Y ≤ ∏ k ∈ C, mult2 k := by
      rw [← Finset.mul_prod_erase C mult2 hv₀C]
      have hmv : mult2 v₀ = Y := by dsimp only [mult2]; simp [hv₀S]
      have hrest : 1 ≤ ∏ k ∈ C.erase v₀, mult2 k := by
        simpa only [Finset.prod_const_one] using
          Finset.prod_le_prod₀ (s := C.erase v₀) (f := fun _ => (1 : ℝ)) (g := mult2)
            (fun _ _ => zero_le_one) (fun k _ => hmult2_ge1 k)
      rw [hmv]
      nlinarith only [hY_pos, hrest]
    exact mul_le_mul_of_nonneg_right hY_le_prod
      (Finset.prod_nonneg fun k _ => hw2_nn k)
  exact ⟨hseed2_qY.trans hcap.2.2.2.1, hseed2_qY.trans hcap.2.2.2.2⟩

/-- **Unconditional Cover Volume Upper Bound from Genuine Site-Hit Sum:**
if every label `γ ∈ Λ` has nonempty torus support `(supp γ).Nonempty` and the site-hit sum obeys
`∀ x : TorusSite m, ∑ γ ∈ Λ with x ∈ supp γ, |w γ| ≤ w_max`, then dropping compatibility
restrictions after taking absolute values yields
`|∑ F ∈ Λ_compat, ∏ γ ∈ F, w γ| ≤ ∑ F ∈ Λ_compat, ∏ γ ∈ F, |w γ| ≤ exp(w_max * m²)`! -/
public theorem cover_upper_of_site_hit_sum {m : ℕ} [NeZero m] {Pol : Type*} [DecidableEq Pol]
    (Λ : Finset Pol) (supp : Pol → Finset (TorusSite m)) (w : Pol → ℝ) {w_max : ℝ}
    (hnonempty : ∀ γ ∈ Λ, (supp γ).Nonempty)
    (hhit : ∀ x : TorusSite m, ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ), |w γ| ≤ w_max) :
    letI : DecidablePred (fun F : Finset Pol => ((F : Set Pol)).PairwiseDisjoint supp) :=
      Classical.decPred _
    let compat : Finset (Finset Pol) :=
      Λ.powerset.filter (fun F : Finset Pol => ((F : Set Pol)).PairwiseDisjoint supp)
    |∑ F ∈ compat, ∏ γ ∈ F, w γ| ≤ Real.exp (w_max * (m : ℝ) ^ 2) ∧
    ∑ F ∈ compat, ∏ γ ∈ F, |w γ| ≤ Real.exp (w_max * (m : ℝ) ^ 2) := by
  classical
  intro compat
  have habs_le : |∑ F ∈ compat, ∏ γ ∈ F, w γ| ≤ ∑ F ∈ compat, ∏ γ ∈ F, |w γ| := by
    calc |∑ F ∈ compat, ∏ γ ∈ F, w γ|
        ≤ ∑ F ∈ compat, |∏ γ ∈ F, w γ| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ F ∈ compat, ∏ γ ∈ F, |w γ| := Finset.sum_congr rfl fun F _ => Finset.abs_prod _ _
  have hdrop : ∑ F ∈ compat, ∏ γ ∈ F, |w γ| ≤ ∑ F ∈ Λ.powerset, ∏ γ ∈ F, |w γ| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have hprod_expand : ∑ F ∈ Λ.powerset, ∏ γ ∈ F, |w γ| = ∏ γ ∈ Λ, (|w γ| + 1) := by
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun F _ => by simp
  have hprod_exp : ∏ γ ∈ Λ, (|w γ| + 1) ≤ Real.exp (∑ γ ∈ Λ, |w γ|) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun γ _ => Real.add_one_le_exp |w γ|)
  have hsum_le : ∑ γ ∈ Λ, |w γ| ≤ w_max * (m : ℝ) ^ 2 := by
    have hpt : ∀ γ ∈ Λ, |w γ| ≤ ∑ x : TorusSite m, if x ∈ supp γ then |w γ| else 0 := fun γ hγ => by
      obtain ⟨x₀, hx₀⟩ := hnonempty γ hγ
      have h1 : |w γ| = if x₀ ∈ supp γ then |w γ| else 0 := by simp [hx₀]
      conv_lhs => rw [h1]
      exact Finset.single_le_sum (f := fun x => if x ∈ supp γ then |w γ| else 0)
        (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ x₀)
    calc ∑ γ ∈ Λ, |w γ|
        ≤ ∑ γ ∈ Λ, ∑ x : TorusSite m, if x ∈ supp γ then |w γ| else 0 := Finset.sum_le_sum hpt
      _ = ∑ x : TorusSite m, ∑ γ ∈ Λ, if x ∈ supp γ then |w γ| else 0 := Finset.sum_comm
      _ = ∑ x : TorusSite m, ∑ γ ∈ Λ.filter (fun γ => x ∈ supp γ), |w γ| :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ _x : TorusSite m, w_max := Finset.sum_le_sum fun x _ => hhit x
      _ = w_max * (m : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  have hmain : ∑ F ∈ compat, ∏ γ ∈ F, |w γ| ≤ Real.exp (w_max * (m : ℝ) ^ 2) :=
    hdrop.trans (hprod_expand ▸ hprod_exp.trans (Real.exp_le_exp.mpr hsum_le))
  exact ⟨habs_le.trans hmain, hmain⟩

/-! ### 4. Clamped-History Full-Band Extension, `h = 0` Derivative Bound & Period Transfer -/

/-- **Equal-History Slow-Variation Invariant (`u ≤ r |λ|`):**
for `0 ≤ q < 1`, `C ≥ 0`, `r := (1 - q) / (4 * (1 + C))`, `0 ≤ ε ≤ r * (1 - q) / 4`,
and `θ := C * r + ε`:
1. `0 < r`, `θ ≤ (1 - q) / 2`, `θ < 1 / 2`, and `q * r + ε ≤ (1 - θ) * r`;
2. Whenever `u ≤ r * |λ|`, `u' ≤ q * u + ε * |λ|`, and `|λ' - λ| ≤ C * u + ε * |λ|`:
   `(1 - θ) * |λ| ≤ |λ'| ≤ (1 + θ) * |λ|` AND `u' ≤ r * |λ'|`;
3. For a real coupling map `F` with `|(F b₂ - F b₁) - (b₂ - b₁)| ≤ C * u + ε * (b₂ - b₁)`
   on `b₁ ≤ b₂` (`u ≤ r * (b₂ - b₁)`), `(1 - θ) * (b₂ - b₁) ≤ F b₂ - F b₁ ≤ (1 + θ) * (b₂ - b₁)`! -/
public theorem slow_variation_step_invariant {q C ε : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hC : 0 ≤ C) (_hε0 : 0 ≤ ε)
    (hε_le : ε ≤ ((1 - q) / (4 * (1 + C))) * (1 - q) / 4) :
    let r : ℝ := (1 - q) / (4 * (1 + C))
    let θ : ℝ := C * r + ε
    0 < r ∧ θ ≤ (1 - q) / 2 ∧ θ < 1 / 2 ∧ q * r + ε ≤ (1 - θ) * r ∧
    (∀ u u' lam lam' : ℝ,
      u ≤ r * |lam| → u' ≤ q * u + ε * |lam| → |lam' - lam| ≤ C * u + ε * |lam| →
      (1 - θ) * |lam| ≤ |lam'| ∧ |lam'| ≤ (1 + θ) * |lam| ∧ u' ≤ r * |lam'|) ∧
    (∀ F : ℝ → ℝ, ∀ b₁ b₂ u : ℝ, b₁ ≤ b₂ → u ≤ r * (b₂ - b₁) →
      |(F b₂ - F b₁) - (b₂ - b₁)| ≤ C * u + ε * (b₂ - b₁) →
      (1 - θ) * (b₂ - b₁) ≤ F b₂ - F b₁ ∧ F b₂ - F b₁ ≤ (1 + θ) * (b₂ - b₁)) := by
  intro r θ
  have h1q : 0 < 1 - q := by linarith only [hq1]
  have h1q_le1 : 1 - q ≤ 1 := by linarith only [hq0]
  have h1C : 1 ≤ 1 + C := by linarith only [hC]
  have hr_pos : 0 < r := div_pos h1q (by positivity)
  have hCr : C * r ≤ (1 - q) / 4 := by
    dsimp only [r]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hC, h1q]
  have hε_q4 : ε ≤ (1 - q) / 4 := by
    have hr_le : r ≤ 1 := by
      dsimp only [r]; rw [div_le_one (by positivity)]; linarith only [h1q_le1, h1C]
    have h1 : r * (1 - q) / 4 ≤ 1 * (1 - q) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr_le h1q.le) (by norm_num)
    linarith only [hε_le, h1]
  have hθ_le : θ ≤ (1 - q) / 2 := by dsimp only [θ]; linarith only [hCr, hε_q4]
  have hθ_lt : θ < 1 / 2 := by
    have hCr_lt : C * r < (1 - q) / 4 := by
      dsimp only [r]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hC, h1q]
    have hε_le' : ε ≤ (1 - q) / 4 := hε_q4
    have hlt : θ < (1 - q) / 2 := by dsimp only [θ]; linarith only [hCr_lt, hε_le']
    linarith only [hlt, h1q_le1]
  have hqr_le : q * r + ε ≤ (1 - θ) * r := by
    have h1 : θ * r ≤ ((1 - q) / 2) * r := mul_le_mul_of_nonneg_right hθ_le hr_pos.le
    have h2 : ε ≤ ((1 - q) / 4) * r := by linarith only [hε_le]
    nlinarith only [h1, h2, h1q, hr_pos]
  refine ⟨hr_pos, hθ_le, hθ_lt, hqr_le, ?_, ?_⟩
  · intro u u' lam lam' hu hu' hlam'
    have hdiff : |lam' - lam| ≤ θ * |lam| := by
      dsimp only [θ]
      calc |lam' - lam| ≤ C * u + ε * |lam| := hlam'
        _ ≤ C * (r * |lam|) + ε * |lam| := add_le_add (mul_le_mul_of_nonneg_left hu hC) le_rfl
        _ = (C * r + ε) * |lam| := by ring
    have hlo_lam : (1 - θ) * |lam| ≤ |lam'| := by
      have htri : |lam| - |lam'| ≤ |lam' - lam| := by
        have := abs_sub_abs_le_abs_sub lam lam'
        rwa [abs_sub_comm] at this
      linarith only [htri, hdiff]
    have hhi_lam : |lam'| ≤ (1 + θ) * |lam| := by
      have htri : |lam'| - |lam| ≤ |lam' - lam| := abs_sub_abs_le_abs_sub lam' lam
      linarith only [htri, hdiff]
    have hu'_le : u' ≤ r * |lam'| := by
      calc u' ≤ q * u + ε * |lam| := hu'
        _ ≤ q * (r * |lam|) + ε * |lam| := add_le_add (mul_le_mul_of_nonneg_left hu hq0) le_rfl
        _ = (q * r + ε) * |lam| := by ring
        _ ≤ ((1 - θ) * r) * |lam| := mul_le_mul_of_nonneg_right hqr_le (abs_nonneg _)
        _ = r * ((1 - θ) * |lam|) := by ring
        _ ≤ r * |lam'| := mul_le_mul_of_nonneg_left hlo_lam hr_pos.le
    exact ⟨hlo_lam, hhi_lam, hu'_le⟩
  · intro F b₁ b₂ u hb hu hF
    have hdiff : |(F b₂ - F b₁) - (b₂ - b₁)| ≤ θ * (b₂ - b₁) := by
      dsimp only [θ]
      calc |(F b₂ - F b₁) - (b₂ - b₁)| ≤ C * u + ε * (b₂ - b₁) := hF
        _ ≤ C * (r * (b₂ - b₁)) + ε * (b₂ - b₁) :=
            add_le_add (mul_le_mul_of_nonneg_left hu hC) le_rfl
        _ = (C * r + ε) * (b₂ - b₁) := by ring
    have habs := abs_le.mp hdiff
    exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩

/-- **Nonexpansive Clamped Interval Inverse (`clamped_interval_inverse_extension`):**
given ANY `a ≤ c`, `α > 0`, and continuous `F : ℝ → ℝ` satisfying `α * (b₂ - b₁) ≤ F b₂ - F b₁`
for all `a ≤ b₁ ≤ b₂ ≤ c`, constructs a continuous clamped inverse `G : ℝ → ℝ` such that:
1. `∀ y, G y ∈ Set.Icc a c`,
2. `∀ b ∈ Set.Icc a c, G (F b) = b` (reproducing EVERY physical output, even outside the next band!),
3. `∀ y₁ y₂ : ℝ, |G y₁ - G y₂| ≤ α⁻¹ * |y₁ - y₂|` (preserving the slow-variation invariant globally!),
4. `Continuous G` (hence `Measurable G`). -/
public theorem clamped_interval_inverse_extension {a c α : ℝ} (hac : a ≤ c) (hα : 0 < α)
    (F : ℝ → ℝ) (hF_cont : ContinuousOn F (Set.Icc a c))
    (hF_mono : ∀ b₁ b₂ : ℝ, b₁ ∈ Set.Icc a c → b₂ ∈ Set.Icc a c → b₁ ≤ b₂ →
      α * (b₂ - b₁) ≤ F b₂ - F b₁) :
    ∃ G : ℝ → ℝ,
      (∀ y : ℝ, G y ∈ Set.Icc a c) ∧
      (∀ b ∈ Set.Icc a c, G (F b) = b) ∧
      (∀ y₁ y₂ : ℝ, |G y₁ - G y₂| ≤ α⁻¹ * |y₁ - y₂|) ∧
      Continuous G := by
  have hFa_le_Fc : F a ≤ F c := by
    have h1 := hF_mono a c ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hac
    nlinarith only [h1, hα, hac]
  let clamp : ℝ → ℝ := fun y => max (F a) (min (F c) y)
  have hclamp_mem : ∀ y : ℝ, clamp y ∈ Set.Icc (F a) (F c) := fun y => by
    dsimp only [clamp]
    exact ⟨le_max_left _ _, max_le hFa_le_Fc (min_le_left _ _)⟩
  have hclamp_nonexp : ∀ y₁ y₂ : ℝ, |clamp y₁ - clamp y₂| ≤ |y₁ - y₂| := fun y₁ y₂ => by
    dsimp only [clamp]
    have hmin_lip : ∀ u v w : ℝ, |min u v - min u w| ≤ |v - w| := fun u v w => by
      have hvw : v - w ≤ |v - w| := le_abs_self _
      have hwv : w - v ≤ |v - w| := by rw [abs_sub_comm]; exact le_abs_self _
      rw [abs_le]
      constructor
      · rcases le_total u v with h1 | h1 <;> rcases le_total u w with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; linarith only [abs_nonneg (v - w)]
        · rw [min_eq_left h1, min_eq_right h2]; linarith only [h1, h2, hvw, hwv]
        · rw [min_eq_right h1, min_eq_left h2]; linarith only [h1, h2, hvw, hwv]
        · rw [min_eq_right h1, min_eq_right h2]; linarith only [hvw, hwv]
      · rcases le_total u v with h1 | h1 <;> rcases le_total u w with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]; linarith only [abs_nonneg (v - w)]
        · rw [min_eq_left h1, min_eq_right h2]; linarith only [h1, h2, hvw, hwv]
        · rw [min_eq_right h1, min_eq_left h2]; linarith only [h1, h2, hvw, hwv]
        · rw [min_eq_right h1, min_eq_right h2]; linarith only [hvw, hwv]
    have hmax_lip : ∀ u v w : ℝ, |max u v - max u w| ≤ |v - w| := fun u v w => by
      have hvw : v - w ≤ |v - w| := le_abs_self _
      have hwv : w - v ≤ |v - w| := by rw [abs_sub_comm]; exact le_abs_self _
      rw [abs_le]
      constructor
      · rcases le_total u v with h1 | h1 <;> rcases le_total u w with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]; linarith only [hvw, hwv]
        · rw [max_eq_right h1, max_eq_left h2]; linarith only [h1, h2, hvw, hwv]
        · rw [max_eq_left h1, max_eq_right h2]; linarith only [h1, h2, hvw, hwv]
        · rw [max_eq_left h1, max_eq_left h2]; linarith only [abs_nonneg (v - w)]
      · rcases le_total u v with h1 | h1 <;> rcases le_total u w with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2]; linarith only [hvw, hwv]
        · rw [max_eq_right h1, max_eq_left h2]; linarith only [h1, h2, hvw, hwv]
        · rw [max_eq_left h1, max_eq_right h2]; linarith only [h1, h2, hvw, hwv]
        · rw [max_eq_left h1, max_eq_left h2]; linarith only [abs_nonneg (v - w)]
    exact (hmax_lip (F a) (min (F c) y₁) (min (F c) y₂)).trans (hmin_lip (F c) y₁ y₂)
  have hclamp_on : ∀ b ∈ Set.Icc a c, clamp (F b) = F b := fun b hb => by
    have h1 : F a ≤ F b := by
      have := hF_mono a b ⟨le_rfl, hac⟩ hb hb.1; nlinarith only [this, hα, hb.1]
    have h2 : F b ≤ F c := by
      have := hF_mono b c hb ⟨hac, le_rfl⟩ hb.2; nlinarith only [this, hα, hb.2]
    dsimp only [clamp]
    rw [min_eq_right h2, max_eq_right h1]
  have hsurj : ∀ y : ℝ, ∃ b ∈ Set.Icc a c, F b = clamp y := fun y =>
    intermediate_value_Icc hac hF_cont (hclamp_mem y)
  choose G hG_mem hG_eq using hsurj
  have hG_lip : ∀ y₁ y₂ : ℝ, |G y₁ - G y₂| ≤ α⁻¹ * |y₁ - y₂| := fun y₁ y₂ => by
    have hFG : α * |G y₁ - G y₂| ≤ |F (G y₁) - F (G y₂)| := by
      rcases le_total (G y₁) (G y₂) with h12 | h21
      · have h1 := hF_mono (G y₁) (G y₂) (hG_mem y₁) (hG_mem y₂) h12
        rw [abs_sub_comm (G y₁) (G y₂), abs_of_nonneg (sub_nonneg.mpr h12),
          abs_sub_comm (F (G y₁)) (F (G y₂)),
          abs_of_nonneg (by nlinarith only [h1, hα, h12])]
        exact h1
      · have h1 := hF_mono (G y₂) (G y₁) (hG_mem y₂) (hG_mem y₁) h21
        rw [abs_of_nonneg (sub_nonneg.mpr h21),
          abs_of_nonneg (by nlinarith only [h1, hα, h21])]
        exact h1
    rw [hG_eq y₁, hG_eq y₂] at hFG
    have h1 : α * |G y₁ - G y₂| ≤ |y₁ - y₂| := hFG.trans (hclamp_nonexp y₁ y₂)
    rw [inv_mul_eq_div, le_div_iff₀' hα]
    exact h1
  have hG_left : ∀ b ∈ Set.Icc a c, G (F b) = b := fun b hb => by
    have hFG : F (G (F b)) = F b := by rw [hG_eq (F b), hclamp_on b hb]
    have hzero : |G (F b) - b| = 0 := by
      have hα_le : α * |G (F b) - b| ≤ |F (G (F b)) - F b| := by
        rcases le_total (G (F b)) b with h12 | h21
        · have h1 := hF_mono (G (F b)) b (hG_mem (F b)) hb h12
          rw [abs_sub_comm (G (F b)) b, abs_of_nonneg (sub_nonneg.mpr h12),
            abs_sub_comm (F (G (F b))) (F b), abs_of_nonneg (by nlinarith only [h1, hα, h12])]
          exact h1
        · have h1 := hF_mono b (G (F b)) hb (hG_mem (F b)) h21
          rw [abs_of_nonneg (sub_nonneg.mpr h21), abs_of_nonneg (by nlinarith only [h1, hα, h21])]
          exact h1
      rw [hFG, sub_self, abs_zero] at hα_le
      nlinarith only [hα, hα_le, abs_nonneg (G (F b) - b)]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hG_cont : Continuous G := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨α * ε, mul_pos hα hε, fun y' hy' => ?_⟩
    rw [Real.dist_eq] at hy' ⊢
    calc |G y' - G y| ≤ α⁻¹ * |y' - y| := hG_lip y' y
      _ < α⁻¹ * (α * ε) := mul_lt_mul_of_pos_left hy' (inv_pos.mpr hα)
      _ = ε := by field_simp [hα.ne']
  exact ⟨G, hG_mem, hG_left, hG_lip, hG_cont⟩

/-- **Uniform `h = 0` Cover-Weight Derivative Bound:**
for `T > 0`, `T / 2 ≤ b`, and `D ≥ 0`:
`D * Real.exp (-b * D) ≤ (4 / (Real.exp 1 * T)) * Real.exp (-(T * D) / 4)`! -/
public theorem h0_cover_deriv_exp_bound {T b D : ℝ} (hT : 0 < T) (hb : T / 2 ≤ b) (hD : 0 ≤ D) :
    D * Real.exp (-b * D) ≤ (4 / (Real.exp 1 * T)) * Real.exp (-(T * D) / 4) := by
  have hsplit : Real.exp (-b * D) ≤ Real.exp (-(T * D) / 4) * Real.exp (-(T * D) / 4) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    nlinarith only [hb, hD]
  have hxe : ∀ x : ℝ, 0 ≤ x → x * Real.exp (-x) ≤ (Real.exp 1)⁻¹ := fun x _ => by
    have h1 : x ≤ Real.exp (x - 1) := by
      have := Real.add_one_le_exp (x - 1); linarith only [this]
    have h2 : x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    rw [← Real.exp_add] at h2
    have h3 : (x - 1) + -x = -1 := by ring
    rw [h3] at h2
    exact h2.trans_eq (Real.exp_neg 1)
  have hTD4 := hxe (T * D / 4) (by positivity)
  have hD_exp : D * Real.exp (-(T * D) / 4) ≤ 4 / (Real.exp 1 * T) := by
    have hrew : (T * D / 4) * Real.exp (-(T * D / 4)) =
        (T / 4) * (D * Real.exp (-(T * D) / 4)) := by
      have hneg : -(T * D / 4) = -(T * D) / 4 := by ring
      rw [hneg]; ring
    rw [hrew] at hTD4
    have hT4_pos : 0 < T / 4 := by positivity
    rw [le_div_iff₀ (mul_pos (Real.exp_pos 1) hT)]
    have hmul := mul_le_mul_of_nonneg_left hTD4 (by positivity : 0 ≤ 4 * Real.exp 1)
    have hL : 4 * Real.exp 1 * ((T / 4) * (D * Real.exp (-(T * D) / 4))) =
        D * Real.exp (-(T * D) / 4) * (Real.exp 1 * T) := by ring
    have hR : 4 * Real.exp 1 * (Real.exp 1)⁻¹ = 4 := by field_simp [(Real.exp_pos 1).ne']
    linarith only [hmul, hL, hR]
  calc D * Real.exp (-b * D)
      ≤ D * (Real.exp (-(T * D) / 4) * Real.exp (-(T * D) / 4)) :=
        mul_le_mul_of_nonneg_left hsplit hD
    _ = (D * Real.exp (-(T * D) / 4)) * Real.exp (-(T * D) / 4) := by ring
    _ ≤ (4 / (Real.exp 1 * T)) * Real.exp (-(T * D) / 4) :=
        mul_le_mul_of_nonneg_right hD_exp (Real.exp_pos _).le

/-- **Admitted-Period Transfer Across One Reference Step (`S → S + γ`):**
for `C_adm > 0`, `γ > 0`, `S ≥ max 8 γ`, dyadic `L = 2^q` with `6 ≤ L` (hence `8 ≤ L`),
`IsAdmittedPeriodAt C_adm S m` implies `IsAdmittedPeriodAt C_adm (S + γ) (m * L)`! -/
public theorem isAdmittedPeriodAt_step_transfer {C_adm γ S : ℝ} {m L : ℕ}
    (hCadm : 0 < C_adm) (hγ : 0 < γ) (hS8 : 8 ≤ S) (hSγ : γ ≤ S)
    (hL6 : 6 ≤ L) (hL_dy : ∃ q : ℕ, 1 ≤ q ∧ L = 2 ^ q)
    (hm : IsAdmittedPeriodAt C_adm S m) :
    IsAdmittedPeriodAt C_adm (S + γ) (m * L) := by
  rcases hm with ⟨⟨p, hp2, rfl⟩, hbound⟩
  rcases hL_dy with ⟨q, hq1, rfl⟩
  refine ⟨⟨p + q, by omega, by rw [pow_add]⟩, ?_⟩
  have hS_pos : 0 < S := by linarith only [hS8]
  have hlog2_le_S : Real.log 2 ≤ Real.log S := Real.log_le_log (by norm_num) (by linarith only [hS8])
  have hlog_add : Real.log (S + γ) ≤ 2 * Real.log S := by
    have h1 : S + γ ≤ 2 * S := by linarith only [hSγ]
    calc Real.log (S + γ) ≤ Real.log (2 * S) := Real.log_le_log (by positivity) h1
      _ = Real.log 2 + Real.log S := Real.log_mul (by norm_num) hS_pos.ne'
      _ ≤ 2 * Real.log S := by linarith only [hlog2_le_S]
  have hlogS_nn : 0 ≤ Real.log S := Real.log_nonneg (by linarith only [hS8])
  have hlog_add_nn : 0 ≤ Real.log (S + γ) := Real.log_nonneg (by linarith only [hS8, hγ])
  have hsq : (Real.log (S + γ)) ^ 2 ≤ 4 * (Real.log S) ^ 2 := by
    have h1 := pow_le_pow_left₀ hlog_add_nn hlog_add 2
    linarith only [h1]
  have hceil : Nat.ceil ((Real.log (S + γ)) ^ 2) ≤ 4 * Nat.ceil ((Real.log S) ^ 2) := by
    refine Nat.ceil_le.mpr ?_
    have hle : (Real.log S) ^ 2 ≤ (Nat.ceil ((Real.log S) ^ 2) : ℝ) := Nat.le_ceil _
    push_cast
    linarith only [hsq, hle]
  have hceil_r : (Nat.ceil ((Real.log (S + γ)) ^ 2) : ℝ) ≤
      (2 ^ q : ℝ) * (Nat.ceil ((Real.log S) ^ 2) : ℝ) := by
    have h4L : (4 : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ 2 ^ q by omega)
    have hcr : (Nat.ceil ((Real.log (S + γ)) ^ 2) : ℝ) ≤
        4 * (Nat.ceil ((Real.log S) ^ 2) : ℝ) := by exact_mod_cast hceil
    have hnn : 0 ≤ (Nat.ceil ((Real.log S) ^ 2) : ℝ) := Nat.cast_nonneg _
    have hpow_cast : ((2 ^ q : ℕ) : ℝ) = (2 ^ q : ℝ) := by push_cast; rfl
    rw [← hpow_cast]
    nlinarith only [hcr, h4L, hnn]
  have hcast : ((2 ^ p * 2 ^ q : ℕ) : ℝ) = ((2 ^ p : ℕ) : ℝ) * (2 ^ q : ℝ) := by push_cast; rfl
  rw [hcast]
  calc C_adm * (Nat.ceil ((Real.log (S + γ)) ^ 2) : ℝ)
      ≤ C_adm * ((2 ^ q : ℝ) * (Nat.ceil ((Real.log S) ^ 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hceil_r hCadm.le
    _ = (C_adm * (Nat.ceil ((Real.log S) ^ 2) : ℝ)) * (2 ^ q : ℝ) := by ring
    _ ≤ ((2 ^ p : ℕ) : ℝ) * (2 ^ q : ℝ) := mul_le_mul_of_nonneg_right hbound (by positivity)

end PCMMassGap
