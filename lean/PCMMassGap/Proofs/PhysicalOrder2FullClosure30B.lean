-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.TorusPeriodizedOperators30B
public import PCMMassGap.Proofs.MultiLayerLaplace30B
public import PCMMassGap.Proofs.GaussianWickAndSchur30B
public import PCMMassGap.Proofs.KineticCompensationAndBulkDrift30B
public import PCMMassGap.Proofs.DihedralPacketAndSchurCov30B
public import PCMMassGap.Proofs.FullCoeffSpace30B
public import PCMMassGap.Proofs.SubstRawTraceAndBulkOrder2_30B
public import PCMMassGap.Proofs.WickContractionWinding30B
public import PCMMassGap.Proofs.Order2BulkSourceAndCommonL30B
public import PCMMassGap.Proofs.PhysicalOrder2DriftBridge30B
public import PCMMassGap.Proofs.CovarianceHistoryAndSourceEval30B
public import PCMMassGap.Proofs.PhysicalMatrixSquareSource30B
public import PCMMassGap.Proofs.PhysicalOrder2GaussianExpect30B
public import PCMMassGap.Proofs.PhysicalOrder2LayerTelescope30B
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Physical Order-2 Quartic Pipeline: Polarization, Fresh Quartic, Canonical Orbit & Bulk Contraction

Pure-Lean formalization (standard axioms only) of the degree-4 bulk quartic pipeline in the
Section 4 order-2 drift calibration (`v1.tex §§3–4`):

1. **Single Fixed Symmetric 4-Tensor & 4-Call `gauss_lie_sq_inner_lin` Polarization (proved):**
   - Defines `symProd U V = (1/2) (U V + V U)` and `symQuarticTensor U₁ U₂ U₃ U₄ = ⟨U₁ ∘ U₂, U₃ ∘ U₄⟩`.
   - Proves exact polarization `F = (1/16) ∑_{ε, η ∈ {±1}} ε η ⟨(U₁ + ε U₂)², (U₃ + η U₄)²⟩`,
     nonnegativity `0 ≤ ⟨A², B²⟩` for skew-Hermitian `A, B`, and applies `gauss_lie_sq_inner_lin`
     4 times on any color-diagonal Gaussian precision `colorDiagMat e A` to get BOTH the exact
     expectation `Φ(B) = J B₁₂ B₃₄ + (W / 4)(B₁₃ B₂₄ + B₁₄ B₂₃)` AND the uniform dominated bound
     `E[|F(U)|] ≤ 4 V² (J + W / 2)`.
   - On the one-pin multi-layer stack (`multiLayerFullMatrix spec m s eIdx`), proves uniform
     layer integrability/bounds AND the exact Schur-step quartic increment expectation for any
     scalar-lifted quartic list `liftColorQuart T c4` without conditional integration.
2. **Fresh Quartic `S4_fresh`, Canonical Quartic Orbit `V4_bulk`, Contraction `quarticToQuadContr`,
   Exact Zero-Winding Identities & Schur-Step Bulk Comparison (proved):**
   - Constructs `S4_fresh` at quarter rate `σ = fam.m_op / 4` with uniform norm and `L^{-h}`
     history bounds, and proves the exact zero-winding torus identity
     `stepSchurFreshQuart_eq_evalTorusQuart_S4_fresh`.
   - Constructs the canonical quartic orbit `V4_bulk` with uniform norm bound `≤ 2 S4FreshNormConst`
     and `2^{-h}` history convergence (`V4_bulk_hist_diff_le`) via the quarter-rate substitution
     history estimate `fullHigherSubstOp_hist_diff_le`.
   - Constructs the six-pair quartic-to-quadratic contraction `quarticToQuadContr` in
     `FullQuadCoeffSpace (fam.m_op / 2)` (with uniform norm, `L^{-h}` history, and `2^{-h}`
     composed orbit bounds), the generalized zero-winding substitution `evalTorusQuart_subst_eq_gen`,
     and the Schur-step bulk comparison `evalTorusQuart_schur_step_bulk_cmp`.
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Topology ENNReal
open MeasureTheory ProbabilityTheory Filter

/-! ### 0. Syntactic Integral Helpers (avoiding `whnf` unfolding of `centeredGaussProb`) -/

private lemma integral_add_fun_pfc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x + g x) ∂μ = (∫ x, f x ∂μ) + ∫ x, g x ∂μ := integral_add hf hg

private lemma integral_sub_fun_pfc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, (f x - g x) ∂μ = (∫ x, f x ∂μ) - ∫ x, g x ∂μ := integral_sub hf hg

private lemma integrable_add_fun_pfc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ := hf.add hg

private lemma integrable_sub_fun_pfc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ := hf.sub hg

/-! ### 1. Single Fixed Symmetric 4-Tensor & 4-Call `gauss_lie_sq_inner_lin` Polarization -/

/-- Symmetrized matrix product `U ∘ V = (U V + V U) / 2`. -/
public noncomputable def symProd {N : ℕ} (U V : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (U * V + V * U)

/-- Single fixed symmetric 4-tensor `F(U₁, U₂, U₃, U₄) = ⟨U₁ ∘ U₂, U₃ ∘ U₄⟩`. -/
public noncomputable def symQuarticTensor {N : ℕ}
    (U₁ U₂ U₃ U₄ : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  frobInner (symProd U₁ U₂) (symProd U₃ U₄)

/-- Scalar lift of a degree-4 path coefficient list into color-indexed degree-4 coefficients
using the single fixed 4-tensor `symQuarticTensor`. -/
public noncomputable def liftColorQuart {M : PCMGroupRep} {σ : ℝ}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c4 : FullPathCoeffSpace 4 σ) : (Fin 4 → Fin M.dim) → FullPathCoeffSpace 4 σ :=
  fun a => weightedL1Smul (symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))) c4

private lemma symProd_self_pfc {N : ℕ} (U : Matrix (Fin N) (Fin N) ℂ) :
    symProd U U = U ^ 2 := by
  unfold symProd
  rw [sq, ← two_smul ℂ (U * U), smul_smul]
  have h1 : (((1 / 2 : ℝ) : ℂ) * (2 : ℂ)) = 1 := by push_cast; norm_num
  rw [h1, one_smul]

private lemma symProd_polarize_pfc {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    ((1 / 4 : ℝ) : ℂ) • ((A + B) ^ 2 - (A - B) ^ 2) = symProd A B := by
  unfold symProd
  have hdiff : (A + B) ^ 2 - (A - B) ^ 2 = (2 : ℂ) • (A * B + B * A) := by
    rw [sq, sq, smul_add, two_smul, two_smul]
    noncomm_ring
  rw [hdiff, smul_smul]
  congr 1
  push_cast; norm_num

private lemma frobInner_smul_left_pfc {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((c : ℂ) • A) B = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma frobInner_smul_right_pfc {N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((c : ℂ) • B) = c * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma frobInner_add_left_pfc {N : ℕ} (A₁ A₂ B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  unfold frobInner
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_left_pfc {N : ℕ} (A₁ A₂ B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  unfold frobInner
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_add_right_pfc {N : ℕ} (A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  unfold frobInner
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sub_right_pfc {N : ℕ} (A B₁ B₂ : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  unfold frobInner
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]

private lemma frobInner_sum_left_pfc {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_left_pfc, ih, Finset.sum_insert ha]

private lemma frobInner_sum_right_pfc {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobInner_add_right_pfc, ih, Finset.sum_insert ha]

private lemma frobNormSq_nonneg_pfc {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  have hsum : (Aᴴ * A).trace.re = ∑ i : Fin N, ∑ j : Fin N, Complex.normSq (A j i) := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Exact 4-term polarization identity expressing `symQuarticTensor U₁ U₂ U₃ U₄` purely in terms
of `frobInner (A ^ 2) (B ^ 2)`. -/
public theorem symQuarticTensor_polarize {N : ℕ}
    (U₁ U₂ U₃ U₄ : Matrix (Fin N) (Fin N) ℂ) :
    symQuarticTensor U₁ U₂ U₃ U₄ =
      (1 / 16 : ℝ) *
        (frobInner ((U₁ + U₂) ^ 2) ((U₃ + U₄) ^ 2) -
         frobInner ((U₁ + U₂) ^ 2) ((U₃ - U₄) ^ 2) -
         frobInner ((U₁ - U₂) ^ 2) ((U₃ + U₄) ^ 2) +
         frobInner ((U₁ - U₂) ^ 2) ((U₃ - U₄) ^ 2)) := by
  unfold symQuarticTensor
  rw [← symProd_polarize_pfc U₁ U₂, ← symProd_polarize_pfc U₃ U₄,
    frobInner_smul_left_pfc, frobInner_smul_right_pfc,
    frobInner_sub_left_pfc, frobInner_sub_right_pfc, frobInner_sub_right_pfc]
  ring

/-- For skew-Hermitian matrices `A, B`, `frobInner (A ^ 2) (B ^ 2) = frobNormSq (A * B) ≥ 0`. -/
public theorem frobInner_sq_nonneg_of_skew {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    0 ≤ frobInner (A ^ 2) (B ^ 2) := by
  have heq : frobInner (A ^ 2) (B ^ 2) = frobNormSq (A * B) := by
    unfold frobNormSq frobInner
    rw [sq, sq, Matrix.conjTranspose_mul, hA, neg_mul, mul_neg, neg_neg,
      Matrix.conjTranspose_mul, hA, hB, neg_mul, mul_neg, neg_neg]
    have htr : ((A * A) * (B * B)).trace = ((B * A) * (A * B)).trace := by
      have h1 : (A * A) * (B * B) = (A * A * B) * B := by simp only [Matrix.mul_assoc]
      have h2 : (B * A) * (A * B) = B * (A * A * B) := by simp only [Matrix.mul_assoc]
      rw [h1, h2, Matrix.trace_mul_comm]
    rw [htr]
  rw [heq]
  exact frobNormSq_nonneg_pfc (A * B)

/-- Exact multilinearity expansion of `symQuarticTensor` in an orthonormal Lie frame `T`. -/
public lemma symQuarticTensor_span_expand {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v : Fin 4 → Fin M.dim → ℝ) :
    symQuarticTensor
      (∑ a : Fin M.dim, (v 0 a : ℂ) • T a)
      (∑ a : Fin M.dim, (v 1 a : ℂ) • T a)
      (∑ a : Fin M.dim, (v 2 a : ℂ) • T a)
      (∑ a : Fin M.dim, (v 3 a : ℂ) • T a) =
    ∑ a : Fin 4 → Fin M.dim,
      symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * ∏ k : Fin 4, v k (a k) := by
  have hsp : ∀ (u w : Fin M.dim → ℝ),
      symProd (∑ a : Fin M.dim, (u a : ℂ) • T a) (∑ b : Fin M.dim, (w b : ℂ) • T b) =
        ∑ a : Fin M.dim, ∑ b : Fin M.dim, ((u a * w b : ℝ) : ℂ) • symProd (T a) (T b) := by
    intro u w
    unfold symProd
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun b a => ((w b : ℂ) • T b) * ((u a : ℂ) • T a)),
      ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm (w b : ℂ) (u a : ℂ), ← smul_add, smul_smul, smul_smul,
      Complex.ofReal_mul]
    congr 1; ring
  unfold symQuarticTensor
  rw [hsp (v 0) (v 1), hsp (v 2) (v 3), frobInner_sum_left_pfc]
  have hL : (∑ a0 : Fin M.dim, frobInner (∑ a1 : Fin M.dim, ((v 0 a0 * v 1 a1 : ℝ) : ℂ) • symProd (T a0) (T a1))
        (∑ a2 : Fin M.dim, ∑ a3 : Fin M.dim, ((v 2 a2 * v 3 a3 : ℝ) : ℂ) • symProd (T a2) (T a3))) =
      ∑ a0 : Fin M.dim, ∑ a1 : Fin M.dim, ∑ a2 : Fin M.dim, ∑ a3 : Fin M.dim,
        frobInner (symProd (T a0) (T a1)) (symProd (T a2) (T a3)) *
          (v 0 a0 * v 1 a1 * v 2 a2 * v 3 a3) := by
    refine Finset.sum_congr rfl fun a0 _ => ?_
    rw [frobInner_sum_left_pfc]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [frobInner_sum_right_pfc]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    rw [frobInner_sum_right_pfc]
    refine Finset.sum_congr rfl fun a3 _ => ?_
    rw [frobInner_smul_left_pfc, frobInner_smul_right_pfc]; ring
  rw [hL]
  let e4 : (Fin 4 → Fin M.dim) ≃ Fin M.dim × Fin M.dim × Fin M.dim × Fin M.dim :=
    { toFun := fun a => (a 0, a 1, a 2, a 3)
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
      left_inv := fun a => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  rw [← e4.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ =>
    Finset.sum_congr rfl fun a2 _ => Finset.sum_congr rfl fun a3 _ => ?_
  rw [Fin.prod_univ_four]
  simp only [e4, Equiv.coe_fn_symm_mk]

private lemma quadForm_psd_and_cs_pfc {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f]
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) {c_min : ℝ} (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1) :
    (∀ i j, C i j = C j i) ∧
    (∀ u : ι_f → ℝ, 0 ≤ ∑ i : ι_f, ∑ j : ι_f, u i * u j * C i j) ∧
    (∀ u v : ι_f → ℝ,
      (∑ i : ι_f, ∑ j : ι_f, u i * v j * C i j) ^ 2 ≤
        (∑ i : ι_f, ∑ j : ι_f, u i * u j * C i j) *
        (∑ i : ι_f, ∑ j : ι_f, v i * v j * C i j)) := by
  have hA_symm : Aᵀ = A := by
    ext i j
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hCT : Cᵀ = C := by
    have hAT_CT : Cᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hAC, Matrix.transpose_one]
    rw [hA_symm] at hAT_CT
    calc Cᵀ = Cᵀ * 1 := (Matrix.mul_one _).symm
      _ = Cᵀ * (A * C) := by rw [hAC]
      _ = (Cᵀ * A) * C := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * C := by rw [hAT_CT]
      _ = C := Matrix.one_mul _
  have hC_symm : ∀ i j, C i j = C j i := fun i j => (congrFun (congrFun hCT i) j).symm
  have hquad_eq : ∀ u v : ι_f → ℝ,
      (∑ i : ι_f, ∑ j : ι_f, u i * v j * C i j) = dotProduct u (C *ᵥ v) := fun u v => by
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  have hpsd : ∀ u : ι_f → ℝ, 0 ≤ ∑ i : ι_f, ∑ j : ι_f, u i * u j * C i j := by
    intro u
    rw [hquad_eq u u]
    have hdot : dotProduct u (C *ᵥ u) = dotProduct (C *ᵥ u) (A *ᵥ (C *ᵥ u)) := by
      rw [Matrix.mulVec_mulVec, hAC, Matrix.one_mulVec, dotProduct_comm]
    rw [hdot]
    exact le_trans (mul_nonneg hc_pos.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hlo (C *ᵥ u))
  refine ⟨hC_symm, hpsd, fun u v => ?_⟩
  let a := ∑ i : ι_f, ∑ j : ι_f, u i * u j * C i j
  let b := ∑ i : ι_f, ∑ j : ι_f, u i * v j * C i j
  let c := ∑ i : ι_f, ∑ j : ι_f, v i * v j * C i j
  have ha : 0 ≤ a := hpsd u
  have hc : 0 ≤ c := hpsd v
  have hpoly : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := by
    intro t
    have h1 := hpsd (fun i => u i + t * v i)
    have hexp : (∑ i : ι_f, ∑ j : ι_f, (u i + t * v i) * (u j + t * v j) * C i j) =
        a + 2 * t * b + t ^ 2 * c := by
      have hsym : (∑ i : ι_f, ∑ j : ι_f, v i * u j * C i j) = b := by
        dsimp only [b]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hC_symm j i]; ring
      have hterm : ∀ i j : ι_f, (u i + t * v i) * (u j + t * v j) * C i j =
          u i * u j * C i j + t * (u i * v j * C i j) + t * (v i * u j * C i j) +
          t ^ 2 * (v i * v j * C i j) := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsym]; ring
    linarith
  change b ^ 2 ≤ a * c
  by_cases hc0 : c = 0
  · rw [hc0, mul_zero]
    have hb0 : b = 0 := by
      by_contra hne
      have h1 := hpoly (-(a + 1) / (2 * b))
      rw [hc0, mul_zero, add_zero] at h1
      have hcalc : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
      linarith
    rw [hb0]; norm_num
  · have hc_pos' : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have h1 := hpoly (-b / c)
    have hmul : 0 ≤ c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) := mul_nonneg hc_pos'.le h1
    have hcalc : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hc_pos'.ne']; ring
    linarith

/-- **4-Call Polarized Gaussian Quartic Formula & Uniform Dominated Bound:**
applying `gauss_lie_sq_inner_lin` 4 times on `colorDiagMat e A` yields BOTH:
1. Exact expectation `∫ symQuarticTensor(U₁, U₂, U₃, U₄) = J B₁₂ B₃₄ + (W/4)(B₁₃ B₂₄ + B₁₄ B₂₃)`,
2. Uniform dominated bound `∫ |symQuarticTensor(U₁, U₂, U₃, U₄)| ≤ 4 V² (J + W/2)` whenever
   `B(c_k, c_k) ≤ V` for all `k : Fin 4` (uniform in offsets, enabling `integral_tsum`!). -/
public theorem gauss_symQuarticTensor_lin (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (A C : Matrix ι_f ι_f ℝ) (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1) (c₁ c₂ c₃ c₄ : ι_f → ℝ) :
    let Q_full := colorDiagMat e A
    let μ := centeredGaussProb Q_full
    let U : (ι_f → ℝ) → (Fin N → ℝ) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun c z => ∑ i : ι_f, (c i : ℂ) • gaussLieField T e z i
    let B : (ι_f → ℝ) → (ι_f → ℝ) → ℝ :=
      fun u v => ∑ i : ι_f, ∑ j : ι_f, u i * v j * C i j
    Integrable (fun z => symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)) μ ∧
    (∫ z, symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z) ∂μ =
      lieCasimirSqNorm T * (B c₁ c₂ * B c₃ c₄) +
      (lieAnticommSqSum T / 4) * (B c₁ c₃ * B c₂ c₄ + B c₁ c₄ * B c₂ c₃)) ∧
    (∀ V : ℝ, 0 ≤ V →
      B c₁ c₁ ≤ V → B c₂ c₂ ≤ V → B c₃ c₃ ≤ V → B c₄ c₄ ≤ V →
      ∫ z, |symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)| ∂μ ≤
        4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) := by
  intro Q_full μ U B
  obtain ⟨hC_symm, hB_psd, hB_cs⟩ := quadForm_psd_and_cs_pfc A C hA hc_pos hlo hAC
  have hB_symm : ∀ u v, B u v = B v u := fun u v => by
    dsimp only [B]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hC_symm j i]; ring
  have hB_add_l : ∀ u₁ u₂ v, B (fun i => u₁ i + u₂ i) v = B u₁ v + B u₂ v := fun u₁ u₂ v => by
    dsimp only [B]
    simp_rw [add_mul, Finset.sum_add_distrib]
  have hB_sub_l : ∀ u₁ u₂ v, B (fun i => u₁ i - u₂ i) v = B u₁ v - B u₂ v := fun u₁ u₂ v => by
    dsimp only [B]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hB_add_r : ∀ u v₁ v₂, B u (fun j => v₁ j + v₂ j) = B u v₁ + B u v₂ := fun u v₁ v₂ => by
    rw [hB_symm, hB_add_l, hB_symm v₁ u, hB_symm v₂ u]
  have hB_sub_r : ∀ u v₁ v₂, B u (fun j => v₁ j - v₂ j) = B u v₁ - B u v₂ := fun u v₁ v₂ => by
    rw [hB_symm, hB_sub_l, hB_symm v₁ u, hB_symm v₂ u]
  have hU_add : ∀ u v z, U (fun i => u i + v i) z = U u z + U v z := fun u v z => by
    dsimp only [U]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_add, add_smul]
  have hU_sub : ∀ u v z, U (fun i => u i - v i) z = U u z - U v z := fun u v z => by
    dsimp only [U]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by rw [Complex.ofReal_sub, sub_smul]
  have hU_skew : ∀ (c : ι_f → ℝ) (z : Fin N → ℝ), (U c z)ᴴ = -U c z := by
    intro c z; dsimp only [U]
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_neg]
    congr 1
    unfold gaussLieField
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
  let pp := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC
    (fun i => c₁ i + c₂ i) (fun i => c₃ i + c₄ i)
  let pm := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC
    (fun i => c₁ i + c₂ i) (fun i => c₃ i - c₄ i)
  let mp := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC
    (fun i => c₁ i - c₂ i) (fun i => c₃ i + c₄ i)
  let mm := gauss_lie_sq_inner_lin M T hskew e A C hA c_min hc_pos hlo hAC
    (fun i => c₁ i - c₂ i) (fun i => c₃ i - c₄ i)
  let Hpp : (Fin N → ℝ) → ℝ := fun z => frobInner ((U (fun i => c₁ i + c₂ i) z) ^ 2) ((U (fun i => c₃ i + c₄ i) z) ^ 2)
  let Hpm : (Fin N → ℝ) → ℝ := fun z => frobInner ((U (fun i => c₁ i + c₂ i) z) ^ 2) ((U (fun i => c₃ i - c₄ i) z) ^ 2)
  let Hmp : (Fin N → ℝ) → ℝ := fun z => frobInner ((U (fun i => c₁ i - c₂ i) z) ^ 2) ((U (fun i => c₃ i + c₄ i) z) ^ 2)
  let Hmm : (Fin N → ℝ) → ℝ := fun z => frobInner ((U (fun i => c₁ i - c₂ i) z) ^ 2) ((U (fun i => c₃ i - c₄ i) z) ^ 2)
  have hpp_int : Integrable Hpp μ := pp.1
  have hpm_int : Integrable Hpm μ := pm.1
  have hmp_int : Integrable Hmp μ := mp.1
  have hmm_int : Integrable Hmm μ := mm.1
  have hpol : (fun z => symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)) =
      fun z => (1 / 16 : ℝ) * (Hpp z - Hpm z - Hmp z + Hmm z) := by
    funext z
    rw [symQuarticTensor_polarize]
    dsimp only [Hpp, Hpm, Hmp, Hmm]
    rw [hU_add c₁ c₂ z, hU_sub c₁ c₂ z, hU_add c₃ c₄ z, hU_sub c₃ c₄ z]
  have hint : Integrable (fun z => symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)) μ := by
    rw [hpol]
    exact (integrable_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc hpp_int hpm_int) hmp_int) hmm_int).const_mul (1 / 16 : ℝ)
  have hexp : ∫ z, symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z) ∂μ =
      lieCasimirSqNorm T * (B c₁ c₂ * B c₃ c₄) +
      (lieAnticommSqSum T / 4) * (B c₁ c₃ * B c₂ c₄ + B c₁ c₄ * B c₂ c₃) := by
    rw [hpol, integral_const_mul,
      integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc hpp_int hpm_int) hmp_int) hmm_int,
      integral_sub_fun_pfc (integrable_sub_fun_pfc hpp_int hpm_int) hmp_int,
      integral_sub_fun_pfc hpp_int hpm_int]
    have e1 : ∫ z, Hpp z ∂μ =
        B (fun i => c₁ i + c₂ i) (fun i => c₁ i + c₂ i) *
        B (fun i => c₃ i + c₄ i) (fun i => c₃ i + c₄ i) * lieCasimirSqNorm T +
        (B (fun i => c₁ i + c₂ i) (fun i => c₃ i + c₄ i)) ^ 2 * (lieAnticommSqSum T / 2) := pp.2
    have e2 : ∫ z, Hpm z ∂μ =
        B (fun i => c₁ i + c₂ i) (fun i => c₁ i + c₂ i) *
        B (fun i => c₃ i - c₄ i) (fun i => c₃ i - c₄ i) * lieCasimirSqNorm T +
        (B (fun i => c₁ i + c₂ i) (fun i => c₃ i - c₄ i)) ^ 2 * (lieAnticommSqSum T / 2) := pm.2
    have e3 : ∫ z, Hmp z ∂μ =
        B (fun i => c₁ i - c₂ i) (fun i => c₁ i - c₂ i) *
        B (fun i => c₃ i + c₄ i) (fun i => c₃ i + c₄ i) * lieCasimirSqNorm T +
        (B (fun i => c₁ i - c₂ i) (fun i => c₃ i + c₄ i)) ^ 2 * (lieAnticommSqSum T / 2) := mp.2
    have e4 : ∫ z, Hmm z ∂μ =
        B (fun i => c₁ i - c₂ i) (fun i => c₁ i - c₂ i) *
        B (fun i => c₃ i - c₄ i) (fun i => c₃ i - c₄ i) * lieCasimirSqNorm T +
        (B (fun i => c₁ i - c₂ i) (fun i => c₃ i - c₄ i)) ^ 2 * (lieAnticommSqSum T / 2) := mm.2
    rw [e1, e2, e3, e4]
    simp only [hB_add_l, hB_sub_l, hB_add_r, hB_sub_r]
    rw [hB_symm c₂ c₁, hB_symm c₄ c₃]
    ring
  refine ⟨hint, hexp, fun V hV h1 h2 h3 h4 => ?_⟩
  have hH_nn : ∀ z, 0 ≤ Hpp z ∧ 0 ≤ Hpm z ∧ 0 ≤ Hmp z ∧ 0 ≤ Hmm z := fun z =>
    ⟨frobInner_sq_nonneg_of_skew (hU_skew _ z) (hU_skew _ z),
     frobInner_sq_nonneg_of_skew (hU_skew _ z) (hU_skew _ z),
     frobInner_sq_nonneg_of_skew (hU_skew _ z) (hU_skew _ z),
     frobInner_sq_nonneg_of_skew (hU_skew _ z) (hU_skew _ z)⟩
  have habs_le : ∀ z, |symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)| ≤
      (1 / 16 : ℝ) * (Hpp z + Hpm z + Hmp z + Hmm z) := by
    intro z
    rw [show symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z) =
        (1 / 16 : ℝ) * (Hpp z - Hpm z - Hmp z + Hmm z) from congrFun hpol z,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    obtain ⟨n1, n2, n3, n4⟩ := hH_nn z
    rw [abs_le]; constructor <;> linarith
  have hdom_int : Integrable (fun z => (1 / 16 : ℝ) * (Hpp z + Hpm z + Hmp z + Hmm z)) μ :=
    (integrable_add_fun_pfc (integrable_add_fun_pfc (integrable_add_fun_pfc hpp_int hpm_int) hmp_int) hmm_int).const_mul (1 / 16 : ℝ)
  have hle_int : ∫ z, |symQuarticTensor (U c₁ z) (U c₂ z) (U c₃ z) (U c₄ z)| ∂μ ≤
      ∫ z, (1 / 16 : ℝ) * (Hpp z + Hpm z + Hmp z + Hmm z) ∂μ :=
    integral_mono hint.abs hdom_int habs_le
  have hsum_var : ∀ u v : ι_f → ℝ, B u u ≤ V → B v v ≤ V →
      B (fun i => u i + v i) (fun i => u i + v i) ≤ 4 * V ∧
      B (fun i => u i - v i) (fun i => u i - v i) ≤ 4 * V := by
    intro u v hu hv
    have hp := hB_psd (fun i => u i + v i)
    have hm := hB_psd (fun i => u i - v i)
    have hpar : B (fun i => u i + v i) (fun i => u i + v i) +
        B (fun i => u i - v i) (fun i => u i - v i) = 2 * B u u + 2 * B v v := by
      simp only [hB_add_l, hB_sub_l, hB_add_r, hB_sub_r]; ring
    exact ⟨by linarith, by linarith⟩
  have hJ_nn : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
  have hW_nn : 0 ≤ lieAnticommSqSum T :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_pfc (T a * T b + T b * T a)
  have hterm_bd : ∀ u v : ι_f → ℝ, B u u ≤ 4 * V → B v v ≤ 4 * V →
      B u u * B v v * lieCasimirSqNorm T + (B u v) ^ 2 * (lieAnticommSqSum T / 2) ≤
        (4 * V) ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := by
    intro u v hu hv
    have hprod : B u u * B v v ≤ (4 * V) ^ 2 := by
      rw [sq]; exact mul_le_mul hu hv (hB_psd v) (by linarith)
    have hcs := (hB_cs u v).trans hprod
    have h1 := mul_le_mul_of_nonneg_right hprod hJ_nn
    have h2 := mul_le_mul_of_nonneg_right hcs (div_nonneg hW_nn (by norm_num : (0 : ℝ) ≤ 2))
    linarith
  have ⟨v12p, v12m⟩ := hsum_var c₁ c₂ h1 h2
  have ⟨v34p, v34m⟩ := hsum_var c₃ c₄ h3 h4
  have hdom_eval : ∫ z, (1 / 16 : ℝ) * (Hpp z + Hpm z + Hmp z + Hmm z) ∂μ ≤
      4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := by
    rw [integral_const_mul,
      integral_add_fun_pfc (integrable_add_fun_pfc (integrable_add_fun_pfc hpp_int hpm_int) hmp_int) hmm_int,
      integral_add_fun_pfc (integrable_add_fun_pfc hpp_int hpm_int) hmp_int,
      integral_add_fun_pfc hpp_int hpm_int]
    have b1 := hterm_bd _ _ v12p v34p
    have b2 := hterm_bd _ _ v12p v34m
    have b3 := hterm_bd _ _ v12m v34p
    have b4 := hterm_bd _ _ v12m v34m
    have e1 : ∫ z, Hpp z ∂μ = _ := pp.2
    have e2 : ∫ z, Hpm z ∂μ = _ := pm.2
    have e3 : ∫ z, Hmp z ∂μ = _ := mp.2
    have e4 : ∫ z, Hmm z ∂μ = _ := mm.2
    rw [e1, e2, e3, e4]
    linarith
  exact hle_int.trans hdom_eval

/-- Exact equality `multiLayerFullMatrix spec m s eIdx = colorDiagMat eIdx (multiLayerScalarMatrix spec m s)`. -/
public lemma multiLayerFullMatrix_eq_colorDiagMat {M : PCMGroupRep} {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    multiLayerFullMatrix spec m s eIdx = colorDiagMat eIdx (multiLayerScalarMatrix spec m s) := by
  ext i j
  simp only [multiLayerFullMatrix, colorDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
    tensorIdMat]

/-- Exact rewrite of `evalTorusQuart n (liftColorQuart T c4) f` in terms of `symQuarticTensor`. -/
public lemma evalTorusQuart_liftColor_eq {M : PCMGroupRep} {σ : ℝ} (hσ : 0 ≤ σ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (n : ℕ) [NeZero n] (c4 : FullPathCoeffSpace 4 σ)
    (f : TorusSite n → Fin M.dim → ℝ) :
    let X : TorusSite n → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun x => ∑ a : Fin M.dim, (f x a : ℂ) • T a
    evalTorusQuart n (liftColorQuart T c4) f =
      ∑ O : TorusSite n, ∑' r : Fin 4 → LatticeSite,
        c4.coeff r * symQuarticTensor
          (X (O + projTorus n (r 0)) - X O)
          (X (O + projTorus n (r 1)) - X O)
          (X (O + projTorus n (r 2)) - X O)
          (X (O + projTorus n (r 3)) - X O) := by
  intro X
  unfold evalTorusQuart
  refine Finset.sum_congr rfl fun O _ => ?_
  have hc4_abs : Summable (fun r : Fin 4 → LatticeSite => |c4.coeff r|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_) c4.summable
    have hpw : 1 ≤ pathWeight σ (pathParam r) := by
      unfold pathWeight
      have hp1 : 1 ≤ pathParam r := pathParam_ge_one r
      have he := Real.one_le_exp (mul_nonneg hσ (by linarith))
      have hsq : 1 ≤ (1 + pathParam r) ^ 2 := by nlinarith
      nlinarith
    exact le_mul_of_one_le_right (abs_nonneg _) hpw
  let B : ℝ := ∑ x : TorusSite n, ∑ a : Fin M.dim, |f x a|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdiff_le : ∀ (x : TorusSite n) (a : Fin M.dim), |f x a - f O a| ≤ 2 * B := fun x a => by
    have hle : ∀ y : TorusSite n, |f y a| ≤ B := fun y =>
      (Finset.single_le_sum (f := fun b : Fin M.dim => |f y b|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun z : TorusSite n => ∑ b : Fin M.dim, |f z b|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y))
    exact (abs_sub _ _).trans (by linarith [hle x, hle O])
  have hs_a : ∀ a : Fin 4 → Fin M.dim, Summable (fun r : Fin 4 → LatticeSite =>
      ((liftColorQuart T c4 a).coeff r) * ∏ k : Fin 4, (f (O + projTorus n (r k)) (a k) - f O (a k))) := by
    intro a
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      (hc4_abs.mul_left (|symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))| * (2 * B) ^ 4)))
    change |symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * c4.coeff r *
        ∏ k : Fin 4, (f (O + projTorus n (r k)) (a k) - f O (a k))| ≤ _
    rw [abs_mul, abs_mul, Finset.abs_prod]
    have hprod : ∏ k : Fin 4, |f (O + projTorus n (r k)) (a k) - f O (a k)| ≤ (2 * B) ^ 4 := by
      rw [Fin.prod_univ_four]
      have b0 := hdiff_le (O + projTorus n (r 0)) (a 0)
      have b1 := hdiff_le (O + projTorus n (r 1)) (a 1)
      have b2 := hdiff_le (O + projTorus n (r 2)) (a 2)
      have b3 := hdiff_le (O + projTorus n (r 3)) (a 3)
      have h01 := mul_le_mul b0 b1 (abs_nonneg _) (by positivity)
      have h23 := mul_le_mul b2 b3 (abs_nonneg _) (by positivity)
      have h0123 := mul_le_mul h01 h23 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      linarith [show (2 * B * (2 * B)) * (2 * B * (2 * B)) = (2 * B) ^ 4 by ring]
    have hm := mul_le_mul_of_nonneg_left hprod
      (mul_nonneg (abs_nonneg (symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))))
        (abs_nonneg (c4.coeff r)))
    linarith [show |symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))| * |c4.coeff r| * (2 * B) ^ 4 =
        |symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))| * (2 * B) ^ 4 * |c4.coeff r| by ring]
  rw [← Summable.tsum_finsetSum (fun a _ => hs_a a)]
  congr 1; ext r
  have hX_diff : ∀ k : Fin 4, X (O + projTorus n (r k)) - X O =
      ∑ a : Fin M.dim, ((f (O + projTorus n (r k)) a - f O a : ℝ) : ℂ) • T a := fun k => by
    dsimp only [X]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
  rw [hX_diff 0, hX_diff 1, hX_diff 2, hX_diff 3,
    symQuarticTensor_span_expand T (fun k a => f (O + projTorus n (r k)) a - f O a),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) * c4.coeff r) * _ = _
  ring

/-- Helper: `c4.coeff` is absolutely summable with `∑' r, |c4.coeff r| ≤ weightedL1Norm c4`. -/
private lemma fullPath4_abs_summable_pfc {σ : ℝ} (hσ : 0 ≤ σ) (c4 : FullPathCoeffSpace 4 σ) :
    Summable (fun r : Fin 4 → LatticeSite => |c4.coeff r|) ∧
    (∑' r : Fin 4 → LatticeSite, |c4.coeff r|) ≤ weightedL1Norm c4 := by
  have h1 : ∀ r : Fin 4 → LatticeSite, |c4.coeff r| ≤ |c4.coeff r| * pathWeight σ (pathParam r) := fun r => by
    have hpw : 1 ≤ pathWeight σ (pathParam r) := by
      unfold pathWeight
      have hp1 : 1 ≤ pathParam r := pathParam_ge_one r
      have he := Real.one_le_exp (mul_nonneg hσ (by linarith))
      have hsq : 1 ≤ (1 + pathParam r) ^ 2 := by nlinarith
      nlinarith
    exact le_mul_of_one_le_right (abs_nonneg _) hpw
  have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) h1 c4.summable
  exact ⟨hs, hs.tsum_le_tsum h1 c4.summable⟩

/-- Generic `integral_tsum` exchange for an absolutely summable `symQuarticTensor` series on any
color-diagonal Gaussian measure `centeredGaussProb (colorDiagMat e A)` with uniform variance bound `V`. -/
private lemma tsum_symQuartic_expect_pfc (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f] {N : ℕ}
    (e : ι_f × Fin M.dim ≃ Fin N)
    (Q : Matrix (Fin N) (Fin N) ℝ)
    (A C : Matrix ι_f ι_f ℝ) (hQ : Q = colorDiagMat e A)
    (hA : A.IsHermitian) (c_min : ℝ) (hc_pos : 0 < c_min)
    (hlo : ∀ v : ι_f → ℝ, c_min * (∑ i : ι_f, v i ^ 2) ≤ dotProduct v (A *ᵥ v))
    (hAC : A * C = 1)
    {σ : ℝ} (hσ : 0 ≤ σ) (c4 : FullPathCoeffSpace 4 σ)
    (cD : (Fin 4 → LatticeSite) → Fin 4 → ι_f → ℝ)
    {V : ℝ} (hV : 0 ≤ V)
    (hvar : ∀ (rr : Fin 4 → LatticeSite) (k : Fin 4),
      (∑ i : ι_f, ∑ j : ι_f, cD rr k i * cD rr k j * C i j) ≤ V) :
    let B : (ι_f → ℝ) → (ι_f → ℝ) → ℝ :=
      fun u v => ∑ i : ι_f, ∑ j : ι_f, u i * v j * C i j
    let Φ : (Fin 4 → LatticeSite) → ℝ := fun rr =>
      c4.coeff rr *
        (lieCasimirSqNorm T * (B (cD rr 0) (cD rr 1) * B (cD rr 2) (cD rr 3)) +
         (lieAnticommSqSum T / 4) *
           (B (cD rr 0) (cD rr 2) * B (cD rr 1) (cD rr 3) +
            B (cD rr 0) (cD rr 3) * B (cD rr 1) (cD rr 2)))
    Integrable (fun z => ∑' rr : Fin 4 → LatticeSite,
      c4.coeff rr * symQuarticTensor
        (∑ i : ι_f, (cD rr 0 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 1 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 2 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 3 i : ℂ) • gaussLieField T e z i)) (centeredGaussProb Q) ∧
    Summable Φ ∧
    (∫ z, (∑' rr : Fin 4 → LatticeSite,
      c4.coeff rr * symQuarticTensor
        (∑ i : ι_f, (cD rr 0 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 1 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 2 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 3 i : ℂ) • gaussLieField T e z i)) ∂(centeredGaussProb Q)) =
      ∑' rr : Fin 4 → LatticeSite, Φ rr ∧
    |∫ z, (∑' rr : Fin 4 → LatticeSite,
      c4.coeff rr * symQuarticTensor
        (∑ i : ι_f, (cD rr 0 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 1 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 2 i : ℂ) • gaussLieField T e z i)
        (∑ i : ι_f, (cD rr 3 i : ℂ) • gaussLieField T e z i)) ∂(centeredGaussProb Q)| ≤
      (4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) * weightedL1Norm c4 := by
  subst hQ
  intro B Φ
  let μ := centeredGaussProb (colorDiagMat e A)
  obtain ⟨hc4_abs, hc4_le⟩ := fullPath4_abs_summable_pfc hσ c4
  let M4 : ℝ := 4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)
  have hM4_nn : 0 ≤ M4 := by
    have hJ : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
    have hW : 0 ≤ lieAnticommSqSum T :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        frobNormSq_nonneg_pfc (T a * T b + T b * T a)
    positivity
  let term : (Fin 4 → LatticeSite) → (Fin N → ℝ) → ℝ := fun rr z =>
    c4.coeff rr * symQuarticTensor
      (∑ i : ι_f, (cD rr 0 i : ℂ) • gaussLieField T e z i)
      (∑ i : ι_f, (cD rr 1 i : ℂ) • gaussLieField T e z i)
      (∑ i : ι_f, (cD rr 2 i : ℂ) • gaussLieField T e z i)
      (∑ i : ι_f, (cD rr 3 i : ℂ) • gaussLieField T e z i)
  have hrr : ∀ rr : Fin 4 → LatticeSite,
      Integrable (term rr) μ ∧
      ∫ z, ‖term rr z‖ ∂μ ≤ |c4.coeff rr| * M4 ∧
      ∫ z, term rr z ∂μ = Φ rr := fun rr => by
    have hp := gauss_symQuarticTensor_lin M T hskew e A C hA c_min hc_pos hlo hAC
      (cD rr 0) (cD rr 1) (cD rr 2) (cD rr 3)
    refine ⟨hp.1.const_mul _, ?_, ?_⟩
    · have hn : (fun z => ‖term rr z‖) =
          fun z => |c4.coeff rr| * |symQuarticTensor
            (∑ i : ι_f, (cD rr 0 i : ℂ) • gaussLieField T e z i)
            (∑ i : ι_f, (cD rr 1 i : ℂ) • gaussLieField T e z i)
            (∑ i : ι_f, (cD rr 2 i : ℂ) • gaussLieField T e z i)
            (∑ i : ι_f, (cD rr 3 i : ℂ) • gaussLieField T e z i)| := by
        funext z; dsimp only [term]; rw [Real.norm_eq_abs, abs_mul]
      rw [hn, integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (hp.2.2 V hV (hvar rr 0) (hvar rr 1) (hvar rr 2) (hvar rr 3)) (abs_nonneg _)
    · dsimp only [term, Φ]; rw [integral_const_mul, hp.2.1]
  have hs_n : Summable (fun rr => ∫ z, ‖term rr z‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun rr => (hrr rr).2.1) (hc4_abs.mul_right M4)
  have h_enorm : ∑' rr, ∫⁻ z, ‖term rr z‖ₑ ∂μ ≠ ⊤ := by
    simp_rw [fun rr => (ofReal_integral_norm_eq_lintegral_enorm (hrr rr).1).symm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs_n]
    exact ENNReal.ofReal_ne_top
  have hint : Integrable (fun z => ∑' rr, term rr z) μ := by
    let fL1 : (Fin 4 → LatticeSite) → Lp ℝ 1 μ := fun rr => (hrr rr).1.toL1 (term rr)
    have hL1_enorm : ∑' rr, ‖fL1 rr‖ₑ ≠ ⊤ := by
      have heq : ∀ rr, ‖fL1 rr‖ₑ = ∫⁻ z, ‖term rr z‖ₑ ∂μ := fun rr => by
        rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (fL1 rr))]
        exact lintegral_congr_ae ((hrr rr).1.coeFn_toL1.mono fun z hz => by dsimp only [fL1]; rw [hz])
      simp_rw [heq]; exact h_enorm
    have hcoe := Lp.coeFn_tsum hL1_enorm
    have hae_all : ∀ᵐ z ∂μ, ∀ rr : Fin 4 → LatticeSite, fL1 rr z = term rr z :=
      ae_all_iff.mpr fun rr => (hrr rr).1.coeFn_toL1
    have hae_eq : (⇑(∑' rr, fL1 rr) : (Fin N → ℝ) → ℝ) =ᵐ[μ] fun z => ∑' rr, term rr z := by
      filter_upwards [hcoe, hae_all] with z hz1 hz2
      rw [hz1]; congr 1; funext rr; exact hz2 rr
    exact (L1.integrable_coeFn (∑' rr, fL1 rr)).congr hae_eq
  have hswap := integral_tsum (fun rr => (hrr rr).1.aestronglyMeasurable) h_enorm
  have hs_int_n : Summable (fun rr => ‖∫ z, term rr z ∂μ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun rr => norm_integral_le_integral_norm _) hs_n
  have hs_Phi : Summable Φ :=
    (Summable.of_norm hs_int_n).congr fun rr => (hrr rr).2.2
  have heq : ∫ z, (∑' rr, term rr z) ∂μ = ∑' rr, Φ rr := by
    rw [hswap]; congr 1; funext rr; exact (hrr rr).2.2
  refine ⟨hint, hs_Phi, heq, ?_⟩
  rw [hswap]
  have h1 : |∑' rr, ∫ z, term rr z ∂μ| ≤ ∑' rr, ∫ z, ‖term rr z‖ ∂μ := by
    calc |∑' rr, ∫ z, term rr z ∂μ|
        = ‖∑' rr, ∫ z, term rr z ∂μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' rr, ‖∫ z, term rr z ∂μ‖ := norm_tsum_le_tsum_norm hs_int_n
      _ ≤ ∑' rr, ∫ z, ‖term rr z‖ ∂μ :=
          hs_int_n.tsum_le_tsum (fun rr => norm_integral_le_integral_norm _) hs_n
  have h2 : (∑' rr, ∫ z, ‖term rr z‖ ∂μ) ≤ (∑' rr, |c4.coeff rr|) * M4 := by
    rw [← tsum_mul_right]
    exact hs_n.tsum_le_tsum (fun rr => (hrr rr).2.1) (hc4_abs.mul_right M4)
  calc _ ≤ (∑' rr, |c4.coeff rr|) * M4 := h1.trans h2
    _ ≤ weightedL1Norm c4 * M4 := mul_le_mul_of_nonneg_right hc4_le hM4_nn
    _ = M4 * weightedL1Norm c4 := mul_comm _ _

/-- Helper: per-color covariance `B_S u v` equals `∫ z, (∑ p, u p * z(e(p, a))) * (∑ q, v q * z(e(q, a)))`
for EVERY color `a : Fin M.dim` under `centeredGaussProb (multiLayerFullMatrix spec m s eIdx)`. -/
private lemma multiLayer_scalar_cov_eq_expect_pfc (M : PCMGroupRep) {L : ℕ} [NeZero L]
    (spec : GroupObsSpec M L) (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D) :
    let A := multiLayerScalarMatrix spec m s
    let Q := multiLayerFullMatrix spec m s eIdx
    ∃ (C : Matrix (MultiLayerUnpinnedSite m L s) (MultiLayerUnpinnedSite m L s) ℝ) (c_min : ℝ),
      0 < c_min ∧ A.IsHermitian ∧
      (∀ v, c_min * (∑ p, v p ^ 2) ≤ dotProduct v (A *ᵥ v)) ∧
      A * C = 1 ∧
      ∀ (u v : MultiLayerUnpinnedSite m L s → ℝ) (a : Fin M.dim),
        Integrable (fun z : Fin D → ℝ =>
          (∑ p, u p * z (eIdx (p, a))) * (∑ q, v q * z (eIdx (q, a)))) (centeredGaussProb Q) ∧
        (∫ z : Fin D → ℝ,
          (∑ p, u p * z (eIdx (p, a))) * (∑ q, v q * z (eIdx (q, a))) ∂(centeredGaussProb Q)) =
        ∑ p, ∑ q, u p * v q * C p q := by
  intro A Q
  obtain ⟨c_min, hc_pos, hlo⟩ := multiLayerScalarMatrix_posDef spec m s
  have hA : A.IsHermitian := multiLayerScalarMatrix_isHermitian spec m s
  let eS := Fintype.equivFin (MultiLayerUnpinnedSite m L s)
  have hA_det : A.det ≠ 0 := by
    let A' := Matrix.reindex eS eS A
    have hA'_h : A'.IsHermitian := by
      ext i j; simp only [A', Matrix.conjTranspose_apply, star_trivial, Matrix.reindex_apply,
        Matrix.submatrix_apply]
      have hsym := congrFun (congrFun hA (eS.symm i)) (eS.symm j)
      simpa [Matrix.conjTranspose_apply, star_trivial] using hsym
    have hA'_lo : ∀ w, c_min * (∑ i, w i ^ 2) ≤ dotProduct w (A' *ᵥ w) := by
      intro w
      have h1 : c_min * (∑ p, w (eS p) ^ 2) ≤ dotProduct (fun p => w (eS p)) (A *ᵥ fun p => w (eS p)) :=
        hlo (fun p => w (eS p))
      have hsum : ∑ p : MultiLayerUnpinnedSite m L s, w (eS p) ^ 2 = ∑ i, w i ^ 2 :=
        eS.sum_comp (fun i => w i ^ 2)
      have hdot : dotProduct (fun p => w (eS p)) (A *ᵥ fun p => w (eS p)) = dotProduct w (A' *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, A', Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← eS.sum_comp]
        refine Finset.sum_congr rfl fun p _ => ?_
        congr 1
        rw [← eS.sum_comp]
        refine Finset.sum_congr rfl fun q _ => by simp
      rw [hsum, hdot] at h1
      exact h1
    have hpos : 0 < A'.det := (gaussZ_exact_formula A' hA'_h c_min hc_pos hA'_lo).1
    have hdet_eq : A'.det = A.det := Matrix.det_reindex_self eS A
    intro h0; linarith
  have hAC : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA_det)
  refine ⟨A⁻¹, c_min, hc_pos, hA, hlo, hAC, fun u v a => ?_⟩
  have hQ_eq : Q = colorDiagMat eIdx A := multiLayerFullMatrix_eq_colorDiagMat spec m s eIdx
  have hQ_herm : Q.IsHermitian := multiLayerFullMatrix_isHermitian spec m s eIdx
  have hQ_lo : ∀ w : Fin D → ℝ, c_min * (∑ i, w i ^ 2) ≤ dotProduct w (Q *ᵥ w) := by
    rw [hQ_eq]
    intro w
    have hsum : ∑ i : Fin D, w i ^ 2 = ∑ a' : Fin M.dim, ∑ p : MultiLayerUnpinnedSite m L s, w (eIdx (p, a')) ^ 2 := by
      rw [← eIdx.sum_comp, Fintype.sum_prod_type_right]
    have hdot : dotProduct w ((colorDiagMat eIdx A) *ᵥ w) =
        ∑ a' : Fin M.dim, dotProduct (fun p => w (eIdx (p, a'))) (A *ᵥ fun p => w (eIdx (p, a'))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← eIdx.sum_comp, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun p _ => ?_
      congr 1
      rw [← eIdx.sum_comp, Fintype.sum_prod_type_right]
      rw [Finset.sum_eq_single a']
      · refine Finset.sum_congr rfl fun q _ => by simp [colorDiagMat]
      · intro b' _ hb'; exact Finset.sum_eq_zero fun q _ => by simp [colorDiagMat, hb'.symm]
      · intro h; exact absurd (Finset.mem_univ a') h
    rw [hsum, hdot, Finset.mul_sum]
    exact Finset.sum_le_sum fun a' _ => hlo (fun p => w (eIdx (p, a')))
  have hQ_inv : Q * colorDiagMat eIdx A⁻¹ = 1 := by
    rw [hQ_eq]
    ext i j
    simp only [Matrix.mul_apply, colorDiagMat, Matrix.one_apply]
    rw [← eIdx.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ p : MultiLayerUnpinnedSite m L s,
        (∑ b : Fin M.dim,
          (if (eIdx.symm i).2 = (eIdx.symm (eIdx (p, b))).2 then A (eIdx.symm i).1 (eIdx.symm (eIdx (p, b))).1 else 0) *
          (if (eIdx.symm (eIdx (p, b))).2 = (eIdx.symm j).2 then A⁻¹ (eIdx.symm (eIdx (p, b))).1 (eIdx.symm j).1 else 0)) =
        if (eIdx.symm i).2 = (eIdx.symm j).2 then A (eIdx.symm i).1 p * A⁻¹ p (eIdx.symm j).1 else 0 := by
      intro p
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single (eIdx.symm i).2]
      · simp only [↓reduceIte]; split_ifs <;> simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    by_cases hc : (eIdx.symm i).2 = (eIdx.symm j).2
    · simp only [hc, ↓reduceIte]
      have hmul : ∑ p, A (eIdx.symm i).1 p * A⁻¹ p (eIdx.symm j).1 = (A * A⁻¹) (eIdx.symm i).1 (eIdx.symm j).1 := rfl
      rw [hmul, hAC, Matrix.one_apply]
      by_cases hp : (eIdx.symm i).1 = (eIdx.symm j).1
      · have hij : i = j := eIdx.symm.injective (Prod.ext hp hc)
        simp [hij]
      · have hij : i ≠ j := fun h => hp (by rw [h])
        simp [hp, hij]
    · have hij : i ≠ j := fun h => hc (by rw [h])
      simp [hc, hij]
  have hm2 := (centeredGaussProb_wick_moments Q (colorDiagMat eIdx A⁻¹) hQ_herm c_min hc_pos hQ_lo hQ_inv).2.1
  have hrew : (fun z : Fin D → ℝ =>
      (∑ p, u p * z (eIdx (p, a))) * (∑ q, v q * z (eIdx (q, a)))) =
      fun z => ∑ p, ∑ q, (u p * v q) * (z (eIdx (p, a)) * z (eIdx (q, a))) := by
    funext z; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
  rw [hrew]
  have hint : Integrable (fun z : Fin D → ℝ =>
      ∑ p, ∑ q, (u p * v q) * (z (eIdx (p, a)) * z (eIdx (q, a)))) (centeredGaussProb Q) :=
    integrable_finsetSum Finset.univ fun p _ =>
      integrable_finsetSum Finset.univ fun q _ => (hm2 _ _).1.const_mul _
  refine ⟨hint, ?_⟩
  rw [integral_finsetSum Finset.univ fun p _ =>
    integrable_finsetSum Finset.univ fun q _ => (hm2 _ _).1.const_mul _]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum Finset.univ fun q _ => (hm2 _ _).1.const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul, (hm2 _ _).2]
  simp [colorDiagMat]

/-- **Polarized Uniform Integrability & Layer Expectation Bound for `evalTorusQuart`:**
for EVERY layer `r : Fin (s + 1)` and ANY scalar quartic list `c4 : FullPathCoeffSpace 4 (fam.m_op / 2)`:
`evalTorusQuart n (liftColorQuart T c4) f_r` is integrable under `centeredGaussProb Q`, with
`|∫ evalTorusQuart| ≤ n² * (4 * (4 * C_base * (C_P²) ^ r)² * (J + W / 2)) * weightedL1Norm c4`!
In particular, at `r = 0` (`n = m`), this bound is completely INDEPENDENT of depth `s`! -/
public theorem evalTorusQuart_liftColor_layer_expect_bound
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin (s + 1)) {σ : ℝ} (hσ : 0 ≤ σ) (c4 : FullPathCoeffSpace 4 σ) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let n := torusDim m L r.val
    let f_r : (Fin D → ℝ) → TorusSite n → Fin M.dim → ℝ :=
      fun z x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r x
    let C_P : ℝ := max 2 fam.C0
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
    let V : ℝ := 4 * (C_base * (C_P ^ 2) ^ r.val)
    Integrable (fun z => evalTorusQuart n (liftColorQuart T c4) (f_r z)) (centeredGaussProb Q) ∧
    |∫ z, evalTorusQuart n (liftColorQuart T c4) (f_r z) ∂(centeredGaussProb Q)| ≤
      (n : ℝ) ^ 2 * (4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) *
        weightedL1Norm c4 := by
  intro Q n f_r C_P C_base V
  have hQ_eq : Q = colorDiagMat eIdx (multiLayerScalarMatrix spec m s) :=
    multiLayerFullMatrix_eq_colorDiagMat spec m s eIdx
  obtain ⟨C, c_min, hc_pos, hA, hlo, hAC, hB_eq⟩ :=
    multiLayer_scalar_cov_eq_expect_pfc M spec m s eIdx
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  let a0 : Fin M.dim := ⟨0, M.dim_pos⟩
  let cSite : TorusSite n → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => extendPinnedScalar (Pi.single p 1) r x
  have hlin_f : ∀ (z : Fin D → ℝ) (x : TorusSite n) (a : Fin M.dim),
      f_r z x a = ∑ p : MultiLayerUnpinnedSite m L s, cSite x p * z (eIdx (p, a)) := by
    intro z x a
    dsimp only [f_r, cSite]; unfold extendPinnedScalar
    split_ifs with h
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r, x⟩, h⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_X : ∀ (z : Fin D → ℝ) (x : TorusSite n),
      (∑ a : Fin M.dim, (f_r z x a : ℂ) • T a) =
      ∑ p : MultiLayerUnpinnedSite m L s, (cSite x p : ℂ) • gaussLieField T eIdx z p := by
    intro z x
    simp_rw [hlin_f z x, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold gaussLieField; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, smul_smul]
  let cDiff : TorusSite n → LatticeSite → MultiLayerUnpinnedSite m L s → ℝ :=
    fun O off p => cSite (O + projTorus n off) p - cSite O p
  have hV_nn : 0 ≤ V := by
    have := covEnvConst_nonneg fam
    have : 0 ≤ C_P := by linarith [le_max_left (2 : ℝ) fam.C0]
    positivity
  have hvar_le : ∀ (O : TorusSite n) (off : LatticeSite),
      ∑ p, ∑ q, cDiff O off p * cDiff O off q * C p q ≤ V := by
    intro O off
    rw [← (hB_eq (cDiff O off) (cDiff O off) a0).2]
    have hpt : (fun z : Fin D → ℝ =>
        (∑ p, cDiff O off p * z (eIdx (p, a0))) * (∑ q, cDiff O off q * z (eIdx (q, a0)))) =
        fun z =>
          f_r z (O + projTorus n off) a0 * f_r z (O + projTorus n off) a0 -
          f_r z (O + projTorus n off) a0 * f_r z O a0 -
          f_r z O a0 * f_r z (O + projTorus n off) a0 +
          f_r z O a0 * f_r z O a0 := by
      funext z
      have hd : (∑ p, cDiff O off p * z (eIdx (p, a0))) =
          f_r z (O + projTorus n off) a0 - f_r z O a0 := by
        dsimp only [cDiff]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← hlin_f]
      rw [hd]; ring
    rw [hpt]
    have hi : ∀ x y : TorusSite n, Integrable (fun z => f_r z x a0 * f_r z y a0) (centeredGaussProb Q) := fun x y => by
      have heq : (fun z => f_r z x a0 * f_r z y a0) =
          fun z => (∑ p, cSite x p * z (eIdx (p, a0))) * (∑ q, cSite y q * z (eIdx (q, a0))) := by
        funext z; rw [hlin_f, hlin_f]
      rw [heq]; exact (hB_eq (cSite x) (cSite y) a0).1
    rw [integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hi _ _) (hi _ _)) (hi _ _)) (hi _ _),
      integral_sub_fun_pfc (integrable_sub_fun_pfc (hi _ _) (hi _ _)) (hi _ _),
      integral_sub_fun_pfc (hi _ _) (hi _ _)]
    have b1 := (le_abs_self _).trans (hcov r (O + projTorus n off) (O + projTorus n off) a0 a0)
    have b2 := (neg_le_abs _).trans (hcov r (O + projTorus n off) O a0 a0)
    have b3 := (neg_le_abs _).trans (hcov r O (O + projTorus n off) a0 a0)
    have b4 := (le_abs_self _).trans (hcov r O O a0 a0)
    dsimp only [V, f_r] at b1 b2 b3 b4 ⊢
    linarith
  have heval_eq : (fun z : Fin D → ℝ => evalTorusQuart n (liftColorQuart T c4) (f_r z)) =
      fun z => ∑ O : TorusSite n, ∑' rr : Fin 4 → LatticeSite,
        c4.coeff rr * symQuarticTensor
          (∑ p, (cDiff O (rr 0) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cDiff O (rr 1) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cDiff O (rr 2) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cDiff O (rr 3) p : ℂ) • gaussLieField T eIdx z p) := by
    funext z
    rw [evalTorusQuart_liftColor_eq hσ T n c4 (f_r z)]
    refine Finset.sum_congr rfl fun O _ => tsum_congr fun rr => ?_
    have hXd : ∀ off : LatticeSite,
        (∑ a : Fin M.dim, (f_r z (O + projTorus n off) a : ℂ) • T a) -
        (∑ a : Fin M.dim, (f_r z O a : ℂ) • T a) =
        ∑ p, (cDiff O off p : ℂ) • gaussLieField T eIdx z p := fun off => by
      rw [hlin_X z (O + projTorus n off), hlin_X z O, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by
        dsimp only [cDiff]; rw [Complex.ofReal_sub, sub_smul]
    exact congrArg (c4.coeff rr * ·) (by dsimp only []; rw [hXd (rr 0), hXd (rr 1), hXd (rr 2), hXd (rr 3)])
  have hO := fun O : TorusSite n =>
    tsum_symQuartic_expect_pfc M T hskew eIdx Q (multiLayerScalarMatrix spec m s) C hQ_eq
      hA c_min hc_pos hlo hAC hσ c4 (fun rr k => cDiff O (rr k)) hV_nn
      (fun rr k => hvar_le O (rr k))
  rw [heval_eq]
  refine ⟨integrable_finsetSum Finset.univ fun O _ => (hO O).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun O _ => (hO O).1]
  have hcard : (Fintype.card (TorusSite n) : ℝ) = (n : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card]; push_cast; ring
  calc |∑ O : TorusSite n, _|
      ≤ ∑ O : TorusSite n, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _O : TorusSite n, (4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) * weightedL1Norm c4 :=
        Finset.sum_le_sum fun O _ => (hO O).2.2.2
    _ = (n : ℝ) ^ 2 * (4 * V ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2)) * weightedL1Norm c4 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring

/-- Helper: Schur orthogonality `E[X_{k, a}(Y) * Z_{r, a}(x)] = 0` for `k ≤ r` under `centeredGaussProb Q`. -/
private lemma multiLayer_schur_cross_zero_pfc
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) (a : Fin M.dim) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let m_c := torusDim m L r.castSucc.val
    let n_f := m_c * L
    let h := s - 1 - r.val
    let f_fine : (Fin D → ℝ) → TorusSite n_f → ℝ :=
      fun z x => extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ x
    let f_pred : (Fin D → ℝ) → TorusSite n_f → ℝ :=
      fun z x => ∑ Y : TorusSite m_c, torusP fam h m_c x Y *
        extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
    ∀ (k : ℕ) (hk : k ≤ r.val) (Y : TorusSite (torusDim m L k)) (x : TorusSite n_f),
      ∫ z, extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨k, by omega⟩ Y *
        (f_fine z x - f_pred z x) ∂(centeredGaussProb Q) = 0 := by
  intro Q m_c n_f h f_fine f_pred
  obtain ⟨C, c_min, hc_pos, hA, hlo, hAC, hB_eq⟩ :=
    multiLayer_scalar_cov_eq_expect_pfc M spec m s eIdx
  have hschur := multiLayerGauss_schur_block_cov M hL fam spec hbwt m s eIdx
  let cF : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => extendPinnedScalar (Pi.single p 1) r.succ x
  let cP : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => ∑ Y : TorusSite m_c, torusP fam h m_c x Y * extendPinnedScalar (Pi.single p 1) r.castSucc Y
  have hlin_site : ∀ (r' : Fin (s + 1)) (W : TorusSite (torusDim m L r'.val)) (z : Fin D → ℝ),
      extendPinnedScalar (fun p => z (eIdx (p, a))) r' W =
      ∑ p, extendPinnedScalar (Pi.single p 1) r' W * z (eIdx (p, a)) := fun r' W z => by
    unfold extendPinnedScalar; split_ifs with hc
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r', W⟩, hc⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_res : ∀ (x : TorusSite n_f) (z : Fin D → ℝ),
      f_fine z x - f_pred z x = ∑ p, (cF x p - cP x p) * z (eIdx (p, a)) := fun x z => by
    have h1 : f_fine z x = ∑ p, cF x p * z (eIdx (p, a)) := hlin_site r.succ x z
    have h2 : f_pred z x = ∑ p, cP x p * z (eIdx (p, a)) := by
      dsimp only [f_pred, cP]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Y _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1; exact hlin_site r.castSucc Y z
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hint_layer : ∀ (r' : Fin (s + 1)) (W : TorusSite (torusDim m L r'.val)) (x : TorusSite n_f),
      Integrable (fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) r' W *
        (f_fine z x - f_pred z x)) (centeredGaussProb Q) := fun r' W x => by
    have heq : (fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) r' W * (f_fine z x - f_pred z x)) =
        fun z => (∑ p, extendPinnedScalar (Pi.single p 1) r' W * z (eIdx (p, a))) *
          (∑ q, (cF x q - cP x q) * z (eIdx (q, a))) := by
      funext z; rw [hlin_site r' W z, hlin_res x z]
    rw [heq]; exact (hB_eq _ _ a).1
  intro k
  induction k with
  | zero =>
    intro _ Y x
    by_cases hY : Y = 0
    · subst hY
      have h0 : ∀ z : Fin D → ℝ, extendPinnedScalar (fun p => z (eIdx (p, a))) ⟨0, by omega⟩
          (0 : TorusSite (torusDim m L 0)) = 0 := fun _ => by
        change extendPinnedScalar _ 0 (0 : TorusSite m) = 0
        unfold extendPinnedScalar; split_ifs with hc
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hc
      simp_rw [h0, zero_mul, integral_zero]
    · exact hschur.2 ⟨Y, hY⟩ r x a a
  | succ k ih =>
    intro hk Y x
    let rk : Fin s := ⟨k, by omega⟩
    have hschur_rk : ∀ z : Fin D → ℝ,
        multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨rk, Y⟩) =
        extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ Y -
        ∑ W : TorusSite (torusDim m L rk.castSucc.val),
          torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) Y W *
            extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W := fun _ => rfl
    have hschur_r : ∀ z : Fin D → ℝ,
        multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨r, x⟩) =
        f_fine z x - f_pred z x := fun _ => rfl
    have hdecomp : ∀ z : Fin D → ℝ,
        extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ Y * (f_fine z x - f_pred z x) =
        multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨rk, Y⟩) *
          multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨r, x⟩) +
        ∑ W : TorusSite (torusDim m L rk.castSucc.val),
          torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) Y W *
          (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W *
            (f_fine z x - f_pred z x)) := fun z => by
      rw [hschur_rk z, hschur_r z, sub_mul, Finset.sum_mul]
      have hsum : ∑ W : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) Y W *
              extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W *
              (f_fine z x - f_pred z x) =
          ∑ W : TorusSite (torusDim m L rk.castSucc.val),
            torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) Y W *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W *
                (f_fine z x - f_pred z x)) :=
        Finset.sum_congr rfl fun W _ => mul_assoc _ _ _
      rw [hsum]; ring
    have hint_zz : Integrable (fun z =>
        multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨rk, Y⟩) *
          multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨r, x⟩))
        (centeredGaussProb Q) := by
      have hrew : (fun z => multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨rk, Y⟩) *
            multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨r, x⟩)) =
          fun z => extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ Y * (f_fine z x - f_pred z x) -
            ∑ W : TorusSite (torusDim m L rk.castSucc.val),
              torusP fam (s - 1 - rk.val) (torusDim m L rk.castSucc.val) Y W *
              (extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W *
                (f_fine z x - f_pred z x)) := funext fun z => by linarith [hdecomp z]
      rw [hrew]
      exact integrable_sub_fun_pfc (hint_layer rk.succ Y x)
        (integrable_finsetSum Finset.univ fun W _ => (hint_layer rk.castSucc W x).const_mul _)
    change ∫ z, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.succ Y *
      (f_fine z x - f_pred z x) ∂(centeredGaussProb Q) = 0
    simp_rw [hdecomp]
    rw [integral_add_fun_pfc hint_zz
      (integrable_finsetSum Finset.univ fun W _ => (hint_layer rk.castSucc W x).const_mul _)]
    have hzz : ∫ z, multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨rk, Y⟩) *
        multiLayerSchurEquiv fam m s (fun p => z (eIdx (p, a))) (Sum.inr ⟨r, x⟩) ∂(centeredGaussProb Q) = 0 := by
      rw [hschur.1 rk r Y x a a]
      have hne : rk ≠ r := fun heq => absurd (congrArg Fin.val heq) (by dsimp only [rk]; omega)
      simp [hne]
    rw [hzz, zero_add,
      integral_finsetSum Finset.univ fun W _ => (hint_layer rk.castSucc W x).const_mul _]
    exact Finset.sum_eq_zero fun W _ => by
      rw [integral_const_mul]
      have h0 : (∫ z, extendPinnedScalar (fun p => z (eIdx (p, a))) rk.castSucc W *
          (f_fine z x - f_pred z x) ∂(centeredGaussProb Q)) = 0 := ih (by omega) W x
      rw [h0, mul_zero]

/-- **Exact Polarized Schur-Step Quartic Increment Formula (ZERO Conditional Integration!):**
for EVERY `r : Fin s` (`m_c = torusDim m L r`, `n_f = m_c * L`, `h = s - 1 - r`) and EVERY
scalar quartic list `c4 : FullPathCoeffSpace 4 (fam.m_op / 2)`:
`E[evalTorusQuart n_f (liftColorQuart T c4) X_{r+1}] - E[evalTorusQuart n_f (liftColorQuart T c4) (P X_r)]`
equals the exact `Φ(D_torus)` constant + the 6 exact `D_torus * R_pred` quadratic pairings
with weights `J / d` on `(01, 23)` and `W / (4 d)` on `(02, 13, 03, 12)`! -/
public theorem evalTorusQuart_liftColor_schur_diff_expect
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) {σ : ℝ} (hσ : 0 ≤ σ) (c4 : FullPathCoeffSpace 4 σ) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let m_c := torusDim m L r.castSucc.val
    let n_f := m_c * L
    let h := s - 1 - r.val
    let f_fine : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
      fun z x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ x
    let f_pred : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
      fun z x a => ∑ Y : TorusSite m_c, torusP fam h m_c x Y *
        extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
    let D_tor : TorusSite n_f → LatticeSite → LatticeSite → ℝ := fun O r₁ r₂ =>
      torusC fam h m_c (O + projTorus n_f r₁) (O + projTorus n_f r₂) -
      torusC fam h m_c O (O + projTorus n_f r₂) -
      torusC fam h m_c (O + projTorus n_f r₁) O +
      torusC fam h m_c O O
    let R_sum : TorusSite n_f → LatticeSite → LatticeSite → ℝ := fun O r₁ r₂ =>
      ∑ a : Fin M.dim, ∫ z,
        (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
        (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)
    Integrable (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_fine z)) (centeredGaussProb Q) ∧
    Integrable (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_pred z)) (centeredGaussProb Q) ∧
    (∫ z, evalTorusQuart n_f (liftColorQuart T c4) (f_fine z) ∂(centeredGaussProb Q)) -
    (∫ z, evalTorusQuart n_f (liftColorQuart T c4) (f_pred z) ∂(centeredGaussProb Q)) =
      ∑ O : TorusSite n_f, ∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
        (lieCasimirSqNorm T * (D_tor O (rr 0) (rr 1) * D_tor O (rr 2) (rr 3)) +
         (lieAnticommSqSum T / 4) *
           (D_tor O (rr 0) (rr 2) * D_tor O (rr 1) (rr 3) +
            D_tor O (rr 0) (rr 3) * D_tor O (rr 1) (rr 2)) +
         (lieCasimirSqNorm T / (M.dim : ℝ)) *
           (D_tor O (rr 0) (rr 1) * R_sum O (rr 2) (rr 3) +
            D_tor O (rr 2) (rr 3) * R_sum O (rr 0) (rr 1)) +
         (lieAnticommSqSum T / (4 * (M.dim : ℝ))) *
           (D_tor O (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) +
            D_tor O (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
            D_tor O (rr 0) (rr 3) * R_sum O (rr 1) (rr 2) +
            D_tor O (rr 1) (rr 2) * R_sum O (rr 0) (rr 3))) := by
  intro Q m_c n_f h f_fine f_pred D_tor R_sum
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hQ_eq : Q = colorDiagMat eIdx (multiLayerScalarMatrix spec m s) :=
    multiLayerFullMatrix_eq_colorDiagMat spec m s eIdx
  obtain ⟨C, c_min, hc_pos, hA, hlo, hAC, hB_eq⟩ :=
    multiLayer_scalar_cov_eq_expect_pfc M spec m s eIdx
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  have hschur := multiLayerGauss_schur_block_cov M hL fam spec hbwt m s eIdx
  let a0 : Fin M.dim := ⟨0, M.dim_pos⟩
  have hcross := multiLayer_schur_cross_zero_pfc M hL fam spec hbwt m s eIdx r a0
  let cF : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => extendPinnedScalar (Pi.single p 1) r.succ x
  let cP : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => ∑ Y : TorusSite m_c, torusP fam h m_c x Y * extendPinnedScalar (Pi.single p 1) r.castSucc Y
  let cF_d : TorusSite n_f → LatticeSite → MultiLayerUnpinnedSite m L s → ℝ :=
    fun O off p => cF (O + projTorus n_f off) p - cF O p
  let cP_d : TorusSite n_f → LatticeSite → MultiLayerUnpinnedSite m L s → ℝ :=
    fun O off p => cP (O + projTorus n_f off) p - cP O p
  have hlin_fF : ∀ (z : Fin D → ℝ) (x : TorusSite n_f) (a : Fin M.dim),
      f_fine z x a = ∑ p, cF x p * z (eIdx (p, a)) := fun z x a => by
    dsimp only [f_fine, cF]; unfold extendPinnedScalar
    split_ifs with hx
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r.succ, x⟩, hx⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_fP : ∀ (z : Fin D → ℝ) (x : TorusSite n_f) (a : Fin M.dim),
      f_pred z x a = ∑ p, cP x p * z (eIdx (p, a)) := fun z x a => by
    dsimp only [f_pred, cP]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    unfold extendPinnedScalar
    split_ifs with hY
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r.castSucc, Y⟩, hY⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_XF : ∀ (z : Fin D → ℝ) (x : TorusSite n_f),
      (∑ a : Fin M.dim, (f_fine z x a : ℂ) • T a) =
      ∑ p, (cF x p : ℂ) • gaussLieField T eIdx z p := fun z x => by
    simp_rw [hlin_fF z x, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold gaussLieField; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, smul_smul]
  have hlin_XP : ∀ (z : Fin D → ℝ) (x : TorusSite n_f),
      (∑ a : Fin M.dim, (f_pred z x a : ℂ) • T a) =
      ∑ p, (cP x p : ℂ) • gaussLieField T eIdx z p := fun z x => by
    simp_rw [hlin_fP z x, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold gaussLieField; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_mul, smul_smul]
  let B : (MultiLayerUnpinnedSite m L s → ℝ) → (MultiLayerUnpinnedSite m L s → ℝ) → ℝ :=
    fun u v => ∑ p, ∑ q, u p * v q * C p q
  have hB_Rsum : ∀ (O : TorusSite n_f) (r₁ r₂ : LatticeSite),
      R_sum O r₁ r₂ = (M.dim : ℝ) * B (cP_d O r₁) (cP_d O r₂) := fun O r₁ r₂ => by
    dsimp only [R_sum, B]
    have hterm : ∀ a : Fin M.dim,
        (∫ z, (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
              (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)) =
        ∑ p, ∑ q, cP_d O r₁ p * cP_d O r₂ q * C p q := fun a => by
      have heq : (fun z => (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
            (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)) =
          fun z => (∑ p, cP_d O r₁ p * z (eIdx (p, a))) * (∑ q, cP_d O r₂ q * z (eIdx (q, a))) := by
        funext z
        have hd : ∀ off, f_pred z (O + projTorus n_f off) a - f_pred z O a =
            ∑ p, cP_d O off p * z (eIdx (p, a)) := fun off => by
          rw [hlin_fP z (O + projTorus n_f off) a, hlin_fP z O a, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by dsimp only [cP_d]; ring
        rw [hd r₁, hd r₂]
      rw [heq]; exact (hB_eq (cP_d O r₁) (cP_d O r₂) a).2
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB_split : ∀ (O : TorusSite n_f) (r₁ r₂ : LatticeSite),
      B (cF_d O r₁) (cF_d O r₂) = B (cP_d O r₁) (cP_d O r₂) + D_tor O r₁ r₂ := by
    intro O r₁ r₂
    have hbase : ∀ x y : TorusSite n_f, B (cF x) (cF y) = B (cP x) (cP y) + torusC fam h m_c x y := by
      intro x y
      have h1 : B (cF x) (cF y) = ∫ z, f_fine z x a0 * f_fine z y a0 ∂(centeredGaussProb Q) := by
        dsimp only [B]; rw [← (hB_eq (cF x) (cF y) a0).2]; congr 1; funext z; rw [hlin_fF, hlin_fF]
      have h2 : B (cP x) (cP y) = ∫ z, f_pred z x a0 * f_pred z y a0 ∂(centeredGaussProb Q) := by
        dsimp only [B]; rw [← (hB_eq (cP x) (cP y) a0).2]; congr 1; funext z; rw [hlin_fP, hlin_fP]
      have hres_eq : ∀ z, f_fine z x a0 * f_fine z y a0 =
          f_pred z x a0 * f_pred z y a0 +
          f_pred z x a0 * (f_fine z y a0 - f_pred z y a0) +
          f_pred z y a0 * (f_fine z x a0 - f_pred z x a0) +
          (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0) := fun _ => by ring
      have hiP : Integrable (fun z => f_pred z x a0 * f_pred z y a0) (centeredGaussProb Q) := by
        have heq : (fun z => f_pred z x a0 * f_pred z y a0) =
            fun z => (∑ p, cP x p * z (eIdx (p, a0))) * (∑ q, cP y q * z (eIdx (q, a0))) := by
          funext z; rw [hlin_fP, hlin_fP]
        rw [heq]; exact (hB_eq (cP x) (cP y) a0).1
      have hiPR : ∀ u v : TorusSite n_f,
          Integrable (fun z => f_pred z u a0 * (f_fine z v a0 - f_pred z v a0)) (centeredGaussProb Q) ∧
          ∫ z, f_pred z u a0 * (f_fine z v a0 - f_pred z v a0) ∂(centeredGaussProb Q) = 0 := fun u v => by
        have heq : (fun z => f_pred z u a0 * (f_fine z v a0 - f_pred z v a0)) =
            fun z => (∑ p, cP u p * z (eIdx (p, a0))) * (∑ q, (cF v q - cP v q) * z (eIdx (q, a0))) := by
          funext z; rw [hlin_fP z u a0, hlin_fF z v a0, hlin_fP z v a0, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun q _ => by ring
        have hint : Integrable (fun z => f_pred z u a0 * (f_fine z v a0 - f_pred z v a0)) (centeredGaussProb Q) := by
          rw [heq]; exact (hB_eq (cP u) (fun q => cF v q - cP v q) a0).1
        refine ⟨hint, ?_⟩
        have hsum_eq : (fun z => f_pred z u a0 * (f_fine z v a0 - f_pred z v a0)) =
            fun z => ∑ Y : TorusSite m_c, torusP fam h m_c u Y *
              (extendPinnedScalar (fun p => z (eIdx (p, a0))) r.castSucc Y *
                (f_fine z v a0 - f_pred z v a0)) := by
          funext z; dsimp only [f_pred]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun Y _ => by ring
        have hiY : ∀ Y : TorusSite m_c, Integrable (fun z =>
            extendPinnedScalar (fun p => z (eIdx (p, a0))) r.castSucc Y *
              (f_fine z v a0 - f_pred z v a0)) (centeredGaussProb Q) := fun Y => by
          let cY : MultiLayerUnpinnedSite m L s → ℝ := fun p => extendPinnedScalar (Pi.single p 1) r.castSucc Y
          have heqY : (fun z => extendPinnedScalar (fun p => z (eIdx (p, a0))) r.castSucc Y *
                (f_fine z v a0 - f_pred z v a0)) =
              fun z => (∑ p, cY p * z (eIdx (p, a0))) * (∑ q, (cF v q - cP v q) * z (eIdx (q, a0))) := by
            funext z; rw [hlin_fF z v a0, hlin_fP z v a0, ← Finset.sum_sub_distrib]
            congr 1
            · dsimp only [cY]; unfold extendPinnedScalar; split_ifs with hc
              · simp
              · rw [Finset.sum_eq_single ⟨⟨r.castSucc, Y⟩, hc⟩]
                · simp
                · intro p _ hp; simp [Ne.symm hp]
                · intro hm; exact absurd (Finset.mem_univ _) hm
            · refine Finset.sum_congr rfl fun q _ => by ring
          rw [heqY]; exact (hB_eq cY (fun q => cF v q - cP v q) a0).1
        rw [hsum_eq, integral_finsetSum Finset.univ fun Y _ => (hiY Y).const_mul _]
        exact Finset.sum_eq_zero fun Y _ => by
          rw [integral_const_mul]
          have h0 : (∫ z, extendPinnedScalar (fun p => z (eIdx (p, a0))) r.castSucc Y *
              (f_fine z v a0 - f_pred z v a0) ∂(centeredGaussProb Q)) = 0 :=
            hcross r.val le_rfl Y v
          rw [h0, mul_zero]
      have hiRR : Integrable (fun z => (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0))
          (centeredGaussProb Q) := by
        have heq : (fun z => (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0)) =
            fun z => (∑ p, (cF x p - cP x p) * z (eIdx (p, a0))) *
              (∑ q, (cF y q - cP y q) * z (eIdx (q, a0))) := by
          funext z; rw [hlin_fF, hlin_fP, hlin_fF, hlin_fP, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        rw [heq]; exact (hB_eq (fun p => cF x p - cP x p) (fun q => cF y q - cP y q) a0).1
      rw [h1, h2]
      simp_rw [hres_eq]
      rw [integral_add_fun_pfc (integrable_add_fun_pfc (integrable_add_fun_pfc hiP (hiPR x y).1) (hiPR y x).1) hiRR,
        integral_add_fun_pfc (integrable_add_fun_pfc hiP (hiPR x y).1) (hiPR y x).1,
        integral_add_fun_pfc hiP (hiPR x y).1, (hiPR x y).2, (hiPR y x).2, add_zero, add_zero]
      congr 1
      have hrr_eq := hschur.1 r r x y a0 a0
      simp only [↓reduceIte, ↓reduceDIte] at hrr_eq
      exact hrr_eq
    have hB_exp : ∀ (u₁ u₂ v₁ v₂ : MultiLayerUnpinnedSite m L s → ℝ),
        B (fun p => u₁ p - u₂ p) (fun q => v₁ q - v₂ q) =
        B u₁ v₁ - B u₂ v₁ - B u₁ v₂ + B u₂ v₂ := fun u₁ u₂ v₁ v₂ => by
      dsimp only [B]
      have hterm : ∀ p q, (u₁ p - u₂ p) * (v₁ q - v₂ q) * C p q =
          u₁ p * v₁ q * C p q - u₂ p * v₁ q * C p q - u₁ p * v₂ q * C p q + u₂ p * v₂ q * C p q :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    dsimp only [cF_d, cP_d, D_tor]
    rw [hB_exp, hB_exp, hbase, hbase, hbase, hbase]; ring
  let C_P : ℝ := max 2 fam.C0
  let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
  let V_max : ℝ := 4 * (C_base * (C_P ^ 2) ^ r.succ.val)
  have hV_nn : 0 ≤ V_max := by
    have := covEnvConst_nonneg fam
    have : 0 ≤ C_P := by linarith [le_max_left (2 : ℝ) fam.C0]
    positivity
  have hvar_F : ∀ (O : TorusSite n_f) (off : LatticeSite), B (cF_d O off) (cF_d O off) ≤ V_max := by
    intro O off
    dsimp only [B]; rw [← (hB_eq (cF_d O off) (cF_d O off) a0).2]
    have hpt : (fun z : Fin D → ℝ =>
        (∑ p, cF_d O off p * z (eIdx (p, a0))) * (∑ q, cF_d O off q * z (eIdx (q, a0)))) =
        fun z => f_fine z (O + projTorus n_f off) a0 * f_fine z (O + projTorus n_f off) a0 -
          f_fine z (O + projTorus n_f off) a0 * f_fine z O a0 -
          f_fine z O a0 * f_fine z (O + projTorus n_f off) a0 +
          f_fine z O a0 * f_fine z O a0 := by
      funext z
      have hd : (∑ p, cF_d O off p * z (eIdx (p, a0))) =
          f_fine z (O + projTorus n_f off) a0 - f_fine z O a0 := by
        dsimp only [cF_d]; simp_rw [sub_mul, Finset.sum_sub_distrib, ← hlin_fF]
      rw [hd]; ring
    have hiF2 : ∀ x y : TorusSite n_f, Integrable (fun z => f_fine z x a0 * f_fine z y a0) (centeredGaussProb Q) := fun x y => by
      have heq : (fun z => f_fine z x a0 * f_fine z y a0) =
          fun z => (∑ p, cF x p * z (eIdx (p, a0))) * (∑ q, cF y q * z (eIdx (q, a0))) := by
        funext z; rw [hlin_fF, hlin_fF]
      rw [heq]; exact (hB_eq (cF x) (cF y) a0).1
    rw [hpt,
      integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hiF2 _ _) (hiF2 _ _)) (hiF2 _ _)) (hiF2 _ _),
      integral_sub_fun_pfc (integrable_sub_fun_pfc (hiF2 _ _) (hiF2 _ _)) (hiF2 _ _),
      integral_sub_fun_pfc (hiF2 _ _) (hiF2 _ _)]
    have b1 := (le_abs_self _).trans (hcov r.succ (O + projTorus n_f off) (O + projTorus n_f off) a0 a0)
    have b2 := (neg_le_abs _).trans (hcov r.succ (O + projTorus n_f off) O a0 a0)
    have b3 := (neg_le_abs _).trans (hcov r.succ O (O + projTorus n_f off) a0 a0)
    have b4 := (le_abs_self _).trans (hcov r.succ O O a0 a0)
    dsimp only [V_max, f_fine] at b1 b2 b3 b4 ⊢; linarith
  have hvar_P : ∀ (O : TorusSite n_f) (off : LatticeSite), B (cP_d O off) (cP_d O off) ≤ V_max := by
    intro O off
    have hD_nn : 0 ≤ D_tor O off off := by
      have hhi : ∀ x y : TorusSite n_f,
          Integrable (fun z => (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0))
            (centeredGaussProb Q) ∧
          ∫ z, (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0) ∂(centeredGaussProb Q) =
            torusC fam h m_c x y := fun x y => by
        have heq : (fun z => (f_fine z x a0 - f_pred z x a0) * (f_fine z y a0 - f_pred z y a0)) =
            fun z => (∑ p, (cF x p - cP x p) * z (eIdx (p, a0))) *
              (∑ q, (cF y q - cP y q) * z (eIdx (q, a0))) := by
          funext z; rw [hlin_fF, hlin_fP, hlin_fF, hlin_fP, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        refine ⟨by rw [heq]; exact (hB_eq _ _ a0).1, ?_⟩
        have hrr_eq := hschur.1 r r x y a0 a0
        simp only [↓reduceIte, ↓reduceDIte] at hrr_eq
        exact hrr_eq
      have hsq : ∫ z, ((f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) -
            (f_fine z O a0 - f_pred z O a0)) ^ 2 ∂(centeredGaussProb Q) = D_tor O off off := by
        have hexp : (fun z => ((f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) -
              (f_fine z O a0 - f_pred z O a0)) ^ 2) =
            fun z => (f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) *
                (f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) -
              (f_fine z O a0 - f_pred z O a0) *
                (f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) -
              (f_fine z (O + projTorus n_f off) a0 - f_pred z (O + projTorus n_f off) a0) *
                (f_fine z O a0 - f_pred z O a0) +
              (f_fine z O a0 - f_pred z O a0) * (f_fine z O a0 - f_pred z O a0) := by funext z; ring
        rw [hexp,
          integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hhi _ _).1 (hhi _ _).1) (hhi _ _).1) (hhi _ _).1,
          integral_sub_fun_pfc (integrable_sub_fun_pfc (hhi _ _).1 (hhi _ _).1) (hhi _ _).1,
          integral_sub_fun_pfc (hhi _ _).1 (hhi _ _).1,
          (hhi _ _).2, (hhi _ _).2, (hhi _ _).2, (hhi _ _).2]
      rw [← hsq]; exact integral_nonneg fun _ => sq_nonneg _
    linarith [hvar_F O off, hB_split O off off]
  have hrewF : (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_fine z)) =
      fun z => ∑ O : TorusSite n_f, ∑' rr : Fin 4 → LatticeSite,
        c4.coeff rr * symQuarticTensor
          (∑ p, (cF_d O (rr 0) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cF_d O (rr 1) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cF_d O (rr 2) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cF_d O (rr 3) p : ℂ) • gaussLieField T eIdx z p) := by
    funext z; rw [evalTorusQuart_liftColor_eq hσ T n_f c4 (f_fine z)]
    refine Finset.sum_congr rfl fun O _ => tsum_congr fun rr => ?_
    have hXd : ∀ off, (∑ a : Fin M.dim, (f_fine z (O + projTorus n_f off) a : ℂ) • T a) -
        (∑ a : Fin M.dim, (f_fine z O a : ℂ) • T a) =
        ∑ p, (cF_d O off p : ℂ) • gaussLieField T eIdx z p := fun off => by
      rw [hlin_XF, hlin_XF, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [cF_d]; rw [Complex.ofReal_sub, sub_smul]
    exact congrArg (c4.coeff rr * ·) (by dsimp only []; rw [hXd (rr 0), hXd (rr 1), hXd (rr 2), hXd (rr 3)])
  have hrewP : (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_pred z)) =
      fun z => ∑ O : TorusSite n_f, ∑' rr : Fin 4 → LatticeSite,
        c4.coeff rr * symQuarticTensor
          (∑ p, (cP_d O (rr 0) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cP_d O (rr 1) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cP_d O (rr 2) p : ℂ) • gaussLieField T eIdx z p)
          (∑ p, (cP_d O (rr 3) p : ℂ) • gaussLieField T eIdx z p) := by
    funext z; rw [evalTorusQuart_liftColor_eq hσ T n_f c4 (f_pred z)]
    refine Finset.sum_congr rfl fun O _ => tsum_congr fun rr => ?_
    have hXd : ∀ off, (∑ a : Fin M.dim, (f_pred z (O + projTorus n_f off) a : ℂ) • T a) -
        (∑ a : Fin M.dim, (f_pred z O a : ℂ) • T a) =
        ∑ p, (cP_d O off p : ℂ) • gaussLieField T eIdx z p := fun off => by
      rw [hlin_XP, hlin_XP, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [cP_d]; rw [Complex.ofReal_sub, sub_smul]
    exact congrArg (c4.coeff rr * ·) (by dsimp only []; rw [hXd (rr 0), hXd (rr 1), hXd (rr 2), hXd (rr 3)])
  have hOF := fun O : TorusSite n_f =>
    tsum_symQuartic_expect_pfc M T hskew eIdx Q (multiLayerScalarMatrix spec m s) C hQ_eq
      hA c_min hc_pos hlo hAC hσ c4 (fun rr k => cF_d O (rr k)) hV_nn
      (fun rr k => hvar_F O (rr k))
  have hOP := fun O : TorusSite n_f =>
    tsum_symQuartic_expect_pfc M T hskew eIdx Q (multiLayerScalarMatrix spec m s) C hQ_eq
      hA c_min hc_pos hlo hAC hσ c4 (fun rr k => cP_d O (rr k)) hV_nn
      (fun rr k => hvar_P O (rr k))
  rw [hrewF, hrewP]
  refine ⟨integrable_finsetSum Finset.univ fun O _ => (hOF O).1,
    integrable_finsetSum Finset.univ fun O _ => (hOP O).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun O _ => (hOF O).1,
    integral_finsetSum Finset.univ fun O _ => (hOP O).1,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [(hOF O).2.2.1, (hOP O).2.2.1, ← (hOF O).2.1.tsum_sub (hOP O).2.1]
  congr 1; funext rr
  change c4.coeff rr *
      (lieCasimirSqNorm T * (B (cF_d O (rr 0)) (cF_d O (rr 1)) * B (cF_d O (rr 2)) (cF_d O (rr 3))) +
       (lieAnticommSqSum T / 4) *
         (B (cF_d O (rr 0)) (cF_d O (rr 2)) * B (cF_d O (rr 1)) (cF_d O (rr 3)) +
          B (cF_d O (rr 0)) (cF_d O (rr 3)) * B (cF_d O (rr 1)) (cF_d O (rr 2)))) -
    c4.coeff rr *
      (lieCasimirSqNorm T * (B (cP_d O (rr 0)) (cP_d O (rr 1)) * B (cP_d O (rr 2)) (cP_d O (rr 3))) +
       (lieAnticommSqSum T / 4) *
         (B (cP_d O (rr 0)) (cP_d O (rr 2)) * B (cP_d O (rr 1)) (cP_d O (rr 3)) +
          B (cP_d O (rr 0)) (cP_d O (rr 3)) * B (cP_d O (rr 1)) (cP_d O (rr 2)))) = _
  rw [hB_split O (rr 0) (rr 1), hB_split O (rr 2) (rr 3),
    hB_split O (rr 0) (rr 2), hB_split O (rr 1) (rr 3),
    hB_split O (rr 0) (rr 3), hB_split O (rr 1) (rr 2),
    hB_Rsum O (rr 0) (rr 1), hB_Rsum O (rr 2) (rr 3),
    hB_Rsum O (rr 0) (rr 2), hB_Rsum O (rr 1) (rr 3),
    hB_Rsum O (rr 0) (rr 3), hB_Rsum O (rr 1) (rr 2)]
  field_simp [hd_pos.ne']
  ring

/-! ### 2. Fresh Quartic `S4_fresh`, Canonical Quartic Orbit `V4_bulk` & Quartic Contraction -/

/-! #### 2A. Reusable Exponential-Weight, Lattice-Shift & Torus-Periodization Helpers -/

private lemma pathWeight_half_le_exp_three_quarters_pfc {μ t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t) :
    pathWeight (μ / 2) t ≤ (1 + 8 / μ) ^ 2 * Real.exp ((3 * μ / 4) * t) := by
  unfold pathWeight
  have h1 : 1 + t ≤ (1 + 8 / μ) * Real.exp ((μ / 8) * t) := by
    have hexp : 1 + (μ / 8) * t ≤ Real.exp ((μ / 8) * t) := by
      linarith [Real.add_one_le_exp ((μ / 8) * t)]
    have hmul : (1 + 8 / μ) * (1 + (μ / 8) * t) = 1 + t + 8 / μ + (μ / 8) * t := by
      field_simp [hμ.ne']; ring
    have hge : 1 + t ≤ (1 + 8 / μ) * (1 + (μ / 8) * t) := by
      rw [hmul]; have : 0 ≤ 8 / μ := by positivity
      have : 0 ≤ (μ / 8) * t := by positivity
      linarith
    exact hge.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hsq : (1 + t) ^ 2 ≤ (1 + 8 / μ) ^ 2 * Real.exp ((μ / 4) * t) := by
    have h2 := mul_self_le_mul_self (by linarith) h1
    have hrhs : ((1 + 8 / μ) * Real.exp ((μ / 8) * t)) * ((1 + 8 / μ) * Real.exp ((μ / 8) * t)) =
        (1 + 8 / μ) ^ 2 * Real.exp ((μ / 4) * t) := by
      have he : Real.exp ((μ / 8) * t) * Real.exp ((μ / 8) * t) = Real.exp ((μ / 4) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc _ = (1 + 8 / μ) ^ 2 * (Real.exp ((μ / 8) * t) * Real.exp ((μ / 8) * t)) := by ring
        _ = _ := by rw [he]
    rw [← sq] at h2
    exact h2.trans_eq hrhs
  calc Real.exp ((μ / 2) * t) * (1 + t) ^ 2
      ≤ Real.exp ((μ / 2) * t) * ((1 + 8 / μ) ^ 2 * Real.exp ((μ / 4) * t)) :=
        mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
    _ = (1 + 8 / μ) ^ 2 * (Real.exp ((μ / 2) * t) * Real.exp ((μ / 4) * t)) := by ring
    _ = (1 + 8 / μ) ^ 2 * Real.exp ((3 * μ / 4) * t) := by
        rw [← Real.exp_add]; congr 2; ring

private lemma latDist_origin_le_siteDistToCoarse_add_pfc {L : ℕ} (x u : LatticeSite) :
    latDist (0, 0) u ≤ siteDistToCoarse L x u + siteDistToCoarse L x (0, 0) := by
  unfold latDist siteDistToCoarse
  have h1 : (|(0 : ℤ) - u.1| : ℝ) ≤
      |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - (u.1 : ℝ)| +
      |((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((0 : ℤ) : ℝ)| := by
    simp only [zero_sub, abs_neg, Int.cast_zero, sub_zero]
    have htri := abs_sub_le (u.1 : ℝ) (((x.1 : ℝ) - blockCenterOffset L) / (L : ℝ)) 0
    rw [sub_zero, sub_zero, abs_sub_comm (u.1 : ℝ)] at htri
    exact htri
  have h2 : (|(0 : ℤ) - u.2| : ℝ) ≤
      |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - (u.2 : ℝ)| +
      |((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ) - ((0 : ℤ) : ℝ)| := by
    simp only [zero_sub, abs_neg, Int.cast_zero, sub_zero]
    have htri := abs_sub_le (u.2 : ℝ) (((x.2 : ℝ) - blockCenterOffset L) / (L : ℝ)) 0
    rw [sub_zero, sub_zero, abs_sub_comm (u.2 : ℝ)] at htri
    exact htri
  push_cast
  linarith

private lemma siteDistToCoarse_origin_le_of_anchor_pfc {L : ℕ} (hL : 1 ≤ L)
    {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) (j : LatticeSite) :
    siteDistToCoarse L j (0, 0) ≤ 1 + latDist o j / (L : ℝ) := by
  have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ho0 := siteDistToCoarse_anchor_offset_le hL ho (0, 0)
  have h0eq : latAdd o (0, 0) = o := by cases o; simp [latAdd]
  have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
  rw [h0eq, hd0, zero_div, add_zero] at ho0
  have hcoord : ∀ a b : ℤ,
      |((b : ℝ) - blockCenterOffset L) / (L : ℝ) - 0| ≤
        |((a : ℝ) - blockCenterOffset L) / (L : ℝ) - 0| + (|a - b| : ℝ) / (L : ℝ) := fun a b => by
    simp only [sub_zero]
    have hsplit : ((b : ℝ) - blockCenterOffset L) / (L : ℝ) =
        ((a : ℝ) - blockCenterOffset L) / (L : ℝ) + ((b : ℝ) - (a : ℝ)) / (L : ℝ) := by
      field_simp [hLr.ne']; ring
    rw [hsplit]
    have htri := abs_add_le (((a : ℝ) - blockCenterOffset L) / (L : ℝ)) (((b : ℝ) - (a : ℝ)) / (L : ℝ))
    have hab : |((b : ℝ) - (a : ℝ)) / (L : ℝ)| = ((|a - b| : ℤ) : ℝ) / (L : ℝ) := by
      rw [abs_div, abs_of_pos hLr, abs_sub_comm, ← Int.cast_sub, ← Int.cast_abs]
    rw [hab] at htri
    simpa [Int.cast_abs] using htri
  have hc1 := hcoord o.1 j.1
  have hc2 := hcoord o.2 j.2
  unfold siteDistToCoarse at ho0 ⊢
  unfold latDist
  simp only [Int.cast_zero] at ho0 ⊢
  push_cast at hc1 hc2 ⊢
  rw [add_div]
  linarith

private lemma fam_P_exp_tsum_pfc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    Summable (fun y : LatticeSite => |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' y : LatticeSite, |fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤ fam.C0 :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.P_row_bounds h).1 x)⟩

private lemma fam_P_hist_exp_tsum_pfc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (x : LatticeSite) :
    Summable (fun y : LatticeSite =>
      |fam.P hbar x y - fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y)) ∧
    ∑' y : LatticeSite,
      |fam.P hbar x y - fam.P h x y| * Real.exp (fam.m_op * siteDistToCoarse L x y) ≤
      fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).1 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).1 x)⟩

private lemma fam_K_hist_exp_tsum_pfc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (x : LatticeSite) :
    Summable (fun y : LatticeSite =>
      |fam.K hbar x y - fam.K h x y| * Real.exp (fam.m_op * latDist x y)) ∧
    ∑' y : LatticeSite,
      |fam.K hbar x y - fam.K h x y| * Real.exp (fam.m_op * latDist x y) ≤
      fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) :=
  ⟨summable_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).2 x),
   Real.tsum_le_of_sum_le (fun _ => by positivity) ((fam.history_diff_bounds h hbar hh).2 x)⟩

private lemma weighted_origin_exp_tsum_of_coarse_pfc {L : ℕ}
    {μ M : ℝ} (hμ : 0 < μ) (x : LatticeSite) (g : LatticeSite → ℝ)
    (hg_s : Summable (fun u : LatticeSite => |g u| * Real.exp (μ * siteDistToCoarse L x u)))
    (hg_le : ∑' u : LatticeSite, |g u| * Real.exp (μ * siteDistToCoarse L x u) ≤ M) :
    Summable (fun u : LatticeSite => |g u| * Real.exp ((3 * μ / 4) * latDist (0, 0) u)) ∧
    ∑' u : LatticeSite, |g u| * Real.exp ((3 * μ / 4) * latDist (0, 0) u) ≤
      M * Real.exp ((3 * μ / 4) * siteDistToCoarse L x (0, 0)) := by
  have hpt : ∀ u : LatticeSite,
      |g u| * Real.exp ((3 * μ / 4) * latDist (0, 0) u) ≤
      (|g u| * Real.exp (μ * siteDistToCoarse L x u)) *
        Real.exp ((3 * μ / 4) * siteDistToCoarse L x (0, 0)) := fun u => by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have htri := latDist_origin_le_siteDistToCoarse_add_pfc (L := L) x u
    have hsd : 0 ≤ siteDistToCoarse L x u := by unfold siteDistToCoarse; positivity
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hg_s.mul_right _)
  refine ⟨hs, (hs.tsum_le_tsum hpt (hg_s.mul_right _)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le

private lemma tsum_prod_mul_pfc {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable (fun a => |f a|)) (hg : Summable (fun b => |g b|)) :
    Summable (fun p : α × β => f p.1 * g p.2) ∧
    (∑' p : α × β, f p.1 * g p.2) = (∑' a, f a) * (∑' b, g b) := by
  have habs : Summable (fun p : α × β => |f p.1 * g p.2|) :=
    (hf.mul_of_nonneg hg (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
      fun p => (abs_mul _ _).symm
  have hs := Summable.of_abs habs
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod' (fun a => (Summable.of_abs hg).mul_left (f a))]
  simp_rw [tsum_mul_left]
  exact tsum_mul_right

private lemma tsum_fin4_prod_pfc {f0 f1 f2 f3 : LatticeSite → ℝ}
    (h0 : Summable (fun u => |f0 u|)) (h1 : Summable (fun u => |f1 u|))
    (h2 : Summable (fun u => |f2 u|)) (h3 : Summable (fun u => |f3 u|)) :
    Summable (fun v : Fin 4 → LatticeSite => |f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3)|) ∧
    ∑' v : Fin 4 → LatticeSite, |f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3)| =
      (∑' u, |f0 u|) * (∑' u, |f1 u|) * (∑' u, |f2 u|) * (∑' u, |f3 u|) := by
  let e4 : (Fin 4 → LatticeSite) ≃ LatticeSite × LatticeSite × LatticeSite × LatticeSite :=
    { toFun := fun v => (v 0, v 1, v 2, v 3)
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
      left_inv := fun v => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  obtain ⟨s23, e23⟩ := tsum_prod_mul_pfc (h2.congr fun _ => (abs_abs _).symm) (h3.congr fun _ => (abs_abs _).symm)
  obtain ⟨s123, e123⟩ := tsum_prod_mul_pfc (h1.congr fun _ => (abs_abs _).symm)
    (s23.congr fun _ => (abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))).symm)
  obtain ⟨s0123, e0123⟩ := tsum_prod_mul_pfc (h0.congr fun _ => (abs_abs _).symm)
    (s123.congr fun _ => (abs_of_nonneg (mul_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))).symm)
  have hrew : ∀ v : Fin 4 → LatticeSite,
      |f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3)| =
      |f0 (v 0)| * (|f1 (v 1)| * (|f2 (v 2)| * |f3 (v 3)|)) := fun v => by
    rw [abs_mul, abs_mul, abs_mul]; ring
  have hs : Summable (fun v : Fin 4 → LatticeSite => |f0 (v 0) * f1 (v 1) * f2 (v 2) * f3 (v 3)|) := by
    rw [← e4.symm.summable_iff]
    exact s0123.congr fun t => (hrew (e4.symm t)).symm
  refine ⟨hs, ?_⟩
  rw [← e4.symm.tsum_eq]
  have hfun : (fun t : LatticeSite × LatticeSite × LatticeSite × LatticeSite =>
      |f0 (e4.symm t 0) * f1 (e4.symm t 1) * f2 (e4.symm t 2) * f3 (e4.symm t 3)|) =
      fun t => |f0 t.1| * (|f1 t.2.1| * (|f2 t.2.2.1| * |f3 t.2.2.2|)) := by
    funext ⟨a, b, c, d⟩; exact hrew (e4.symm (a, b, c, d))
  rw [hfun, e0123, e123, e23]; ring

private lemma blockAvgKernel_nonneg_pfc (L : ℕ) (w x : LatticeSite) :
    0 ≤ blockAvgKernel smoothL5Profile1D L w x := by
  unfold blockAvgKernel
  split_ifs with h
  · unfold blockAvgWeight
    have hnum : 0 ≤ blockWeight1D smoothL5Profile1D L (Int.toNat (x.1 - (L : ℤ) * w.1)) *
        blockWeight1D smoothL5Profile1D L (Int.toNat (x.2 - (L : ℤ) * w.2)) :=
      mul_nonneg (smoothL5Profile1D.nonneg _) (smoothL5Profile1D.nonneg _)
    have hden : 0 ≤ ∑ s₁ ∈ Finset.range L, ∑ s₂ ∈ Finset.range L,
        blockWeight1D smoothL5Profile1D L s₁ * blockWeight1D smoothL5Profile1D L s₂ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (smoothL5Profile1D.nonneg _) (smoothL5Profile1D.nonneg _)
    exact div_nonneg hnum hden
  · exact le_rfl

private lemma blockAvgKernel_sum_one_pfc {L : ℕ} (hL : 6 ≤ L) :
    ∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o = 1 := by
  let e : Fin L × Fin L ≃ { x : LatticeSite // x ∈ blockAnchorSites L (0, 0) } :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨by omega, by have := p.1.isLt; omega⟩, ⟨by omega, by have := p.2.isLt; omega⟩⟩⟩
      invFun := fun x =>
        (⟨Int.toNat x.1.1, by have hx := mem_blockAnchorSites x.2; omega⟩,
         ⟨Int.toNat x.1.2, by have hx := mem_blockAnchorSites x.2; omega⟩)
      left_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ => by apply Prod.ext <;> apply Fin.ext <;> simp
      right_inv := fun ⟨⟨x1, x2⟩, hx⟩ => by
        have h := mem_blockAnchorSites hx
        apply Subtype.ext; apply Prod.ext <;> dsimp only [] <;> omega }
  rw [← Finset.sum_attach (blockAnchorSites L (0, 0)) (fun x => blockAvgKernel smoothL5Profile1D L (0, 0) x)]
  change (∑ x : { x : LatticeSite // x ∈ blockAnchorSites L (0, 0) },
    blockAvgKernel smoothL5Profile1D L (0, 0) x.1) = 1
  rw [← Fintype.sum_equiv e (fun p => smoothL5BumpWeight L p)
    (fun x => blockAvgKernel smoothL5Profile1D L (0, 0) x.1)]
  · exact smoothL5BumpWeight_sum L hL
  · intro p
    have hcond : (L : ℤ) * 0 ≤ (p.1.val : ℤ) ∧ (p.1.val : ℤ) < (L : ℤ) * 0 + (L : ℤ) ∧
        (L : ℤ) * 0 ≤ (p.2.val : ℤ) ∧ (p.2.val : ℤ) < (L : ℤ) * 0 + (L : ℤ) :=
      ⟨by omega, by have := p.1.isLt; omega, by omega, by have := p.2.isLt; omega⟩
    change smoothL5BumpWeight L p =
      if (L : ℤ) * 0 ≤ (p.1.val : ℤ) ∧ (p.1.val : ℤ) < (L : ℤ) * 0 + (L : ℤ) ∧
         (L : ℤ) * 0 ≤ (p.2.val : ℤ) ∧ (p.2.val : ℤ) < (L : ℤ) * 0 + (L : ℤ) then
        blockAvgWeight smoothL5Profile1D L
          (Int.toNat ((p.1.val : ℤ) - (L : ℤ) * 0))
          (Int.toNat ((p.2.val : ℤ) - (L : ℤ) * 0))
      else 0
    rw [ite_eq_left_iff.mpr (fun h => absurd hcond h)]
    simp only [mul_zero, sub_zero, Int.toNat_natCast]
    exact (blockAvgWeight_smoothL5Profile1D_eq hL p).symm

private lemma torusQ_apply_eq_blockAvgKernel_pfc {L m : ℕ} [NeZero L] [NeZero m]
    (O : TorusSite m) (o : LatticeSite) (ho : o ∈ blockAnchorSites L (0, 0)) :
    torusQ smoothL5Profile1D L m O (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) =
      blockAvgKernel smoothL5Profile1D L (0, 0) o := by
  have hmL_pos : 0 < m * L := mul_pos (NeZero.pos m) (NeZero.pos L)
  have hO1 : 0 ≤ (liftSite O).1 ∧ (liftSite O).1 < (m : ℤ) := by
    unfold liftSite; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O.1)⟩
  have hO2 : 0 ≤ (liftSite O).2 ∧ (liftSite O).2 < (m : ℤ) := by
    unfold liftSite; exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O.2)⟩
  have ho_b := mem_blockAnchorSites ho
  have hlift : liftSite (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) =
      latAdd (latScale (L : ℤ) (liftSite O)) o := by
    have hL_pos : 0 < L := NeZero.pos L
    have h1_nn : 0 ≤ (L : ℤ) * (liftSite O).1 + o.1 := by nlinarith
    have h1_lt : (L : ℤ) * (liftSite O).1 + o.1 < ((m * L : ℕ) : ℤ) := by
      push_cast; nlinarith
    have h2_nn : 0 ≤ (L : ℤ) * (liftSite O).2 + o.2 := by nlinarith
    have h2_lt : (L : ℤ) * (liftSite O).2 + o.2 < ((m * L : ℕ) : ℤ) := by
      push_cast; nlinarith
    have hmod : ∀ a : ℤ, 0 ≤ a → a < ((m * L : ℕ) : ℤ) →
        ((ZMod.val (a : ZMod (m * L)) : ℕ) : ℤ) = a := fun a ha0 halt => by
      have hnat : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg ha0).symm
      rw [hnat, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    unfold liftSite projTorus latAdd latScale
    ext <;> dsimp only []
    · exact hmod _ h1_nn h1_lt
    · exact hmod _ h2_nn h2_lt
  unfold torusQ
  rw [hlift, tsum_eq_single (0, 0)]
  · simp only [latScale, mul_zero, latAdd, add_zero]
    unfold blockAvgKernel
    have hL1 : (L : ℤ) * (liftSite O).1 ≤ (L : ℤ) * (liftSite O).1 + o.1 ∧
        (L : ℤ) * (liftSite O).1 + o.1 < (L : ℤ) * (liftSite O).1 + (L : ℤ) ∧
        (L : ℤ) * (liftSite O).2 ≤ (L : ℤ) * (liftSite O).2 + o.2 ∧
        (L : ℤ) * (liftSite O).2 + o.2 < (L : ℤ) * (liftSite O).2 + (L : ℤ) :=
      ⟨by omega, by omega, by omega, by omega⟩
    have hL0 : (L : ℤ) * 0 ≤ o.1 ∧ o.1 < (L : ℤ) * 0 + (L : ℤ) ∧
        (L : ℤ) * 0 ≤ o.2 ∧ o.2 < (L : ℤ) * 0 + (L : ℤ) :=
      ⟨by omega, by omega, by omega, by omega⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd hL1 h), ite_eq_left_iff.mpr (fun h => absurd hL0 h)]
    simp only [add_sub_cancel_left, mul_zero, sub_zero]
  · intro k hk
    unfold blockAvgKernel
    refine ite_eq_right_iff.mpr fun hmem => False.elim (hk ?_)
    have hL_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
    have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast NeZero.pos m
    simp only [latAdd, latScale, Nat.cast_mul] at hmem
    have hk1 : k.1 = 0 := by nlinarith
    have hk2 : k.2 = 0 := by nlinarith
    exact Prod.ext hk1 hk2

/-! #### 2B. Fresh Quartic `S4_fresh`, Norm & History Bounds, and Exact Zero-Winding Equality -/

/-- Bulk quadratic-defect kernel `k_D(h, x, u₁, u₂) = P_h(x, u₁) P_h(x, u₂) - δ_{u₁, u₂} P_h(x, u₁)`. -/
public noncomputable def freshKD {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (x u₁ u₂ : LatticeSite) : ℝ :=
  fam.P h x u₁ * fam.P h x u₂ - if u₁ = u₂ then fam.P h x u₁ else 0

/-- Bulk coarse-residual linear kernel `k_r(h, u) = -∑_{o ∈ I₀} q(o) P_h(o, u)`. -/
public noncomputable def freshKr {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (u : LatticeSite) : ℝ :=
  -∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o * fam.P h o u

/-- Bulk relative-block linear kernel `k_{rel}(h, o, u) = P_h(o, u) + k_r(h, u)`. -/
public noncomputable def freshKrel {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o u : LatticeSite) : ℝ :=
  fam.P h o u + freshKr fam h u

/-- Bulk `S₀` quadratic kernel `k_S(h, u₁, u₂) = ∑_{o ∈ I₀} q(o) k_{rel}(h, o, u₁) k_{rel}(h, o, u₂)`. -/
public noncomputable def freshKS {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (u₁ u₂ : LatticeSite) : ℝ :=
  ∑ o ∈ blockAnchorSites L (0, 0),
    blockAvgKernel smoothL5Profile1D L (0, 0) o * freshKrel fam h o u₁ * freshKrel fam h o u₂

/-- Raw scalar degree-4 fresh bulk coefficient matching `stepSchurFreshQuart` on every torus
with ZERO winding error. -/
public noncomputable def S4_fresh_coeff {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (v : Fin 4 → LatticeSite) : ℝ :=
  (1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
    ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) +
  (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
    blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
    freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) +
  (1 / 8 : ℝ) * (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
    freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))

private lemma weighted_origin_exp38_tsum_of_coarse_pfc {L : ℕ}
    {μ M : ℝ} (hμ : 0 < μ) (x : LatticeSite) (g : LatticeSite → ℝ)
    (hg_s : Summable (fun u : LatticeSite => |g u| * Real.exp (μ * siteDistToCoarse L x u)))
    (hg_le : ∑' u : LatticeSite, |g u| * Real.exp (μ * siteDistToCoarse L x u) ≤ M) :
    Summable (fun u : LatticeSite => |g u| * Real.exp ((3 * μ / 8) * latDist (0, 0) u)) ∧
    ∑' u : LatticeSite, |g u| * Real.exp ((3 * μ / 8) * latDist (0, 0) u) ≤
      M * Real.exp ((3 * μ / 8) * siteDistToCoarse L x (0, 0)) := by
  have hpt : ∀ u : LatticeSite,
      |g u| * Real.exp ((3 * μ / 8) * latDist (0, 0) u) ≤
      (|g u| * Real.exp (μ * siteDistToCoarse L x u)) *
        Real.exp ((3 * μ / 8) * siteDistToCoarse L x (0, 0)) := fun u => by
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    have htri := latDist_origin_le_siteDistToCoarse_add_pfc (L := L) x u
    have hsd : 0 ≤ siteDistToCoarse L x u := by unfold siteDistToCoarse; positivity
    nlinarith
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hg_s.mul_right _)
  refine ⟨hs, (hs.tsum_le_tsum hpt (hg_s.mul_right _)).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hg_le (Real.exp_pos _).le

private lemma diag_tsum_eq_pfc {f : LatticeSite → ℝ} (hf : Summable f) :
    Summable (fun uu : LatticeSite × LatticeSite => if uu.1 = uu.2 then f uu.1 else 0) ∧
    (∑' uu : LatticeSite × LatticeSite, if uu.1 = uu.2 then f uu.1 else 0) = ∑' u : LatticeSite, f u := by
  let diag : LatticeSite → LatticeSite × LatticeSite := fun u => (u, u)
  have hinj : Function.Injective diag := fun _ _ h => congrArg Prod.fst h
  have hsupp : ∀ uu : LatticeSite × LatticeSite, uu ∉ Set.range diag →
      (if uu.1 = uu.2 then f uu.1 else 0) = 0 := by
    intro ⟨a, b⟩ hnot
    have hne : a ≠ b := fun hab => hnot ⟨a, by simp [diag, hab]⟩
    simp [hne]
  have hsupp_sub : Function.support (fun uu : LatticeSite × LatticeSite => if uu.1 = uu.2 then f uu.1 else 0) ⊆
      Set.range diag := by
    intro uu huu; by_contra hnot; exact huu (hsupp uu hnot)
  have hs_range : Summable (fun u : LatticeSite => (fun uu : LatticeSite × LatticeSite =>
      if uu.1 = uu.2 then f uu.1 else 0) (diag u)) := by
    simpa [diag] using hf
  have hs : Summable (fun uu : LatticeSite × LatticeSite => if uu.1 = uu.2 then f uu.1 else 0) :=
    (Function.Injective.summable_iff hinj hsupp).mp hs_range
  refine ⟨hs, ?_⟩
  rw [← hinj.tsum_eq hsupp_sub]
  simp [diag]

private lemma freshKD_exp38_tsum_le_pfc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) (x : LatticeSite) :
    let E : ℝ := Real.exp ((3 * fam.m_op / 4) * siteDistToCoarse L x (0, 0))
    Summable (fun uu : LatticeSite × LatticeSite =>
      |freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2))) ∧
    ∑' uu : LatticeSite × LatticeSite,
      |freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      (fam.C0 ^ 2 + fam.C0) * E := by
  intro E
  have hP38 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op x (fam.P h x)
    (fam_P_exp_tsum_pfc fam h x).1 (fam_P_exp_tsum_pfc fam h x).2
  have hP34 := weighted_origin_exp_tsum_of_coarse_pfc fam.hm_op x (fam.P h x)
    (fam_P_exp_tsum_pfc fam h x).1 (fam_P_exp_tsum_pfc fam h x).2
  obtain ⟨hp_s, hp_eq⟩ := tsum_prod_mul_pfc
    (hP38.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
    (hP38.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  obtain ⟨hd_s, hd_eq⟩ := diag_tsum_eq_pfc hP34.1
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      (|fam.P h x uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
        (|fam.P h x uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)) +
      (if uu.1 = uu.2 then |fam.P h x uu.1| * Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) uu.1) else 0) := by
    intro ⟨u₁, u₂⟩
    have htri : |freshKD fam h x u₁ u₂| ≤ |fam.P h x u₁| * |fam.P h x u₂| +
        (if u₁ = u₂ then |fam.P h x u₁| else 0) := by
      unfold freshKD
      have h1 := abs_sub (fam.P h x u₁ * fam.P h x u₂) (if u₁ = u₂ then fam.P h x u₁ else 0)
      rw [abs_mul] at h1
      split_ifs at h1 ⊢
      · linarith
      · simp at h1 ⊢
    have hexp : Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) u₁ + latDist (0, 0) u₂)) =
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u₁) *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u₂) := by
      rw [mul_add, Real.exp_add]
    have hmul := mul_le_mul_of_nonneg_right htri
      (Real.exp_pos ((3 * fam.m_op / 8) * (latDist (0, 0) u₁ + latDist (0, 0) u₂))).le
    refine hmul.trans_eq ?_
    rw [add_mul]
    congr 1
    · rw [hexp]; ring
    · split_ifs with heq
      · subst heq; congr 1; congr 1; ring
      · simp
  have hdom_s := hp_s.add hd_s
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [hp_s.tsum_add hd_s, hp_eq, hd_eq]
  have hEsq : Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) *
      Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) = E := by
    dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
  have h1 : (∑' u, |fam.P h x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) *
      (∑' u, |fam.P h x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
      fam.C0 ^ 2 * E := by
    have hm := mul_le_mul hP38.2 hP38.2 (tsum_nonneg fun _ => by positivity) (mul_nonneg fam.hC0 (Real.exp_pos _).le)
    calc _ ≤ (fam.C0 * Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0))) *
              (fam.C0 * Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0))) := hm
      _ = fam.C0 ^ 2 * (Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) *
              Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0))) := by ring
      _ = fam.C0 ^ 2 * E := by rw [hEsq]
  linarith [hP34.2]

private lemma freshKD_hist_exp38_tsum_le_pfc {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (x : LatticeSite) :
    let E : ℝ := Real.exp ((3 * fam.m_op / 4) * siteDistToCoarse L x (0, 0))
    Summable (fun uu : LatticeSite × LatticeSite =>
      |freshKD fam hbar x uu.1 uu.2 - freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2))) ∧
    ∑' uu : LatticeSite × LatticeSite,
      |freshKD fam hbar x uu.1 uu.2 - freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * E := by
  intro E
  have hP38_h := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op x (fam.P h x)
    (fam_P_exp_tsum_pfc fam h x).1 (fam_P_exp_tsum_pfc fam h x).2
  have hP38_hb := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op x (fam.P hbar x)
    (fam_P_exp_tsum_pfc fam hbar x).1 (fam_P_exp_tsum_pfc fam hbar x).2
  have hd38 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op x (fun u => fam.P hbar x u - fam.P h x u)
    (fam_P_hist_exp_tsum_pfc fam hh x).1 (fam_P_hist_exp_tsum_pfc fam hh x).2
  have hd34 := weighted_origin_exp_tsum_of_coarse_pfc fam.hm_op x (fun u => fam.P hbar x u - fam.P h x u)
    (fam_P_hist_exp_tsum_pfc fam hh x).1 (fam_P_hist_exp_tsum_pfc fam hh x).2
  obtain ⟨s1, e1⟩ := tsum_prod_mul_pfc
    (hd38.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
    (hP38_hb.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  obtain ⟨s2, e2⟩ := tsum_prod_mul_pfc
    (hP38_h.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
    (hd38.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  obtain ⟨s3, e3⟩ := diag_tsum_eq_pfc hd34.1
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |freshKD fam hbar x uu.1 uu.2 - freshKD fam h x uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      (|fam.P hbar x uu.1 - fam.P h x uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
        (|fam.P hbar x uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)) +
      (|fam.P h x uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
        (|fam.P hbar x uu.2 - fam.P h x uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)) +
      (if uu.1 = uu.2 then |fam.P hbar x uu.1 - fam.P h x uu.1| * Real.exp ((3 * fam.m_op / 4) * latDist (0, 0) uu.1) else 0) := by
    intro ⟨u₁, u₂⟩
    have htri : |freshKD fam hbar x u₁ u₂ - freshKD fam h x u₁ u₂| ≤
        |fam.P hbar x u₁ - fam.P h x u₁| * |fam.P hbar x u₂| +
        |fam.P h x u₁| * |fam.P hbar x u₂ - fam.P h x u₂| +
        (if u₁ = u₂ then |fam.P hbar x u₁ - fam.P h x u₁| else 0) := by
      unfold freshKD
      have hsplit : (fam.P hbar x u₁ * fam.P hbar x u₂ - if u₁ = u₂ then fam.P hbar x u₁ else 0) -
          (fam.P h x u₁ * fam.P h x u₂ - if u₁ = u₂ then fam.P h x u₁ else 0) =
          ((fam.P hbar x u₁ - fam.P h x u₁) * fam.P hbar x u₂ +
           fam.P h x u₁ * (fam.P hbar x u₂ - fam.P h x u₂)) -
          (if u₁ = u₂ then fam.P hbar x u₁ - fam.P h x u₁ else 0) := by
        split_ifs <;> ring
      rw [hsplit]
      have h1 := (abs_sub ((fam.P hbar x u₁ - fam.P h x u₁) * fam.P hbar x u₂ +
          fam.P h x u₁ * (fam.P hbar x u₂ - fam.P h x u₂))
          (if u₁ = u₂ then fam.P hbar x u₁ - fam.P h x u₁ else 0)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul, abs_mul] at h1
      split_ifs at h1 ⊢
      · linarith
      · simp at h1 ⊢; linarith
    have hexp : Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) u₁ + latDist (0, 0) u₂)) =
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u₁) *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u₂) := by rw [mul_add, Real.exp_add]
    refine (mul_le_mul_of_nonneg_right htri
      (Real.exp_pos ((3 * fam.m_op / 8) * (latDist (0, 0) u₁ + latDist (0, 0) u₂))).le).trans_eq ?_
    rw [add_mul, add_mul]
    congr 1
    · congr 1 <;> (rw [hexp]; ring)
    · split_ifs with heq
      · subst heq; congr 1; congr 1; ring
      · simp
  have hdom_s := (s1.add s2).add s3
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [(s1.add s2).tsum_add s3, s1.tsum_add s2, e1, e2, e3]
  have hEsq : Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) *
      Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) = E := by
    dsimp only [E]; rw [← Real.exp_add]; congr 1; ring
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  have hm1 : (∑' u, |fam.P hbar x u - fam.P h x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) *
      (∑' u, |fam.P hbar x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
      fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * E := by
    have hm := mul_le_mul hd38.2 hP38_hb.2 (tsum_nonneg fun _ => by positivity) (mul_nonneg hCh_nn (Real.exp_pos _).le)
    calc _ ≤ _ := hm
      _ = fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
            (Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) *
             Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0))) := by ring
      _ = _ := by rw [hEsq]
  have hm2 : (∑' u, |fam.P h x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) *
      (∑' u, |fam.P hbar x u - fam.P h x u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
      fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * E := by
    have hm := mul_le_mul hP38_h.2 hd38.2 (tsum_nonneg fun _ => by positivity) (mul_nonneg fam.hC0 (Real.exp_pos _).le)
    calc _ ≤ _ := hm
      _ = fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
            (Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0)) *
             Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L x (0, 0))) := by ring
      _ = _ := by rw [hEsq]
  linarith [hd34.2]

private lemma freshKr_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    Summable (fun u : LatticeSite => |freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
    ∑' u : LatticeSite, |freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      fam.C0 * Real.exp (3 * fam.m_op / 8) := by
  have hP := fun o (ho : o ∈ blockAnchorSites L (0, 0)) =>
    weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o (fam.P h o)
      (fam_P_exp_tsum_pfc fam h o).1 (fam_P_exp_tsum_pfc fam h o).2
  have ho_le : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hpt : ∀ u : LatticeSite,
      |freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        (|fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) := fun u => by
    unfold freshKr; rw [abs_neg]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [abs_mul, abs_of_nonneg (blockAvgKernel_nonneg_pfc L _ _), mul_assoc]
  have hdom_s : Summable (fun u : LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        (|fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u))) :=
    summable_sum fun o ho => (hP o ho).1.mul_left _
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [Summable.tsum_finsetSum fun o ho => (hP o ho).1.mul_left _]
  calc ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' u, blockAvgKernel smoothL5Profile1D L (0, 0) o *
          (|fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u))
      ≤ ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o * (fam.C0 * Real.exp (3 * fam.m_op / 8)) := by
        refine Finset.sum_le_sum fun o ho => ?_
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ((hP o ho).2.trans ?_) (blockAvgKernel_nonneg_pfc L _ _)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) fam.hC0
        nlinarith [ho_le o ho, fam.hm_op]
    _ = fam.C0 * Real.exp (3 * fam.m_op / 8) := by
        rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]

private lemma freshKr_hist_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar) :
    Summable (fun u : LatticeSite =>
      |freshKr fam hbar u - freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
    ∑' u : LatticeSite,
      |freshKr fam hbar u - freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp (3 * fam.m_op / 8) := by
  have hP := fun o (_ho : o ∈ blockAnchorSites L (0, 0)) =>
    weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o (fun u => fam.P hbar o u - fam.P h o u)
      (fam_P_hist_exp_tsum_pfc fam hh o).1 (fam_P_hist_exp_tsum_pfc fam hh o).2
  have ho_le : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hpt : ∀ u : LatticeSite,
      |freshKr fam hbar u - freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        (|fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) := fun u => by
    have heq : freshKr fam hbar u - freshKr fam h u =
        -∑ o ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o * (fam.P hbar o u - fam.P h o u) := by
      unfold freshKr
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [heq, abs_neg]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [abs_mul, abs_of_nonneg (blockAvgKernel_nonneg_pfc L _ _), mul_assoc]
  have hdom_s : Summable (fun u : LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        (|fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u))) :=
    summable_sum fun o ho => (hP o ho).1.mul_left _
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [Summable.tsum_finsetSum fun o ho => (hP o ho).1.mul_left _]
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  calc ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' u, blockAvgKernel smoothL5Profile1D L (0, 0) o *
          (|fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u))
      ≤ ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
          (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp (3 * fam.m_op / 8)) := by
        refine Finset.sum_le_sum fun o ho => ?_
        rw [tsum_mul_left]
        refine mul_le_mul_of_nonneg_left ((hP o ho).2.trans ?_) (blockAvgKernel_nonneg_pfc L _ _)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCh_nn
        nlinarith [ho_le o ho, fam.hm_op]
    _ = fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp (3 * fam.m_op / 8) := by
        rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]

private lemma freshKS_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2))) ∧
    ∑' uu : LatticeSite × LatticeSite,
      |freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4) := by
  have hKr := freshKr_exp38_tsum_le_pfc hL fam h
  have ho_le : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hrel : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun u : LatticeSite => |freshKrel fam h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
      ∑' u : LatticeSite, |freshKrel fam h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        2 * fam.C0 * Real.exp (3 * fam.m_op / 8) := fun o ho => by
    have hP := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o (fam.P h o)
      (fam_P_exp_tsum_pfc fam h o).1 (fam_P_exp_tsum_pfc fam h o).2
    have hpt : ∀ u, |freshKrel fam h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        |fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) +
        |freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) := fun u => by
      unfold freshKrel; rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hP.1.add hKr.1)
    refine ⟨hs, (hs.tsum_le_tsum hpt (hP.1.add hKr.1)).trans ?_⟩
    rw [hP.1.tsum_add hKr.1]
    have hP1 : ∑' u, |fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        fam.C0 * Real.exp (3 * fam.m_op / 8) :=
      hP.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho_le o ho, fam.hm_op])) fam.hC0)
    linarith [hKr.2]
  have hpair := fun o (ho : o ∈ blockAnchorSites L (0, 0)) =>
    tsum_prod_mul_pfc
      ((hrel o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
      ((hrel o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        ((|freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam h o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2))) := fun ⟨u₁, u₂⟩ => by
    unfold freshKS
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (blockAvgKernel_nonneg_pfc L _ _), mul_add, Real.exp_add]
    ring
  have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        ((|freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam h o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)))) :=
    summable_sum fun o ho => (hpair o ho).1.mul_left _
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [Summable.tsum_finsetSum fun o ho => (hpair o ho).1.mul_left _]
  have hEsq : Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8) = Real.exp (3 * fam.m_op / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' uu : LatticeSite × LatticeSite, blockAvgKernel smoothL5Profile1D L (0, 0) o * _
      ≤ ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o * (4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4)) := by
        refine Finset.sum_le_sum fun o ho => ?_
        rw [tsum_mul_left, (hpair o ho).2]
        refine mul_le_mul_of_nonneg_left ?_ (blockAvgKernel_nonneg_pfc L _ _)
        have hm := mul_le_mul (hrel o ho).2 (hrel o ho).2 (tsum_nonneg fun _ => by positivity)
          (mul_nonneg (mul_nonneg (by norm_num) fam.hC0) (Real.exp_pos _).le)
        calc _ ≤ _ := hm
          _ = 4 * fam.C0 ^ 2 * (Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8)) := by ring
          _ = _ := by rw [hEsq]
    _ = 4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4) := by
        rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]

private lemma freshKS_hist_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar) :
    Summable (fun uu : LatticeSite × LatticeSite =>
      |freshKS fam hbar uu.1 uu.2 - freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2))) ∧
    ∑' uu : LatticeSite × LatticeSite,
      |freshKS fam hbar uu.1 uu.2 - freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4) := by
  have hKr_h := freshKr_exp38_tsum_le_pfc hL fam h
  have hKr_hb := freshKr_exp38_tsum_le_pfc hL fam hbar
  have hKr_d := freshKr_hist_exp38_tsum_le_pfc hL fam hh
  have ho_le : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  have hrel : ∀ (h' : ℕ) (o : LatticeSite), o ∈ blockAnchorSites L (0, 0) →
      Summable (fun u : LatticeSite => |freshKrel fam h' o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
      ∑' u : LatticeSite, |freshKrel fam h' o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        2 * fam.C0 * Real.exp (3 * fam.m_op / 8) := fun h' o ho => by
    have hP := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o (fam.P h' o)
      (fam_P_exp_tsum_pfc fam h' o).1 (fam_P_exp_tsum_pfc fam h' o).2
    have hKr' := freshKr_exp38_tsum_le_pfc hL fam h'
    have hpt : ∀ u, |freshKrel fam h' o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        |fam.P h' o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) +
        |freshKr fam h' u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) := fun u => by
      unfold freshKrel; rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hP.1.add hKr'.1)
    refine ⟨hs, (hs.tsum_le_tsum hpt (hP.1.add hKr'.1)).trans ?_⟩
    rw [hP.1.tsum_add hKr'.1]
    have hP1 : (∑' u, |fam.P h' o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
        fam.C0 * Real.exp (3 * fam.m_op / 8) :=
      hP.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho_le o ho, fam.hm_op])) fam.hC0)
    linarith [hKr'.2]
  have hrel_d : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun u : LatticeSite => |freshKrel fam hbar o u - freshKrel fam h o u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
      ∑' u : LatticeSite, |freshKrel fam hbar o u - freshKrel fam h o u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 8) := fun o ho => by
    have hPd := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o (fun u => fam.P hbar o u - fam.P h o u)
      (fam_P_hist_exp_tsum_pfc fam hh o).1 (fam_P_hist_exp_tsum_pfc fam hh o).2
    have hpt : ∀ u, |freshKrel fam hbar o u - freshKrel fam h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
        |fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) +
        |freshKr fam hbar u - freshKr fam h u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) := fun u => by
      have heq : freshKrel fam hbar o u - freshKrel fam h o u =
          (fam.P hbar o u - fam.P h o u) + (freshKr fam hbar u - freshKr fam h u) := by
        unfold freshKrel; ring
      rw [heq, ← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (hPd.1.add hKr_d.1)
    refine ⟨hs, (hs.tsum_le_tsum hpt (hPd.1.add hKr_d.1)).trans ?_⟩
    rw [hPd.1.tsum_add hKr_d.1]
    have hP1 : (∑' u, |fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * Real.exp (3 * fam.m_op / 8) :=
      hPd.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho_le o ho, fam.hm_op])) hCh_nn)
    linarith [hKr_d.2]
  have hp1 := fun o (ho : o ∈ blockAnchorSites L (0, 0)) =>
    tsum_prod_mul_pfc
      ((hrel_d o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
      ((hrel hbar o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  have hp2 := fun o (ho : o ∈ blockAnchorSites L (0, 0)) =>
    tsum_prod_mul_pfc
      ((hrel h o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
      ((hrel_d o ho).1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  have hpt : ∀ uu : LatticeSite × LatticeSite,
      |freshKS fam hbar uu.1 uu.2 - freshKS fam h uu.1 uu.2| *
        Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) uu.1 + latDist (0, 0) uu.2)) ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        ((|freshKrel fam hbar o uu.1 - freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam hbar o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)) +
         (|freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam hbar o uu.2 - freshKrel fam h o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2))) := fun ⟨u₁, u₂⟩ => by
    have heq : freshKS fam hbar u₁ u₂ - freshKS fam h u₁ u₂ =
        ∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o *
          ((freshKrel fam hbar o u₁ - freshKrel fam h o u₁) * freshKrel fam hbar o u₂ +
           freshKrel fam h o u₁ * (freshKrel fam hbar o u₂ - freshKrel fam h o u₂)) := by
      unfold freshKS; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o _ => by ring
    rw [heq]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun o _ => ?_
    rw [abs_mul, abs_of_nonneg (blockAvgKernel_nonneg_pfc L _ _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (blockAvgKernel_nonneg_pfc L _ _)
    have htri : |(freshKrel fam hbar o u₁ - freshKrel fam h o u₁) * freshKrel fam hbar o u₂ +
          freshKrel fam h o u₁ * (freshKrel fam hbar o u₂ - freshKrel fam h o u₂)| ≤
        |freshKrel fam hbar o u₁ - freshKrel fam h o u₁| * |freshKrel fam hbar o u₂| +
        |freshKrel fam h o u₁| * |freshKrel fam hbar o u₂ - freshKrel fam h o u₂| := by
      have h1 := abs_add_le ((freshKrel fam hbar o u₁ - freshKrel fam h o u₁) * freshKrel fam hbar o u₂)
        (freshKrel fam h o u₁ * (freshKrel fam hbar o u₂ - freshKrel fam h o u₂))
      rwa [abs_mul, abs_mul] at h1
    refine (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans_eq ?_
    rw [mul_add, Real.exp_add]; ring
  have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
        ((|freshKrel fam hbar o uu.1 - freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam hbar o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)) +
         (|freshKrel fam h o uu.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.1)) *
         (|freshKrel fam hbar o uu.2 - freshKrel fam h o uu.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) uu.2)))) :=
    summable_sum fun o ho => ((hp1 o ho).1.add (hp2 o ho).1).mul_left _
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [Summable.tsum_finsetSum fun o ho => ((hp1 o ho).1.add (hp2 o ho).1).mul_left _]
  have hEsq : Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8) = Real.exp (3 * fam.m_op / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  calc ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' uu : LatticeSite × LatticeSite, blockAvgKernel smoothL5Profile1D L (0, 0) o * _
      ≤ ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o *
          (8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4)) := by
        refine Finset.sum_le_sum fun o ho => ?_
        rw [tsum_mul_left, (hp1 o ho).1.tsum_add (hp2 o ho).1, (hp1 o ho).2, (hp2 o ho).2]
        refine mul_le_mul_of_nonneg_left ?_ (blockAvgKernel_nonneg_pfc L _ _)
        have hm1 := mul_le_mul (hrel_d o ho).2 (hrel hbar o ho).2 (tsum_nonneg fun _ => by positivity)
          (by positivity)
        have hm2 := mul_le_mul (hrel h o ho).2 (hrel_d o ho).2 (tsum_nonneg fun _ => by positivity)
          (by positivity)
        have hcalc : (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 8)) *
              (2 * fam.C0 * Real.exp (3 * fam.m_op / 8)) +
            (2 * fam.C0 * Real.exp (3 * fam.m_op / 8)) *
              (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 8)) =
            8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4) := by
          calc _ = 8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
                (Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8)) := by ring
            _ = _ := by rw [hEsq]
        linarith
    _ = 8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4) := by
        rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]

/-- Explicit uniform-in-`h` `FullPathCoeffSpace 4 (fam.m_op / 4)` norm constant for `S4_fresh`. -/
public noncomputable def S4FreshNormConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  (1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8) *
    ((1 / 8 : ℝ) * (L : ℝ) ^ 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) +
     (1 / 8 : ℝ) * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) +
     (1 / 8 : ℝ) * (24 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2)))

private lemma pathWeight_quarter_le_pfc {μ : ℝ} (hμ : 0 < μ) (v : Fin 4 → LatticeSite) :
    pathWeight (μ / 4) (pathParam v) ≤
      (1 + 16 / μ) ^ 2 * Real.exp (3 * μ / 8) *
      Real.exp ((3 * μ / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1))) *
      Real.exp ((3 * μ / 8) * (latDist (0, 0) (v 2) + latDist (0, 0) (v 3))) := by
  have h1 := pathWeight_half_le_exp_three_quarters_pfc (μ := μ / 2) (t := pathParam v)
    (half_pos hμ) (by linarith [pathParam_ge_one v])
  have hdiv1 : μ / 2 / 2 = μ / 4 := by ring
  have hdiv2 : 1 + 8 / (μ / 2) = 1 + 16 / μ := by field_simp [hμ.ne']; ring
  have hdiv3 : 3 * (μ / 2) / 4 = 3 * μ / 8 := by ring
  rw [hdiv1, hdiv2, hdiv3] at h1
  refine h1.trans_eq ?_
  have hp : pathParam v = 1 + (latDist (0, 0) (v 0) + latDist (0, 0) (v 1)) +
      (latDist (0, 0) (v 2) + latDist (0, 0) (v 3)) := by
    unfold pathParam latDist
    simp only [zero_sub, abs_neg]
    rw [Fin.sum_univ_four]; push_cast; ring
  rw [hp, mul_add, mul_add, Real.exp_add, Real.exp_add, mul_one]; ring

private lemma pair_tsum_fin4_nonneg_pfc {f g : LatticeSite × LatticeSite → ℝ}
    (hf_nn : ∀ p, 0 ≤ f p) (hg_nn : ∀ p, 0 ≤ g p)
    (hf : Summable f) (hg : Summable g) :
    Summable (fun v : Fin 4 → LatticeSite => f (v 0, v 1) * g (v 2, v 3)) ∧
    (∑' v : Fin 4 → LatticeSite, f (v 0, v 1) * g (v 2, v 3)) = (∑' p, f p) * (∑' p, g p) := by
  let e : (Fin 4 → LatticeSite) ≃ (LatticeSite × LatticeSite) × (LatticeSite × LatticeSite) :=
    { toFun := fun v => ((v 0, v 1), (v 2, v 3))
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1.1 | ⟨1, _⟩ => t.1.2 | ⟨2, _⟩ => t.2.1 | ⟨3, _⟩ => t.2.2
      left_inv := fun v => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  obtain ⟨sp, ep⟩ := tsum_prod_mul_pfc
    (hf.congr fun p => (abs_of_nonneg (hf_nn p)).symm)
    (hg.congr fun p => (abs_of_nonneg (hg_nn p)).symm)
  have hs : Summable (fun v : Fin 4 → LatticeSite => f (v 0, v 1) * g (v 2, v 3)) :=
    e.symm.summable_iff.mp sp
  refine ⟨hs, ?_⟩
  rw [← e.symm.tsum_eq]
  exact ep

private lemma K_KD_weighted_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (o : LatticeSite) (ho : o ∈ blockAnchorSites L (0, 0)) :
    let w1 : LatticeSite × LatticeSite → ℝ := fun p =>
      Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) p.1 + latDist (0, 0) p.2))
    Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
      |fam.K h o p.1| * (|freshKD fam h o (p.2 0) (p.2 1)| * w1 (p.2 0, p.2 1)) *
        (|freshKD fam h p.1 (p.2 2) (p.2 3)| * w1 (p.2 2, p.2 3))) ∧
    (∑' v : Fin 4 → LatticeSite,
      |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| *
        (w1 (v 0, v 1) * w1 (v 2, v 3))) ≤
      famKExpConst fam * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) := by
  intro w1
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  have ho1 : siteDistToCoarse L o (0, 0) ≤ 1 := by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hK := fam_K_exp_tsum fam h o
  have hKDo := freshKD_exp38_tsum_le_pfc fam h o
  have hKDj := fun j₀ : LatticeSite => freshKD_exp38_tsum_le_pfc fam h j₀
  have hprod_j : ∀ j₀ : LatticeSite,
      Summable (fun v : Fin 4 → LatticeSite =>
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) ∧
      (∑' v : Fin 4 → LatticeSite,
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) ≤
        (|fam.K h o j₀| * Real.exp (fam.m_op * latDist o j₀)) *
          ((fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2)) := fun j₀ => by
    obtain ⟨sp, ep⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity)
      hKDo.1 (hKDj j₀).1
    have hrew : (fun v : Fin 4 → LatticeSite =>
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) =
        fun v => |fam.K h o j₀| *
          ((|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
           (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) := funext fun _ => mul_assoc _ _ _
    rw [hrew]
    refine ⟨sp.mul_left _, ?_⟩
    rw [tsum_mul_left, ep]
    have hs1 : (∑' p : LatticeSite × LatticeSite, |freshKD fam h o p.1 p.2| * w1 p) ≤
        (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4) :=
      hKDo.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1, fam.hm_op])) (by positivity))
    have hs2 : (∑' p : LatticeSite × LatticeSite, |freshKD fam h j₀ p.1 p.2| * w1 p) ≤
        (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4) * Real.exp (fam.m_op * latDist o j₀) := by
      refine (hKDj j₀).2.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hj := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho j₀
      have hLge : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hd_nn : 0 ≤ latDist o j₀ := by unfold latDist; positivity
      have hdiv : latDist o j₀ / (L : ℝ) ≤ latDist o j₀ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      nlinarith [fam.hm_op, hj, hdiv]
    have hE : Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4) = Real.exp (3 * fam.m_op / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm := mul_le_mul hs1 hs2 (tsum_nonneg fun _ => by positivity) (by positivity)
    calc |fam.K h o j₀| * _ ≤ |fam.K h o j₀| *
          (((fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4)) *
           ((fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4) * Real.exp (fam.m_op * latDist o j₀))) :=
        mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = (|fam.K h o j₀| * Real.exp (fam.m_op * latDist o j₀)) *
          ((fam.C0 ^ 2 + fam.C0) ^ 2 * (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4))) := by ring
      _ = _ := by rw [hE]
  have hprod_all : Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
      |fam.K h o p.1| * (|freshKD fam h o (p.2 0) (p.2 1)| * w1 (p.2 0, p.2 1)) *
        (|freshKD fam h p.1 (p.2 2) (p.2 3)| * w1 (p.2 2, p.2 3))) :=
    (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨fun j₀ => (hprod_j j₀).1,
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity)
        (fun j₀ => (hprod_j j₀).2) (hK.1.mul_right _)⟩
  refine ⟨hprod_all, ?_⟩
  have hmarg : Summable (fun v : Fin 4 → LatticeSite =>
      ∑' j₀ : LatticeSite,
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
    ((summable_prod_of_nonneg (fun _ => by positivity)).mp hprod_all.prod_symm).2
  have hpt : ∀ v : Fin 4 → LatticeSite,
      |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| *
        (w1 (v 0, v 1) * w1 (v 2, v 3)) ≤
      ∑' j₀ : LatticeSite,
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) := fun v => by
    have hfac : ∀ j₀, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
        (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) =
        |fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| *
        (w1 (v 0, v 1) * w1 (v 2, v 3)) := fun _ => by rw [abs_mul, abs_mul]; ring
    simp_rw [hfac, tsum_mul_right]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hsv : Summable (fun j₀ => ‖fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)‖) := by
      have h1 := (hprod_all.prod_symm.prod_factor v).mul_right (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹
      refine h1.congr fun j₀ => ?_
      simp only [Prod.swap_prod_mk]
      rw [hfac j₀, Real.norm_eq_abs, mul_inv_cancel_right₀ (by positivity)]
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsv
  have hs_lhs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmarg
  refine (hs_lhs.tsum_le_tsum hpt hmarg).trans ?_
  have hswap := Summable.tsum_comm' hprod_all (fun j₀ => hprod_all.prod_factor j₀)
    (fun v => hprod_all.prod_symm.prod_factor v)
  rw [hswap]
  have hs_j : Summable (fun j₀ => ∑' v : Fin 4 → LatticeSite,
      |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
        (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity)
      (fun j₀ => (hprod_j j₀).2) (hK.1.mul_right _)
  refine (hs_j.tsum_le_tsum (fun j₀ => (hprod_j j₀).2) (hK.1.mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact (mul_le_mul_of_nonneg_right hK.2 (by positivity)).trans_eq (by ring)

/-- Summability and uniform-in-`h` norm bound of `S4_fresh_coeff` in `FullPathCoeffSpace 4 (fam.m_op / 4)`. -/
public theorem S4_fresh_summable_and_norm_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    Summable (fun v : Fin 4 → LatticeSite =>
      |S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v)) ∧
    ∑' v : Fin 4 → LatticeSite,
      |S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v) ≤
      S4FreshNormConst fam := by
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  let Cpw : ℝ := (1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8)
  have hCpw_nn : 0 ≤ Cpw := by have := fam.hm_op; positivity
  let w1 : LatticeSite × LatticeSite → ℝ := fun p =>
    Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) p.1 + latDist (0, 0) p.2))
  let wE : (Fin 4 → LatticeSite) → ℝ := fun v => w1 (v 0, v 1) * w1 (v 2, v 3)
  have ho1 : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  -- Term 1 (`K` sum)
  have hT1_o : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun v : Fin 4 → LatticeSite =>
        |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v) ∧
      (∑' v : Fin 4 → LatticeSite,
        |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v) ≤
        famKExpConst fam * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) := fun o ho => by
    have hK := K_KD_weighted_tsum_le_pfc hL fam h o ho
    have hmarg : Summable (fun v : Fin 4 → LatticeSite =>
        ∑' j₀ : LatticeSite,
          |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
            (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hK.1.prod_symm).2
    have hpt : ∀ v, |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v ≤
        ∑' j₀, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) := fun v => by
      have hfac : ∀ j₀, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) =
          |fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v := fun _ => by
        dsimp only [wE]; rw [abs_mul, abs_mul]; ring
      simp_rw [hfac, tsum_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsv : Summable (fun j₀ => ‖fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)‖) := by
        have h1 := (hK.1.prod_symm.prod_factor v).mul_right (wE v)⁻¹
        refine h1.congr fun j₀ => ?_
        simp only [Prod.swap_prod_mk]
        change |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
            (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) * (wE v)⁻¹ = _
        rw [hfac j₀, Real.norm_eq_abs, mul_inv_cancel_right₀ (by positivity)]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsv
    exact ⟨Summable.of_nonneg_of_le (fun _ => by positivity) hpt hmarg, hK.2⟩
  -- Term 2 (`Qᵀ Q` sum)
  have hKD_o : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : LatticeSite × LatticeSite => |freshKD fam h o p.1 p.2| * w1 p) ∧
      (∑' p : LatticeSite × LatticeSite, |freshKD fam h o p.1 p.2| * w1 p) ≤
        (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4) := fun o ho =>
    ⟨(freshKD_exp38_tsum_le_pfc fam h o).1,
     (freshKD_exp38_tsum_le_pfc fam h o).2.trans
       (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1 o ho, fam.hm_op])) (by positivity))⟩
  have hT2_oo : ∀ o₁ ∈ blockAnchorSites L (0, 0), ∀ o₂ ∈ blockAnchorSites L (0, 0),
      Summable (fun v : Fin 4 → LatticeSite => |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) ∧
      (∑' v : Fin 4 → LatticeSite, |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) ≤
        (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) := fun o₁ ho₁ o₂ ho₂ => by
    obtain ⟨sp, ep⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity)
      (hKD_o o₁ ho₁).1 (hKD_o o₂ ho₂).1
    have hrew : (fun v : Fin 4 → LatticeSite => |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) =
        fun v => (|freshKD fam h o₁ (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h o₂ (v 2) (v 3)| * w1 (v 2, v 3)) := funext fun v => by
      dsimp only [wE]; rw [abs_mul]; ring
    rw [hrew]; refine ⟨sp, ?_⟩
    rw [ep]
    have hE : Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4) = Real.exp (3 * fam.m_op / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hm := mul_le_mul (hKD_o o₁ ho₁).2 (hKD_o o₂ ho₂).2 (tsum_nonneg fun _ => by positivity) (by positivity)
    calc _ ≤ _ := hm
      _ = (fam.C0 ^ 2 + fam.C0) ^ 2 * (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4)) := by ring
      _ = _ := by rw [hE]
  -- Term 3 (`obs` sum)
  have hKr := freshKr_exp38_tsum_le_pfc hL fam h
  have hKS := freshKS_exp38_tsum_le_pfc hL fam h
  obtain ⟨hKr2_s, hKr2_eq⟩ := tsum_prod_mul_pfc
    (hKr.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
    (hKr.1.congr fun _ => (abs_of_nonneg (by positivity)).symm)
  obtain ⟨h3a_s, h3a_eq⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKr2_s hKS.1
  obtain ⟨h3b_s, h3b_eq⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKS.1 hKS.1
  let f3a : (Fin 4 → LatticeSite) → ℝ := fun v =>
    ((|freshKr fam h (v 0)| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) (v 0))) *
     (|freshKr fam h (v 1)| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) (v 1)))) *
    (|freshKS fam h (v 2) (v 3)| * w1 (v 2, v 3))
  let f3b : (Fin 4 → LatticeSite) → ℝ := fun v =>
    (|freshKS fam h (v 0) (v 1)| * w1 (v 0, v 1)) * (|freshKS fam h (v 2) (v 3)| * w1 (v 2, v 3))
  let dom : (Fin 4 → LatticeSite) → ℝ := fun v =>
    Cpw * ((1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
        |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v) +
      (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        (|freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) +
      (1 / 8 : ℝ) * (2 * f3a v + f3b v))
  have hpt : ∀ v : Fin 4 → LatticeSite,
      |S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v) ≤ dom v := fun v => by
    have hpw : pathWeight (fam.m_op / 4) (pathParam v) ≤ Cpw * wE v := by
      dsimp only [Cpw, wE, w1]; linarith [pathWeight_quarter_le_pfc fam.hm_op v]
    have hcoeff : |S4_fresh_coeff fam h v| ≤
        (1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
          |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)|) +
        (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)|) +
        (1 / 8 : ℝ) * (2 * |freshKr fam h (v 0)| * |freshKr fam h (v 1)| * |freshKS fam h (v 2) (v 3)| +
          |freshKS fam h (v 0) (v 1)| * |freshKS fam h (v 2) (v 3)|) := by
      unfold S4_fresh_coeff
      have t1 : |(1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
              ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) +
            (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) +
            (1 / 8 : ℝ) * (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
              freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))| ≤
          |(1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
              ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| +
          |(1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))| +
          |(1 / 8 : ℝ) * (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
              freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have b1 : |(1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
            ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| ≤
          (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
            |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      have b2 : |(1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| ≤
          (1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun o₁ _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun o₂ _ => ?_))) (by positivity)
        have hrew : blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3) =
            (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂) *
            (freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) := by ring
        rw [hrew, abs_mul, abs_of_nonneg (mul_nonneg (blockAvgKernel_nonneg_pfc L _ _) (blockAvgKernel_nonneg_pfc L _ _))]
      have b3 : |(1 / 8 : ℝ) * (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
          freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))| ≤
          (1 / 8 : ℝ) * (2 * |freshKr fam h (v 0)| * |freshKr fam h (v 1)| * |freshKS fam h (v 2) (v 3)| +
          |freshKS fam h (v 0) (v 1)| * |freshKS fam h (v 2) (v 3)|) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h3 := abs_sub (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3))
          (freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))
        simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3; exact h3
      linarith
    have hnn_rhs : 0 ≤ (1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
          |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)|) +
        (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)|) +
        (1 / 8 : ℝ) * (2 * |freshKr fam h (v 0)| * |freshKr fam h (v 1)| * |freshKS fam h (v 2) (v 3)| +
          |freshKS fam h (v 0) (v 1)| * |freshKS fam h (v 2) (v 3)|) := by
      have hb1 : 0 ≤ ∑ o ∈ blockAnchorSites L (0, 0),
          |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hb2 : 0 ≤ ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          |freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| :=
        Finset.sum_nonneg fun o₁ _ => Finset.sum_nonneg fun o₂ _ =>
          mul_nonneg (mul_nonneg (blockAvgKernel_nonneg_pfc L _ _) (blockAvgKernel_nonneg_pfc L _ _)) (abs_nonneg _)
      positivity
    have hm := mul_le_mul hcoeff hpw (pathWeight_pathParam_pos _ _).le hnn_rhs
    refine hm.trans_eq ?_
    dsimp only [dom, f3a, f3b, wE, w1]
    have hE01 : Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1))) =
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) (v 0)) *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) (v 1)) := by rw [mul_add, Real.exp_add]
    rw [mul_left_comm]
    congr 1
    rw [add_mul, add_mul]
    congr 1
    · congr 1
      · rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
      · rw [mul_assoc]; congr 1; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun o₂ _ => by ring
    · rw [hE01]; ring
  have hs1 : Summable (fun v : Fin 4 → LatticeSite => (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
      |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v) :=
    (summable_sum fun o ho => (hT1_o o ho).1).mul_left _
  have hs2 : Summable (fun v : Fin 4 → LatticeSite => (1 / 8 : ℝ) *
      ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        (|freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) :=
    (summable_sum fun o₁ ho₁ => summable_sum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _).mul_left _
  have hs3 : Summable (fun v : Fin 4 → LatticeSite => (1 / 8 : ℝ) * (2 * f3a v + f3b v)) :=
    ((h3a_s.mul_left 2).add h3b_s).mul_left _
  have hdom_s : Summable dom := ((hs1.add hs2).add hs3).mul_left Cpw
  have hs := Summable.of_nonneg_of_le (fun v => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ v).le) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  dsimp only [dom]
  rw [tsum_mul_left, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2]
  have hcard_blk : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
    unfold blockAnchorSites; rw [Finset.card_product]
    simp only [mul_zero, zero_add, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_mul]
    ring
  have hb1 : (∑' v, (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
        |∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * wE v) ≤
      (1 / 8 : ℝ) * (L : ℝ) ^ 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun o ho => (hT1_o o ho).1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o ho => (hT1_o o ho).2) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_blk]; ring
  have hb2 : (∑' v, (1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        (|freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) ≤
      (1 / 8 : ℝ) * (fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun o₁ ho₁ =>
      summable_sum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _]
    have hinner : ∀ o₁ ∈ blockAnchorSites L (0, 0),
        (∑' v, ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          (|freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) ≤
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * ((fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2)) := fun o₁ ho₁ => by
      rw [Summable.tsum_finsetSum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _]
      calc _ ≤ ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              ((fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2)) :=
            Finset.sum_le_sum fun o₂ ho₂ => by
              rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (hT2_oo o₁ ho₁ o₂ ho₂).2
                (mul_nonneg (blockAvgKernel_nonneg_pfc L _ _) (blockAvgKernel_nonneg_pfc L _ _))
        _ = blockAvgKernel smoothL5Profile1D L (0, 0) o₁ *
              (∑ o₂ ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o₂) *
              ((fam.C0 ^ 2 + fam.C0) ^ 2 * Real.exp (3 * fam.m_op / 2)) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by rw [blockAvgKernel_sum_one_pfc hL, mul_one]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)).trans_eq ?_
    rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]; ring
  have hb3 : (∑' v, (1 / 8 : ℝ) * (2 * f3a v + f3b v)) ≤
      (1 / 8 : ℝ) * (24 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2)) := by
    rw [tsum_mul_left, (h3a_s.mul_left 2).tsum_add h3b_s, tsum_mul_left]
    have hE1 : Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8) = Real.exp (3 * fam.m_op / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE2 : Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4) = Real.exp (3 * fam.m_op / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3a_le : (∑' v, f3a v) ≤ 4 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) := by
      rw [h3a_eq, hKr2_eq]
      have h1 := mul_le_mul hKr.2 hKr.2 (tsum_nonneg fun _ => by positivity) (mul_nonneg fam.hC0 (Real.exp_pos _).le)
      have h2 := mul_le_mul h1 hKS.2 (tsum_nonneg fun _ => by positivity) (by positivity)
      calc _ ≤ _ := h2
        _ = 4 * fam.C0 ^ 4 * ((Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8)) * Real.exp (3 * fam.m_op / 4)) := by ring
        _ = _ := by rw [hE1, hE2]
    have h3b_le : (∑' v, f3b v) ≤ 16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) := by
      rw [h3b_eq]
      have h1 := mul_le_mul hKS.2 hKS.2 (tsum_nonneg fun _ => by positivity) (by positivity)
      calc _ ≤ _ := h1
        _ = 16 * fam.C0 ^ 4 * (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4)) := by ring
        _ = _ := by rw [hE2]
    have hsum : 2 * (4 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2)) +
        16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) = 24 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) := by ring
    linarith
  unfold S4FreshNormConst
  exact mul_le_mul_of_nonneg_left (by linarith) hCpw_nn

/-- Fresh scalar degree-4 source `S4_fresh h` in `FullPathCoeffSpace 4 (fam.m_op / 4)`. -/
public noncomputable def S4_fresh {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    FullPathCoeffSpace 4 (fam.m_op / 4) :=
  ⟨S4_fresh_coeff fam h, (S4_fresh_summable_and_norm_le hL fam h).1⟩

/-- Uniform-in-`h` norm bound for `S4_fresh h`. -/
public theorem S4_fresh_norm_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ) :
    weightedL1Norm (S4_fresh hL fam h) ≤ S4FreshNormConst fam :=
  (S4_fresh_summable_and_norm_le hL fam h).2

/-- Explicit `L^{-h}` history-difference constant for `S4_fresh`. -/
public noncomputable def S4FreshHistConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  (1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8) *
    ((1 / 8 : ℝ) * (L : ℝ) ^ 2 *
      ((fam.C0 ^ 2 + fam.C0) ^ 2 + 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
      fam.C_hist * Real.exp (3 * fam.m_op / 2) +
     (1 / 8 : ℝ) * (2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
      fam.C_hist * Real.exp (3 * fam.m_op / 2) +
     (1 / 8 : ℝ) * (96 * fam.C0 ^ 3 * fam.C_hist * Real.exp (3 * fam.m_op / 2)))

private lemma K_KD_hist_weighted_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (o : LatticeSite) (ho : o ∈ blockAnchorSites L (0, 0)) :
    let w1 : LatticeSite × LatticeSite → ℝ := fun p =>
      Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) p.1 + latDist (0, 0) p.2))
    Summable (fun v : Fin 4 → LatticeSite =>
      |(∑' j₀ : LatticeSite, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
       (∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| *
        (w1 (v 0, v 1) * w1 (v 2, v 3))) ∧
    (∑' v : Fin 4 → LatticeSite,
      |(∑' j₀ : LatticeSite, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
       (∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| *
        (w1 (v 0, v 1) * w1 (v 2, v 3))) ≤
      ((fam.C0 ^ 2 + fam.C0) ^ 2 + 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := by
  intro w1
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  have hKexp_nn : 0 ≤ famKExpConst fam :=
    (tsum_nonneg fun _ => by positivity).trans (fam_K_exp_tsum fam h o).2
  have ho1 : siteDistToCoarse L o (0, 0) ≤ 1 := by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hEj_le : ∀ j₀ : LatticeSite,
      Real.exp ((3 * fam.m_op / 4) * siteDistToCoarse L j₀ (0, 0)) ≤
        Real.exp (3 * fam.m_op / 4) * Real.exp (fam.m_op * latDist o j₀) := fun j₀ => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hj := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho j₀
    have hLge : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have hd_nn : 0 ≤ latDist o j₀ := by unfold latDist; positivity
    have hdiv : latDist o j₀ / (L : ℝ) ≤ latDist o j₀ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [fam.hm_op, hj, hdiv]
  have hE32 : Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4) = Real.exp (3 * fam.m_op / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  -- Generic 3-way product summability helper `(K_fn, A_fn, B_fn)`
  have h3way : ∀ (Kfn : LatticeSite → ℝ) (Afn : LatticeSite × LatticeSite → ℝ)
      (Bfn : LatticeSite → LatticeSite × LatticeSite → ℝ) {MK MA MB : ℝ},
      0 ≤ MK → 0 ≤ MA → 0 ≤ MB →
      (Summable fun j => |Kfn j| * Real.exp (fam.m_op * latDist o j)) →
      (∑' j, |Kfn j| * Real.exp (fam.m_op * latDist o j)) ≤ MK →
      (Summable fun p => |Afn p| * w1 p) →
      (∑' p, |Afn p| * w1 p) ≤ MA * Real.exp (3 * fam.m_op / 4) →
      (∀ j, Summable fun p => |Bfn j p| * w1 p) →
      (∀ j, (∑' p, |Bfn j p| * w1 p) ≤ MB * Real.exp ((3 * fam.m_op / 4) * siteDistToCoarse L j (0, 0))) →
      Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
        |Kfn p.1| * (|Afn (p.2 0, p.2 1)| * w1 (p.2 0, p.2 1)) *
          (|Bfn p.1 (p.2 2, p.2 3)| * w1 (p.2 2, p.2 3))) ∧
      (∑' v : Fin 4 → LatticeSite, ∑' j₀ : LatticeSite,
        |Kfn j₀| * (|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) ≤
        MK * MA * MB * Real.exp (3 * fam.m_op / 2) := by
    intro Kfn Afn Bfn MK MA MB hMK hMA hMB hKs hKle hAs hAle hBs hBle
    have hpj : ∀ j₀,
        Summable (fun v : Fin 4 → LatticeSite =>
          |Kfn j₀| * (|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) ∧
        (∑' v : Fin 4 → LatticeSite,
          |Kfn j₀| * (|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) ≤
          (|Kfn j₀| * Real.exp (fam.m_op * latDist o j₀)) * (MA * MB * Real.exp (3 * fam.m_op / 2)) := fun j₀ => by
      obtain ⟨sp, ep⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hAs (hBs j₀)
      have hrew : (fun v : Fin 4 → LatticeSite =>
          |Kfn j₀| * (|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) =
          fun v => |Kfn j₀| * ((|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) :=
        funext fun _ => mul_assoc _ _ _
      rw [hrew]; refine ⟨sp.mul_left _, ?_⟩
      rw [tsum_mul_left, ep]
      have hB2 : (∑' p, |Bfn j₀ p| * w1 p) ≤ MB * Real.exp (3 * fam.m_op / 4) * Real.exp (fam.m_op * latDist o j₀) :=
        (hBle j₀).trans ((mul_le_mul_of_nonneg_left (hEj_le j₀) hMB).trans_eq (by ring))
      have hm := mul_le_mul hAle hB2 (tsum_nonneg fun _ => by positivity) (by positivity)
      calc |Kfn j₀| * _ ≤ |Kfn j₀| * ((MA * Real.exp (3 * fam.m_op / 4)) *
            (MB * Real.exp (3 * fam.m_op / 4) * Real.exp (fam.m_op * latDist o j₀))) :=
          mul_le_mul_of_nonneg_left hm (abs_nonneg _)
        _ = (|Kfn j₀| * Real.exp (fam.m_op * latDist o j₀)) *
            (MA * MB * (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4))) := by ring
        _ = _ := by rw [hE32]
    have hall : Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
        |Kfn p.1| * (|Afn (p.2 0, p.2 1)| * w1 (p.2 0, p.2 1)) *
          (|Bfn p.1 (p.2 2, p.2 3)| * w1 (p.2 2, p.2 3))) :=
      (summable_prod_of_nonneg (fun _ => by positivity)).mpr ⟨fun j₀ => (hpj j₀).1,
        Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity)
          (fun j₀ => (hpj j₀).2) (hKs.mul_right _)⟩
    refine ⟨hall, ?_⟩
    have hsw := Summable.tsum_comm' hall (fun j₀ => hall.prod_factor j₀)
      (fun v => hall.prod_symm.prod_factor v)
    rw [hsw]
    have hsj : Summable (fun j₀ => ∑' v : Fin 4 → LatticeSite,
        |Kfn j₀| * (|Afn (v 0, v 1)| * w1 (v 0, v 1)) * (|Bfn j₀ (v 2, v 3)| * w1 (v 2, v 3))) :=
      Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => by positivity)
        (fun j₀ => (hpj j₀).2) (hKs.mul_right _)
    refine (hsj.tsum_le_tsum (fun j₀ => (hpj j₀).2) (hKs.mul_right _)).trans ?_
    rw [tsum_mul_right]
    exact (mul_le_mul_of_nonneg_right hKle (by positivity)).trans_eq (by ring)
  have h1 := h3way (fun j => fam.K hbar o j - fam.K h o j) (fun p => freshKD fam hbar o p.1 p.2)
    (fun j p => freshKD fam hbar j p.1 p.2) hCh_nn (by positivity) (by positivity)
    (fam_K_hist_exp_tsum_pfc fam hh o).1 (fam_K_hist_exp_tsum_pfc fam hh o).2
    (freshKD_exp38_tsum_le_pfc fam hbar o).1
    ((freshKD_exp38_tsum_le_pfc fam hbar o).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1, fam.hm_op])) (by positivity)))
    (fun j => (freshKD_exp38_tsum_le_pfc fam hbar j).1) (fun j => (freshKD_exp38_tsum_le_pfc fam hbar j).2)
  have h2 := h3way (fam.K h o) (fun p => freshKD fam hbar o p.1 p.2 - freshKD fam h o p.1 p.2)
    (fun j p => freshKD fam hbar j p.1 p.2) hKexp_nn (by positivity) (by positivity)
    (fam_K_exp_tsum fam h o).1 (fam_K_exp_tsum fam h o).2
    (freshKD_hist_exp38_tsum_le_pfc fam hh o).1
    ((freshKD_hist_exp38_tsum_le_pfc fam hh o).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1, fam.hm_op])) (by positivity)))
    (fun j => (freshKD_exp38_tsum_le_pfc fam hbar j).1) (fun j => (freshKD_exp38_tsum_le_pfc fam hbar j).2)
  have h3 := h3way (fam.K h o) (fun p => freshKD fam h o p.1 p.2)
    (fun j p => freshKD fam hbar j p.1 p.2 - freshKD fam h j p.1 p.2) hKexp_nn (by positivity) (by positivity)
    (fam_K_exp_tsum fam h o).1 (fam_K_exp_tsum fam h o).2
    (freshKD_exp38_tsum_le_pfc fam h o).1
    ((freshKD_exp38_tsum_le_pfc fam h o).2.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1, fam.hm_op])) (by positivity)))
    (fun j => (freshKD_hist_exp38_tsum_le_pfc fam hh j).1) (fun j => (freshKD_hist_exp38_tsum_le_pfc fam hh j).2)
  have hm1 : Summable (fun v : Fin 4 → LatticeSite =>
      ∑' j₀ : LatticeSite, |fam.K hbar o j₀ - fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
        (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
    ((summable_prod_of_nonneg (fun _ => by positivity)).mp h1.1.prod_symm).2
  have hm2 : Summable (fun v : Fin 4 → LatticeSite =>
      ∑' j₀ : LatticeSite, |fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
        (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
    ((summable_prod_of_nonneg (fun _ => by positivity)).mp h2.1.prod_symm).2
  have hm3 : Summable (fun v : Fin 4 → LatticeSite =>
      ∑' j₀ : LatticeSite, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
        (|freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) :=
    ((summable_prod_of_nonneg (fun _ => by positivity)).mp h3.1.prod_symm).2
  have hKb := K_KD_weighted_tsum_le_pfc hL fam hbar o ho
  have hKh := K_KD_weighted_tsum_le_pfc hL fam h o ho
  have hpt : ∀ v : Fin 4 → LatticeSite,
      |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
       (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| *
        (w1 (v 0, v 1) * w1 (v 2, v 3)) ≤
      (∑' j₀, |fam.K hbar o j₀ - fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) +
      (∑' j₀, |fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) +
      (∑' j₀, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3))) := fun v => by
    have hsb : Summable (fun j₀ => fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) := by
      refine Summable.of_abs ?_
      have hfac := (hKb.1.prod_symm.prod_factor v).mul_right (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹
      refine hfac.congr fun j₀ => ?_
      simp only [Prod.swap_prod_mk]
      change |fam.K hbar o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3)) * (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹ = _
      have he : |fam.K hbar o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3)) =
          |fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)| *
          (w1 (v 0, v 1) * w1 (v 2, v 3)) := by rw [abs_mul, abs_mul]; ring
      rw [he, mul_inv_cancel_right₀ (by positivity)]
    have hsh : Summable (fun j₀ => fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) := by
      refine Summable.of_abs ?_
      have hfac := (hKh.1.prod_symm.prod_factor v).mul_right (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹
      refine hfac.congr fun j₀ => ?_
      simp only [Prod.swap_prod_mk]
      change |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) * (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹ = _
      have he : |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) =
          |fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| *
          (w1 (v 0, v 1) * w1 (v 2, v 3)) := by rw [abs_mul, abs_mul]; ring
      rw [he, mul_inv_cancel_right₀ (by positivity)]
    rw [← hsb.tsum_sub hsh]
    have hsum1 := h1.1.prod_symm.prod_factor v
    have hsum2 := h2.1.prod_symm.prod_factor v
    have hsum3 := h3.1.prod_symm.prod_factor v
    simp only [Prod.swap_prod_mk] at hsum1 hsum2 hsum3
    rw [← hsum1.tsum_add hsum2, ← (hsum1.add hsum2).tsum_add hsum3]
    have hpt_j : ∀ j₀,
        |fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) -
         fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| *
          (w1 (v 0, v 1) * w1 (v 2, v 3)) ≤
        |fam.K hbar o j₀ - fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
            (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3)) +
        |fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
            (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3)) +
        |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
            (|freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)) := fun j₀ => by
      have htel : fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) -
          fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3) =
          (fam.K hbar o j₀ - fam.K h o j₀) * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) +
          fam.K h o j₀ * (freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)) * freshKD fam hbar j₀ (v 2) (v 3) +
          fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * (freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3)) := by
        ring
      rw [htel]
      have htri : |(fam.K hbar o j₀ - fam.K h o j₀) * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) +
            fam.K h o j₀ * (freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)) * freshKD fam hbar j₀ (v 2) (v 3) +
            fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * (freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3))| ≤
          |(fam.K hbar o j₀ - fam.K h o j₀) * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)| +
          |fam.K h o j₀ * (freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)) * freshKD fam hbar j₀ (v 2) (v 3)| +
          |fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * (freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      simp only [abs_mul] at htri
      exact (mul_le_mul_of_nonneg_right htri (by positivity)).trans_eq (by ring)
    have hnorm_s : Summable (fun j₀ => ‖fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) -
        fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)‖) := by
      have hs_abs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt_j ((hsum1.add hsum2).add hsum3)
      exact (hs_abs.mul_right (w1 (v 0, v 1) * w1 (v 2, v 3))⁻¹).congr fun j₀ => by
        rw [Real.norm_eq_abs, mul_inv_cancel_right₀ (by positivity)]
    have hnle : |∑' j₀, (fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) -
          fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * (w1 (v 0, v 1) * w1 (v 2, v 3)) ≤
        ∑' j₀, |fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3) -
          fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| * (w1 (v 0, v 1) * w1 (v 2, v 3)) := by
      rw [tsum_mul_right]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_s) (by positivity)
    exact hnle.trans ((Summable.of_nonneg_of_le (fun _ => by positivity) hpt_j ((hsum1.add hsum2).add hsum3)).tsum_le_tsum
      hpt_j ((hsum1.add hsum2).add hsum3))
  have hdom_s : Summable (fun v : Fin 4 → LatticeSite =>
      (∑' j₀, |fam.K hbar o j₀ - fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) +
      (∑' j₀, |fam.K h o j₀| * (|freshKD fam hbar o (v 0) (v 1) - freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3)| * w1 (v 2, v 3))) +
      (∑' j₀, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar j₀ (v 2) (v 3) - freshKD fam h j₀ (v 2) (v 3)| * w1 (v 2, v 3)))) :=
    (hm1.add hm2).add hm3
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt hdom_s
  refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
  rw [(hm1.add hm2).tsum_add hm3, hm1.tsum_add hm2]
  have b1 := h1.2; have b2 := h2.2; have b3 := h3.2
  linarith [show (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * (fam.C0 ^ 2 + fam.C0) * (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 2) +
      famKExpConst fam * ((2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) * (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 2) +
      famKExpConst fam * (fam.C0 ^ 2 + fam.C0) * ((2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))) * Real.exp (3 * fam.m_op / 2) =
      ((fam.C0 ^ 2 + fam.C0) ^ 2 + 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) by ring]

/-- **`L^{-h}` History-Difference Bound for `S4_fresh` in `FullPathCoeffSpace 4 (fam.m_op / 4)`:**
for all `h ≤ hbar`, `weightedL1Norm (S4_fresh hbar - S4_fresh h) ≤ S4FreshHistConst fam * L^{-h}`! -/
public theorem S4_fresh_hist_diff_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar) :
    weightedL1Norm (weightedL1Sub (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le)
      (S4_fresh hL fam hbar) (S4_fresh hL fam h)) ≤
      S4FreshHistConst fam * (L : ℝ) ^ (-(h : ℤ)) := by
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  let Cpw : ℝ := (1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8)
  have hCpw_nn : 0 ≤ Cpw := by have := fam.hm_op; positivity
  let w1 : LatticeSite × LatticeSite → ℝ := fun p =>
    Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) p.1 + latDist (0, 0) p.2))
  let wE : (Fin 4 → LatticeSite) → ℝ := fun v => w1 (v 0, v 1) * w1 (v 2, v 3)
  have ho1 : ∀ o ∈ blockAnchorSites L (0, 0), siteDistToCoarse L o (0, 0) ≤ 1 := fun o ho => by
    have h1 := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hd : latDist o o = 0 := by simp [latDist]
    rw [hd, zero_div, add_zero] at h1; exact h1
  have hE1 : Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8) = Real.exp (3 * fam.m_op / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hE2 : Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4) = Real.exp (3 * fam.m_op / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  -- Term 1 (`K` diff)
  have hT1_o := fun o (ho : o ∈ blockAnchorSites L (0, 0)) => K_KD_hist_weighted_tsum_le_pfc hL fam hh o ho
  -- Term 2 (`Qᵀ Q` diff)
  have hKD_o : ∀ (h' : ℕ) (o : LatticeSite), o ∈ blockAnchorSites L (0, 0) →
      Summable (fun p : LatticeSite × LatticeSite => |freshKD fam h' o p.1 p.2| * w1 p) ∧
      (∑' p : LatticeSite × LatticeSite, |freshKD fam h' o p.1 p.2| * w1 p) ≤
        (fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4) := fun h' o ho =>
    ⟨(freshKD_exp38_tsum_le_pfc fam h' o).1,
     (freshKD_exp38_tsum_le_pfc fam h' o).2.trans
       (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1 o ho, fam.hm_op])) (by positivity))⟩
  have hKD_d : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : LatticeSite × LatticeSite => |freshKD fam hbar o p.1 p.2 - freshKD fam h o p.1 p.2| * w1 p) ∧
      (∑' p : LatticeSite × LatticeSite, |freshKD fam hbar o p.1 p.2 - freshKD fam h o p.1 p.2| * w1 p) ≤
        (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4) := fun o ho =>
    ⟨(freshKD_hist_exp38_tsum_le_pfc fam hh o).1,
     (freshKD_hist_exp38_tsum_le_pfc fam hh o).2.trans
       (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ho1 o ho, fam.hm_op])) (by positivity))⟩
  have hT2_oo : ∀ o₁ ∈ blockAnchorSites L (0, 0), ∀ o₂ ∈ blockAnchorSites L (0, 0),
      Summable (fun v : Fin 4 → LatticeSite =>
        |freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
         freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) ∧
      (∑' v : Fin 4 → LatticeSite,
        |freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
         freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) ≤
        2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) *
          (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := fun o₁ ho₁ o₂ ho₂ => by
    obtain ⟨sa, ea⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity)
      (hKD_d o₁ ho₁).1 (hKD_o hbar o₂ ho₂).1
    obtain ⟨sb, eb⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity)
      (hKD_o h o₁ ho₁).1 (hKD_d o₂ ho₂).1
    have hpt : ∀ v : Fin 4 → LatticeSite,
        |freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
         freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v ≤
        (|freshKD fam hbar o₁ (v 0) (v 1) - freshKD fam h o₁ (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar o₂ (v 2) (v 3)| * w1 (v 2, v 3)) +
        (|freshKD fam h o₁ (v 0) (v 1)| * w1 (v 0, v 1)) *
          (|freshKD fam hbar o₂ (v 2) (v 3) - freshKD fam h o₂ (v 2) (v 3)| * w1 (v 2, v 3)) := fun v => by
      have htel : freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3) =
          (freshKD fam hbar o₁ (v 0) (v 1) - freshKD fam h o₁ (v 0) (v 1)) * freshKD fam hbar o₂ (v 2) (v 3) +
          freshKD fam h o₁ (v 0) (v 1) * (freshKD fam hbar o₂ (v 2) (v 3) - freshKD fam h o₂ (v 2) (v 3)) := by ring
      rw [htel]
      have htri := abs_add_le ((freshKD fam hbar o₁ (v 0) (v 1) - freshKD fam h o₁ (v 0) (v 1)) * freshKD fam hbar o₂ (v 2) (v 3))
        (freshKD fam h o₁ (v 0) (v 1) * (freshKD fam hbar o₂ (v 2) (v 3) - freshKD fam h o₂ (v 2) (v 3)))
      simp only [abs_mul] at htri
      exact (mul_le_mul_of_nonneg_right htri (by positivity)).trans_eq (by dsimp only [wE]; ring)
    have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (sa.add sb)
    refine ⟨hs, (hs.tsum_le_tsum hpt (sa.add sb)).trans ?_⟩
    rw [sa.tsum_add sb, ea, eb]
    have ha := mul_le_mul (hKD_d o₁ ho₁).2 (hKD_o hbar o₂ ho₂).2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have hb := mul_le_mul (hKD_o h o₁ ho₁).2 (hKD_d o₂ ho₂).2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have heq : ((2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4)) *
          ((fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4)) +
        ((fam.C0 ^ 2 + fam.C0) * Real.exp (3 * fam.m_op / 4)) *
          ((2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4)) =
        2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := by
      calc _ = 2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
            (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4)) := by ring
        _ = _ := by rw [hE2]
    linarith
  -- Term 3 (`obs` diff)
  have hKr_h := freshKr_exp38_tsum_le_pfc hL fam h
  have hKr_hb := freshKr_exp38_tsum_le_pfc hL fam hbar
  have hKr_d := freshKr_hist_exp38_tsum_le_pfc hL fam hh
  have hKS_h := freshKS_exp38_tsum_le_pfc hL fam h
  have hKS_hb := freshKS_exp38_tsum_le_pfc hL fam hbar
  have hKS_d := freshKS_hist_exp38_tsum_le_pfc hL fam hh
  have hpair_kr : ∀ {f g : LatticeSite → ℝ} {Mf Mg : ℝ}, 0 ≤ Mf → 0 ≤ Mg →
      Summable (fun u => |f u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) →
      (∑' u, |f u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤ Mf * Real.exp (3 * fam.m_op / 8) →
      Summable (fun u => |g u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) →
      (∑' u, |g u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤ Mg * Real.exp (3 * fam.m_op / 8) →
      Summable (fun p : LatticeSite × LatticeSite => |f p.1 * g p.2| * w1 p) ∧
      (∑' p : LatticeSite × LatticeSite, |f p.1 * g p.2| * w1 p) ≤ Mf * Mg * Real.exp (3 * fam.m_op / 4) := by
    intro f g Mf Mg hMf hMg hfs hfle hgs hgle
    obtain ⟨sp, ep⟩ := tsum_prod_mul_pfc
      (hfs.congr fun _ => (abs_of_nonneg (by positivity)).symm)
      (hgs.congr fun _ => (abs_of_nonneg (by positivity)).symm)
    have hrew : (fun p : LatticeSite × LatticeSite => |f p.1 * g p.2| * w1 p) =
        fun p => (|f p.1| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) p.1)) *
          (|g p.2| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) p.2)) := funext fun p => by
      dsimp only [w1]; rw [abs_mul, mul_add, Real.exp_add]; ring
    rw [hrew]; refine ⟨sp, ?_⟩
    rw [ep]
    have hm := mul_le_mul hfle hgle (tsum_nonneg fun _ => by positivity) (by positivity)
    calc _ ≤ _ := hm
      _ = Mf * Mg * (Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 8)) := by ring
      _ = _ := by rw [hE1]
  have hKr_dhb := hpair_kr hCh_nn hC0_nn hKr_d.1 hKr_d.2 hKr_hb.1 hKr_hb.2
  have hKr_hd := hpair_kr hC0_nn hCh_nn hKr_h.1 hKr_h.2 hKr_d.1 hKr_d.2
  have hKr_hh := hpair_kr hC0_nn hC0_nn hKr_h.1 hKr_h.2 hKr_h.1 hKr_h.2
  obtain ⟨s3a1, e3a1⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKr_dhb.1 hKS_hb.1
  obtain ⟨s3a2, e3a2⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKr_hd.1 hKS_hb.1
  obtain ⟨s3a3, e3a3⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKr_hh.1 hKS_d.1
  obtain ⟨s3b1, e3b1⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKS_d.1 hKS_hb.1
  obtain ⟨s3b2, e3b2⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => by positivity) (fun _ => by positivity) hKS_h.1 hKS_d.1
  let d3 : (Fin 4 → LatticeSite) → ℝ := fun v =>
    2 * ((|((freshKr fam hbar (v 0) - freshKr fam h (v 0)) * freshKr fam hbar (v 1))| * w1 (v 0, v 1)) *
          (|freshKS fam hbar (v 2) (v 3)| * w1 (v 2, v 3)) +
         (|(freshKr fam h (v 0) * (freshKr fam hbar (v 1) - freshKr fam h (v 1)))| * w1 (v 0, v 1)) *
          (|freshKS fam hbar (v 2) (v 3)| * w1 (v 2, v 3)) +
         (|(freshKr fam h (v 0) * freshKr fam h (v 1))| * w1 (v 0, v 1)) *
          (|freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)| * w1 (v 2, v 3))) +
    ((|freshKS fam hbar (v 0) (v 1) - freshKS fam h (v 0) (v 1)| * w1 (v 0, v 1)) *
      (|freshKS fam hbar (v 2) (v 3)| * w1 (v 2, v 3)) +
     (|freshKS fam h (v 0) (v 1)| * w1 (v 0, v 1)) *
      (|freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)| * w1 (v 2, v 3)))
  have hs3 : Summable (fun v => (1 / 8 : ℝ) * d3 v) :=
    ((((s3a1.add s3a2).add s3a3).mul_left 2).add (s3b1.add s3b2)).mul_left _
  have hd3_le : (∑' v, (1 / 8 : ℝ) * d3 v) ≤
      (1 / 8 : ℝ) * (96 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2)) := by
    dsimp only [d3]
    rw [tsum_mul_left, (((s3a1.add s3a2).add s3a3).mul_left 2).tsum_add (s3b1.add s3b2),
      tsum_mul_left, (s3a1.add s3a2).tsum_add s3a3, s3a1.tsum_add s3a2, s3b1.tsum_add s3b2,
      e3a1, e3a2, e3a3, e3b1, e3b2]
    have b1 := mul_le_mul hKr_dhb.2 hKS_hb.2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have b2 := mul_le_mul hKr_hd.2 hKS_hb.2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have b3 := mul_le_mul hKr_hh.2 hKS_d.2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have b4 := mul_le_mul hKS_d.2 hKS_hb.2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have b5 := mul_le_mul hKS_h.2 hKS_d.2 (tsum_nonneg fun _ => by positivity) (by positivity)
    have htot : 2 * ((fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * fam.C0 * Real.exp (3 * fam.m_op / 4)) *
            (4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4)) +
          (fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4)) *
            (4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4)) +
          (fam.C0 * fam.C0 * Real.exp (3 * fam.m_op / 4)) *
            (8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4))) +
        ((8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4)) *
            (4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4)) +
          (4 * fam.C0 ^ 2 * Real.exp (3 * fam.m_op / 4)) *
            (8 * fam.C0 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 4))) =
        96 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := by
      calc _ = 96 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
            (Real.exp (3 * fam.m_op / 4) * Real.exp (3 * fam.m_op / 4)) := by ring
        _ = _ := by rw [hE2]
    linarith
  let dom : (Fin 4 → LatticeSite) → ℝ := fun v =>
    Cpw * ((1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
        |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
         (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * wE v) +
      (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) +
      (1 / 8 : ℝ) * d3 v)
  have hs1 : Summable (fun v => (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
      |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
       (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * wE v) :=
    (summable_sum fun o ho => (hT1_o o ho).1).mul_left _
  have hs2 : Summable (fun v => (1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
      blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
      (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
        freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) :=
    (summable_sum fun o₁ ho₁ => summable_sum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _).mul_left _
  have hdom_s : Summable dom := ((hs1.add hs2).add hs3).mul_left Cpw
  have hpt : ∀ v : Fin 4 → LatticeSite,
      |S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v) ≤ dom v := fun v => by
    have hpw : pathWeight (fam.m_op / 4) (pathParam v) ≤ Cpw * wE v := by
      dsimp only [Cpw, wE, w1]; linarith [pathWeight_quarter_le_pfc fam.hm_op v]
    have hsplit : S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v =
        (1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
          ((∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
           (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)))) +
        (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
           freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))) +
        (1 / 8 : ℝ) * (2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
            freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) -
          (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
           freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))) := by
      unfold S4_fresh_coeff
      simp_rw [Finset.sum_sub_distrib, mul_sub]
      have h2 : ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
            (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3)) -
             blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))) =
          (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
            blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3)) -
          (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
            blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) := by
        simp_rw [Finset.sum_sub_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2]; ring
    have hcoeff : |S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| * wE v ≤
        (1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
          |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
           (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * wE v) +
        (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) +
        (1 / 8 : ℝ) * d3 v := by
      rw [hsplit]
      have htri : |(1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
              ((∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
               (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)))) +
            (1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
               freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))) +
            (1 / 8 : ℝ) * (2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
                freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) -
              (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
               freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)))| ≤
          |(1 / 8 : ℝ) * (∑ o ∈ blockAnchorSites L (0, 0),
              ((∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
               (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))))| +
          |(1 / 8 : ℝ) * (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
               freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)))| +
          |(1 / 8 : ℝ) * (2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
                freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) -
              (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
               freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)))| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      have hb1 : |(1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
            ((∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
             (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)))| * wE v ≤
          (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
            |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
             (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * wE v := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), mul_assoc, ← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)) (by positivity)
      have hb2 : |(1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
            blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
             freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))| * wE v ≤
          (1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
            blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
              freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v) := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsum_abs : |∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
               freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3))| ≤
            ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              |freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
               freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o₁ _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o₂ _ => by
              rw [abs_mul, abs_of_nonneg (mul_nonneg (blockAvgKernel_nonneg_pfc L _ _) (blockAvgKernel_nonneg_pfc L _ _))]))
        refine (mul_le_mul_of_nonneg_right hsum_abs (by positivity)).trans_eq ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o₁ _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o₂ _ => by ring
      have hb3 : |(1 / 8 : ℝ) * (2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
              freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) -
            (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
             freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)))| * wE v ≤ (1 / 8 : ℝ) * d3 v := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hta : freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
            freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) =
            ((freshKr fam hbar (v 0) - freshKr fam h (v 0)) * freshKr fam hbar (v 1)) * freshKS fam hbar (v 2) (v 3) +
            (freshKr fam h (v 0) * (freshKr fam hbar (v 1) - freshKr fam h (v 1))) * freshKS fam hbar (v 2) (v 3) +
            (freshKr fam h (v 0) * freshKr fam h (v 1)) * (freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)) := by ring
        have htb : freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
            freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3) =
            (freshKS fam hbar (v 0) (v 1) - freshKS fam h (v 0) (v 1)) * freshKS fam hbar (v 2) (v 3) +
            freshKS fam h (v 0) (v 1) * (freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)) := by ring
        have h1 := abs_sub (2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
            freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)))
          (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
           freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hta, htb] at h1
        have ha1 : |((freshKr fam hbar (v 0) - freshKr fam h (v 0)) * freshKr fam hbar (v 1)) * freshKS fam hbar (v 2) (v 3) +
              (freshKr fam h (v 0) * (freshKr fam hbar (v 1) - freshKr fam h (v 1))) * freshKS fam hbar (v 2) (v 3) +
              (freshKr fam h (v 0) * freshKr fam h (v 1)) * (freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3))| ≤
            |((freshKr fam hbar (v 0) - freshKr fam h (v 0)) * freshKr fam hbar (v 1)) * freshKS fam hbar (v 2) (v 3)| +
            |(freshKr fam h (v 0) * (freshKr fam hbar (v 1) - freshKr fam h (v 1))) * freshKS fam hbar (v 2) (v 3)| +
            |(freshKr fam h (v 0) * freshKr fam h (v 1)) * (freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3))| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        simp only [abs_mul] at ha1
        have hb1' := abs_add_le ((freshKS fam hbar (v 0) (v 1) - freshKS fam h (v 0) (v 1)) * freshKS fam hbar (v 2) (v 3))
          (freshKS fam h (v 0) (v 1) * (freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)))
        simp only [abs_mul] at hb1'
        have hcomb : |2 * (freshKr fam hbar (v 0) * freshKr fam hbar (v 1) * freshKS fam hbar (v 2) (v 3) -
              freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) -
            (freshKS fam hbar (v 0) (v 1) * freshKS fam hbar (v 2) (v 3) -
             freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3))| ≤
            2 * (|(freshKr fam hbar (v 0) - freshKr fam h (v 0)) * freshKr fam hbar (v 1)| * |freshKS fam hbar (v 2) (v 3)| +
                 |freshKr fam h (v 0) * (freshKr fam hbar (v 1) - freshKr fam h (v 1))| * |freshKS fam hbar (v 2) (v 3)| +
                 |freshKr fam h (v 0) * freshKr fam h (v 1)| * |freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)|) +
            (|freshKS fam hbar (v 0) (v 1) - freshKS fam h (v 0) (v 1)| * |freshKS fam hbar (v 2) (v 3)| +
             |freshKS fam h (v 0) (v 1)| * |freshKS fam hbar (v 2) (v 3) - freshKS fam h (v 2) (v 3)|) := by
          rw [hta, htb]; simp only [abs_mul] at h1 ha1 hb1' ⊢; linarith
        exact (mul_le_mul_of_nonneg_right hcomb (by positivity)).trans_eq (by dsimp only [d3, wE]; ring)
      have hmul := mul_le_mul_of_nonneg_right htri (by positivity : (0 : ℝ) ≤ wE v)
      rw [add_mul, add_mul] at hmul; linarith
    calc |S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v)
        ≤ |S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| * (Cpw * wE v) :=
          mul_le_mul_of_nonneg_left hpw (abs_nonneg _)
      _ = Cpw * (|S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| * wE v) := by ring
      _ ≤ dom v := mul_le_mul_of_nonneg_left hcoeff hCpw_nn
  change ∑' v : Fin 4 → LatticeSite,
      |S4_fresh_coeff fam hbar v + -S4_fresh_coeff fam h v| * pathWeight (fam.m_op / 4) (pathParam v) ≤ _
  have hsub_rew : ∀ v, |S4_fresh_coeff fam hbar v + -S4_fresh_coeff fam h v| =
      |S4_fresh_coeff fam hbar v - S4_fresh_coeff fam h v| := fun v => by rw [sub_eq_add_neg]
  simp_rw [hsub_rew]
  have hs := Summable.of_nonneg_of_le (fun v => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ v).le) hpt hdom_s
  refine (hs.tsum_le_tsum hpt hdom_s).trans ?_
  dsimp only [dom]
  rw [tsum_mul_left, (hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2]
  have hcard_blk : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
    unfold blockAnchorSites; rw [Finset.card_product]
    simp only [mul_zero, zero_add, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_mul]; ring
  have hb1 : (∑' v, (1 / 8 : ℝ) * ∑ o ∈ blockAnchorSites L (0, 0),
        |(∑' j₀, fam.K hbar o j₀ * freshKD fam hbar o (v 0) (v 1) * freshKD fam hbar j₀ (v 2) (v 3)) -
         (∑' j₀, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3))| * wE v) ≤
      (1 / 8 : ℝ) * (L : ℝ) ^ 2 *
        ((fam.C0 ^ 2 + fam.C0) ^ 2 + 2 * famKExpConst fam * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun o ho => (hT1_o o ho).1]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o ho => (hT1_o o ho).2) (by positivity)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, hcard_blk]; ring
  have hb2 : (∑' v, (1 / 8 : ℝ) * ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) ≤
      (1 / 8 : ℝ) * (2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1)) *
        (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) := by
    rw [tsum_mul_left, Summable.tsum_finsetSum fun o₁ ho₁ =>
      summable_sum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _]
    have hinner : ∀ o₁ ∈ blockAnchorSites L (0, 0),
        (∑' v, ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          (|freshKD fam hbar o₁ (v 0) (v 1) * freshKD fam hbar o₂ (v 2) (v 3) -
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)| * wE v)) ≤
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ *
          (2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2)) := fun o₁ ho₁ => by
      rw [Summable.tsum_finsetSum fun o₂ ho₂ => (hT2_oo o₁ ho₁ o₂ ho₂).1.mul_left _]
      calc _ ≤ ∑ o₂ ∈ blockAnchorSites L (0, 0),
              blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              (2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2)) :=
            Finset.sum_le_sum fun o₂ ho₂ => by
              rw [tsum_mul_left]
              exact mul_le_mul_of_nonneg_left (hT2_oo o₁ ho₁ o₂ ho₂).2
                (mul_nonneg (blockAvgKernel_nonneg_pfc L _ _) (blockAvgKernel_nonneg_pfc L _ _))
        _ = blockAvgKernel smoothL5Profile1D L (0, 0) o₁ *
              (∑ o₂ ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o₂) *
              (2 * (fam.C0 ^ 2 + fam.C0) * (2 * fam.C0 + 1) * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2)) := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by rw [blockAvgKernel_sum_one_pfc hL, mul_one]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (by positivity)).trans_eq ?_
    rw [← Finset.sum_mul, blockAvgKernel_sum_one_pfc hL, one_mul]; ring
  unfold S4FreshHistConst
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hb1 hb2) hd3_le) hCpw_nn).trans_eq ?_
  dsimp only [Cpw]; ring

/-! #### 2C. Canonical Quartic Orbit `V4_bulk` & Quarter-to-Half Contraction `quarticToQuadContr` -/

/-- Canonical scalar bulk degree-4 orbit `V4_bulk` in `FullPathCoeffSpace 4 (fam.m_op / 4)`:
`V4_bulk 0 = 0`, `V4_bulk (h + 1) = fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => V4_bulk h) + S4_fresh h`. -/
public noncomputable def V4_bulk {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) :
    ℕ → FullPathCoeffSpace 4 (fam.m_op / 4)
  | 0 => weightedL1Zero
  | h + 1 => weightedL1Add (fun r => (pathWeight_pathParam_pos (fam.m_op / 4) r).le)
      (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => V4_bulk hL fam h))
      (S4_fresh hL fam h)

private lemma weightedL1_ext_pfc {ι : Type*} {w : ι → ℝ} {a b : WeightedL1 ι w}
    (h : ∀ r, a.coeff r = b.coeff r) : a = b := by
  cases a; cases b; congr 1; exact funext h

/-- Uniform-in-`h` norm bound `weightedL1Norm (V4_bulk h) ≤ 2 * S4FreshNormConst fam` under
`1/2`-contraction of `fullHigherSubstOp` at `σ = fam.m_op / 4`. -/
public theorem V4_bulk_norm_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hcontr4 : ∀ (h : ℕ) (O : LatticeSite)
      (c₁ c₂ : LatticeSite → FullPathCoeffSpace 4 (fam.m_op / 4)) (A_norm : ℝ),
      0 ≤ A_norm →
      (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₁ u) ∧
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₂ u) ∧
      weightedL1Norm (fullHigherSubstOp L 4 (fam.P h) O c₁ -
        fullHigherSubstOp L 4 (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm)
    (h : ℕ) :
    weightedL1Norm (V4_bulk hL fam h) ≤ 2 * S4FreshNormConst fam := by
  let hw_nn : ∀ r : Fin 4 → LatticeSite, 0 ≤ pathWeight (fam.m_op / 4) (pathParam r) :=
    fun r => (pathWeight_pathParam_pos _ r).le
  have hMS_nn : 0 ≤ S4FreshNormConst fam :=
    (weightedL1Norm_nonneg hw_nn (S4_fresh hL fam 0)).trans (S4_fresh_norm_le hL fam 0)
  have hsubst0 : ∀ k : ℕ,
      fullHigherSubstOp (σ := fam.m_op / 4) L 4 (fam.P k) (0, 0) (fun _ => weightedL1Zero) = weightedL1Zero := fun k => by
    have hcoeff0 : fullHigherSubstCoeff L 4 (fam.P k) (0, 0)
        (fun _ => (weightedL1Zero : FullPathCoeffSpace 4 (fam.m_op / 4))) = fun _ => 0 := by
      ext u; unfold fullHigherSubstCoeff weightedL1Zero; simp
    unfold fullHigherSubstOp
    rw [hcoeff0]
    have hs0 : Summable (fun u : Fin 4 → LatticeSite => |(0 : ℝ)| * pathWeight (fam.m_op / 4) (pathParam u)) := by simp
    simp only [hs0, ↓reduceDIte]; rfl
  have hsub0 : ∀ x : FullPathCoeffSpace 4 (fam.m_op / 4), x - weightedL1Zero = x := fun x =>
    weightedL1_ext_pfc fun r => by change x.coeff r + -(0 : ℝ) = x.coeff r; ring
  induction h with
  | zero =>
    have h0 : weightedL1Norm (V4_bulk hL fam 0) = 0 := by simp [V4_bulk, weightedL1Norm, weightedL1Zero]
    rw [h0]; linarith
  | succ k ih =>
    have hstep := (hcontr4 k (0, 0) (fun _ => V4_bulk hL fam k) (fun _ => weightedL1Zero)
      (weightedL1Norm (V4_bulk hL fam k)) (weightedL1Norm_nonneg hw_nn _)
      (fun _ _ => by rw [hsub0])).2.2
    rw [hsubst0 k, hsub0] at hstep
    have htri := weightedL1Norm_add_le hw_nn
      (fullHigherSubstOp L 4 (fam.P k) (0, 0) (fun _ => V4_bulk hL fam k))
      (S4_fresh hL fam k)
    have hfr := S4_fresh_norm_le hL fam k
    change weightedL1Norm (weightedL1Add hw_nn _ _) ≤ _
    linarith

/-- Quarter-rate input to half-rate output norm bound for `anchoredQuarticPacket` (`L ≥ 6 ≥ 4`). -/
public theorem anchoredQuarticPacket_norm_le_quarter {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O) (r : Fin 4 → LatticeSite) :
    weightedL1Norm (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3)) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        covEnvConst fam * fam.C0 ^ 2 * pathWeight (fam.m_op / 4) (pathParam r) := by
  let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
    fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
  have hLr : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hexp_q : ∀ y₃ y₄ : LatticeSite,
      (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
        Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 4) (pathParam r) := fun y₃ y₄ hy₃ hy₄ => by
    have hd : ∀ (y r0 : LatticeSite), (y = latAdd o r0 ∨ y = o) →
        siteDistToCoarse L y O ≤ 1 + latDist (0, 0) r0 / (L : ℝ) := fun y r0 hy => by
      rcases hy with hy | hy
      · rw [hy]; exact siteDistToCoarse_anchor_offset_le (by omega) ho r0
      · rw [hy]
        have h0 := siteDistToCoarse_anchor_offset_le (by omega) ho (0, 0)
        have h0eq : latAdd o (0, 0) = o := by unfold latAdd; ext <;> simp
        have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
        rw [h0eq, hd0, zero_div, add_zero] at h0
        have hnn : 0 ≤ latDist (0, 0) r0 / (L : ℝ) := div_nonneg (by unfold latDist; positivity) hLr_pos.le
        linarith
    have hd3 := hd y₃ (r 2) hy₃; have hd4 := hd y₄ (r 3) hy₄
    have hS : latDist (0, 0) (r 2) + latDist (0, 0) (r 3) ≤ pathParam r := by
      unfold pathParam latDist; simp only [zero_sub, abs_neg]; rw [Fin.sum_univ_four]
      have h0 : (0 : ℝ) ≤ ((|(r 0).1| + |(r 0).2| : ℤ) : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ ((|(r 1).1| + |(r 1).2| : ℤ) : ℝ) := by positivity
      linarith
    have hp_nn : 0 ≤ pathParam r := by linarith [pathParam_ge_one r]
    have hdiv4 : (latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ) ≤ pathParam r / 4 :=
      (div_le_div_of_nonneg_right hS hLr_pos.le).trans
        (div_le_div_of_nonneg_left hp_nn (by norm_num) (by linarith))
    have hexp : Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
        Real.exp (2 * fam.m_op) * Real.exp ((fam.m_op / 4) * pathParam r) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hadd := add_div (latDist (0, 0) (r 2)) (latDist (0, 0) (r 3)) (L : ℝ)
      nlinarith [fam.hm_op]
    have hpw : Real.exp ((fam.m_op / 4) * pathParam r) ≤ pathWeight (fam.m_op / 4) (pathParam r) := by
      unfold pathWeight; exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
    exact hexp.trans (mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le)
  let B : ℝ := quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    covEnvConst fam * fam.C0 ^ 2 * pathWeight (fam.m_op / 4) (pathParam r)
  have hsingle : ∀ x₁ x₂ y₃ y₄, (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      weightedL1Norm (singleContrQuadPacket fam h O x₁ x₂ y₃ y₄) ≤ B := fun x₁ x₂ y₃ y₄ hy₃ hy₄ => by
    have h1 := singleContrQuadPacket_norm_le fam h O x₁ x₂ y₃ y₄
    have h2 := hexp_q y₃ y₄ hy₃ hy₄
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (quadWtExpConst_nonneg fam.hm_op))
      (mul_nonneg (covEnvConst_nonneg fam) (sq_nonneg fam.C0))
    dsimp only [B]; linarith [
      show quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) *
          covEnvConst fam * fam.C0 ^ 2 =
        (quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O))) *
          (covEnvConst fam * fam.C0 ^ 2) by ring,
      show (quadWtExpConst fam.m_op * (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 4) (pathParam r))) *
          (covEnvConst fam * fam.C0 ^ 2) =
        quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * covEnvConst fam * fam.C0 ^ 2 *
          pathWeight (fam.m_op / 4) (pathParam r) by ring]
  have hsub_le : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) ≤ weightedL1Norm a + weightedL1Norm b := fun a b => by
    unfold weightedL1Sub; simpa only [weightedL1Norm_neg] using weightedL1Norm_add_le hw_nn a (weightedL1Neg b)
  let pair34 : LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) := fun x₁ x₂ =>
    weightedL1Add hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
      (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
      (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
      (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o))
      (singleContrQuadPacket fam h O x₁ x₂ o o)
  have hpair4 : ∀ x₁ x₂, weightedL1Norm (pair34 x₁ x₂) ≤ 4 * B := fun x₁ x₂ => by
    dsimp only [pair34]
    linarith [weightedL1Norm_add_le hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o))
        (singleContrQuadPacket fam h O x₁ x₂ o o),
      hsub_le (weightedL1Sub hw_nn
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))))
        (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) o),
      hsub_le (singleContrQuadPacket fam h O x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (singleContrQuadPacket fam h O x₁ x₂ o (latAdd o (r 3))),
      hsingle x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)) (Or.inl rfl) (Or.inl rfl),
      hsingle x₁ x₂ o (latAdd o (r 3)) (Or.inr rfl) (Or.inl rfl),
      hsingle x₁ x₂ (latAdd o (r 2)) o (Or.inl rfl) (Or.inr rfl),
      hsingle x₁ x₂ o o (Or.inr rfl) (Or.inr rfl)]
  change weightedL1Norm (weightedL1Add hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
    (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
    (pair34 (latAdd o (r 0)) o)) (pair34 o o)) ≤ _
  linarith [weightedL1Norm_add_le hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
      (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
      (pair34 (latAdd o (r 0)) o)) (pair34 o o),
    hsub_le (weightedL1Sub hw_nn (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))))
      (pair34 (latAdd o (r 0)) o),
    hsub_le (pair34 (latAdd o (r 0)) (latAdd o (r 1))) (pair34 o (latAdd o (r 1))),
    hpair4 (latAdd o (r 0)) (latAdd o (r 1)), hpair4 o (latAdd o (r 1)),
    hpair4 (latAdd o (r 0)) o, hpair4 o o,
    show 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * covEnvConst fam * fam.C0 ^ 2 *
        pathWeight (fam.m_op / 4) (pathParam r) = 16 * B by dsimp only [B]; ring]

/-- Quarter-rate input to half-rate output `L^{-h}` history-difference bound for `anchoredQuarticPacket`. -/
public theorem anchoredQuarticPacket_hist_diff_le_quarter {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O) (r : Fin 4 → LatticeSite) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    weightedL1Norm (weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar O o (r 0) (r 1) (r 2) (r 3))
      (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3))) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 4) (pathParam r) := by
  intro hw_nn
  have hLr : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hexp_q : ∀ y₃ y₄ : LatticeSite,
      (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
        Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 4) (pathParam r) := fun y₃ y₄ hy₃ hy₄ => by
    have hd : ∀ (y r0 : LatticeSite), (y = latAdd o r0 ∨ y = o) →
        siteDistToCoarse L y O ≤ 1 + latDist (0, 0) r0 / (L : ℝ) := fun y r0 hy => by
      rcases hy with hy | hy
      · rw [hy]; exact siteDistToCoarse_anchor_offset_le (by omega) ho r0
      · rw [hy]
        have h0 := siteDistToCoarse_anchor_offset_le (by omega) ho (0, 0)
        have h0eq : latAdd o (0, 0) = o := by unfold latAdd; ext <;> simp
        have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
        rw [h0eq, hd0, zero_div, add_zero] at h0
        have hnn : 0 ≤ latDist (0, 0) r0 / (L : ℝ) := div_nonneg (by unfold latDist; positivity) hLr_pos.le
        linarith
    have hd3 := hd y₃ (r 2) hy₃; have hd4 := hd y₄ (r 3) hy₄
    have hS : latDist (0, 0) (r 2) + latDist (0, 0) (r 3) ≤ pathParam r := by
      unfold pathParam latDist; simp only [zero_sub, abs_neg]; rw [Fin.sum_univ_four]
      have h0 : (0 : ℝ) ≤ ((|(r 0).1| + |(r 0).2| : ℤ) : ℝ) := by positivity
      have h1 : (0 : ℝ) ≤ ((|(r 1).1| + |(r 1).2| : ℤ) : ℝ) := by positivity
      linarith
    have hp_nn : 0 ≤ pathParam r := by linarith [pathParam_ge_one r]
    have hdiv4 : (latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ) ≤ pathParam r / 4 :=
      (div_le_div_of_nonneg_right hS hLr_pos.le).trans
        (div_le_div_of_nonneg_left hp_nn (by norm_num) (by linarith))
    have hexp : Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) ≤
        Real.exp (2 * fam.m_op) * Real.exp ((fam.m_op / 4) * pathParam r) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hadd := add_div (latDist (0, 0) (r 2)) (latDist (0, 0) (r 3)) (L : ℝ)
      nlinarith [fam.hm_op]
    have hpw : Real.exp ((fam.m_op / 4) * pathParam r) ≤ pathWeight (fam.m_op / 4) (pathParam r) := by
      unfold pathWeight; exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
    exact hexp.trans (mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le)
  let H := covEnvConst fam
  let B : ℝ := quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) *
    pathWeight (fam.m_op / 4) (pathParam r)
  let diff1 : LatticeSite → LatticeSite → LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun x₁ x₂ y₃ y₄ => weightedL1Sub hw_nn
      (singleContrQuadPacket fam hbar O x₁ x₂ y₃ y₄)
      (singleContrQuadPacket fam h O x₁ x₂ y₃ y₄)
  have hsingle : ∀ x₁ x₂ y₃ y₄, (y₃ = latAdd o (r 2) ∨ y₃ = o) → (y₄ = latAdd o (r 3) ∨ y₄ = o) →
      weightedL1Norm (diff1 x₁ x₂ y₃ y₄) ≤ B := fun x₁ x₂ y₃ y₄ hy₃ hy₄ => by
    have h1 := singleContrQuadPacket_hist_diff_le hL fam h hbar hh O x₁ x₂ y₃ y₄
    have h2 := hexp_q y₃ y₄ hy₃ hy₄
    have hH_nn : 0 ≤ H := covEnvConst_nonneg fam
    have hC0_nn : 0 ≤ fam.C0 := fam.hC0
    have hCh_nn : 0 ≤ fam.C_hist := fam.hC_hist
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (quadWtExpConst_nonneg fam.hm_op))
      (show 0 ≤ (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) by positivity)
    dsimp only [diff1, B]
    linarith [
      show quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O)) *
          (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) =
        (quadWtExpConst fam.m_op * Real.exp (fam.m_op * (siteDistToCoarse L y₃ O + siteDistToCoarse L y₄ O))) *
          ((H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) by ring,
      show (quadWtExpConst fam.m_op * (Real.exp (2 * fam.m_op) * pathWeight (fam.m_op / 4) (pathParam r))) *
          ((H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) =
        quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) *
          fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 4) (pathParam r) by ring]
  have hsub_le : ∀ a b : FullQuadCoeffSpace (fam.m_op / 2),
      weightedL1Norm (weightedL1Sub hw_nn a b) ≤ weightedL1Norm a + weightedL1Norm b := fun a b => by
    unfold weightedL1Sub; simpa only [weightedL1Norm_neg] using weightedL1Norm_add_le hw_nn a (weightedL1Neg b)
  let dp34 : LatticeSite → LatticeSite → FullQuadCoeffSpace (fam.m_op / 2) := fun x₁ x₂ =>
    weightedL1Add hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
      (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3))) (diff1 x₁ x₂ o (latAdd o (r 3))))
      (diff1 x₁ x₂ (latAdd o (r 2)) o)) (diff1 x₁ x₂ o o)
  have hdp4 : ∀ x₁ x₂, weightedL1Norm (dp34 x₁ x₂) ≤ 4 * B := fun x₁ x₂ => by
    dsimp only [dp34]
    linarith [weightedL1Norm_add_le hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
        (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3))) (diff1 x₁ x₂ o (latAdd o (r 3))))
        (diff1 x₁ x₂ (latAdd o (r 2)) o)) (diff1 x₁ x₂ o o),
      hsub_le (weightedL1Sub hw_nn (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)))
        (diff1 x₁ x₂ o (latAdd o (r 3)))) (diff1 x₁ x₂ (latAdd o (r 2)) o),
      hsub_le (diff1 x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3))) (diff1 x₁ x₂ o (latAdd o (r 3))),
      hsingle x₁ x₂ (latAdd o (r 2)) (latAdd o (r 3)) (Or.inl rfl) (Or.inl rfl),
      hsingle x₁ x₂ o (latAdd o (r 3)) (Or.inr rfl) (Or.inl rfl),
      hsingle x₁ x₂ (latAdd o (r 2)) o (Or.inl rfl) (Or.inr rfl),
      hsingle x₁ x₂ o o (Or.inr rfl) (Or.inr rfl)]
  have heq : weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar O o (r 0) (r 1) (r 2) (r 3))
      (anchoredQuarticPacket fam h O o (r 0) (r 1) (r 2) (r 3)) =
      weightedL1Add hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
        (dp34 (latAdd o (r 0)) (latAdd o (r 1))) (dp34 o (latAdd o (r 1))))
        (dp34 (latAdd o (r 0)) o)) (dp34 o o) := by
    apply weightedL1_ext_pfc; intro uu
    simp only [dp34, diff1, anchoredQuarticPacket, weightedL1Add, weightedL1Sub, weightedL1Neg]
    ring
  rw [heq]
  linarith [weightedL1Norm_add_le hw_nn (weightedL1Sub hw_nn (weightedL1Sub hw_nn
      (dp34 (latAdd o (r 0)) (latAdd o (r 1))) (dp34 o (latAdd o (r 1))))
      (dp34 (latAdd o (r 0)) o)) (dp34 o o),
    hsub_le (weightedL1Sub hw_nn (dp34 (latAdd o (r 0)) (latAdd o (r 1))) (dp34 o (latAdd o (r 1))))
      (dp34 (latAdd o (r 0)) o),
    hsub_le (dp34 (latAdd o (r 0)) (latAdd o (r 1))) (dp34 o (latAdd o (r 1))),
    hdp4 (latAdd o (r 0)) (latAdd o (r 1)), hdp4 o (latAdd o (r 1)),
    hdp4 (latAdd o (r 0)) o, hdp4 o o,
    show 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * (H ^ 2 * fam.C0 ^ 2 + 2 * H * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 4) (pathParam r) = 16 * B by dsimp only [B]; ring]

/-- Six-pair weighted contraction of a degree-4 scalar list `c4 : FullPathCoeffSpace 4 (fam.m_op / 4)`
into a degree-2 raw quadratic packet coefficient in `FullQuadCoeffSpace (fam.m_op / 2)`
(weights `J/d` on `(01, 23)` and `W/(4d)` on `(02, 13, 03, 12)`). -/
public noncomputable def quarticToQuadContr_coeff (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) (uu : LatticeSite × LatticeSite) : ℝ :=
  let wJ : ℝ := lieCasimirSqNorm T / (M.dim : ℝ)
  let wW : ℝ := lieAnticommSqSum T / (4 * (M.dim : ℝ))
  ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
    (wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
           (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
     wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
           (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
           (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
           (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu))

/-- Volume-proportional bulk degree-0 constant per coarse site produced by contracting `c4` with
bulk `covDoubleDiff`. -/
public noncomputable def quarticToConst (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) : ℝ :=
  ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
    (lieCasimirSqNorm T * (covDoubleDiff fam h o (rr 0) (rr 1) * covDoubleDiff fam h o (rr 2) (rr 3)) +
     (lieAnticommSqSum T / 4) *
       (covDoubleDiff fam h o (rr 0) (rr 2) * covDoubleDiff fam h o (rr 1) (rr 3) +
        covDoubleDiff fam h o (rr 0) (rr 3) * covDoubleDiff fam h o (rr 1) (rr 2)))

/-! #### 2D. `quarticToQuadContr`, `V4_bulk` History Rate, Exact Torus Identities & Bulk Comparison -/

private lemma pathParam_perm_eq_pfc (rr : Fin 4 → LatticeSite) (e : Equiv.Perm (Fin 4)) :
    pathParam (fun k => rr (e k)) = pathParam rr := by
  unfold pathParam
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private lemma anchoredQuarticPacket_perm_norm_le_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O)
    (rr : Fin 4 → LatticeSite) (e : Equiv.Perm (Fin 4)) :
    weightedL1Norm (anchoredQuarticPacket fam h O o (rr (e 0)) (rr (e 1)) (rr (e 2)) (rr (e 3))) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        covEnvConst fam * fam.C0 ^ 2 * pathWeight (fam.m_op / 4) (pathParam rr) := by
  have h1 := anchoredQuarticPacket_norm_le_quarter hL fam h ho (fun k => rr (e k))
  rwa [pathParam_perm_eq_pfc rr e] at h1

private lemma anchoredQuarticPacket_perm_hist_diff_le_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    {O o : LatticeSite} (ho : o ∈ blockAnchorSites L O)
    (rr : Fin 4 → LatticeSite) (e : Equiv.Perm (Fin 4)) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    weightedL1Norm (weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar O o (rr (e 0)) (rr (e 1)) (rr (e 2)) (rr (e 3)))
      (anchoredQuarticPacket fam h O o (rr (e 0)) (rr (e 1)) (rr (e 2)) (rr (e 3)))) ≤
      16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
        ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) *
        fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * pathWeight (fam.m_op / 4) (pathParam rr) := by
  have h1 := anchoredQuarticPacket_hist_diff_le_quarter hL fam hh ho (fun k => rr (e k))
  dsimp only at h1 ⊢
  rwa [pathParam_perm_eq_pfc rr e] at h1

/-- Base prefactor for `quarticToQuadContr` norm and history bounds. -/
public noncomputable def quarticContrBaseConst (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  16 * (L : ℝ) ^ 2 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    ((2 * lieCasimirSqNorm T + lieAnticommSqSum T) / (M.dim : ℝ))

/-- Norm operator constant for `quarticToQuadContr : FullPathCoeffSpace 4 (m_op/4) → FullQuadCoeffSpace (m_op/2)`. -/
public noncomputable def quarticContrNormConst (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  quarticContrBaseConst M T fam * covEnvConst fam * fam.C0 ^ 2

/-- Same-input `L^{-h}` history constant for `quarticToQuadContr`. -/
public noncomputable def quarticContrHistConst (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  quarticContrBaseConst M T fam *
    ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) * fam.C_hist

private lemma card_blockAnchorSites_pfc (L : ℕ) :
    ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := by
  unfold blockAnchorSites; rw [Finset.card_product]
  simp only [mul_zero, zero_add, mul_one, Int.card_Ico, sub_zero, Int.toNat_natCast, Nat.cast_mul]
  ring

/-- Summability and weighted `ℓ¹` norm bound for the six-pair quartic-to-quadratic contraction. -/
public theorem sixPair_packet_weighted_sum (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) :
    let wJ : ℝ := lieCasimirSqNorm T / (M.dim : ℝ)
    let wW : ℝ := lieAnticommSqSum T / (4 * (M.dim : ℝ))
    let pkt6 : LatticeSite → (Fin 4 → LatticeSite) → (LatticeSite × LatticeSite) → ℝ := fun o rr uu =>
      wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
      wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
    (∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) =>
        |c4.coeff p.1 * pkt6 o p.1 p.2| * quadPacketWeight (fam.m_op / 2) p.2)) ∧
    Summable (fun uu : LatticeSite × LatticeSite =>
      |quarticToQuadContr_coeff M T fam h c4 uu| * quadPacketWeight (fam.m_op / 2) uu) ∧
    (∑' uu : LatticeSite × LatticeSite,
      |quarticToQuadContr_coeff M T fam h c4 uu| * quadPacketWeight (fam.m_op / 2) uu) ≤
      quarticContrNormConst M T fam * weightedL1Norm c4 := by
  intro wJ wW pkt6
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hJ_nn : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
  have hW_nn : 0 ≤ lieAnticommSqSum T :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_pfc (T a * T b + T b * T a)
  have hwJ_nn : 0 ≤ wJ := div_nonneg hJ_nn hd_pos.le
  have hwW_nn : 0 ≤ wW := div_nonneg hW_nn (by positivity)
  let e0123 : Equiv.Perm (Fin 4) := Equiv.refl _
  let e2301 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e0213 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let e1302 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e0312 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
      invFun := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e1203 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 3
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let C1 : ℝ := 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) * covEnvConst fam * fam.C0 ^ 2
  have hC1_nn : 0 ≤ C1 := by
    have := quadWtExpConst_nonneg fam.hm_op; have := covEnvConst_nonneg fam; have := fam.hC0
    dsimp only [C1]; positivity
  have hw_comb : 2 * wJ + 4 * wW = (2 * lieCasimirSqNorm T + lieAnticommSqSum T) / (M.dim : ℝ) := by
    dsimp only [wJ, wW]; field_simp [hd_pos.ne']
  have hpkt6_row : ∀ o ∈ blockAnchorSites L (0, 0), ∀ rr : Fin 4 → LatticeSite,
      Summable (fun uu : LatticeSite × LatticeSite => |pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) ∧
      (∑' uu : LatticeSite × LatticeSite, |pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) ≤
        ((2 * wJ + 4 * wW) * C1) * pathWeight (fam.m_op / 4) (pathParam rr) := fun o ho rr => by
    let pA := anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)
    let pB := anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)
    let pC := anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)
    let pD := anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)
    let pE := anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)
    let pF := anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)
    have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
        wJ * (|pA.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pB.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) +
        wW * (|pC.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pD.coeff uu| * quadPacketWeight (fam.m_op / 2) uu +
              |pE.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pF.coeff uu| * quadPacketWeight (fam.m_op / 2) uu)) :=
      ((pA.summable.add pB.summable).mul_left wJ).add
        ((((pC.summable.add pD.summable).add pE.summable).add pF.summable).mul_left wW)
    have hpt : ∀ uu : LatticeSite × LatticeSite,
        |pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu ≤
        wJ * (|pA.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pB.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) +
        wW * (|pC.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pD.coeff uu| * quadPacketWeight (fam.m_op / 2) uu +
              |pE.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pF.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) := fun uu => by
      have h1 : |pkt6 o rr uu| ≤ wJ * (|pA.coeff uu| + |pB.coeff uu|) +
          wW * (|pC.coeff uu| + |pD.coeff uu| + |pE.coeff uu| + |pF.coeff uu|) := by
        dsimp only [pkt6, pA, pB, pC, pD, pE, pF]
        have htri1 := abs_add_le
          (wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
                 (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu))
          (wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
                 (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
                 (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
                 (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu))
        rw [abs_mul, abs_mul, abs_of_nonneg hwJ_nn, abs_of_nonneg hwW_nn] at htri1
        have hsum2 : |(anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu| ≤
            |(anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu| +
            |(anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu| := abs_add_le _ _
        have hsum4 : |(anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu| ≤
            |(anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu| +
            |(anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu| +
            |(anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu| +
            |(anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu| := by
          have t1 := abs_add_le ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu)
            ((anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
          have t2 := abs_add_le ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu)
            ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu)
          have t3 := abs_add_le ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu)
            ((anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu)
          linarith
        nlinarith
      refine (mul_le_mul_of_nonneg_right h1 (quadPacketWeight_pos (fam.m_op / 2) uu).le).trans_eq ?_; ring
    have hs := Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le) hpt hdom_s
    refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
    rw [((pA.summable.add pB.summable).mul_left wJ).tsum_add
        ((((pC.summable.add pD.summable).add pE.summable).add pF.summable).mul_left wW),
      tsum_mul_left, tsum_mul_left, pA.summable.tsum_add pB.summable,
      ((pC.summable.add pD.summable).add pE.summable).tsum_add pF.summable,
      (pC.summable.add pD.summable).tsum_add pE.summable, pC.summable.tsum_add pD.summable]
    have bA : weightedL1Norm pA ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e0123
    have bB : weightedL1Norm pB ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e2301
    have bC : weightedL1Norm pC ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e0213
    have bD : weightedL1Norm pD ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e1302
    have bE : weightedL1Norm pE ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e0312
    have bF : weightedL1Norm pF ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_norm_le_pfc hL fam h ho rr e1203
    unfold weightedL1Norm at bA bB bC bD bE bF
    nlinarith
  have hprod : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) =>
        |c4.coeff p.1 * pkt6 o p.1 p.2| * quadPacketWeight (fam.m_op / 2) p.2) := fun o ho => by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mpr ⟨fun rr => ?_, ?_⟩
    · simp_rw [abs_mul, mul_assoc]; exact (hpkt6_row o ho rr).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)
        (fun rr => ?_) (c4.summable.mul_left ((2 * wJ + 4 * wW) * C1))
      simp_rw [abs_mul, mul_assoc, tsum_mul_left]
      have := mul_le_mul_of_nonneg_left (hpkt6_row o ho rr).2 (abs_nonneg (c4.coeff rr))
      linarith
  have hmarg : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun uu : LatticeSite × LatticeSite =>
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) := fun o ho =>
    ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mp (hprod o ho).prod_symm).2
  have hdom_all : Summable (fun uu : LatticeSite × LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) :=
    summable_sum fun o ho => hmarg o ho
  have hpt_all : ∀ uu : LatticeSite × LatticeSite,
      |quarticToQuadContr_coeff M T fam h c4 uu| * quadPacketWeight (fam.m_op / 2) uu ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu := fun uu => by
    have h1 : |quarticToQuadContr_coeff M T fam h c4 uu| ≤
        ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * pkt6 o rr uu| := by
      unfold quarticToQuadContr_coeff
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => ?_)
      have hpos : 0 < quadPacketWeight (fam.m_op / 2) uu := quadPacketWeight_pos _ _
      have hsr : Summable (fun rr : Fin 4 → LatticeSite => ‖c4.coeff rr * pkt6 o rr uu‖) := by
        have hf := ((hprod o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)
        refine hf.congr fun rr => ?_
        simp only [Prod.swap_prod_mk]
        rw [Real.norm_eq_abs, mul_div_cancel_right₀ _ hpos.ne']
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsr
    refine (mul_le_mul_of_nonneg_right h1 (quadPacketWeight_pos _ _).le).trans_eq ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o _ => tsum_mul_right.symm
  have hs_all := Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le) hpt_all hdom_all
  refine ⟨hprod, hs_all, (hs_all.tsum_le_tsum hpt_all hdom_all).trans ?_⟩
  rw [Summable.tsum_finsetSum fun o ho => hmarg o ho]
  have hcard : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := card_blockAnchorSites_pfc L
  calc ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' uu, ∑' rr, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu
      = ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr, ∑' uu, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu := by
        refine Finset.sum_congr rfl fun o ho => ?_
        exact Summable.tsum_comm' (hprod o ho) (fun rr => (hprod o ho).prod_factor rr)
          (fun uu => (hprod o ho).prod_symm.prod_factor uu)
    _ ≤ ∑ _o ∈ blockAnchorSites L (0, 0), ((2 * wJ + 4 * wW) * C1) * weightedL1Norm c4 := by
        refine Finset.sum_le_sum fun o ho => ?_
        have hs1 : Summable (fun rr => ∑' uu, |c4.coeff rr * pkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) :=
          ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mp (hprod o ho)).2
        refine (hs1.tsum_le_tsum (fun rr => ?_) (c4.summable.mul_left ((2 * wJ + 4 * wW) * C1))).trans_eq ?_
        · simp_rw [abs_mul, mul_assoc, tsum_mul_left]
          have := mul_le_mul_of_nonneg_left (hpkt6_row o ho rr).2 (abs_nonneg (c4.coeff rr))
          linarith
        · rw [tsum_mul_left]; rfl
    _ = quarticContrNormConst M T fam * weightedL1Norm c4 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        unfold quarticContrNormConst quarticContrBaseConst
        rw [← hw_comb]; dsimp only [C1]; ring

/-- Six-pair weighted contraction of a quarter-rate quartic list `c4 : FullPathCoeffSpace 4 (fam.m_op / 4)`
into a half-rate quadratic coefficient list in `FullQuadCoeffSpace (fam.m_op / 2)`. -/
public noncomputable def quarticToQuadContr (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) : FullQuadCoeffSpace (fam.m_op / 2) :=
  ⟨quarticToQuadContr_coeff M T fam h c4, (sixPair_packet_weighted_sum M T hL fam h c4).2.1⟩

/-- Uniform operator-norm bound for `quarticToQuadContr`. -/
public theorem quarticToQuadContr_norm_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) :
    weightedL1Norm (quarticToQuadContr M T hL fam h c4) ≤
      quarticContrNormConst M T fam * weightedL1Norm c4 :=
  (sixPair_packet_weighted_sum M T hL fam h c4).2.2

/-- Exact linearity in `c4` for `quarticToQuadContr` (subtraction form). -/
public theorem quarticToQuadContr_sub (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h : ℕ)
    (c4₁ c4₂ : FullPathCoeffSpace 4 (fam.m_op / 4)) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    quarticToQuadContr M T hL fam h (c4₁ - c4₂) =
      weightedL1Sub hw_nn (quarticToQuadContr M T hL fam h c4₁) (quarticToQuadContr M T hL fam h c4₂) := by
  intro hw_nn
  apply weightedL1_ext_pfc; intro uu
  have hpos : 0 < quadPacketWeight (fam.m_op / 2) uu := quadPacketWeight_pos _ _
  have hs1 := (sixPair_packet_weighted_sum M T hL fam h c4₁).1
  have hs2 := (sixPair_packet_weighted_sum M T hL fam h c4₂).1
  let wJ : ℝ := lieCasimirSqNorm T / (M.dim : ℝ)
  let wW : ℝ := lieAnticommSqSum T / (4 * (M.dim : ℝ))
  let pkt6 : LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun o rr =>
    wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
          (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
    wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
          (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
          (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
          (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
  change quarticToQuadContr_coeff M T fam h (c4₁ - c4₂) uu =
    quarticToQuadContr_coeff M T fam h c4₁ uu + -(quarticToQuadContr_coeff M T fam h c4₂ uu)
  unfold quarticToQuadContr_coeff
  rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun o ho => ?_
  have h1 : Summable (fun rr : Fin 4 → LatticeSite => c4₁.coeff rr * pkt6 o rr) :=
    Summable.of_abs ((((hs1 o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)).congr fun rr =>
      mul_div_cancel_right₀ _ hpos.ne')
  have h2 : Summable (fun rr : Fin 4 → LatticeSite => c4₂.coeff rr * pkt6 o rr) :=
    Summable.of_abs ((((hs2 o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)).congr fun rr =>
      mul_div_cancel_right₀ _ hpos.ne')
  change (∑' rr, (c4₁ - c4₂).coeff rr * pkt6 o rr) =
    (∑' rr, c4₁.coeff rr * pkt6 o rr) - (∑' rr, c4₂.coeff rr * pkt6 o rr)
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun rr => ?_
  change (c4₁.coeff rr + -(c4₂.coeff rr)) * pkt6 o rr = _
  ring

/-- Same-input `L^{-h}` history-difference bound for `quarticToQuadContr`. -/
public theorem quarticToQuadContr_hist_diff_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (c4 : FullPathCoeffSpace 4 (fam.m_op / 4)) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    weightedL1Norm (weightedL1Sub hw_nn
      (quarticToQuadContr M T hL fam hbar c4) (quarticToQuadContr M T hL fam h c4)) ≤
      quarticContrHistConst M T fam * (L : ℝ) ^ (-(h : ℤ)) * weightedL1Norm c4 := by
  intro hw_nn
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hJ_nn : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
  have hW_nn : 0 ≤ lieAnticommSqSum T :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_pfc (T a * T b + T b * T a)
  let wJ : ℝ := lieCasimirSqNorm T / (M.dim : ℝ)
  let wW : ℝ := lieAnticommSqSum T / (4 * (M.dim : ℝ))
  have hwJ_nn : 0 ≤ wJ := div_nonneg hJ_nn hd_pos.le
  have hwW_nn : 0 ≤ wW := div_nonneg hW_nn (by positivity)
  let e0123 : Equiv.Perm (Fin 4) := Equiv.refl _
  let e2301 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e0213 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let e1302 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 2
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e0312 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2
      invFun := fun k => match k with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 1
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let e1203 : Equiv.Perm (Fin 4) :=
    { toFun := fun k => match k with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 3
      invFun := fun k => match k with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 3
      left_inv := fun k => by fin_cases k <;> rfl
      right_inv := fun k => by fin_cases k <;> rfl }
  let dp : LatticeSite → (Fin 4 → LatticeSite) → Equiv.Perm (Fin 4) → FullQuadCoeffSpace (fam.m_op / 2) :=
    fun o rr e => weightedL1Sub hw_nn
      (anchoredQuarticPacket fam hbar (0, 0) o (rr (e 0)) (rr (e 1)) (rr (e 2)) (rr (e 3)))
      (anchoredQuarticPacket fam h (0, 0) o (rr (e 0)) (rr (e 1)) (rr (e 2)) (rr (e 3)))
  let dpkt6 : LatticeSite → (Fin 4 → LatticeSite) → (LatticeSite × LatticeSite) → ℝ := fun o rr uu =>
    wJ * ((dp o rr e0123).coeff uu + (dp o rr e2301).coeff uu) +
    wW * ((dp o rr e0213).coeff uu + (dp o rr e1302).coeff uu + (dp o rr e0312).coeff uu + (dp o rr e1203).coeff uu)
  let C1 : ℝ := 16 * quadWtExpConst fam.m_op * Real.exp (2 * fam.m_op) *
    ((covEnvConst fam) ^ 2 * fam.C0 ^ 2 + 2 * covEnvConst fam * fam.C0) * fam.C_hist * (L : ℝ) ^ (-(h : ℤ))
  have hC1_nn : 0 ≤ C1 := by
    have := quadWtExpConst_nonneg fam.hm_op; have := covEnvConst_nonneg fam
    have := fam.hC0; have := fam.hC_hist
    dsimp only [C1]; positivity
  have hw_comb : 2 * wJ + 4 * wW = (2 * lieCasimirSqNorm T + lieAnticommSqSum T) / (M.dim : ℝ) := by
    dsimp only [wJ, wW]; field_simp [hd_pos.ne']
  have hrow : ∀ o ∈ blockAnchorSites L (0, 0), ∀ rr : Fin 4 → LatticeSite,
      Summable (fun uu : LatticeSite × LatticeSite => |dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) ∧
      (∑' uu : LatticeSite × LatticeSite, |dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) ≤
        ((2 * wJ + 4 * wW) * C1) * pathWeight (fam.m_op / 4) (pathParam rr) := fun o ho rr => by
    let pA := dp o rr e0123; let pB := dp o rr e2301; let pC := dp o rr e0213
    let pD := dp o rr e1302; let pE := dp o rr e0312; let pF := dp o rr e1203
    have hdom_s : Summable (fun uu : LatticeSite × LatticeSite =>
        wJ * (|pA.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pB.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) +
        wW * (|pC.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pD.coeff uu| * quadPacketWeight (fam.m_op / 2) uu +
              |pE.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pF.coeff uu| * quadPacketWeight (fam.m_op / 2) uu)) :=
      ((pA.summable.add pB.summable).mul_left wJ).add
        ((((pC.summable.add pD.summable).add pE.summable).add pF.summable).mul_left wW)
    have hpt : ∀ uu : LatticeSite × LatticeSite,
        |dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu ≤
        wJ * (|pA.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pB.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) +
        wW * (|pC.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pD.coeff uu| * quadPacketWeight (fam.m_op / 2) uu +
              |pE.coeff uu| * quadPacketWeight (fam.m_op / 2) uu + |pF.coeff uu| * quadPacketWeight (fam.m_op / 2) uu) := fun uu => by
      have h1 : |dpkt6 o rr uu| ≤ wJ * (|pA.coeff uu| + |pB.coeff uu|) +
          wW * (|pC.coeff uu| + |pD.coeff uu| + |pE.coeff uu| + |pF.coeff uu|) := by
        dsimp only [dpkt6, pA, pB, pC, pD, pE, pF]
        have htri1 := abs_add_le
          (wJ * ((dp o rr e0123).coeff uu + (dp o rr e2301).coeff uu))
          (wW * ((dp o rr e0213).coeff uu + (dp o rr e1302).coeff uu + (dp o rr e0312).coeff uu + (dp o rr e1203).coeff uu))
        rw [abs_mul, abs_mul, abs_of_nonneg hwJ_nn, abs_of_nonneg hwW_nn] at htri1
        have hsum2 := abs_add_le ((dp o rr e0123).coeff uu) ((dp o rr e2301).coeff uu)
        have hsum4 : |(dp o rr e0213).coeff uu + (dp o rr e1302).coeff uu + (dp o rr e0312).coeff uu + (dp o rr e1203).coeff uu| ≤
            |(dp o rr e0213).coeff uu| + |(dp o rr e1302).coeff uu| + |(dp o rr e0312).coeff uu| + |(dp o rr e1203).coeff uu| := by
          have t1 := abs_add_le ((dp o rr e0213).coeff uu + (dp o rr e1302).coeff uu + (dp o rr e0312).coeff uu) ((dp o rr e1203).coeff uu)
          have t2 := abs_add_le ((dp o rr e0213).coeff uu + (dp o rr e1302).coeff uu) ((dp o rr e0312).coeff uu)
          have t3 := abs_add_le ((dp o rr e0213).coeff uu) ((dp o rr e1302).coeff uu)
          linarith
        nlinarith
      refine (mul_le_mul_of_nonneg_right h1 (quadPacketWeight_pos _ _).le).trans_eq ?_; ring
    have hs := Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le) hpt hdom_s
    refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
    rw [((pA.summable.add pB.summable).mul_left wJ).tsum_add
        ((((pC.summable.add pD.summable).add pE.summable).add pF.summable).mul_left wW),
      tsum_mul_left, tsum_mul_left, pA.summable.tsum_add pB.summable,
      ((pC.summable.add pD.summable).add pE.summable).tsum_add pF.summable,
      (pC.summable.add pD.summable).tsum_add pE.summable, pC.summable.tsum_add pD.summable]
    have bA : weightedL1Norm pA ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e0123
    have bB : weightedL1Norm pB ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e2301
    have bC : weightedL1Norm pC ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e0213
    have bD : weightedL1Norm pD ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e1302
    have bE : weightedL1Norm pE ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e0312
    have bF : weightedL1Norm pF ≤ C1 * pathWeight (fam.m_op / 4) (pathParam rr) :=
      anchoredQuarticPacket_perm_hist_diff_le_pfc hL fam hh ho rr e1203
    unfold weightedL1Norm at bA bB bC bD bE bF
    nlinarith
  have hprod : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) =>
        |c4.coeff p.1 * dpkt6 o p.1 p.2| * quadPacketWeight (fam.m_op / 2) p.2) := fun o ho => by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mpr ⟨fun rr => ?_, ?_⟩
    · simp_rw [abs_mul, mul_assoc]; exact (hrow o ho rr).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)
        (fun rr => ?_) (c4.summable.mul_left ((2 * wJ + 4 * wW) * C1))
      simp_rw [abs_mul, mul_assoc, tsum_mul_left]
      have := mul_le_mul_of_nonneg_left (hrow o ho rr).2 (abs_nonneg (c4.coeff rr))
      linarith
  have hmarg : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun uu : LatticeSite × LatticeSite =>
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) := fun o ho =>
    ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mp (hprod o ho).prod_symm).2
  have hs_hb := (sixPair_packet_weighted_sum M T hL fam hbar c4).1
  have hs_h := (sixPair_packet_weighted_sum M T hL fam h c4).1
  have hcoeff_eq : ∀ uu : LatticeSite × LatticeSite,
      (weightedL1Sub hw_nn (quarticToQuadContr M T hL fam hbar c4) (quarticToQuadContr M T hL fam h c4)).coeff uu =
      ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, c4.coeff rr * dpkt6 o rr uu := fun uu => by
    have hpos : 0 < quadPacketWeight (fam.m_op / 2) uu := quadPacketWeight_pos _ _
    let p_hb : LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun o rr =>
      wJ * ((anchoredQuarticPacket fam hbar (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam hbar (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
      wW * ((anchoredQuarticPacket fam hbar (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam hbar (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam hbar (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam hbar (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
    let p_h : LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun o rr =>
      wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
      wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
            (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
    change quarticToQuadContr_coeff M T fam hbar c4 uu + -(quarticToQuadContr_coeff M T fam h c4 uu) = _
    unfold quarticToQuadContr_coeff
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun o ho => ?_
    have h1 : Summable (fun rr : Fin 4 → LatticeSite => c4.coeff rr * p_hb o rr) :=
      Summable.of_abs ((((hs_hb o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)).congr fun rr =>
        mul_div_cancel_right₀ _ hpos.ne')
    have h2 : Summable (fun rr : Fin 4 → LatticeSite => c4.coeff rr * p_h o rr) :=
      Summable.of_abs ((((hs_h o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)).congr fun rr =>
        mul_div_cancel_right₀ _ hpos.ne')
    change (∑' rr, c4.coeff rr * p_hb o rr) - (∑' rr, c4.coeff rr * p_h o rr) = _
    rw [← h1.tsum_sub h2]
    refine tsum_congr fun rr => ?_
    have heq_perm : ∀ (p : ℕ → LatticeSite → LatticeSite → LatticeSite → LatticeSite → ℝ),
        p hbar (rr 0) (rr 1) (rr 2) (rr 3) = p hbar (rr (e0123 0)) (rr (e0123 1)) (rr (e0123 2)) (rr (e0123 3)) ∧
        p h (rr 0) (rr 1) (rr 2) (rr 3) = p h (rr (e0123 0)) (rr (e0123 1)) (rr (e0123 2)) (rr (e0123 3)) ∧
        p hbar (rr 2) (rr 3) (rr 0) (rr 1) = p hbar (rr (e2301 0)) (rr (e2301 1)) (rr (e2301 2)) (rr (e2301 3)) ∧
        p h (rr 2) (rr 3) (rr 0) (rr 1) = p h (rr (e2301 0)) (rr (e2301 1)) (rr (e2301 2)) (rr (e2301 3)) ∧
        p hbar (rr 0) (rr 2) (rr 1) (rr 3) = p hbar (rr (e0213 0)) (rr (e0213 1)) (rr (e0213 2)) (rr (e0213 3)) ∧
        p h (rr 0) (rr 2) (rr 1) (rr 3) = p h (rr (e0213 0)) (rr (e0213 1)) (rr (e0213 2)) (rr (e0213 3)) ∧
        p hbar (rr 1) (rr 3) (rr 0) (rr 2) = p hbar (rr (e1302 0)) (rr (e1302 1)) (rr (e1302 2)) (rr (e1302 3)) ∧
        p h (rr 1) (rr 3) (rr 0) (rr 2) = p h (rr (e1302 0)) (rr (e1302 1)) (rr (e1302 2)) (rr (e1302 3)) ∧
        p hbar (rr 0) (rr 3) (rr 1) (rr 2) = p hbar (rr (e0312 0)) (rr (e0312 1)) (rr (e0312 2)) (rr (e0312 3)) ∧
        p h (rr 0) (rr 3) (rr 1) (rr 2) = p h (rr (e0312 0)) (rr (e0312 1)) (rr (e0312 2)) (rr (e0312 3)) ∧
        p hbar (rr 1) (rr 2) (rr 0) (rr 3) = p hbar (rr (e1203 0)) (rr (e1203 1)) (rr (e1203 2)) (rr (e1203 3)) ∧
        p h (rr 1) (rr 2) (rr 0) (rr 3) = p h (rr (e1203 0)) (rr (e1203 1)) (rr (e1203 2)) (rr (e1203 3)) :=
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    let P := fun k r0 r1 r2 r3 => (anchoredQuarticPacket fam k (0, 0) o r0 r1 r2 r3).coeff uu
    have hp := heq_perm P
    change c4.coeff rr * (wJ * (P hbar (rr 0) (rr 1) (rr 2) (rr 3) + P hbar (rr 2) (rr 3) (rr 0) (rr 1)) +
        wW * (P hbar (rr 0) (rr 2) (rr 1) (rr 3) + P hbar (rr 1) (rr 3) (rr 0) (rr 2) +
              P hbar (rr 0) (rr 3) (rr 1) (rr 2) + P hbar (rr 1) (rr 2) (rr 0) (rr 3))) -
      c4.coeff rr * (wJ * (P h (rr 0) (rr 1) (rr 2) (rr 3) + P h (rr 2) (rr 3) (rr 0) (rr 1)) +
        wW * (P h (rr 0) (rr 2) (rr 1) (rr 3) + P h (rr 1) (rr 3) (rr 0) (rr 2) +
              P h (rr 0) (rr 3) (rr 1) (rr 2) + P h (rr 1) (rr 2) (rr 0) (rr 3))) =
      c4.coeff rr * (wJ * ((P hbar (rr (e0123 0)) (rr (e0123 1)) (rr (e0123 2)) (rr (e0123 3)) +
            -P h (rr (e0123 0)) (rr (e0123 1)) (rr (e0123 2)) (rr (e0123 3))) +
          (P hbar (rr (e2301 0)) (rr (e2301 1)) (rr (e2301 2)) (rr (e2301 3)) +
            -P h (rr (e2301 0)) (rr (e2301 1)) (rr (e2301 2)) (rr (e2301 3)))) +
        wW * ((P hbar (rr (e0213 0)) (rr (e0213 1)) (rr (e0213 2)) (rr (e0213 3)) +
            -P h (rr (e0213 0)) (rr (e0213 1)) (rr (e0213 2)) (rr (e0213 3))) +
          (P hbar (rr (e1302 0)) (rr (e1302 1)) (rr (e1302 2)) (rr (e1302 3)) +
            -P h (rr (e1302 0)) (rr (e1302 1)) (rr (e1302 2)) (rr (e1302 3))) +
          (P hbar (rr (e0312 0)) (rr (e0312 1)) (rr (e0312 2)) (rr (e0312 3)) +
            -P h (rr (e0312 0)) (rr (e0312 1)) (rr (e0312 2)) (rr (e0312 3))) +
          (P hbar (rr (e1203 0)) (rr (e1203 1)) (rr (e1203 2)) (rr (e1203 3)) +
            -P h (rr (e1203 0)) (rr (e1203 1)) (rr (e1203 2)) (rr (e1203 3)))))
    rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2]
    ring
  have hdom_all : Summable (fun uu : LatticeSite × LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) :=
    summable_sum fun o ho => hmarg o ho
  have hpt_all : ∀ uu : LatticeSite × LatticeSite,
      |(weightedL1Sub hw_nn (quarticToQuadContr M T hL fam hbar c4) (quarticToQuadContr M T hL fam h c4)).coeff uu| *
        quadPacketWeight (fam.m_op / 2) uu ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu := fun uu => by
    rw [hcoeff_eq uu]
    have h1 : |∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, c4.coeff rr * dpkt6 o rr uu| ≤
        ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, |c4.coeff rr * dpkt6 o rr uu| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => ?_)
      have hpos : 0 < quadPacketWeight (fam.m_op / 2) uu := quadPacketWeight_pos _ _
      have hsr : Summable (fun rr : Fin 4 → LatticeSite => ‖c4.coeff rr * dpkt6 o rr uu‖) :=
        (((hprod o ho).prod_symm.prod_factor uu).div_const (quadPacketWeight (fam.m_op / 2) uu)).congr fun rr => by
          simp only [Prod.swap_prod_mk]
          rw [Real.norm_eq_abs, mul_div_cancel_right₀ _ hpos.ne']
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsr
    refine (mul_le_mul_of_nonneg_right h1 (quadPacketWeight_pos _ _).le).trans_eq ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o _ => tsum_mul_right.symm
  have hcard : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := card_blockAnchorSites_pfc L
  unfold weightedL1Norm
  calc ∑' uu, |(weightedL1Sub hw_nn (quarticToQuadContr M T hL fam hbar c4) (quarticToQuadContr M T hL fam h c4)).coeff uu| *
        quadPacketWeight (fam.m_op / 2) uu
      ≤ ∑' uu, ∑ o ∈ blockAnchorSites L (0, 0),
          ∑' rr, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu :=
        (weightedL1Sub hw_nn _ _).summable.tsum_le_tsum hpt_all hdom_all
    _ = ∑ o ∈ blockAnchorSites L (0, 0),
          ∑' rr, ∑' uu, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu := by
        rw [Summable.tsum_finsetSum fun o ho => hmarg o ho]
        refine Finset.sum_congr rfl fun o ho =>
          Summable.tsum_comm' (hprod o ho) (fun rr => (hprod o ho).prod_factor rr)
            (fun uu => (hprod o ho).prod_symm.prod_factor uu)
    _ ≤ ∑ _o ∈ blockAnchorSites L (0, 0), ((2 * wJ + 4 * wW) * C1) * weightedL1Norm c4 := by
        refine Finset.sum_le_sum fun o ho => ?_
        have hs1 : Summable (fun rr => ∑' uu, |c4.coeff rr * dpkt6 o rr uu| * quadPacketWeight (fam.m_op / 2) uu) :=
          ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)).mp (hprod o ho)).2
        refine (hs1.tsum_le_tsum (fun rr => ?_) (c4.summable.mul_left ((2 * wJ + 4 * wW) * C1))).trans_eq ?_
        · simp_rw [abs_mul, mul_assoc, tsum_mul_left]
          have := mul_le_mul_of_nonneg_left (hrow o ho rr).2 (abs_nonneg (c4.coeff rr))
          linarith
        · rw [tsum_mul_left]; rfl
    _ = quarticContrHistConst M T fam * (L : ℝ) ^ (-(h : ℤ)) * weightedL1Norm c4 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        unfold quarticContrHistConst quarticContrBaseConst
        rw [← hw_comb]; dsimp only [C1]; ring

/-- Same-input `L^{-h}` history constant for `fullHigherSubstOp` at quarter rate `σ = fam.m_op / 4`. -/
public noncomputable def higherSubstHistConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  64 * (L : ℝ) ^ 2 * (1 + 16 / fam.m_op) ^ 2 * Real.exp (15 * fam.m_op / 8) * fam.C0 ^ 3 * fam.C_hist

private lemma substKerDiff_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (k : ℕ)
    {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) (a : LatticeSite) :
    Summable (fun u : LatticeSite =>
      |substKerDiff (fam.P k) o a u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
    (∑' u : LatticeSite,
      |substKerDiff (fam.P k) o a u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
      2 * fam.C0 * Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) := by
  have h1 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op (o.1 + a.1, o.2 + a.2)
    (fam.P k (o.1 + a.1, o.2 + a.2)) (fam_P_exp_tsum_pfc fam k _).1 (fam_P_exp_tsum_pfc fam k _).2
  have h2 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o
    (fam.P k o) (fam_P_exp_tsum_pfc fam k o).1 (fam_P_exp_tsum_pfc fam k o).2
  have hpt : ∀ u : LatticeSite,
      |substKerDiff (fam.P k) o a u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      |fam.P k (o.1 + a.1, o.2 + a.2) u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) +
      |fam.P k o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) := fun u => by
    unfold substKerDiff
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (Real.exp_pos _).le).trans_eq ?_; ring
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (h1.1.add h2.1)
  refine ⟨hs, (hs.tsum_le_tsum hpt (h1.1.add h2.1)).trans ?_⟩
  rw [h1.1.tsum_add h2.1]
  have hd1 : siteDistToCoarse L (o.1 + a.1, o.2 + a.2) (0, 0) ≤ 1 + latDist (0, 0) a / (L : ℝ) := by
    have htmp := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho (o.1 + a.1, o.2 + a.2)
    have hdeq : latDist o (o.1 + a.1, o.2 + a.2) = latDist (0, 0) a := by
      unfold latDist; simp only [sub_add_cancel_left, zero_sub]
    rwa [hdeq] at htmp
  have hd2 : siteDistToCoarse L o (0, 0) ≤ 1 + latDist (0, 0) a / (L : ℝ) := by
    have htmp := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hdeq : latDist o o = 0 := by simp [latDist]
    have hnn : 0 ≤ latDist (0, 0) a / (L : ℝ) := div_nonneg (by unfold latDist; positivity) (by positivity)
    rw [hdeq, zero_div, add_zero] at htmp; linarith
  have he1 : fam.C0 * Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L (o.1 + a.1, o.2 + a.2) (0, 0)) ≤
      fam.C0 * Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd1 (by linarith [fam.hm_op]))) fam.hC0
  have he2 : fam.C0 * Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L o (0, 0)) ≤
      fam.C0 * Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd2 (by linarith [fam.hm_op]))) fam.hC0
  linarith [h1.2, h2.2]

private lemma substKerDiff_hist_exp38_tsum_le_pfc {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    {o : LatticeSite} (ho : o ∈ blockAnchorSites L (0, 0)) (a : LatticeSite) :
    Summable (fun u : LatticeSite =>
      |substKerDiff (fam.P hbar) o a u - substKerDiff (fam.P h) o a u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ∧
    (∑' u : LatticeSite,
      |substKerDiff (fam.P hbar) o a u - substKerDiff (fam.P h) o a u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u)) ≤
      2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
        Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) := by
  have h1 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op (o.1 + a.1, o.2 + a.2)
    (fun u => fam.P hbar (o.1 + a.1, o.2 + a.2) u - fam.P h (o.1 + a.1, o.2 + a.2) u)
    (fam_P_hist_exp_tsum_pfc fam hh _).1 (fam_P_hist_exp_tsum_pfc fam hh _).2
  have h2 := weighted_origin_exp38_tsum_of_coarse_pfc fam.hm_op o
    (fun u => fam.P hbar o u - fam.P h o u)
    (fam_P_hist_exp_tsum_pfc fam hh o).1 (fam_P_hist_exp_tsum_pfc fam hh o).2
  have hpt : ∀ u : LatticeSite,
      |substKerDiff (fam.P hbar) o a u - substKerDiff (fam.P h) o a u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) ≤
      |fam.P hbar (o.1 + a.1, o.2 + a.2) u - fam.P h (o.1 + a.1, o.2 + a.2) u| *
        Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) +
      |fam.P hbar o u - fam.P h o u| * Real.exp ((3 * fam.m_op / 8) * latDist (0, 0) u) := fun u => by
    have htri : |substKerDiff (fam.P hbar) o a u - substKerDiff (fam.P h) o a u| ≤
        |fam.P hbar (o.1 + a.1, o.2 + a.2) u - fam.P h (o.1 + a.1, o.2 + a.2) u| +
        |fam.P hbar o u - fam.P h o u| := by
      unfold substKerDiff
      have heq : (fam.P hbar (o.1 + a.1, o.2 + a.2) u - fam.P hbar o u) -
          (fam.P h (o.1 + a.1, o.2 + a.2) u - fam.P h o u) =
          (fam.P hbar (o.1 + a.1, o.2 + a.2) u - fam.P h (o.1 + a.1, o.2 + a.2) u) -
          (fam.P hbar o u - fam.P h o u) := by ring
      rw [heq]; exact abs_sub _ _
    refine (mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le).trans_eq ?_; ring
  have hs := Summable.of_nonneg_of_le (fun _ => by positivity) hpt (h1.1.add h2.1)
  refine ⟨hs, (hs.tsum_le_tsum hpt (h1.1.add h2.1)).trans ?_⟩
  rw [h1.1.tsum_add h2.1]
  have hd1 : siteDistToCoarse L (o.1 + a.1, o.2 + a.2) (0, 0) ≤ 1 + latDist (0, 0) a / (L : ℝ) := by
    have htmp := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho (o.1 + a.1, o.2 + a.2)
    have hdeq : latDist o (o.1 + a.1, o.2 + a.2) = latDist (0, 0) a := by
      unfold latDist; simp only [sub_add_cancel_left, zero_sub]
    rwa [hdeq] at htmp
  have hd2 : siteDistToCoarse L o (0, 0) ≤ 1 + latDist (0, 0) a / (L : ℝ) := by
    have htmp := siteDistToCoarse_origin_le_of_anchor_pfc (by omega : 1 ≤ L) ho o
    have hdeq : latDist o o = 0 := by simp [latDist]
    have hnn : 0 ≤ latDist (0, 0) a / (L : ℝ) := div_nonneg (by unfold latDist; positivity) (by positivity)
    rw [hdeq, zero_div, add_zero] at htmp; linarith
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  have he1 : (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
        Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L (o.1 + a.1, o.2 + a.2) (0, 0)) ≤
      (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
        Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd1 (by linarith [fam.hm_op]))) hCh_nn
  have he2 : (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
        Real.exp ((3 * fam.m_op / 8) * siteDistToCoarse L o (0, 0)) ≤
      (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
        Real.exp ((3 * fam.m_op / 8) * (1 + latDist (0, 0) a / (L : ℝ))) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd2 (by linarith [fam.hm_op]))) hCh_nn
  linarith [h1.2, h2.2]

/-- Same-input `L^{-h}` history-difference bound for `fullHigherSubstOp` at quarter rate
`σ = fam.m_op / 4` (with `L^2` factor confined to the finite history constant). -/
public theorem fullHigherSubstOp_hist_diff_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) {h hbar : ℕ} (hh : h ≤ hbar)
    (c : FullPathCoeffSpace 4 (fam.m_op / 4))
    (hcoeff_hb : ∀ u, (fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c)).coeff u =
      fullHigherSubstCoeff L 4 (fam.P hbar) (0, 0) (fun _ => c) u)
    (hcoeff_h : ∀ u, (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u =
      fullHigherSubstCoeff L 4 (fam.P h) (0, 0) (fun _ => c) u) :
    weightedL1Norm (fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c) -
      fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)) ≤
      higherSubstHistConst fam * (L : ℝ) ^ (-(h : ℤ)) * weightedL1Norm c := by
  have hLr : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hC0_nn : 0 ≤ fam.C0 := fam.hC0
  have hCh_nn : 0 ≤ fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) := mul_nonneg fam.hC_hist (by positivity)
  let θ : ℝ := 3 * fam.m_op / 8
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith [fam.hm_op]
  let P_pref : ℝ := (1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8)
  have hP_pref_nn : 0 ≤ P_pref := by dsimp only [P_pref]; positivity
  have hexp_r : ∀ r : Fin 4 → LatticeSite,
      Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ))) *
      Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ))) *
      Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ))) *
      Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ))) ≤
        Real.exp (3 * fam.m_op / 2) * pathWeight (fam.m_op / 4) (pathParam r) := fun r => by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    have hS : latDist (0, 0) (r 0) + latDist (0, 0) (r 1) + latDist (0, 0) (r 2) + latDist (0, 0) (r 3) ≤ pathParam r := by
      unfold pathParam latDist; simp only [zero_sub, abs_neg]; rw [Fin.sum_univ_four]; linarith
    have hp_nn : 0 ≤ pathParam r := by linarith [pathParam_ge_one r]
    have hdiv : (latDist (0, 0) (r 0) + latDist (0, 0) (r 1) + latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ) ≤
        pathParam r / 6 :=
      (div_le_div_of_nonneg_right hS hLr_pos.le).trans (div_le_div_of_nonneg_left hp_nn (by norm_num) hLr)
    have h1 : Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)) +
        θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)) +
        θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)) +
        θ * (1 + latDist (0, 0) (r 3) / (L : ℝ))) ≤
        Real.exp (3 * fam.m_op / 2) * Real.exp ((fam.m_op / 4) * pathParam r) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hadd : latDist (0, 0) (r 0) / (L : ℝ) + latDist (0, 0) (r 1) / (L : ℝ) +
          latDist (0, 0) (r 2) / (L : ℝ) + latDist (0, 0) (r 3) / (L : ℝ) =
          (latDist (0, 0) (r 0) + latDist (0, 0) (r 1) + latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ) := by ring
      have hLhs : θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)) + θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)) +
          θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)) + θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)) =
          3 * fam.m_op / 2 + θ * ((latDist (0, 0) (r 0) + latDist (0, 0) (r 1) +
            latDist (0, 0) (r 2) + latDist (0, 0) (r 3)) / (L : ℝ)) := by dsimp only [θ]; ring
      rw [hLhs]; dsimp only [θ]; nlinarith [fam.hm_op]
    have hpw : Real.exp ((fam.m_op / 4) * pathParam r) ≤ pathWeight (fam.m_op / 4) (pathParam r) := by
      unfold pathWeight; exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hpw (Real.exp_pos _).le)
  -- Undifferenced weighted summability for any `k` (to justify subtracting the two `tsum`s over `r`).
  have hK_summ : ∀ (k : ℕ) (o : LatticeSite), o ∈ blockAnchorSites L (0, 0) →
      ∀ (u : Fin 4 → LatticeSite),
      Summable (fun r : Fin 4 → LatticeSite => c.coeff r * higherSubstKernel 4 (fam.P k) (0, 0) o r u) := by
    intro k o ho u
    have hK_row : ∀ r : Fin 4 → LatticeSite,
        |higherSubstKernel 4 (fam.P k) (0, 0) o r u| * pathWeight (fam.m_op / 4) (pathParam u) ≤
        P_pref * (16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2)) * pathWeight (fam.m_op / 4) (pathParam r) := fun r => by
      have ha := fun i : Fin 4 => substKerDiff_exp38_tsum_le_pfc hL fam k ho (r i)
      obtain ⟨hs4, heq4⟩ := tsum_fin4_prod_pfc
        ((ha 0).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
        ((ha 1).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
        ((ha 2).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
        ((ha 3).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      have hle_u : |higherSubstKernel 4 (fam.P k) (0, 0) o r u| * pathWeight (fam.m_op / 4) (pathParam u) ≤
          P_pref * (|(substKerDiff (fam.P k) o (r 0) (u 0) * Real.exp (θ * latDist (0, 0) (u 0))) *
                     (substKerDiff (fam.P k) o (r 1) (u 1) * Real.exp (θ * latDist (0, 0) (u 1))) *
                     (substKerDiff (fam.P k) o (r 2) (u 2) * Real.exp (θ * latDist (0, 0) (u 2))) *
                     (substKerDiff (fam.P k) o (r 3) (u 3) * Real.exp (θ * latDist (0, 0) (u 3)))|) := by
        have hpw := pathWeight_quarter_le_pfc fam.hm_op u
        have hker : |higherSubstKernel 4 (fam.P k) (0, 0) o r u| =
            |substKerDiff (fam.P k) o (r 0) (u 0)| * |substKerDiff (fam.P k) o (r 1) (u 1)| *
            |substKerDiff (fam.P k) o (r 2) (u 2)| * |substKerDiff (fam.P k) o (r 3) (u 3)| := by
          unfold higherSubstKernel; rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]; simp only [zero_add]
        refine (mul_le_mul_of_nonneg_left hpw (abs_nonneg _)).trans_eq ?_
        rw [hker, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        dsimp only [P_pref, θ]; rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
      have hterm_le_sum : |(substKerDiff (fam.P k) o (r 0) (u 0) * Real.exp (θ * latDist (0, 0) (u 0))) *
          (substKerDiff (fam.P k) o (r 1) (u 1) * Real.exp (θ * latDist (0, 0) (u 1))) *
          (substKerDiff (fam.P k) o (r 2) (u 2) * Real.exp (θ * latDist (0, 0) (u 2))) *
          (substKerDiff (fam.P k) o (r 3) (u 3) * Real.exp (θ * latDist (0, 0) (u 3)))| ≤
          (∑' x, |substKerDiff (fam.P k) o (r 0) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 1) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 2) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 3) x| * Real.exp (θ * latDist (0, 0) x)) := by
        have hle1 := hs4.le_tsum u (fun _ _ => abs_nonneg _)
        rw [heq4] at hle1
        have hnn_f : ∀ (i : Fin 4) (x : LatticeSite),
            0 ≤ |substKerDiff (fam.P k) o (r i) x| * Real.exp (θ * latDist (0, 0) x) := fun _ _ => by positivity
        have heq_f : ∀ i : Fin 4,
            (∑' x : LatticeSite, |(|substKerDiff (fam.P k) o (r i) x| * Real.exp (θ * latDist (0, 0) x))|) =
            ∑' x : LatticeSite, |substKerDiff (fam.P k) o (r i) x| * Real.exp (θ * latDist (0, 0) x) := fun i =>
          tsum_congr fun x => abs_of_nonneg (hnn_f i x)
        have hrew4 : |(substKerDiff (fam.P k) o (r 0) (u 0) * Real.exp (θ * latDist (0, 0) (u 0))) *
            (substKerDiff (fam.P k) o (r 1) (u 1) * Real.exp (θ * latDist (0, 0) (u 1))) *
            (substKerDiff (fam.P k) o (r 2) (u 2) * Real.exp (θ * latDist (0, 0) (u 2))) *
            (substKerDiff (fam.P k) o (r 3) (u 3) * Real.exp (θ * latDist (0, 0) (u 3)))| =
            (|substKerDiff (fam.P k) o (r 0) (u 0)| * Real.exp (θ * latDist (0, 0) (u 0))) *
            (|substKerDiff (fam.P k) o (r 1) (u 1)| * Real.exp (θ * latDist (0, 0) (u 1))) *
            (|substKerDiff (fam.P k) o (r 2) (u 2)| * Real.exp (θ * latDist (0, 0) (u 2))) *
            (|substKerDiff (fam.P k) o (r 3) (u 3)| * Real.exp (θ * latDist (0, 0) (u 3))) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
        rw [hrew4]
        change |(|substKerDiff (fam.P k) o (r 0) (u 0)| * Real.exp (θ * latDist (0, 0) (u 0))) *
            (|substKerDiff (fam.P k) o (r 1) (u 1)| * Real.exp (θ * latDist (0, 0) (u 1))) *
            (|substKerDiff (fam.P k) o (r 2) (u 2)| * Real.exp (θ * latDist (0, 0) (u 2))) *
            (|substKerDiff (fam.P k) o (r 3) (u 3)| * Real.exp (θ * latDist (0, 0) (u 3)))| ≤
          (∑' x, |(|substKerDiff (fam.P k) o (r 0) x| * Real.exp (θ * latDist (0, 0) x))|) *
          (∑' x, |(|substKerDiff (fam.P k) o (r 1) x| * Real.exp (θ * latDist (0, 0) x))|) *
          (∑' x, |(|substKerDiff (fam.P k) o (r 2) x| * Real.exp (θ * latDist (0, 0) x))|) *
          (∑' x, |(|substKerDiff (fam.P k) o (r 3) x| * Real.exp (θ * latDist (0, 0) x))|) at hle1
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hnn_f 0 _) (hnn_f 1 _)) (hnn_f 2 _)) (hnn_f 3 _)),
          heq_f 0, heq_f 1, heq_f 2, heq_f 3] at hle1
        exact hle1
      have hprod_le : (∑' x, |substKerDiff (fam.P k) o (r 0) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 1) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 2) x| * Real.exp (θ * latDist (0, 0) x)) *
          (∑' x, |substKerDiff (fam.P k) o (r 3) x| * Real.exp (θ * latDist (0, 0) x)) ≤
          16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) * pathWeight (fam.m_op / 4) (pathParam r) := by
        have hm01 := mul_le_mul (ha 0).2 (ha 1).2 (tsum_nonneg fun _ => by positivity) (by positivity)
        have hm012 := mul_le_mul hm01 (ha 2).2 (tsum_nonneg fun _ => by positivity) (by positivity)
        have hm0123 := mul_le_mul hm012 (ha 3).2 (tsum_nonneg fun _ => by positivity) (by positivity)
        refine hm0123.trans ?_
        have hr := mul_le_mul_of_nonneg_left (hexp_r r) (show 0 ≤ 16 * fam.C0 ^ 4 by positivity)
        linarith [
          show (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)))) *
              (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)))) *
              (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)))) *
              (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) =
            16 * fam.C0 ^ 4 * (Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ))) *
              Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ))) *
              Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ))) *
              Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) by ring]
      calc |higherSubstKernel 4 (fam.P k) (0, 0) o r u| * pathWeight (fam.m_op / 4) (pathParam u)
          ≤ P_pref * _ := hle_u
        _ ≤ P_pref * (16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2) * pathWeight (fam.m_op / 4) (pathParam r)) :=
          mul_le_mul_of_nonneg_left (hterm_le_sum.trans hprod_le) hP_pref_nn
        _ = _ := by ring
    have hpos : 0 < pathWeight (fam.m_op / 4) (pathParam u) := pathWeight_pathParam_pos _ u
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => ?_)
      ((c.summable.mul_left (P_pref * (16 * fam.C0 ^ 4 * Real.exp (3 * fam.m_op / 2)))).div_const
        (pathWeight (fam.m_op / 4) (pathParam u))))
    rw [abs_mul, le_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left (hK_row r) (abs_nonneg (c.coeff r))
    linarith
  -- Differenced kernel row sum bound over `u`.
  let dK : LatticeSite → (Fin 4 → LatticeSite) → (Fin 4 → LatticeSite) → ℝ := fun o r u =>
    higherSubstKernel 4 (fam.P hbar) (0, 0) o r u - higherSubstKernel 4 (fam.P h) (0, 0) o r u
  let C_row : ℝ := 64 * P_pref * Real.exp (3 * fam.m_op / 2) * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ)))
  have hC_row_nn : 0 ≤ C_row := by dsimp only [C_row]; positivity
  have hdK_row : ∀ o ∈ blockAnchorSites L (0, 0), ∀ r : Fin 4 → LatticeSite,
      Summable (fun u : Fin 4 → LatticeSite => |dK o r u| * pathWeight (fam.m_op / 4) (pathParam u)) ∧
      (∑' u : Fin 4 → LatticeSite, |dK o r u| * pathWeight (fam.m_op / 4) (pathParam u)) ≤
        C_row * pathWeight (fam.m_op / 4) (pathParam r) := fun o ho r => by
    let a : Fin 4 → LatticeSite → ℝ := fun i x => substKerDiff (fam.P hbar) o (r i) x
    let b : Fin 4 → LatticeSite → ℝ := fun i x => substKerDiff (fam.P h) o (r i) x
    let aw : Fin 4 → LatticeSite → ℝ := fun i x => |a i x| * Real.exp (θ * latDist (0, 0) x)
    let bw : Fin 4 → LatticeSite → ℝ := fun i x => |b i x| * Real.exp (θ * latDist (0, 0) x)
    let dw : Fin 4 → LatticeSite → ℝ := fun i x => |a i x - b i x| * Real.exp (θ * latDist (0, 0) x)
    have ha_s := fun i : Fin 4 => substKerDiff_exp38_tsum_le_pfc hL fam hbar ho (r i)
    have hb_s := fun i : Fin 4 => substKerDiff_exp38_tsum_le_pfc hL fam h ho (r i)
    have hd_s := fun i : Fin 4 => substKerDiff_hist_exp38_tsum_le_pfc hL fam hh ho (r i)
    obtain ⟨hs0, heq0⟩ := tsum_fin4_prod_pfc
      ((hd_s 0).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 1).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 2).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 3).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
    obtain ⟨hs1, heq1⟩ := tsum_fin4_prod_pfc
      ((hb_s 0).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hd_s 1).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 2).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 3).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
    obtain ⟨hs2, heq2⟩ := tsum_fin4_prod_pfc
      ((hb_s 0).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hb_s 1).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hd_s 2).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((ha_s 3).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
    obtain ⟨hs3, heq3⟩ := tsum_fin4_prod_pfc
      ((hb_s 0).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hb_s 1).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hb_s 2).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
      ((hd_s 3).1.congr fun x => (abs_of_nonneg (by positivity)).symm)
    have hdom_s : Summable (fun u : Fin 4 → LatticeSite =>
        P_pref * (|dw 0 (u 0) * aw 1 (u 1) * aw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * dw 1 (u 1) * aw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * bw 1 (u 1) * dw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * bw 1 (u 1) * bw 2 (u 2) * dw 3 (u 3)|)) :=
      (((hs0.add hs1).add hs2).add hs3).mul_left P_pref
    have hpt : ∀ u : Fin 4 → LatticeSite,
        |dK o r u| * pathWeight (fam.m_op / 4) (pathParam u) ≤
        P_pref * (|dw 0 (u 0) * aw 1 (u 1) * aw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * dw 1 (u 1) * aw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * bw 1 (u 1) * dw 2 (u 2) * aw 3 (u 3)| +
                  |bw 0 (u 0) * bw 1 (u 1) * bw 2 (u 2) * dw 3 (u 3)|) := fun u => by
      have htel : dK o r u =
          (a 0 (u 0) - b 0 (u 0)) * a 1 (u 1) * a 2 (u 2) * a 3 (u 3) +
          b 0 (u 0) * (a 1 (u 1) - b 1 (u 1)) * a 2 (u 2) * a 3 (u 3) +
          b 0 (u 0) * b 1 (u 1) * (a 2 (u 2) - b 2 (u 2)) * a 3 (u 3) +
          b 0 (u 0) * b 1 (u 1) * b 2 (u 2) * (a 3 (u 3) - b 3 (u 3)) := by
        dsimp only [dK, a, b]; unfold higherSubstKernel
        rw [Fin.prod_univ_four, Fin.prod_univ_four]; simp only [zero_add]; ring
      have htri : |dK o r u| ≤
          |a 0 (u 0) - b 0 (u 0)| * |a 1 (u 1)| * |a 2 (u 2)| * |a 3 (u 3)| +
          |b 0 (u 0)| * |a 1 (u 1) - b 1 (u 1)| * |a 2 (u 2)| * |a 3 (u 3)| +
          |b 0 (u 0)| * |b 1 (u 1)| * |a 2 (u 2) - b 2 (u 2)| * |a 3 (u 3)| +
          |b 0 (u 0)| * |b 1 (u 1)| * |b 2 (u 2)| * |a 3 (u 3) - b 3 (u 3)| := by
        rw [htel]
        have t1 := abs_add_le ((a 0 (u 0) - b 0 (u 0)) * a 1 (u 1) * a 2 (u 2) * a 3 (u 3) +
          b 0 (u 0) * (a 1 (u 1) - b 1 (u 1)) * a 2 (u 2) * a 3 (u 3) +
          b 0 (u 0) * b 1 (u 1) * (a 2 (u 2) - b 2 (u 2)) * a 3 (u 3))
          (b 0 (u 0) * b 1 (u 1) * b 2 (u 2) * (a 3 (u 3) - b 3 (u 3)))
        have t2 := abs_add_le ((a 0 (u 0) - b 0 (u 0)) * a 1 (u 1) * a 2 (u 2) * a 3 (u 3) +
          b 0 (u 0) * (a 1 (u 1) - b 1 (u 1)) * a 2 (u 2) * a 3 (u 3))
          (b 0 (u 0) * b 1 (u 1) * (a 2 (u 2) - b 2 (u 2)) * a 3 (u 3))
        have t3 := abs_add_le ((a 0 (u 0) - b 0 (u 0)) * a 1 (u 1) * a 2 (u 2) * a 3 (u 3))
          (b 0 (u 0) * (a 1 (u 1) - b 1 (u 1)) * a 2 (u 2) * a 3 (u 3))
        simp only [abs_mul] at t1 t2 t3; linarith
      have hpw := pathWeight_quarter_le_pfc fam.hm_op u
      refine (mul_le_mul htri hpw (pathWeight_pathParam_pos _ u).le (by positivity)).trans_eq ?_
      have hnn : ∀ x y z w : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w → |x * y * z * w| = x * y * z * w :=
        fun _ _ _ _ hx hy hz hw => abs_of_nonneg (by positivity)
      rw [hnn (dw 0 (u 0)) (aw 1 (u 1)) (aw 2 (u 2)) (aw 3 (u 3)) (by dsimp only [dw]; positivity)
            (by dsimp only [aw]; positivity) (by dsimp only [aw]; positivity) (by dsimp only [aw]; positivity),
          hnn (bw 0 (u 0)) (dw 1 (u 1)) (aw 2 (u 2)) (aw 3 (u 3)) (by dsimp only [bw]; positivity)
            (by dsimp only [dw]; positivity) (by dsimp only [aw]; positivity) (by dsimp only [aw]; positivity),
          hnn (bw 0 (u 0)) (bw 1 (u 1)) (dw 2 (u 2)) (aw 3 (u 3)) (by dsimp only [bw]; positivity)
            (by dsimp only [bw]; positivity) (by dsimp only [dw]; positivity) (by dsimp only [aw]; positivity),
          hnn (bw 0 (u 0)) (bw 1 (u 1)) (bw 2 (u 2)) (dw 3 (u 3)) (by dsimp only [bw]; positivity)
            (by dsimp only [bw]; positivity) (by dsimp only [bw]; positivity) (by dsimp only [dw]; positivity)]
      dsimp only [P_pref, aw, bw, dw, θ]
      rw [mul_add, mul_add, Real.exp_add, Real.exp_add]; ring
    have hs := Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ _).le) hpt hdom_s
    refine ⟨hs, (hs.tsum_le_tsum hpt hdom_s).trans ?_⟩
    rw [tsum_mul_left, ((hs0.add hs1).add hs2).tsum_add hs3, (hs0.add hs1).tsum_add hs2, hs0.tsum_add hs1,
      heq0, heq1, heq2, heq3]
    have habs_id : ∀ (f : LatticeSite → ℝ), (∀ x, 0 ≤ f x) → (∑' x, |f x|) = ∑' x, f x := fun f hf =>
      tsum_congr fun x => abs_of_nonneg (hf x)
    have h4 : ∀ (g0 g1 g2 g3 : LatticeSite → ℝ) (M0 M1 M2 M3 : ℝ),
        (∀ x, 0 ≤ g0 x) → (∀ x, 0 ≤ g1 x) → (∀ x, 0 ≤ g2 x) → (∀ x, 0 ≤ g3 x) →
        0 ≤ M0 → 0 ≤ M1 → 0 ≤ M2 → 0 ≤ M3 →
        (∑' x, g0 x) ≤ M0 → (∑' x, g1 x) ≤ M1 → (∑' x, g2 x) ≤ M2 → (∑' x, g3 x) ≤ M3 →
        (∑' x, |g0 x|) * (∑' x, |g1 x|) * (∑' x, |g2 x|) * (∑' x, |g3 x|) ≤ M0 * M1 * M2 * M3 :=
      fun g0 g1 g2 g3 M0 M1 M2 M3 h0 h1 h2 h3 m0 m1 m2 m3 l0 l1 l2 l3 => by
        rw [habs_id g0 h0, habs_id g1 h1, habs_id g2 h2, habs_id g3 h3]
        have p01 := mul_le_mul l0 l1 (tsum_nonneg h1) m0
        have p012 := mul_le_mul p01 l2 (tsum_nonneg h2) (mul_nonneg m0 m1)
        exact mul_le_mul p012 l3 (tsum_nonneg h3) (mul_nonneg (mul_nonneg m0 m1) m2)
    have b0 := h4 (dw 0) (aw 1) (aw 2) (aw 3) _ _ _ _
      (fun _ => by dsimp only [dw]; positivity) (fun _ => by dsimp only [aw]; positivity)
      (fun _ => by dsimp only [aw]; positivity) (fun _ => by dsimp only [aw]; positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hd_s 0).2 (ha_s 1).2 (ha_s 2).2 (ha_s 3).2
    have b1 := h4 (bw 0) (dw 1) (aw 2) (aw 3) _ _ _ _
      (fun _ => by dsimp only [bw]; positivity) (fun _ => by dsimp only [dw]; positivity)
      (fun _ => by dsimp only [aw]; positivity) (fun _ => by dsimp only [aw]; positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hb_s 0).2 (hd_s 1).2 (ha_s 2).2 (ha_s 3).2
    have b2 := h4 (bw 0) (bw 1) (dw 2) (aw 3) _ _ _ _
      (fun _ => by dsimp only [bw]; positivity) (fun _ => by dsimp only [bw]; positivity)
      (fun _ => by dsimp only [dw]; positivity) (fun _ => by dsimp only [aw]; positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hb_s 0).2 (hb_s 1).2 (hd_s 2).2 (ha_s 3).2
    have b3 := h4 (bw 0) (bw 1) (bw 2) (dw 3) _ _ _ _
      (fun _ => by dsimp only [bw]; positivity) (fun _ => by dsimp only [bw]; positivity)
      (fun _ => by dsimp only [bw]; positivity) (fun _ => by dsimp only [dw]; positivity)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (hb_s 0).2 (hb_s 1).2 (hb_s 2).2 (hd_s 3).2
    have hE := mul_le_mul_of_nonneg_left (hexp_r r) (show 0 ≤ 64 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) by positivity)
    have hsum_bd : (∑' x, |dw 0 x|) * (∑' x, |aw 1 x|) * (∑' x, |aw 2 x|) * (∑' x, |aw 3 x|) +
        (∑' x, |bw 0 x|) * (∑' x, |dw 1 x|) * (∑' x, |aw 2 x|) * (∑' x, |aw 3 x|) +
        (∑' x, |bw 0 x|) * (∑' x, |bw 1 x|) * (∑' x, |dw 2 x|) * (∑' x, |aw 3 x|) +
        (∑' x, |bw 0 x|) * (∑' x, |bw 1 x|) * (∑' x, |bw 2 x|) * (∑' x, |dw 3 x|) ≤
        64 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (3 * fam.m_op / 2) *
          pathWeight (fam.m_op / 4) (pathParam r) := by
      have hring :
          (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) +
          (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)))) *
            (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) +
          (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)))) *
            (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) +
          (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ)))) *
            (2 * fam.C0 * Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ)))) *
            (2 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) =
          64 * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) *
            (Real.exp (θ * (1 + latDist (0, 0) (r 0) / (L : ℝ))) *
             Real.exp (θ * (1 + latDist (0, 0) (r 1) / (L : ℝ))) *
             Real.exp (θ * (1 + latDist (0, 0) (r 2) / (L : ℝ))) *
             Real.exp (θ * (1 + latDist (0, 0) (r 3) / (L : ℝ)))) := by ring
      linarith
    exact (mul_le_mul_of_nonneg_left hsum_bd hP_pref_nn).trans_eq (by dsimp only [C_row]; ring)
  have hprod : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (Fin 4 → LatticeSite) =>
        |c.coeff p.1 * dK o p.1 p.2| * pathWeight (fam.m_op / 4) (pathParam p.2)) := fun o ho => by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ _).le)).mpr ⟨fun r => ?_, ?_⟩
    · simp_rw [abs_mul, mul_assoc]; exact (hdK_row o ho r).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ _).le)
        (fun r => ?_) (c.summable.mul_left C_row)
      simp_rw [abs_mul, mul_assoc, tsum_mul_left]
      have := mul_le_mul_of_nonneg_left (hdK_row o ho r).2 (abs_nonneg (c.coeff r))
      linarith
  have hmarg : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun u : Fin 4 → LatticeSite =>
        ∑' r : Fin 4 → LatticeSite, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u)) := fun o ho =>
    ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ _).le)).mp (hprod o ho).prod_symm).2
  have hdom_all : Summable (fun u : Fin 4 → LatticeSite =>
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' r : Fin 4 → LatticeSite, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u)) :=
    summable_sum fun o ho => hmarg o ho
  have hpt_all : ∀ u : Fin 4 → LatticeSite,
      |(fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c) -
        fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u| *
        pathWeight (fam.m_op / 4) (pathParam u) ≤
      ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' r : Fin 4 → LatticeSite, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u) := fun u => by
    have hcoeff : (fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c) -
        fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u =
        ∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite, c.coeff r * dK o r u := by
      change (fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c)).coeff u +
        -((fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u) = _
      rw [hcoeff_hb u, hcoeff_h u, ← sub_eq_add_neg]
      unfold fullHigherSubstCoeff
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun o ho => ?_
      rw [← (hK_summ hbar o ho u).tsum_sub (hK_summ h o ho u)]
      refine tsum_congr fun r => by dsimp only [dK]; ring
    rw [hcoeff]
    have h1 : |∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite, c.coeff r * dK o r u| ≤
        ∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite, |c.coeff r * dK o r u| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => ?_)
      have hpos : 0 < pathWeight (fam.m_op / 4) (pathParam u) := pathWeight_pathParam_pos _ u
      have hsr : Summable (fun r : Fin 4 → LatticeSite => ‖c.coeff r * dK o r u‖) :=
        (((hprod o ho).prod_symm.prod_factor u).div_const (pathWeight (fam.m_op / 4) (pathParam u))).congr fun r => by
          simp only [Prod.swap_prod_mk]
          rw [Real.norm_eq_abs, mul_div_cancel_right₀ _ hpos.ne']
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsr
    refine (mul_le_mul_of_nonneg_right h1 (pathWeight_pathParam_pos _ _).le).trans_eq ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun o _ => tsum_mul_right.symm
  have hcard : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := card_blockAnchorSites_pfc L
  have hE15 : Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 2) = Real.exp (15 * fam.m_op / 8) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold weightedL1Norm
  calc ∑' u, |(fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c) -
        fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).coeff u| * pathWeight (fam.m_op / 4) (pathParam u)
      ≤ ∑' u, ∑ o ∈ blockAnchorSites L (0, 0),
          ∑' r, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u) :=
        (fullHigherSubstOp L 4 (fam.P hbar) (0, 0) (fun _ => c) -
          fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c)).summable.tsum_le_tsum hpt_all hdom_all
    _ = ∑ o ∈ blockAnchorSites L (0, 0),
          ∑' r, ∑' u, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u) := by
        rw [Summable.tsum_finsetSum fun o ho => hmarg o ho]
        refine Finset.sum_congr rfl fun o ho =>
          Summable.tsum_comm' (hprod o ho) (fun r => (hprod o ho).prod_factor r)
            (fun u => (hprod o ho).prod_symm.prod_factor u)
    _ ≤ ∑ _o ∈ blockAnchorSites L (0, 0), C_row * weightedL1Norm c := by
        refine Finset.sum_le_sum fun o ho => ?_
        have hs1 : Summable (fun r => ∑' u, |c.coeff r * dK o r u| * pathWeight (fam.m_op / 4) (pathParam u)) :=
          ((summable_prod_of_nonneg (fun p => mul_nonneg (abs_nonneg _) (pathWeight_pathParam_pos _ _).le)).mp (hprod o ho)).2
        refine (hs1.tsum_le_tsum (fun r => ?_) (c.summable.mul_left C_row)).trans_eq ?_
        · simp_rw [abs_mul, mul_assoc, tsum_mul_left]
          have := mul_le_mul_of_nonneg_left (hdK_row o ho r).2 (abs_nonneg (c.coeff r))
          linarith
        · rw [tsum_mul_left]; rfl
    _ = higherSubstHistConst fam * (L : ℝ) ^ (-(h : ℤ)) * weightedL1Norm c := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        unfold higherSubstHistConst
        dsimp only [C_row, P_pref]
        calc (L : ℝ) ^ 2 * (64 * ((1 + 16 / fam.m_op) ^ 2 * Real.exp (3 * fam.m_op / 8)) *
              Real.exp (3 * fam.m_op / 2) * fam.C0 ^ 3 * (fam.C_hist * (L : ℝ) ^ (-(h : ℤ))) * weightedL1Norm c)
            = 64 * (L : ℝ) ^ 2 * (1 + 16 / fam.m_op) ^ 2 *
              (Real.exp (3 * fam.m_op / 8) * Real.exp (3 * fam.m_op / 2)) *
              fam.C0 ^ 3 * fam.C_hist * (L : ℝ) ^ (-(h : ℤ)) * weightedL1Norm c := by ring
          _ = _ := by rw [hE15]

/-- Explicit `2^{-h}` history convergence constant for the canonical quartic orbit `V4_bulk`. -/
public noncomputable def V4BulkHistConst {L : ℕ}
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) : ℝ :=
  2 * S4FreshNormConst fam +
    3 * (S4FreshHistConst fam + 2 * S4FreshNormConst fam * higherSubstHistConst fam)

/-- **Exact `2^{-h}` History Convergence for `V4_bulk`:**
under `1/2`-contraction of `fullHigherSubstOp` at `σ = fam.m_op / 4`, for all `h ≤ hbar`:
`weightedL1Norm (V4_bulk hbar - V4_bulk h) ≤ V4BulkHistConst fam * (1 / 2)^h`. -/
public theorem V4_bulk_hist_diff_le {L : ℕ} (hL : 6 ≤ L)
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hcontr4 : ∀ (h : ℕ) (O : LatticeSite)
      (c₁ c₂ : LatticeSite → FullPathCoeffSpace 4 (fam.m_op / 4)) (A_norm : ℝ),
      0 ≤ A_norm →
      (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₁ u) ∧
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₂ u) ∧
      weightedL1Norm (fullHigherSubstOp L 4 (fam.P h) O c₁ -
        fullHigherSubstOp L 4 (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm)
    {h hbar : ℕ} (hh : h ≤ hbar) :
    weightedL1Norm (V4_bulk hL fam hbar - V4_bulk hL fam h) ≤
      V4BulkHistConst fam * (1 / 2 : ℝ) ^ h := by
  let hw_nn : ∀ r : Fin 4 → LatticeSite, 0 ≤ pathWeight (fam.m_op / 4) (pathParam r) :=
    fun r => (pathWeight_pathParam_pos _ r).le
  let M : ℝ := S4FreshNormConst fam
  let F : ℝ := S4FreshHistConst fam
  let D : ℝ := higherSubstHistConst fam
  let B : ℝ := F + 2 * M * D
  have hM_nn : 0 ≤ M := (weightedL1Norm_nonneg hw_nn (S4_fresh hL fam 0)).trans (S4_fresh_norm_le hL fam 0)
  have hF_nn : 0 ≤ F := by
    have h0 := S4_fresh_hist_diff_le hL fam (le_refl 0)
    have hnn := weightedL1Norm_nonneg hw_nn (S4_fresh hL fam 0 - S4_fresh hL fam 0)
    simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h0; exact hnn.trans h0
  have hD_nn : 0 ≤ D := by
    have := fam.hC0; have := fam.hC_hist; dsimp only [D]; unfold higherSubstHistConst; positivity
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hLr : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by linarith
  -- Strong 1-step induction: `∀ h j, h ≤ j → ‖V4_bulk j - V4_bulk h‖ + 3 B L^{-h} ≤ (2 M + 3 B) (1/2)^h`.
  have hind : ∀ h j : ℕ, h ≤ j →
      weightedL1Norm (V4_bulk hL fam j - V4_bulk hL fam h) + 3 * B * (L : ℝ) ^ (-(h : ℤ)) ≤
        (2 * M + 3 * B) * (1 / 2 : ℝ) ^ h := by
    intro h
    induction h with
    | zero =>
      intro j _
      have hsub0 : V4_bulk hL fam j - V4_bulk hL fam 0 = V4_bulk hL fam j :=
        weightedL1_ext_pfc fun r => by change (V4_bulk hL fam j).coeff r + -(0 : ℝ) = _; ring
      rw [hsub0]
      simp only [Nat.cast_zero, neg_zero, zpow_zero, mul_one, pow_zero]
      linarith [V4_bulk_norm_le hL fam hcontr4 j]
    | succ k ih =>
      intro j hj
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le hj
      have hj_eq : k + 1 + j' = (k + j') + 1 := by omega
      rw [hj_eq]
      let T : ℕ → FullPathCoeffSpace 4 (fam.m_op / 4) → FullPathCoeffSpace 4 (fam.m_op / 4) :=
        fun m c => fullHigherSubstOp L 4 (fam.P m) (0, 0) (fun _ => c)
      let Vk := V4_bulk hL fam k
      let Vj := V4_bulk hL fam (k + j')
      have hsplit : V4_bulk hL fam ((k + j') + 1) - V4_bulk hL fam (k + 1) =
          weightedL1Add hw_nn (weightedL1Add hw_nn (T (k + j') Vj - T (k + j') Vk)
            (T (k + j') Vk - T k Vk))
            (S4_fresh hL fam (k + j') - S4_fresh hL fam k) :=
        weightedL1_ext_pfc fun r => by
          change ((T (k + j') Vj).coeff r + (S4_fresh hL fam (k + j')).coeff r) +
              -((T k Vk).coeff r + (S4_fresh hL fam k).coeff r) =
            (((T (k + j') Vj).coeff r + -(T (k + j') Vk).coeff r) +
              ((T (k + j') Vk).coeff r + -(T k Vk).coeff r)) +
            ((S4_fresh hL fam (k + j')).coeff r + -(S4_fresh hL fam k).coeff r)
          ring
      have hc_step := hcontr4 (k + j') (0, 0) (fun _ => Vj) (fun _ => Vk)
        (weightedL1Norm (Vj - Vk)) (weightedL1Norm_nonneg hw_nn _) (fun _ _ => le_rfl)
      have hc_k := hcontr4 k (0, 0) (fun _ => Vk) (fun _ => Vk) 0 le_rfl
        (fun _ _ => by
          have hz : Vk - Vk = weightedL1Zero := weightedL1_ext_pfc fun r => by change Vk.coeff r + -Vk.coeff r = 0; ring
          rw [hz]; simp [weightedL1Norm, weightedL1Zero])
      have hT_hist := fullHigherSubstOp_hist_diff_le hL fam (Nat.le_add_right k j') Vk hc_step.2.1 hc_k.1
      have hVk_bd : weightedL1Norm Vk ≤ 2 * M := V4_bulk_norm_le hL fam hcontr4 k
      have hT_hist_bd : weightedL1Norm (T (k + j') Vk - T k Vk) ≤ (2 * M * D) * (L : ℝ) ^ (-(k : ℤ)) := by
        have hm := mul_le_mul_of_nonneg_left hVk_bd (show 0 ≤ D * (L : ℝ) ^ (-(k : ℤ)) by positivity)
        linarith
      have hS_hist : weightedL1Norm (S4_fresh hL fam (k + j') - S4_fresh hL fam k) ≤ F * (L : ℝ) ^ (-(k : ℤ)) :=
        S4_fresh_hist_diff_le hL fam (Nat.le_add_right k j')
      have htri1 := weightedL1Norm_add_le hw_nn (weightedL1Add hw_nn (T (k + j') Vj - T (k + j') Vk)
        (T (k + j') Vk - T k Vk)) (S4_fresh hL fam (k + j') - S4_fresh hL fam k)
      have htri2 := weightedL1Norm_add_le hw_nn (T (k + j') Vj - T (k + j') Vk) (T (k + j') Vk - T k Vk)
      have hE_step : weightedL1Norm (V4_bulk hL fam ((k + j') + 1) - V4_bulk hL fam (k + 1)) ≤
          (1 / 2 : ℝ) * weightedL1Norm (Vj - Vk) + B * (L : ℝ) ^ (-(k : ℤ)) := by
        rw [hsplit]
        have hstep1 : weightedL1Norm (T (k + j') Vj - T (k + j') Vk) ≤ (1 / 2 : ℝ) * weightedL1Norm (Vj - Vk) := hc_step.2.2
        dsimp only [B]; linarith [hstep1, htri1, htri2, hT_hist_bd, hS_hist]
      have hL_step : (L : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ (1 / 6 : ℝ) * (L : ℝ) ^ (-(k : ℤ)) := by
        have hpow : (L : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (L : ℝ) ^ (-(k : ℤ)) / (L : ℝ) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ hLr_pos.ne', zpow_neg_one, div_eq_mul_inv]
        rw [hpow, div_eq_mul_inv, mul_comm _ ((L : ℝ)⁻¹)]
        exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ (by norm_num) (by linarith)) (by positivity)
      have hih := ih (k + j') (Nat.le_add_right k j')
      have hpow2 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ]; ring
      rw [hpow2]
      nlinarith [hE_step, hL_step, hih, hB_nn, show 0 ≤ (L : ℝ) ^ (-(k : ℤ)) by positivity]
  have hnn : 0 ≤ 3 * B * (L : ℝ) ^ (-(h : ℤ)) := by positivity
  have hmain := hind h hbar hh
  dsimp only [V4BulkHistConst, M, F, D, B] at hmain ⊢
  linarith

/-- Composed uniform norm and `2^{-h}` history bounds for `quarticToQuadContr (V4_bulk h)`,
ready to add to `S2_fresh h` as the source input for `order2_canonical_recursion`. -/
public theorem quarticToQuadContr_V4_bulk_norm_and_hist_le (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hcontr4 : ∀ (h : ℕ) (O : LatticeSite)
      (c₁ c₂ : LatticeSite → FullPathCoeffSpace 4 (fam.m_op / 4)) (A_norm : ℝ),
      0 ≤ A_norm →
      (∀ o ∈ blockAnchorSites L O, weightedL1Norm (c₁ o - c₂ o) ≤ A_norm) →
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₁).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₁ u) ∧
      (∀ u, (fullHigherSubstOp L 4 (fam.P h) O c₂).coeff u = fullHigherSubstCoeff L 4 (fam.P h) O c₂ u) ∧
      weightedL1Norm (fullHigherSubstOp L 4 (fam.P h) O c₁ -
        fullHigherSubstOp L 4 (fam.P h) O c₂) ≤ (1 / 2 : ℝ) * A_norm) :
    let hw_nn : ∀ rs, 0 ≤ quadPacketWeight (fam.m_op / 2) rs :=
      fun rs => (quadPacketWeight_pos (fam.m_op / 2) rs).le
    (∀ h : ℕ, weightedL1Norm (quarticToQuadContr M T hL fam h (V4_bulk hL fam h)) ≤
      2 * S4FreshNormConst fam * quarticContrNormConst M T fam) ∧
    (∀ h hbar : ℕ, h ≤ hbar →
      weightedL1Norm (weightedL1Sub hw_nn
        (quarticToQuadContr M T hL fam hbar (V4_bulk hL fam hbar))
        (quarticToQuadContr M T hL fam h (V4_bulk hL fam h))) ≤
      (quarticContrNormConst M T fam * V4BulkHistConst fam +
        2 * S4FreshNormConst fam * quarticContrHistConst M T fam) * (1 / 2 : ℝ) ^ h) := by
  intro hw_nn
  have hU_nn : 0 ≤ quarticContrNormConst M T fam := by
    have hJ : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
    have hW : 0 ≤ lieAnticommSqSum T :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        frobNormSq_nonneg_pfc (T a * T b + T b * T a)
    have := quadWtExpConst_nonneg fam.hm_op; have := covEnvConst_nonneg fam; have := fam.hC0
    unfold quarticContrNormConst quarticContrBaseConst; positivity
  have hUp_nn : 0 ≤ quarticContrHistConst M T fam := by
    have hJ : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
    have hW : 0 ≤ lieAnticommSqSum T :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        frobNormSq_nonneg_pfc (T a * T b + T b * T a)
    have := quadWtExpConst_nonneg fam.hm_op; have := covEnvConst_nonneg fam
    have := fam.hC0; have := fam.hC_hist
    unfold quarticContrHistConst quarticContrBaseConst; positivity
  refine ⟨fun h => ?_, fun h hbar hh => ?_⟩
  · exact (quarticToQuadContr_norm_le M T hL fam h (V4_bulk hL fam h)).trans
      ((mul_le_mul_of_nonneg_left (V4_bulk_norm_le hL fam hcontr4 h) hU_nn).trans_eq (by ring))
  · let A_hb := quarticToQuadContr M T hL fam hbar (V4_bulk hL fam hbar)
    let A_mid := quarticToQuadContr M T hL fam hbar (V4_bulk hL fam h)
    let A_h := quarticToQuadContr M T hL fam h (V4_bulk hL fam h)
    have hsplit : weightedL1Sub hw_nn A_hb A_h =
        weightedL1Add hw_nn (weightedL1Sub hw_nn A_hb A_mid) (weightedL1Sub hw_nn A_mid A_h) :=
      weightedL1_ext_pfc fun uu => by
        change A_hb.coeff uu + -A_h.coeff uu = (A_hb.coeff uu + -A_mid.coeff uu) + (A_mid.coeff uu + -A_h.coeff uu)
        ring
    rw [hsplit]
    have htri := weightedL1Norm_add_le hw_nn (weightedL1Sub hw_nn A_hb A_mid) (weightedL1Sub hw_nn A_mid A_h)
    have h1 : weightedL1Norm (weightedL1Sub hw_nn A_hb A_mid) ≤
        quarticContrNormConst M T fam * V4BulkHistConst fam * (1 / 2 : ℝ) ^ h := by
      rw [← quarticToQuadContr_sub M T hL fam hbar (V4_bulk hL fam hbar) (V4_bulk hL fam h)]
      exact (quarticToQuadContr_norm_le M T hL fam hbar _).trans
        ((mul_le_mul_of_nonneg_left (V4_bulk_hist_diff_le hL fam hcontr4 hh) hU_nn).trans_eq (by ring))
    have hL_le2 : (L : ℝ) ^ (-(h : ℤ)) ≤ (1 / 2 : ℝ) ^ h := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, one_div]
      exact pow_le_pow_left₀ (by positivity) (inv_le_inv₀ (by exact_mod_cast (by omega : 0 < L)) (by norm_num) |>.mpr
        (by exact_mod_cast (by omega : 2 ≤ L))) h
    have h2 : weightedL1Norm (weightedL1Sub hw_nn A_mid A_h) ≤
        2 * S4FreshNormConst fam * quarticContrHistConst M T fam * (1 / 2 : ℝ) ^ h := by
      have ha := quarticToQuadContr_hist_diff_le M T hL fam hh (V4_bulk hL fam h)
      have hb := V4_bulk_norm_le hL fam hcontr4 h
      have hM_nn : 0 ≤ S4FreshNormConst fam :=
        (weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos _ r).le) (S4_fresh hL fam 0)).trans
          (S4_fresh_norm_le hL fam 0)
      have hc := mul_le_mul (mul_le_mul_of_nonneg_left hL_le2 hUp_nn) hb
        (weightedL1Norm_nonneg (fun r => (pathWeight_pathParam_pos _ r).le) _) (by positivity)
      linarith
    linarith

private lemma projTorus_add_pfc (n : ℕ) (a b : LatticeSite) :
    projTorus n (latAdd a b) = projTorus n a + projTorus n b := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  unfold projTorus latAdd; ext <;> simp

private lemma torusP_apply_eq_tsum_lift_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) (x : LatticeSite) :
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) x) Y * v Y) =
      ∑' y : LatticeSite, fam.P h x y * v (projTorus m y) := by
  let B : ℝ := ∑ Y : TorusSite m, |v Y|
  have hv_le : ∀ Y : TorusSite m, |v Y| ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite m => |v Y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
  have hP_abs : Summable (fun y : LatticeSite => |fam.P h x y|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))))
      (fam_P_exp_tsum_pfc fam h x).1
  have hs_all : Summable (fun y : LatticeSite => fam.P h x y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) (hP_abs.mul_right B))
  have hcomp : Summable (fun c : TorusSite m × LatticeSite =>
      fam.P h x (torusLatticeEquiv m c) * v (projTorus m (torusLatticeEquiv m c))) :=
    (torusLatticeEquiv m).summable_iff.mpr hs_all
  rw [← (torusLatticeEquiv m).tsum_eq (fun y => fam.P h x y * v (projTorus m y)),
    hcomp.tsum_prod' (fun Y => hcomp.prod_factor Y), tsum_fintype (β := TorusSite m)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  have hproj : ∀ k : LatticeSite, projTorus m (torusLatticeEquiv m (Y, k)) = Y := fun k => by
    rcases Y with ⟨Y1, Y2⟩; unfold torusLatticeEquiv projTorus liftSite latAdd latScale
    ext <;> dsimp only <;> simp
  simp_rw [hproj, tsum_mul_right]
  have hY : projTorus m (liftSite Y) = Y := by
    rcases Y with ⟨Y1, Y2⟩; unfold projTorus liftSite; ext <;> simp
  have hP := torusP_projTorus_eq_tsum hL fam h m x (liftSite Y)
  rw [hY] at hP; rw [hP]; rfl

private lemma torusP_diff_eq_tsum_substKerDiff_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (v : TorusSite m → ℝ) (O o r : LatticeSite) :
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) (latAdd o r)) Y * v Y) -
    (∑ Y : TorusSite m, torusP fam h m (projTorus (m * L) o) Y * v Y) =
      ∑' u : LatticeSite, substKerDiff (fam.P h) o r (latAdd O u) *
        (v (projTorus m O + projTorus m u) - v (projTorus m O)) := by
  rw [torusP_apply_eq_tsum_lift_pfc hL fam h m v (latAdd o r),
    torusP_apply_eq_tsum_lift_pfc hL fam h m v o]
  let B : ℝ := ∑ Y : TorusSite m, |v Y|
  have hv_le : ∀ Y : TorusSite m, |v Y| ≤ B := fun Y =>
    Finset.single_le_sum (f := fun Y' : TorusSite m => |v Y'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) := fun x =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))))
      (fam_P_exp_tsum_pfc fam h x).1
  have hs1 : Summable (fun y : LatticeSite => fam.P h (latAdd o r) y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) ((hP_abs _).mul_right B))
  have hs2 : Summable (fun y : LatticeSite => fam.P h o y * v (projTorus m y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv_le _) (abs_nonneg _)) ((hP_abs _).mul_right B))
  have hconst : (∑' y : LatticeSite, (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m O)) = 0 := by
    rw [tsum_mul_right, (Summable.of_abs (hP_abs _)).tsum_sub (Summable.of_abs (hP_abs _)),
      fam.P_constant_one h (latAdd o r), fam.P_constant_one h o, sub_self, zero_mul]
  rw [← hs1.tsum_sub hs2]
  have hdiff_s : Summable (fun y : LatticeSite => (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m y)) :=
    (hs1.sub hs2).congr fun y => by ring
  have hconst_s : Summable (fun y : LatticeSite => (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m O)) :=
    ((Summable.of_abs (hP_abs _)).sub (Summable.of_abs (hP_abs _))).mul_right _
  have hsub0 : (∑' y : LatticeSite, (fam.P h (latAdd o r) y * v (projTorus m y) - fam.P h o y * v (projTorus m y))) =
      ∑' y : LatticeSite, (fam.P h (latAdd o r) y - fam.P h o y) * (v (projTorus m y) - v (projTorus m O)) := by
    rw [← sub_zero (∑' y, _), ← hconst]
    have hrew : (∑' y, (fam.P h (latAdd o r) y * v (projTorus m y) - fam.P h o y * v (projTorus m y))) =
        ∑' y, (fam.P h (latAdd o r) y - fam.P h o y) * v (projTorus m y) := by congr 1; ext y; ring
    rw [hrew, ← hdiff_s.tsum_sub hconst_s]
    congr 1; ext y; ring
  rw [hsub0]
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun u => latAdd O u
      invFun := fun y => (y.1 - O.1, y.2 - O.2)
      left_inv := fun ⟨a, b⟩ => by simp [latAdd]
      right_inv := fun ⟨a, b⟩ => by simp [latAdd] }
  rw [← eShift.tsum_eq]
  congr 1; ext u
  change (fam.P h (latAdd o r) (latAdd O u) - fam.P h o (latAdd O u)) *
      (v (projTorus m (latAdd O u)) - v (projTorus m O)) = _
  rw [projTorus_add_pfc]; rfl

private lemma liftSite_projTorus_add_pfc (n : ℕ) [NeZero n] (x : LatticeSite) :
    latAdd (liftSite (projTorus n x)) (latScale (n : ℤ) (x.1 / (n : ℤ), x.2 / (n : ℤ))) = x := by
  have hn : (0 : ℤ) < (n : ℤ) := by exact_mod_cast NeZero.pos n
  have h1 : ∀ a : ℤ, ((ZMod.val (a : ZMod n) : ℕ) : ℤ) + (n : ℤ) * (a / (n : ℤ)) = a := fun a => by
    have hv : ((ZMod.val (a : ZMod n) : ℕ) : ℤ) = a % (n : ℤ) := by
      have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a hn.ne'
      have hlt : a % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos a hn
      have heq : (a : ZMod n) = (((a % (n : ℤ)).toNat : ℕ) : ZMod n) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
        have hdiv : a = (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) := (Int.mul_ediv_add_emod a (n : ℤ)).symm
        conv_lhs => rw [hdiv]
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_add]
      rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hnn]
    rw [hv, add_comm]; exact Int.mul_ediv_add_emod a (n : ℤ)
  unfold latAdd latScale liftSite projTorus
  ext <;> dsimp only [] <;> exact h1 _

private lemma torusK_projTorus_eq_tsum_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h u : ℕ) [NeZero u]
    (x y : LatticeSite) :
    torusK fam h (u * L) (projTorus (u * L) x) (projTorus (u * L) y) =
      ∑' k : LatticeSite, fam.K h x (latAdd y (latScale ((u * L : ℕ) : ℤ) k)) := by
  unfold torusK
  let N : ℕ := u * L
  let qx : LatticeSite := (x.1 / (N : ℤ), x.2 / (N : ℤ))
  let qy : LatticeSite := (y.1 / (N : ℤ), y.2 / (N : ℤ))
  have hx : latAdd (liftSite (projTorus N x)) (latScale (N : ℤ) qx) = x :=
    liftSite_projTorus_add_pfc N x
  have hy : latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy) = y :=
    liftSite_projTorus_add_pfc N y
  let eShift : LatticeSite ≃ LatticeSite :=
    { toFun := fun k => (k.1 + qx.1 - qy.1, k.2 + qx.2 - qy.2)
      invFun := fun k => (k.1 - qx.1 + qy.1, k.2 - qx.2 + qy.2)
      left_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring
      right_inv := fun ⟨a, b⟩ => by apply Prod.ext <;> dsimp only [] <;> ring }
  rw [← eShift.tsum_eq (fun k => fam.K h x (latAdd y (latScale (N : ℤ) k)))]
  refine tsum_congr fun k => ?_
  have hK_inv := (fam_trans_inv hL fam h).1 (latScale (N : ℤ) qx)
    (liftSite (projTorus N x)) (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
  rw [← hK_inv]
  have h2 : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
      (latScale (N : ℤ) qx) =
      latAdd y (latScale (N : ℤ) (eShift k)) := by
    have h2' : latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) k))
        (latScale (N : ℤ) qx) =
        latAdd (latAdd (liftSite (projTorus N y)) (latScale (N : ℤ) qy))
          (latScale (N : ℤ) (eShift k)) := by
      apply Prod.ext <;> dsimp only [latAdd, latScale, eShift, Equiv.coe_fn_mk, N] <;> push_cast <;> ring
    rw [h2', hy]
  rw [hx, h2]

private lemma torusK_apply_eq_tsum_lift_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    (g : TorusSite (m * L) → ℝ) (x : LatticeSite) :
    (∑ j : TorusSite (m * L), torusK fam h (m * L) (projTorus (m * L) x) j * g j) =
      ∑' y : LatticeSite, fam.K h x y * g (projTorus (m * L) y) := by
  let B : ℝ := ∑ j : TorusSite (m * L), |g j|
  have hg_le : ∀ j : TorusSite (m * L), |g j| ≤ B := fun j =>
    Finset.single_le_sum (f := fun j' : TorusSite (m * L) => |g j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hK_abs : Summable (fun y : LatticeSite => |fam.K h x y|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold latDist; positivity))))
      (fam_K_exp_tsum fam h x).1
  have hs_all : Summable (fun y : LatticeSite => fam.K h x y * g (projTorus (m * L) y)) :=
    Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg_le _) (abs_nonneg _)) (hK_abs.mul_right B))
  have hcomp : Summable (fun c : TorusSite (m * L) × LatticeSite =>
      fam.K h x (torusLatticeEquiv (m * L) c) * g (projTorus (m * L) (torusLatticeEquiv (m * L) c))) :=
    (torusLatticeEquiv (m * L)).summable_iff.mpr hs_all
  rw [← (torusLatticeEquiv (m * L)).tsum_eq (fun y => fam.K h x y * g (projTorus (m * L) y)),
    hcomp.tsum_prod' (fun j => hcomp.prod_factor j), tsum_fintype (β := TorusSite (m * L))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hproj : ∀ k : LatticeSite, projTorus (m * L) (torusLatticeEquiv (m * L) (j, k)) = j := fun k => by
    rcases j with ⟨j1, j2⟩
    apply Prod.ext
    · change ((((j1.val : ℤ) + ((m * L : ℕ) : ℤ) * k.1 : ℤ) : ZMod (m * L))) = j1
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero]
    · change ((((j2.val : ℤ) + ((m * L : ℕ) : ℤ) * k.2 : ℤ) : ZMod (m * L))) = j2
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
        ZMod.natCast_self, zero_mul, add_zero]
  simp_rw [hproj, tsum_mul_right]
  have hj : projTorus (m * L) (liftSite j) = j := by
    rcases j with ⟨j1, j2⟩; unfold projTorus liftSite; ext <;> simp
  have hK := torusK_projTorus_eq_tsum_pfc hL fam h m x (liftSite j)
  rw [hj] at hK; rw [hK]; rfl

private def torusBlockProdEquiv_pfc (m L : ℕ) [NeZero m] [NeZero L] :
    TorusSite m × (Fin L × Fin L) ≃ TorusSite (m * L) where
  toFun := fun p =>
    (((p.1.1.val * L + p.2.1.val : ℕ) : ZMod (m * L)),
     ((p.1.2.val * L + p.2.2.val : ℕ) : ZMod (m * L)))
  invFun := fun x =>
    ((((x.1.val / L : ℕ) : ZMod m), ((x.2.val / L : ℕ) : ZMod m)),
     (⟨x.1.val % L, Nat.mod_lt _ (NeZero.pos L)⟩,
      ⟨x.2.val % L, Nat.mod_lt _ (NeZero.pos L)⟩))
  left_inv := fun ⟨⟨y1, y2⟩, ⟨a1, a2⟩⟩ => by
    have hL : 0 < L := NeZero.pos L
    have hy1 := y1.val_lt; have hy2 := y2.val_lt
    have ha1 := a1.isLt; have ha2 := a2.isLt
    have h1 : y1.val * L + a1.val < m * L := by nlinarith
    have h2 : y2.val * L + a2.val < m * L := by nlinarith
    apply Prod.ext
    · apply Prod.ext
      · apply ZMod.val_injective m
        change ZMod.val (((ZMod.val ((y1.val * L + a1.val : ℕ) : ZMod (m * L)) / L : ℕ) : ZMod m)) = y1.val
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h1, mul_comm y1.val L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt ha1, add_zero, Nat.mod_eq_of_lt hy1]
      · apply ZMod.val_injective m
        change ZMod.val (((ZMod.val ((y2.val * L + a2.val : ℕ) : ZMod (m * L)) / L : ℕ) : ZMod m)) = y2.val
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h2, mul_comm y2.val L, Nat.mul_add_div hL,
          Nat.div_eq_of_lt ha2, add_zero, Nat.mod_eq_of_lt hy2]
    · apply Prod.ext <;> apply Fin.ext
      · change (ZMod.val ((y1.val * L + a1.val : ℕ) : ZMod (m * L))) % L = a1.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha1]
      · change (ZMod.val ((y2.val * L + a2.val : ℕ) : ZMod (m * L))) % L = a2.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt h2, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha2]
  right_inv := fun ⟨x1, x2⟩ => by
    have hL : 0 < L := NeZero.pos L
    have hd1 : x1.val / L < m := Nat.div_lt_of_lt_mul (by have := x1.val_lt; nlinarith)
    have hd2 : x2.val / L < m := Nat.div_lt_of_lt_mul (by have := x2.val_lt; nlinarith)
    have hx1 : x1.val / L * L + x1.val % L = x1.val := by have := Nat.div_add_mod x1.val L; linarith
    have hx2 : x2.val / L * L + x2.val % L = x2.val := by have := Nat.div_add_mod x2.val L; linarith
    ext
    · change (((ZMod.val ((x1.val / L : ℕ) : ZMod m) * L + x1.val % L : ℕ) : ZMod (m * L))) = x1
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd1, hx1, ZMod.natCast_zmod_val]
    · change (((ZMod.val ((x2.val / L : ℕ) : ZMod m) * L + x2.val % L : ℕ) : ZMod (m * L))) = x2
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd2, hx2, ZMod.natCast_zmod_val]

private lemma torusQ_sum_eq_blockAnchor_pfc {L m : ℕ} [NeZero L] [NeZero m] {α : Type*}
    [AddCommMonoid α] [Module ℝ α] (O : TorusSite m) (g : TorusSite (m * L) → α) :
    (∑ i : TorusSite (m * L), torusQ smoothL5Profile1D L m O i • g i) =
      ∑ o ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o •
          g (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) := by
  let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
      invFun := fun o =>
        have ho := mem_blockAnchorSites o.2
        (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, hxy⟩ => by have := mem_blockAnchorSites hxy; ext <;> dsimp only <;> omega }
  have hblk_proj : ∀ (O' : TorusSite m) (p : Fin L × Fin L),
      torusBlockProdEquiv_pfc m L (O', p) =
        projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O')) (eBlk p).1) := fun O' p => by
    ext <;> dsimp only [torusBlockProdEquiv_pfc, Equiv.coe_fn_mk, projTorus, latAdd, latScale, liftSite, eBlk] <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
  rw [← (torusBlockProdEquiv_pfc m L).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single O]
  · rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hblk_proj O p, torusQ_apply_eq_blockAvgKernel_pfc O (eBlk p).1 (eBlk p).2]
  · intro O' _ hne
    refine Finset.sum_eq_zero fun p _ => ?_
    have hq0 : torusQ smoothL5Profile1D L m O (torusBlockProdEquiv_pfc m L (O', p)) = 0 := by
      unfold torusQ
      have hzero : ∀ k : LatticeSite, blockAvgKernel smoothL5Profile1D L (liftSite O)
          (latAdd (liftSite (torusBlockProdEquiv_pfc m L (O', p))) (latScale ((m * L : ℕ) : ℤ) k)) = 0 := by
        intro k
        unfold blockAvgKernel
        refine ite_eq_right_iff.mpr fun hmem => False.elim (hne ?_)
        have hL_pos : (0 : ℤ) < (L : ℤ) := by exact_mod_cast NeZero.pos L
        have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast NeZero.pos m
        have hO1 : 0 ≤ (liftSite O).1 ∧ (liftSite O).1 < (m : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O.1)⟩
        have hO2 : 0 ≤ (liftSite O).2 ∧ (liftSite O).2 < (m : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O.2)⟩
        have hO'1 : 0 ≤ (liftSite O').1 ∧ (liftSite O').1 < (m : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O'.1)⟩
        have hO'2 : 0 ≤ (liftSite O').2 ∧ (liftSite O').2 < (m : ℤ) :=
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt O'.2)⟩
        have hp1 : 0 ≤ (p.1.val : ℤ) ∧ (p.1.val : ℤ) < (L : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩
        have hp2 : 0 ≤ (p.2.val : ℤ) ∧ (p.2.val : ℤ) < (L : ℤ) := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩
        have hlift : liftSite (torusBlockProdEquiv_pfc m L (O', p)) =
            ((L : ℤ) * (liftSite O').1 + (p.1.val : ℤ), (L : ℤ) * (liftSite O').2 + (p.2.val : ℤ)) := by
          have hlt1 : O'.1.val * L + p.1.val < m * L := by
            have := O'.1.val_lt; have := p.1.isLt; nlinarith
          have hlt2 : O'.2.val * L + p.2.val < m * L := by
            have := O'.2.val_lt; have := p.2.isLt; nlinarith
          unfold liftSite torusBlockProdEquiv_pfc; ext <;> dsimp only [Equiv.coe_fn_mk]
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt1]; push_cast; ring
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt2]; push_cast; ring
        rw [hlift] at hmem
        simp only [latAdd, latScale, Nat.cast_mul] at hmem
        have hk1 : k.1 = 0 := by
          have hb1 : -(m : ℤ) * (L : ℤ) + (L : ℤ) ≤ (L : ℤ) * (liftSite O').1 + (p.1.val : ℤ) - (L : ℤ) * (liftSite O).1 := by nlinarith
          have hb2 : (L : ℤ) * (liftSite O').1 + (p.1.val : ℤ) - (L : ℤ) * (liftSite O).1 < (m : ℤ) * (L : ℤ) := by nlinarith
          by_contra hk
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · have hle : k.1 ≤ -1 := by omega
            have : (m : ℤ) * (L : ℤ) * k.1 ≤ -(m : ℤ) * (L : ℤ) := by nlinarith [mul_pos hm_pos hL_pos]
            linarith
          · have hge : 1 ≤ k.1 := by omega
            have : (m : ℤ) * (L : ℤ) ≤ (m : ℤ) * (L : ℤ) * k.1 := by nlinarith [mul_pos hm_pos hL_pos]
            linarith
        have hk2 : k.2 = 0 := by
          have hb1 : -(m : ℤ) * (L : ℤ) + (L : ℤ) ≤ (L : ℤ) * (liftSite O').2 + (p.2.val : ℤ) - (L : ℤ) * (liftSite O).2 := by nlinarith
          have hb2 : (L : ℤ) * (liftSite O').2 + (p.2.val : ℤ) - (L : ℤ) * (liftSite O).2 < (m : ℤ) * (L : ℤ) := by nlinarith
          by_contra hk
          rcases lt_or_gt_of_ne hk with hlt | hgt
          · have hle : k.2 ≤ -1 := by omega
            have : (m : ℤ) * (L : ℤ) * k.2 ≤ -(m : ℤ) * (L : ℤ) := by nlinarith [mul_pos hm_pos hL_pos]
            linarith
          · have hge : 1 ≤ k.2 := by omega
            have : (m : ℤ) * (L : ℤ) ≤ (m : ℤ) * (L : ℤ) * k.2 := by nlinarith [mul_pos hm_pos hL_pos]
            linarith
        rw [hk1, hk2] at hmem
        have heq1 : (liftSite O').1 = (liftSite O).1 := by nlinarith
        have heq2 : (liftSite O').2 = (liftSite O).2 := by nlinarith
        ext
        · exact ZMod.val_injective m (Int.ofNat.inj heq1)
        · exact ZMod.val_injective m (Int.ofNat.inj heq2)
      simp_rw [hzero]; exact tsum_zero
    rw [hq0, zero_smul]
  · intro hm; exact absurd (Finset.mem_univ O) hm

private lemma summable_tsum_of_abs_pfc {α β : Type*} {f : α × β → ℝ}
    (habs : Summable (fun p : α × β => |f p|)) :
    Summable (fun a : α => ∑' b : β, f (a, b)) := by
  have hm := ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp habs).2
  refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun a => ?_) hm)
  have ha : Summable (fun b : β => ‖f (a, b)‖) := (habs.prod_factor a).congr fun b => (Real.norm_eq_abs _).symm
  simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ha

private lemma frobInner_symProd_tsum_pfc {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (df : LatticeSite → Fin M.dim → ℝ) (B : ℝ) (hB : ∀ u a, |df u a| ≤ B)
    (g₁ g₂ : LatticeSite × LatticeSite → ℝ)
    (hg₁ : Summable (fun p => |g₁ p|)) (hg₂ : Summable (fun p => |g₂ p|)) :
    let dV : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun u => ∑ a : Fin M.dim, (df u a : ℂ) • T a
    frobInner
      (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, g₁ p * df p.1 a₁ * df p.2 a₂ : ℝ) : ℂ) • symProd (T a₁) (T a₂))
      (∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        ((∑' q : LatticeSite × LatticeSite, g₂ q * df q.1 a₃ * df q.2 a₄ : ℝ) : ℂ) • symProd (T a₃) (T a₄)) =
    ∑' v : Fin 4 → LatticeSite, (g₁ (v 0, v 1) * g₂ (v 2, v 3)) *
      symQuarticTensor (dV (v 0)) (dV (v 1)) (dV (v 2)) (dV (v 3)) := by
  intro dV
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0) ⟨0, M.dim_pos⟩)
  have h1s : ∀ a₁ a₂ : Fin M.dim,
      Summable (fun p : LatticeSite × LatticeSite => |g₁ p * df p.1 a₁ * df p.2 a₂|) := fun a₁ a₂ =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => by
      rw [abs_mul, abs_mul]
      have hm := mul_le_mul (hB p.1 a₁) (hB p.2 a₂) (abs_nonneg _) hB_nn
      calc |g₁ p| * |df p.1 a₁| * |df p.2 a₂| = |g₁ p| * (|df p.1 a₁| * |df p.2 a₂|) := by ring
        _ ≤ |g₁ p| * (B * B) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (hg₁.mul_right (B * B))
  have h2s : ∀ a₃ a₄ : Fin M.dim,
      Summable (fun q : LatticeSite × LatticeSite => |g₂ q * df q.1 a₃ * df q.2 a₄|) := fun a₃ a₄ =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun q => by
      rw [abs_mul, abs_mul]
      have hm := mul_le_mul (hB q.1 a₃) (hB q.2 a₄) (abs_nonneg _) hB_nn
      calc |g₂ q| * |df q.1 a₃| * |df q.2 a₄| = |g₂ q| * (|df q.1 a₃| * |df q.2 a₄|) := by ring
        _ ≤ |g₂ q| * (B * B) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)) (hg₂.mul_right (B * B))
  let e4 : (Fin 4 → LatticeSite) ≃ (LatticeSite × LatticeSite) × (LatticeSite × LatticeSite) :=
    { toFun := fun v => ((v 0, v 1), (v 2, v 3))
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1.1 | ⟨1, _⟩ => t.1.2 | ⟨2, _⟩ => t.2.1 | ⟨3, _⟩ => t.2.2
      left_inv := fun v => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hterm_s : ∀ a₁ a₂ a₃ a₄ : Fin M.dim,
      Summable (fun v : Fin 4 → LatticeSite =>
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄)) ∧
      ((∑' p, g₁ p * df p.1 a₁ * df p.2 a₂) * (∑' q, g₂ q * df q.1 a₃ * df q.2 a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄)) =
      ∑' v : Fin 4 → LatticeSite,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) := fun a₁ a₂ a₃ a₄ => by
    obtain ⟨sp, ep⟩ := tsum_prod_mul_pfc (h1s a₁ a₂) (h2s a₃ a₄)
    have hs4 : Summable (fun v : Fin 4 → LatticeSite =>
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄)) :=
      e4.symm.summable_iff.mp sp
    refine ⟨hs4.mul_right _, ?_⟩
    rw [tsum_mul_right, ← e4.symm.tsum_eq]
    have hfun : (fun t : (LatticeSite × LatticeSite) × (LatticeSite × LatticeSite) =>
        (g₁ (e4.symm t 0, e4.symm t 1) * df (e4.symm t 0) a₁ * df (e4.symm t 1) a₂) *
        (g₂ (e4.symm t 2, e4.symm t 3) * df (e4.symm t 2) a₃ * df (e4.symm t 3) a₄)) =
        fun t => (g₁ t.1 * df t.1.1 a₁ * df t.1.2 a₂) * (g₂ t.2 * df t.2.1 a₃ * df t.2.2 a₄) := by
      ext ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
    rw [hfun, ep]
  rw [frobInner_sum_left_pfc]
  simp_rw [frobInner_sum_left_pfc, frobInner_sum_right_pfc, frobInner_smul_left_pfc, frobInner_smul_right_pfc]
  have hpull : ∀ (a₁ a₂ a₃ a₄ : Fin M.dim),
      (∑' p, g₁ p * df p.1 a₁ * df p.2 a₂) * ((∑' q, g₂ q * df q.1 a₃ * df q.2 a₄) *
        frobInner (symProd (T a₁) (T a₂)) (symProd (T a₃) (T a₄))) =
      ∑' v : Fin 4 → LatticeSite,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) := fun a₁ a₂ a₃ a₄ => by
    rw [← mul_assoc]; exact (hterm_s a₁ a₂ a₃ a₄).2
  simp_rw [hpull]
  have hsum4 : ∀ a₁ a₂ a₃ : Fin M.dim,
      (∑ a₄ : Fin M.dim, ∑' v : Fin 4 → LatticeSite,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄)) =
      ∑' v : Fin 4 → LatticeSite, ∑ a₄ : Fin M.dim,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) := fun a₁ a₂ a₃ =>
    (Summable.tsum_finsetSum fun a₄ _ => (hterm_s a₁ a₂ a₃ a₄).1).symm
  have hsum3 : ∀ a₁ a₂ : Fin M.dim,
      (∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim, ∑' v : Fin 4 → LatticeSite,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄)) =
      ∑' v : Fin 4 → LatticeSite, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) := fun a₁ a₂ => by
    simp_rw [hsum4]; exact (Summable.tsum_finsetSum fun a₃ _ => summable_sum fun a₄ _ => (hterm_s a₁ a₂ a₃ a₄).1).symm
  have hsum2 : ∀ a₁ : Fin M.dim,
      (∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim, ∑' v : Fin 4 → LatticeSite,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄)) =
      ∑' v : Fin 4 → LatticeSite, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
        (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
        symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) := fun a₁ => by
    simp_rw [hsum3]; exact (Summable.tsum_finsetSum fun a₂ _ => summable_sum fun a₃ _ => summable_sum fun a₄ _ => (hterm_s a₁ a₂ a₃ a₄).1).symm
  simp_rw [hsum2]
  rw [← Summable.tsum_finsetSum fun a₁ _ => summable_sum fun a₂ _ => summable_sum fun a₃ _ => summable_sum fun a₄ _ => (hterm_s a₁ a₂ a₃ a₄).1]
  refine tsum_congr fun v => ?_
  have h1 : ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, ∑ a₃ : Fin M.dim, ∑ a₄ : Fin M.dim,
      (g₁ (v 0, v 1) * df (v 0) a₁ * df (v 1) a₂) * (g₂ (v 2, v 3) * df (v 2) a₃ * df (v 3) a₄) *
      symQuarticTensor (T a₁) (T a₂) (T a₃) (T a₄) =
      (g₁ (v 0, v 1) * g₂ (v 2, v 3)) *
      ∑ a : Fin 4 → Fin M.dim,
        (df (v 0) (a 0) * df (v 1) (a 1) * df (v 2) (a 2) * df (v 3) (a 3)) *
        symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) := by
    let eFin : (Fin 4 → Fin M.dim) ≃ Fin M.dim × Fin M.dim × Fin M.dim × Fin M.dim :=
      { toFun := fun a => (a 0, a 1, a 2, a 3)
        invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
        left_inv := fun a => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eFin.symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₄ _ => by dsimp only [eFin, Equiv.coe_fn_symm_mk]; ring
  rw [h1]; congr 1
  have hsp := symQuarticTensor_span_expand T (fun k => df (v k))
  rw [hsp]; refine Finset.sum_congr rfl fun a _ => by rw [Fin.prod_univ_four]; ring

private lemma freshQuart_basis_expand_pfc (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m_c : ℕ) [NeZero m_c]
    (f : TorusSite m_c → Fin M.dim → ℝ) :
    let V : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun y => ∑ a : Fin M.dim, (f y a : ℂ) • T a
    let df : TorusSite m_c → LatticeSite → Fin M.dim → ℝ :=
      fun O u a => f (O + projTorus m_c u) a - f O a
    let Xsite : TorusSite m_c → LatticeSite → TorusSite (m_c * L) :=
      fun O x => projTorus (m_c * L) (latAdd (latScale (L : ℤ) (liftSite O)) x)
    let Yf : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i => ∑ y : TorusSite m_c, (torusP fam h m_c i y : ℂ) • V y
    let D0 : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun i => (Yf i) ^ 2 - ∑ y : TorusSite m_c, (torusP fam h m_c i y : ℂ) • (V y) ^ 2
    let r_vec : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun O => V O - ∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • Yf i
    let y_rel : TorusSite m_c → TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun O i => Yf i - ∑ j : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O j : ℂ) • Yf j
    let S0 : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun O => ∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • (y_rel O i) ^ 2
    (∀ (O : TorusSite m_c) (x : LatticeSite),
      D0 (Xsite O x) = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKD fam h x p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂)) ∧
    (∀ O : TorusSite m_c,
      (r_vec O) ^ 2 = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, (freshKr fam h p.1 * freshKr fam h p.2) * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂)) ∧
    (∀ O : TorusSite m_c,
      S0 O = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKS fam h p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂)) := by
  intro V df Xsite Yf D0 r_vec y_rel S0
  let Bf : ℝ := 2 * ∑ Y : TorusSite m_c, ∑ a : Fin M.dim, |f Y a|
  have hBf_nn : 0 ≤ Bf := by dsimp only [Bf]; positivity
  have hdf_le : ∀ (O : TorusSite m_c) (u : LatticeSite) (a : Fin M.dim), |df O u a| ≤ Bf := fun O u a => by
    have hle : ∀ Y : TorusSite m_c, |f Y a| ≤ ∑ Y' : TorusSite m_c, ∑ a' : Fin M.dim, |f Y' a'| := fun Y =>
      (Finset.single_le_sum (f := fun a' : Fin M.dim => |f Y a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun Y' : TorusSite m_c => ∑ a' : Fin M.dim, |f Y' a'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Y))
    dsimp only [df, Bf]; exact (abs_sub _ _).trans (by linarith [hle (O + projTorus m_c u), hle O])
  have hP_abs : ∀ x : LatticeSite, Summable (fun u : LatticeSite => |fam.P h x u|) := fun x =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity))))
      (fam_P_exp_tsum_pfc fam h x).1
  have hKr_abs : Summable (fun u : LatticeSite => |freshKr fam h u|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op])
        (by unfold latDist; positivity)))) (freshKr_exp38_tsum_le_pfc hL fam h).1
  have hP_shift : ∀ (O : TorusSite m_c) (x : LatticeSite) (a : Fin M.dim),
      (∑ y : TorusSite m_c, torusP fam h m_c (Xsite O x) y * f y a) - f O a =
      ∑' u : LatticeSite, fam.P h x u * df O u a := fun O x a => by
    dsimp only [Xsite]
    rw [torusP_apply_eq_tsum_lift_pfc hL fam h m_c (fun y => f y a)]
    have hO_proj : projTorus m_c (liftSite O) = O := by
      rcases O with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
    let eSh : LatticeSite ≃ LatticeSite :=
      { toFun := fun u => latAdd (liftSite O) u
        invFun := fun y => (y.1 - (liftSite O).1, y.2 - (liftSite O).2)
        left_inv := fun ⟨_, _⟩ => by simp [latAdd]
        right_inv := fun ⟨_, _⟩ => by simp [latAdd] }
    rw [← eSh.tsum_eq]
    have hinv : ∀ u : LatticeSite,
        fam.P h (latAdd (latScale (L : ℤ) (liftSite O)) x) (latAdd (liftSite O) u) = fam.P h x u := fun u => by
      have h1 : latAdd (latScale (L : ℤ) (liftSite O)) x = latAdd x (latScale (L : ℤ) (liftSite O)) := by
        unfold latAdd; ext <;> ring
      have h2 : latAdd (liftSite O) u = latAdd u (liftSite O) := by unfold latAdd; ext <;> ring
      rw [h1, h2]; exact (fam_trans_inv hL fam h).2.2 (liftSite O) x u
    have h1_s : Summable (fun u : LatticeSite => fam.P h x u * f (O + projTorus m_c u) a) :=
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        rw [abs_mul]
        have hle : |f (O + projTorus m_c u) a| ≤ Bf := by
          have h0 := (Finset.single_le_sum (f := fun a' : Fin M.dim => |f (O + projTorus m_c u) a'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
            (Finset.single_le_sum (f := fun Y' : TorusSite m_c => ∑ a' : Fin M.dim, |f Y' a'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ (O + projTorus m_c u)))
          have hnn : 0 ≤ ∑ Y' : TorusSite m_c, ∑ a' : Fin M.dim, |f Y' a'| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          dsimp only [Bf]; linarith
        exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)) ((hP_abs x).mul_right Bf))
    have h2_s : Summable (fun u : LatticeSite => fam.P h x u * f O a) :=
      (Summable.of_abs (hP_abs x)).mul_right _
    have hc : (∑' u : LatticeSite, fam.P h x u * f O a) = f O a := by
      rw [tsum_mul_right, fam.P_constant_one h x, one_mul]
    have hrew : (∑' u : LatticeSite, fam.P h (latAdd (latScale (L : ℤ) (liftSite O)) x) (eSh u) *
        f (projTorus m_c (eSh u)) a) = ∑' u : LatticeSite, fam.P h x u * f (O + projTorus m_c u) a :=
      tsum_congr fun u => by dsimp only [eSh, Equiv.coe_fn_mk]; rw [hinv u, projTorus_add_pfc, hO_proj]
    rw [hrew, ← hc, ← h1_s.tsum_sub h2_s]
    exact tsum_congr fun u => by dsimp only [df]; ring
  have hsym_mat : ∀ (c : Fin M.dim → Fin M.dim → ℝ), (∀ a₁ a₂, c a₁ a₂ = c a₂ a₁) →
      (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (c a₁ a₂ : ℂ) • (T a₁ * T a₂)) =
      ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (c a₁ a₂ : ℂ) • symProd (T a₁) (T a₂) := fun c hcs => by
    unfold symProd
    have hsw : (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (c a₁ a₂ : ℂ) • (T a₂ * T a₁)) =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (c a₁ a₂ : ℂ) • (T a₁ * T a₂) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by rw [hcs a₂ a₁]
    have hexp : (∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (c a₁ a₂ : ℂ) • (((1 / 2 : ℝ) : ℂ) • (T a₁ * T a₂ + T a₂ * T a₁))) =
        ((1 / 2 : ℝ) : ℂ) • (∑ a₁, ∑ a₂, (c a₁ a₂ : ℂ) • (T a₁ * T a₂)) +
        ((1 / 2 : ℝ) : ℂ) • (∑ a₁, ∑ a₂, (c a₁ a₂ : ℂ) • (T a₂ * T a₁)) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a₂ _ => by
        rw [smul_add, smul_add, smul_comm (c a₁ a₂ : ℂ) ((1 / 2 : ℝ) : ℂ) (T a₁ * T a₂),
          smul_comm (c a₁ a₂ : ℂ) ((1 / 2 : ℝ) : ℂ) (T a₂ * T a₁)]
    rw [hexp, hsw, ← add_smul]
    have h1 : (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; norm_num
    rw [h1, one_smul]
  have hY_sub : ∀ (O : TorusSite m_c) (x : LatticeSite),
      Yf (Xsite O x) - V O =
      ∑ a : Fin M.dim, ((∑' u : LatticeSite, fam.P h x u * df O u a : ℝ) : ℂ) • T a := fun O x => by
    have hY_a : Yf (Xsite O x) = ∑ a : Fin M.dim,
        ((∑ y : TorusSite m_c, torusP fam h m_c (Xsite O x) y * f y a : ℝ) : ℂ) • T a := by
      dsimp only [Yf, V]; simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun y _ => by rw [Complex.ofReal_mul, smul_smul]
    rw [hY_a]; dsimp only [V]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [← sub_smul, ← Complex.ofReal_sub, hP_shift O x a]
  have hD0_eq : ∀ (O : TorusSite m_c) (x : LatticeSite),
      D0 (Xsite O x) = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKD fam h x p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := fun O x => by
    have hP1 : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, torusP_row_sum_one fam h m_c (Xsite O x), Complex.ofReal_one]
    have hinvD : D0 (Xsite O x) = (Yf (Xsite O x) - V O) ^ 2 -
        ∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) • (V y - V O) ^ 2 := by
      dsimp only [D0]
      have hsq1 : (Yf (Xsite O x) - V O) ^ 2 =
          (Yf (Xsite O x)) ^ 2 - Yf (Xsite O x) * V O - V O * Yf (Xsite O x) + (V O) ^ 2 := by
        simp only [sq]; noncomm_ring
      have hsq2 : ∀ y : TorusSite m_c, (V y - V O) ^ 2 =
          (V y) ^ 2 - V y * V O - V O * V y + (V O) ^ 2 := fun y => by simp only [sq]; noncomm_ring
      simp_rw [hsq2, smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hL : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) • (V y * V O)) = Yf (Xsite O x) * V O := by
        dsimp only [Yf]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => (smul_mul_assoc _ _ _).symm
      have hR : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) • (V O * V y)) = V O * Yf (Xsite O x) := by
        dsimp only [Yf]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => (mul_smul_comm _ _ _).symm
      have hC : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) • (V O) ^ 2) = (V O) ^ 2 := by
        rw [← Finset.sum_smul, hP1, one_smul]
      rw [hsq1, hL, hR, hC]; abel
    rw [hinvD, hY_sub O x]
    have hterm1 : (∑ a : Fin M.dim, ((∑' u : LatticeSite, fam.P h x u * df O u a : ℝ) : ℂ) • T a) ^ 2 =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          (((∑' u₁, fam.P h x u₁ * df O u₁ a₁) * (∑' u₂, fam.P h x u₂ * df O u₂ a₂) : ℝ) : ℂ) • (T a₁ * T a₂) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => by rw [smul_mul_smul_comm, Complex.ofReal_mul]
    have hterm2 : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) • (V y - V O) ^ 2) =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          ((∑' u : LatticeSite, fam.P h x u * df O u a₁ * df O u a₂ : ℝ) : ℂ) • (T a₁ * T a₂) := by
      have hexp_y : ∀ y : TorusSite m_c, (V y - V O) ^ 2 =
          ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim, (((f y a₁ - f O a₁) * (f y a₂ - f O a₂) : ℝ) : ℂ) • (T a₁ * T a₂) := fun y => by
        have hVsub : V y - V O = ∑ a : Fin M.dim, ((f y a - f O a : ℝ) : ℂ) • T a := by
          dsimp only [V]; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
        rw [hVsub, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => by rw [smul_mul_smul_comm, Complex.ofReal_mul]
      simp_rw [hexp_y, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hsc : (∑ y : TorusSite m_c, (torusP fam h m_c (Xsite O x) y : ℂ) •
          ((((f y a₁ - f O a₁) * (f y a₂ - f O a₂) : ℝ) : ℂ) • (T a₁ * T a₂))) =
          ((∑ y : TorusSite m_c, torusP fam h m_c (Xsite O x) y * ((f y a₁ - f O a₁) * (f y a₂ - f O a₂)) : ℝ) : ℂ) •
          (T a₁ * T a₂) := by
        rw [Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun y _ => by rw [smul_smul, ← Complex.ofReal_mul]
      rw [hsc]; congr 2
      dsimp only [Xsite]
      rw [torusP_apply_eq_tsum_lift_pfc hL fam h m_c (fun y => (f y a₁ - f O a₁) * (f y a₂ - f O a₂))]
      have hO_proj : projTorus m_c (liftSite O) = O := by
        rcases O with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
      let eSh : LatticeSite ≃ LatticeSite :=
        { toFun := fun u => latAdd (liftSite O) u
          invFun := fun y => (y.1 - (liftSite O).1, y.2 - (liftSite O).2)
          left_inv := fun ⟨_, _⟩ => by simp [latAdd]
          right_inv := fun ⟨_, _⟩ => by simp [latAdd] }
      rw [← eSh.tsum_eq]
      refine tsum_congr fun u => ?_
      dsimp only [eSh, Equiv.coe_fn_mk, df]
      have h1 : latAdd (latScale (L : ℤ) (liftSite O)) x = latAdd x (latScale (L : ℤ) (liftSite O)) := by
        unfold latAdd; ext <;> ring
      have h2 : latAdd (liftSite O) u = latAdd u (liftSite O) := by unfold latAdd; ext <;> ring
      rw [h1, h2, (fam_trans_inv hL fam h).2.2 (liftSite O) x u, projTorus_add_pfc, hO_proj, add_comm (projTorus m_c u) O]; ring
    rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
    have hcoeff_sub : (∑ a₁ : Fin M.dim,
        ((∑ a₂ : Fin M.dim, (((∑' u₁, fam.P h x u₁ * df O u₁ a₁) * (∑' u₂, fam.P h x u₂ * df O u₂ a₂) : ℝ) : ℂ) • (T a₁ * T a₂)) -
         (∑ a₂ : Fin M.dim, ((∑' u, fam.P h x u * df O u a₁ * df O u a₂ : ℝ) : ℂ) • (T a₁ * T a₂)))) =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          ((∑' p : LatticeSite × LatticeSite, freshKD fam h x p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) • (T a₁ * T a₂) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← sub_smul, ← Complex.ofReal_sub]; congr 2
      have h1s : Summable (fun u => |fam.P h x u * df O u a₁|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₁) (abs_nonneg _)) ((hP_abs x).mul_right Bf)
      have h2s : Summable (fun u => |fam.P h x u * df O u a₂|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₂) (abs_nonneg _)) ((hP_abs x).mul_right Bf)
      obtain ⟨sp, ep⟩ := tsum_prod_mul_pfc h1s h2s
      have hds : Summable (fun u => fam.P h x u * df O u a₁ * df O u a₂) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul, abs_mul]
          have hm := mul_le_mul (hdf_le O u a₁) (hdf_le O u a₂) (abs_nonneg _) hBf_nn
          calc |fam.P h x u| * |df O u a₁| * |df O u a₂| = |fam.P h x u| * (|df O u a₁| * |df O u a₂|) := by ring
            _ ≤ |fam.P h x u| * (Bf * Bf) := mul_le_mul_of_nonneg_left hm (abs_nonneg _)) ((hP_abs x).mul_right (Bf * Bf)))
      obtain ⟨sd, ed⟩ := diag_tsum_eq_pfc hds
      rw [← ep, ← ed, ← sp.tsum_sub sd]
      refine tsum_congr fun p => ?_
      rcases p with ⟨u₁, u₂⟩
      dsimp only []; unfold freshKD; split_ifs with hu
      · rw [hu]; ring
      · ring
    rw [hcoeff_sub]
    refine hsym_mat _ fun a₁ a₂ => ?_
    let eSw : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite := Equiv.prodComm _ _
    rw [← eSw.tsum_eq]
    refine tsum_congr fun ⟨u₁, u₂⟩ => by
      dsimp only [eSw, Equiv.prodComm_apply, Prod.swap]; unfold freshKD
      by_cases hu : u₁ = u₂
      · subst hu; simp; ring
      · have hu' : u₂ ≠ u₁ := Ne.symm hu
        simp [hu, hu']; ring
  -- Expand `r_vec O` and `S0 O` similarly.
  have hr_eq : ∀ O : TorusSite m_c,
      r_vec O = ∑ a : Fin M.dim, ((∑' u : LatticeSite, freshKr fam h u * df O u a : ℝ) : ℂ) • T a := fun O => by
    have hq1 : (∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ)) = 1 := by
      have hr1 : ∑ i : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O i = 1 := by
        have h := torusQ_sum_eq_blockAnchor_pfc (L := L) (m := m_c) O (fun _ => (1 : ℝ))
        simp only [smul_eq_mul, mul_one] at h
        rw [h, blockAvgKernel_sum_one_pfc hL]
      rw [← Complex.ofReal_sum, hr1, Complex.ofReal_one]
    have hshift : r_vec O = -∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • (Yf i - V O) := by
      dsimp only [r_vec]
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq1, one_smul]; abel
    rw [hshift]
    have hQsum : (∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • (Yf i - V O)) =
        ∑ o ∈ blockAnchorSites L (0, 0),
          (blockAvgKernel smoothL5Profile1D L (0, 0) o : ℂ) • (Yf (Xsite O o) - V O) := by
      have hsm : ∀ (c : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), (c : ℂ) • A = c • A := fun c A => by
        ext i j; simp [Complex.real_smul]
      simp_rw [hsm]
      exact torusQ_sum_eq_blockAnchor_pfc (L := L) (m := m_c) O (fun i => Yf i - V O)
    rw [hQsum]
    simp_rw [hY_sub O, Finset.smul_sum]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hsum_a : -(∑ o ∈ blockAnchorSites L (0, 0), (blockAvgKernel smoothL5Profile1D L (0, 0) o : ℂ) •
          (((∑' u, fam.P h o u * df O u a : ℝ) : ℂ) • T a)) =
        ((-∑ o ∈ blockAnchorSites L (0, 0), blockAvgKernel smoothL5Profile1D L (0, 0) o *
            (∑' u, fam.P h o u * df O u a) : ℝ) : ℂ) • T a := by
      rw [Complex.ofReal_neg, Complex.ofReal_sum, neg_smul, Finset.sum_smul]
      congr 1; refine Finset.sum_congr rfl fun o _ => by rw [smul_smul, Complex.ofReal_mul]
    rw [hsum_a]; congr 2
    have hs_o : ∀ o ∈ blockAnchorSites L (0, 0),
        Summable (fun u : LatticeSite => blockAvgKernel smoothL5Profile1D L (0, 0) o * (fam.P h o u * df O u a)) := fun o _ =>
      (Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a) (abs_nonneg _)) ((hP_abs o).mul_right Bf))).mul_left _
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hs_o, ← tsum_neg]
    refine tsum_congr fun u => ?_
    unfold freshKr; rw [neg_mul, Finset.sum_mul]; congr 1
    refine Finset.sum_congr rfl fun o _ => by ring
  have hr2_eq : ∀ O : TorusSite m_c,
      (r_vec O) ^ 2 = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, (freshKr fam h p.1 * freshKr fam h p.2) * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := fun O => by
    rw [hr_eq O, sq, Finset.sum_mul]
    have h1 : (∑ a₁ : Fin M.dim, (((∑' u, freshKr fam h u * df O u a₁ : ℝ) : ℂ) • T a₁) *
          ∑ a₂ : Fin M.dim, ((∑' u, freshKr fam h u * df O u a₂ : ℝ) : ℂ) • T a₂) =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          ((∑' p : LatticeSite × LatticeSite, (freshKr fam h p.1 * freshKr fam h p.2) * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
          (T a₁ * T a₂) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [smul_mul_smul_comm, ← Complex.ofReal_mul]; congr 2
      have h1s : Summable (fun u => |freshKr fam h u * df O u a₁|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₁) (abs_nonneg _)) (hKr_abs.mul_right Bf)
      have h2s : Summable (fun u => |freshKr fam h u * df O u a₂|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₂) (abs_nonneg _)) (hKr_abs.mul_right Bf)
      obtain ⟨_, ep⟩ := tsum_prod_mul_pfc h1s h2s
      rw [← ep]; exact tsum_congr fun ⟨u₁, u₂⟩ => by ring
    rw [h1]
    refine hsym_mat _ fun a₁ a₂ => ?_
    let eSw : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite := Equiv.prodComm _ _
    rw [← eSw.tsum_eq]
    exact tsum_congr fun ⟨u₁, u₂⟩ => by dsimp only [eSw, Equiv.prodComm_apply, Prod.swap]; ring
  have hS0_eq : ∀ O : TorusSite m_c,
      S0 O = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKS fam h p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := fun O => by
    have hQsum : S0 O = ∑ o ∈ blockAnchorSites L (0, 0),
        (blockAvgKernel smoothL5Profile1D L (0, 0) o : ℂ) • (y_rel O (Xsite O o)) ^ 2 := by
      have hsm : ∀ (c : ℝ) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ), (c : ℂ) • A = c • A := fun c A => by
        ext i j; simp [Complex.real_smul]
      dsimp only [S0]; simp_rw [hsm]
      exact torusQ_sum_eq_blockAnchor_pfc (L := L) (m := m_c) O (fun i => (y_rel O i) ^ 2)
    have hyrel : ∀ o ∈ blockAnchorSites L (0, 0),
        y_rel O (Xsite O o) = ∑ a : Fin M.dim, ((∑' u : LatticeSite, freshKrel fam h o u * df O u a : ℝ) : ℂ) • T a := fun o _ => by
      have hsplit : y_rel O (Xsite O o) = (Yf (Xsite O o) - V O) + r_vec O := by
        dsimp only [y_rel, r_vec]; abel
      rw [hsplit, hY_sub O o, hr_eq O, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← add_smul, ← Complex.ofReal_add]; congr 2
      have h1s : Summable (fun u => fam.P h o u * df O u a) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a) (abs_nonneg _)) ((hP_abs o).mul_right Bf))
      have h2s : Summable (fun u => freshKr fam h u * df O u a) :=
        Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a) (abs_nonneg _)) (hKr_abs.mul_right Bf))
      rw [← h1s.tsum_add h2s]; exact tsum_congr fun u => by unfold freshKrel; ring
    rw [hQsum]
    have hrel_abs : ∀ o : LatticeSite, Summable (fun u : LatticeSite => |freshKrel fam h o u|) := fun o =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_add_le _ _) ((hP_abs o).add hKr_abs)
    have hterm_o : ∀ o ∈ blockAnchorSites L (0, 0),
        (blockAvgKernel smoothL5Profile1D L (0, 0) o : ℂ) • (y_rel O (Xsite O o)) ^ 2 =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          ((∑' p : LatticeSite × LatticeSite,
            (blockAvgKernel smoothL5Profile1D L (0, 0) o * freshKrel fam h o p.1 * freshKrel fam h o p.2) *
            df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) • (T a₁ * T a₂) := fun o ho => by
      rw [hyrel o ho, sq, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [smul_mul_smul_comm, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 2
      have h1s : Summable (fun u => |freshKrel fam h o u * df O u a₁|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₁) (abs_nonneg _)) ((hrel_abs o).mul_right Bf)
      have h2s : Summable (fun u => |freshKrel fam h o u * df O u a₂|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₂) (abs_nonneg _)) ((hrel_abs o).mul_right Bf)
      obtain ⟨_, ep⟩ := tsum_prod_mul_pfc h1s h2s
      rw [← ep, ← tsum_mul_left]
      exact tsum_congr fun ⟨u₁, u₂⟩ => by ring
    rw [Finset.sum_congr rfl hterm_o, Finset.sum_comm]
    have hsum_comb : (∑ a₁ : Fin M.dim, ∑ o ∈ blockAnchorSites L (0, 0), ∑ a₂ : Fin M.dim,
          ((∑' p : LatticeSite × LatticeSite,
            (blockAvgKernel smoothL5Profile1D L (0, 0) o * freshKrel fam h o p.1 * freshKrel fam h o p.2) *
            df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) • (T a₁ * T a₂)) =
        ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
          ((∑' p : LatticeSite × LatticeSite, freshKS fam h p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
          (T a₁ * T a₂) := by
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← Finset.sum_smul, ← Complex.ofReal_sum]; congr 2
      have hs_o : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun p : LatticeSite × LatticeSite =>
          (blockAvgKernel smoothL5Profile1D L (0, 0) o * freshKrel fam h o p.1 * freshKrel fam h o p.2) *
          df O p.1 a₁ * df O p.2 a₂) := fun o _ => by
        have h1s : Summable (fun u => |freshKrel fam h o u * df O u a₁|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₁) (abs_nonneg _)) ((hrel_abs o).mul_right Bf)
        have h2s : Summable (fun u => |freshKrel fam h o u * df O u a₂|) :=
          Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdf_le O u a₂) (abs_nonneg _)) ((hrel_abs o).mul_right Bf)
        obtain ⟨sp, _⟩ := tsum_prod_mul_pfc h1s h2s
        exact (sp.mul_left (blockAvgKernel smoothL5Profile1D L (0, 0) o)).congr fun ⟨u₁, u₂⟩ => by ring
      rw [← Summable.tsum_finsetSum hs_o]
      refine tsum_congr fun ⟨u₁, u₂⟩ => ?_
      unfold freshKS; rw [Finset.sum_mul, Finset.sum_mul]
    rw [hsum_comb]
    refine hsym_mat _ fun a₁ a₂ => ?_
    let eSw : LatticeSite × LatticeSite ≃ LatticeSite × LatticeSite := Equiv.prodComm _ _
    rw [← eSw.tsum_eq]
    refine tsum_congr fun ⟨u₁, u₂⟩ => by
      dsimp only [eSw, Equiv.prodComm_apply, Prod.swap]; unfold freshKS
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => by ring
  exact ⟨hD0_eq, hr2_eq, hS0_eq⟩

/-- **Exact Zero-Winding Fresh Quartic Torus Identity:**
on EVERY coarse torus `m_c = torusDim m L r` and EVERY coarse field `f : TorusSite m_c → Fin M.dim → ℝ`,
`stepSchurFreshQuart M fam m s r V` equals `evalTorusQuart m_c (liftColorQuart T (S4_fresh hL fam h)) f`
IDENTICALLY with ZERO winding error! -/
public theorem stepSchurFreshQuart_eq_evalTorusQuart_S4_fresh (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (m : ℕ) [NeZero m] (s : ℕ)
    (r : Fin s)
    (f : TorusSite (torusDim m L r.castSucc.val) → Fin M.dim → ℝ) :
    let m_c := torusDim m L r.castSucc.val
    let h := s - 1 - r.val
    let V : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
      fun y => ∑ a : Fin M.dim, (f y a : ℂ) • T a
    stepSchurFreshQuart M fam m s r V =
      evalTorusQuart m_c (liftColorQuart T (S4_fresh hL fam h)) f := by
  intro m_c h V
  have hσ : 0 ≤ fam.m_op / 4 := (div_pos fam.hm_op (by norm_num)).le
  rw [evalTorusQuart_liftColor_eq hσ T m_c (S4_fresh hL fam h) f]
  let df : TorusSite m_c → LatticeSite → Fin M.dim → ℝ :=
    fun O u a => f (O + projTorus m_c u) a - f O a
  let dV : TorusSite m_c → LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun O u => ∑ a : Fin M.dim, (df O u a : ℂ) • T a
  have hdV_eq : ∀ (O : TorusSite m_c) (u : LatticeSite),
      V (O + projTorus m_c u) - V O = dV O u := fun O u => by
    dsimp only [V, dV, df]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub, sub_smul]
  let Bf : ℝ := 2 * ∑ Y : TorusSite m_c, ∑ a : Fin M.dim, |f Y a|
  have hBf_nn : 0 ≤ Bf := by dsimp only [Bf]; positivity
  have hdf_le : ∀ (O : TorusSite m_c) (u : LatticeSite) (a : Fin M.dim), |df O u a| ≤ Bf := fun O u a => by
    have hle : ∀ Y : TorusSite m_c, |f Y a| ≤ ∑ Y' : TorusSite m_c, ∑ a' : Fin M.dim, |f Y' a'| := fun Y =>
      (Finset.single_le_sum (f := fun a' : Fin M.dim => |f Y a'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun Y' : TorusSite m_c => ∑ a' : Fin M.dim, |f Y' a'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Y))
    dsimp only [df, Bf]; exact (abs_sub _ _).trans (by linarith [hle (O + projTorus m_c u), hle O])
  let Xsite : TorusSite m_c → LatticeSite → TorusSite (m_c * L) :=
    fun O x => projTorus (m_c * L) (latAdd (latScale (L : ℤ) (liftSite O)) x)
  have hKD_abs : ∀ x : LatticeSite, Summable (fun p : LatticeSite × LatticeSite => |freshKD fam h x p.1 p.2|) := fun x =>
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op])
        (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))))
      (freshKD_exp38_tsum_le_pfc fam h x).1
  have hKr_abs : Summable (fun u : LatticeSite => |freshKr fam h u|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op])
        (by unfold latDist; positivity)))) (freshKr_exp38_tsum_le_pfc hL fam h).1
  have hKS_abs : Summable (fun p : LatticeSite × LatticeSite => |freshKS fam h p.1 p.2|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p =>
      le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op])
        (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))))
      (freshKS_exp38_tsum_le_pfc hL fam h).1
  let Yf : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => ∑ y : TorusSite m_c, (torusP fam h m_c i y : ℂ) • V y
  let D0 : TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun i => (Yf i) ^ 2 - ∑ y : TorusSite m_c, (torusP fam h m_c i y : ℂ) • (V y) ^ 2
  let r_vec : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun O => V O - ∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • Yf i
  let y_rel : TorusSite m_c → TorusSite (m_c * L) → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun O i => Yf i - ∑ j : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O j : ℂ) • Yf j
  let S0 : TorusSite m_c → Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
    fun O => ∑ i : TorusSite (m_c * L), (torusQ smoothL5Profile1D L m_c O i : ℂ) • (y_rel O i) ^ 2
  obtain ⟨hD0_raw, hr2_raw, hS0_raw⟩ := freshQuart_basis_expand_pfc M T hL fam h m_c f
  have hD0_eq : ∀ (O : TorusSite m_c) (x : LatticeSite),
      D0 (Xsite O x) = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKD fam h x p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := hD0_raw
  have hr2_eq : ∀ O : TorusSite m_c,
      (r_vec O) ^ 2 = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, (freshKr fam h p.1 * freshKr fam h p.2) * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := hr2_raw
  have hS0_eq : ∀ O : TorusSite m_c,
      S0 O = ∑ a₁ : Fin M.dim, ∑ a₂ : Fin M.dim,
        ((∑' p : LatticeSite × LatticeSite, freshKS fam h p.1 p.2 * df O p.1 a₁ * df O p.2 a₂ : ℝ) : ℂ) •
        symProd (T a₁) (T a₂) := hS0_raw
  -- Now assemble the 3 pieces of `stepSchurFreshQuart`!
  let symQ : TorusSite m_c → (Fin 4 → LatticeSite) → ℝ := fun O v =>
    symQuarticTensor (dV O (v 0)) (dV O (v 1)) (dV O (v 2)) (dV O (v 3))
  have hsymQ_bd : ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ (O : TorusSite m_c) (v : Fin 4 → LatticeSite), |symQ O v| ≤ Mq := by
    let MT : ℝ := ∑ a : Fin M.dim, ∑ b : Fin M.dim, ∑ c : Fin M.dim, ∑ d : Fin M.dim,
      |symQuarticTensor (T a) (T b) (T c) (T d)|
    refine ⟨Bf ^ 4 * MT, by dsimp only [MT]; positivity, fun O v => ?_⟩
    dsimp only [symQ, dV]
    rw [symQuarticTensor_span_expand T (fun k => df O (v k))]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hstep : ∑ a : Fin 4 → Fin M.dim, |symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3)) *
        (∏ k : Fin 4, df O (v k) (a k))| ≤
        ∑ a : Fin 4 → Fin M.dim, Bf ^ 4 * |symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))| := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [abs_mul, mul_comm |symQuarticTensor _ _ _ _|, Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hm01 := mul_le_mul (hdf_le O (v 0) (a 0)) (hdf_le O (v 1) (a 1)) (abs_nonneg _) hBf_nn
      have hm012 := mul_le_mul hm01 (hdf_le O (v 2) (a 2)) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hm012 (hdf_le O (v 3) (a 3)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine hstep.trans_eq ?_
    rw [← Finset.mul_sum]; congr 1
    let eFin : (Fin 4 → Fin M.dim) ≃ Fin M.dim × Fin M.dim × Fin M.dim × Fin M.dim :=
      { toFun := fun a => (a 0, a 1, a 2, a 3)
        invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
        left_inv := fun a => by funext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [← eFin.symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Fintype.sum_prod_type]; rfl
  obtain ⟨Mq, hMq_nn, hsymQ_le⟩ := hsymQ_bd
  -- The `K` term.
  have hP1 : (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
        torusK fam h (m_c * L) i j * frobInner (D0 i) (D0 j)) =
      ∑ O : TorusSite m_c, ∑' v : Fin 4 → LatticeSite,
        (∑ o ∈ blockAnchorSites L (0, 0),
          ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) *
        symQ O v := by
    let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
      { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
          simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
          exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
            ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
        invFun := fun o =>
          have ho := mem_blockAnchorSites o.2
          (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
        left_inv := fun ⟨_, _⟩ => by ext <;> simp
        right_inv := fun ⟨⟨_, _⟩, hxy⟩ => by have := mem_blockAnchorSites hxy; ext <;> dsimp only <;> omega }
    have hblk_proj : ∀ (O : TorusSite m_c) (p : Fin L × Fin L),
        torusBlockProdEquiv_pfc m_c L (O, p) = Xsite O (eBlk p).1 := fun O p => by
      ext <;> dsimp only [torusBlockProdEquiv_pfc, Equiv.coe_fn_mk, Xsite, projTorus, latAdd, latScale, liftSite, eBlk] <;>
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
    rw [← (torusBlockProdEquiv_pfc m_c L).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun O _ => ?_
    have hstep1 : (∑ p : Fin L × Fin L, ∑ j : TorusSite (m_c * L),
          torusK fam h (m_c * L) (torusBlockProdEquiv_pfc m_c L (O, p)) j *
            frobInner (D0 (torusBlockProdEquiv_pfc m_c L (O, p))) (D0 j)) =
        ∑ o ∈ blockAnchorSites L (0, 0), ∑' j₀ : LatticeSite,
          fam.K h o j₀ * frobInner (D0 (Xsite O o)) (D0 (Xsite O j₀)) := by
      rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hblk_proj O p]
      dsimp only [Xsite]
      rw [torusK_apply_eq_tsum_lift_pfc hL fam h m_c (fun j => frobInner (D0 (Xsite O (eBlk p).1)) (D0 j))]
      let eSh : LatticeSite ≃ LatticeSite :=
        { toFun := fun j₀ => latAdd (latScale (L : ℤ) (liftSite O)) j₀
          invFun := fun y => (y.1 - (L : ℤ) * (liftSite O).1, y.2 - (L : ℤ) * (liftSite O).2)
          left_inv := fun ⟨_, _⟩ => by simp [latAdd, latScale]
          right_inv := fun ⟨_, _⟩ => by simp [latAdd, latScale] }
      rw [← eSh.tsum_eq]
      refine tsum_congr fun j₀ => ?_
      dsimp only [eSh, Equiv.coe_fn_mk]
      have h1 : latAdd (latScale (L : ℤ) (liftSite O)) (eBlk p).1 = latAdd (eBlk p).1 (latScale (L : ℤ) (liftSite O)) := by
        unfold latAdd; ext <;> ring
      have h2 : latAdd (latScale (L : ℤ) (liftSite O)) j₀ = latAdd j₀ (latScale (L : ℤ) (liftSite O)) := by
        unfold latAdd; ext <;> ring
      rw [h1, h2, (fam_trans_inv hL fam h).1 (latScale (L : ℤ) (liftSite O)) (eBlk p).1 j₀, ← h1, ← h2]
    rw [hstep1]
    have hprod_o_abs : ∀ o ∈ blockAnchorSites L (0, 0),
        Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
          |fam.K h o p.1 * (freshKD fam h o (p.2 0) (p.2 1) * freshKD fam h p.1 (p.2 2) (p.2 3)) * symQ O p.2|) := fun o ho => by
      have hK_dom := (K_KD_weighted_tsum_le_pfc hL fam h o ho).1
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_) (hK_dom.mul_right Mq)
      rw [abs_mul, abs_mul, abs_mul]
      have h1 : |fam.K h o p.1| * (|freshKD fam h o (p.2 0) (p.2 1)| * |freshKD fam h p.1 (p.2 2) (p.2 3)|) ≤
          |fam.K h o p.1| * (|freshKD fam h o (p.2 0) (p.2 1)| *
            Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 0) + latDist (0, 0) (p.2 1)))) *
          (|freshKD fam h p.1 (p.2 2) (p.2 3)| *
            Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 2) + latDist (0, 0) (p.2 3)))) := by
        have he1 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 0) + latDist (0, 0) (p.2 1))) :=
          Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
        have he2 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 2) + latDist (0, 0) (p.2 3))) :=
          Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
        have h12 : |freshKD fam h o (p.2 0) (p.2 1)| * |freshKD fam h p.1 (p.2 2) (p.2 3)| ≤
            (|freshKD fam h o (p.2 0) (p.2 1)| * Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 0) + latDist (0, 0) (p.2 1)))) *
            (|freshKD fam h p.1 (p.2 2) (p.2 3)| * Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (p.2 2) + latDist (0, 0) (p.2 3)))) :=
          mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) he1) (le_mul_of_one_le_right (abs_nonneg _) he2)
            (abs_nonneg _) (by positivity)
        calc |fam.K h o p.1| * (|freshKD fam h o (p.2 0) (p.2 1)| * |freshKD fam h p.1 (p.2 2) (p.2 3)|)
            ≤ |fam.K h o p.1| * ((|freshKD fam h o (p.2 0) (p.2 1)| * _) * (|freshKD fam h p.1 (p.2 2) (p.2 3)| * _)) :=
              mul_le_mul_of_nonneg_left h12 (abs_nonneg _)
          _ = _ := by ring
      exact mul_le_mul h1 (hsymQ_le O p.2) (abs_nonneg _) (by positivity)
    have hprod_o : ∀ o ∈ blockAnchorSites L (0, 0),
        Summable (fun p : LatticeSite × (Fin 4 → LatticeSite) =>
          fam.K h o p.1 * (freshKD fam h o (p.2 0) (p.2 1) * freshKD fam h p.1 (p.2 2) (p.2 3)) * symQ O p.2) := fun o ho =>
      Summable.of_abs (hprod_o_abs o ho)
    have hsw_o : ∀ o ∈ blockAnchorSites L (0, 0),
        (∑' j₀ : LatticeSite, fam.K h o j₀ * frobInner (D0 (Xsite O o)) (D0 (Xsite O j₀))) =
        ∑' v : Fin 4 → LatticeSite,
          (∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) *
          symQ O v := fun o ho => by
      have hexp : ∀ j₀ : LatticeSite,
          fam.K h o j₀ * frobInner (D0 (Xsite O o)) (D0 (Xsite O j₀)) =
          ∑' v : Fin 4 → LatticeSite,
            fam.K h o j₀ * (freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) * symQ O v := fun j₀ => by
        rw [hD0_eq O o, hD0_eq O j₀,
          frobInner_symProd_tsum_pfc T (df O) Bf (hdf_le O) (fun p => freshKD fam h o p.1 p.2)
            (fun q => freshKD fam h j₀ q.1 q.2) (hKD_abs o) (hKD_abs j₀), ← tsum_mul_left]
        exact tsum_congr fun v => by ring
      simp_rw [hexp]
      let fK : LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun j₀ v =>
        fam.K h o j₀ * (freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) * symQ O v
      have hcomm : (∑' j₀ : LatticeSite, ∑' v : Fin 4 → LatticeSite, fK j₀ v) =
          ∑' v : Fin 4 → LatticeSite, ∑' j₀ : LatticeSite, fK j₀ v :=
        (Summable.tsum_comm' (f := fK) (hprod_o o ho) (fun j₀ => (hprod_o o ho).prod_factor j₀)
          (fun v => (hprod_o o ho).prod_symm.prod_factor v)).symm
      change (∑' j₀, ∑' v, fK j₀ v) = _
      rw [hcomm]
      refine tsum_congr fun v => ?_
      dsimp only [fK]; rw [← tsum_mul_right]; exact tsum_congr fun j₀ => by ring
    rw [Finset.sum_congr rfl hsw_o]
    have hsum_v : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun v : Fin 4 → LatticeSite =>
        (∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) * symQ O v) := fun o ho => by
      have hm := summable_tsum_of_abs_pfc (f := fun p : (Fin 4 → LatticeSite) × LatticeSite =>
        fam.K h o p.2 * (freshKD fam h o (p.1 0) (p.1 1) * freshKD fam h p.2 (p.1 2) (p.1 3)) * symQ O p.1)
        (hprod_o_abs o ho).prod_symm
      refine hm.congr fun v => ?_
      rw [← tsum_mul_right]; exact tsum_congr fun j₀ => by ring
    rw [← Summable.tsum_finsetSum hsum_v]
    refine tsum_congr fun v => by rw [Finset.sum_mul]
  -- The `Qᵀ Q` term.
  have hP2 : (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
        (∑ O : TorusSite m_c, torusQ smoothL5Profile1D L m_c O i * torusQ smoothL5Profile1D L m_c O j) *
          frobInner (D0 i) (D0 j)) =
      ∑ O : TorusSite m_c, ∑' v : Fin 4 → LatticeSite,
        (∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) *
        symQ O v := by
    have hreord : (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
          (∑ O : TorusSite m_c, torusQ smoothL5Profile1D L m_c O i * torusQ smoothL5Profile1D L m_c O j) *
            frobInner (D0 i) (D0 j)) =
        ∑ O : TorusSite m_c, ∑ i : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O i *
          ∑ j : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O j * frobInner (D0 i) (D0 j) := by
      simp_rw [Finset.sum_mul]
      trans ∑ i : TorusSite (m_c * L), ∑ O : TorusSite m_c, ∑ j : TorusSite (m_c * L),
          torusQ smoothL5Profile1D L m_c O i * torusQ smoothL5Profile1D L m_c O j * frobInner (D0 i) (D0 j)
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hreord]
    refine Finset.sum_congr rfl fun O _ => ?_
    have hq1 : (∑ i : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O i *
          ∑ j : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O j * frobInner (D0 i) (D0 j)) =
        ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          frobInner (D0 (Xsite O o₁)) (D0 (Xsite O o₂)) := by
      have hA := torusQ_sum_eq_blockAnchor_pfc (L := L) (m := m_c) O
        (fun i => ∑ j : TorusSite (m_c * L), torusQ smoothL5Profile1D L m_c O j * frobInner (D0 i) (D0 j))
      simp only [smul_eq_mul] at hA; rw [hA]
      refine Finset.sum_congr rfl fun o₁ _ => ?_
      have hB := torusQ_sum_eq_blockAnchor_pfc (L := L) (m := m_c) O
        (fun j => frobInner (D0 (Xsite O o₁)) (D0 j))
      simp only [smul_eq_mul] at hB; rw [hB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun o₂ _ => by ring
    rw [hq1]
    have hs_o12 : ∀ o₁ o₂ : LatticeSite, Summable (fun v : Fin 4 → LatticeSite =>
        (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
          freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v) := fun o₁ o₂ => by
      obtain ⟨sp, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (hKD_abs o₁) (hKD_abs o₂)
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_)
        ((sp.mul_left (|blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂|)).mul_right Mq))
      rw [abs_mul, abs_mul, abs_mul]
      have hm := mul_le_mul_of_nonneg_left (hsymQ_le O v) (show (0 : ℝ) ≤
        |blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂| *
        |freshKD fam h o₁ (v 0) (v 1)| * |freshKD fam h o₂ (v 2) (v 3)| by positivity)
      linarith
    have hexp12 : ∀ o₁ ∈ blockAnchorSites L (0, 0), ∀ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        frobInner (D0 (Xsite O o₁)) (D0 (Xsite O o₂)) =
        ∑' v : Fin 4 → LatticeSite,
          (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v := fun o₁ _ o₂ _ => by
      rw [hD0_eq O o₁, hD0_eq O o₂,
        frobInner_symProd_tsum_pfc T (df O) Bf (hdf_le O) (fun p => freshKD fam h o₁ p.1 p.2)
          (fun q => freshKD fam h o₂ q.1 q.2) (hKD_abs o₁) (hKD_abs o₂), ← tsum_mul_left]
      exact tsum_congr fun v => by ring
    rw [Finset.sum_congr rfl fun o₁ ho₁ => Finset.sum_congr rfl fun o₂ ho₂ => hexp12 o₁ ho₁ o₂ ho₂]
    have hinner : ∀ o₁ ∈ blockAnchorSites L (0, 0),
        (∑ o₂ ∈ blockAnchorSites L (0, 0), ∑' v : Fin 4 → LatticeSite,
          (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v) =
        ∑' v : Fin 4 → LatticeSite,
          ∑ o₂ ∈ blockAnchorSites L (0, 0),
            (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
              freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v := fun o₁ _ =>
      (Summable.tsum_finsetSum fun o₂ _ => hs_o12 o₁ o₂).symm
    rw [Finset.sum_congr rfl hinner,
      ← Summable.tsum_finsetSum fun o₁ _ => summable_sum fun o₂ _ => hs_o12 o₁ o₂]
    refine tsum_congr fun v => ?_
    simp_rw [← Finset.sum_mul]
  -- The `2 ⟨r_vec², S0⟩ - ‖S0‖²` term.
  have hP3 : (∑ O : TorusSite m_c, (2 * frobInner ((r_vec O) ^ 2) (S0 O) - frobNormSq (S0 O))) =
      ∑ O : TorusSite m_c, ∑' v : Fin 4 → LatticeSite,
        (2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
          freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v := by
    refine Finset.sum_congr rfl fun O _ => ?_
    have hKr2_abs : Summable (fun p : LatticeSite × LatticeSite => |freshKr fam h p.1 * freshKr fam h p.2|) :=
      ((hKr_abs.mul_of_nonneg hKr_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
        fun p => (abs_mul _ _).symm)
    have hA : frobInner ((r_vec O) ^ 2) (S0 O) =
        ∑' v : Fin 4 → LatticeSite,
          (freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v := by
      rw [hr2_eq O, hS0_eq O,
        frobInner_symProd_tsum_pfc T (df O) Bf (hdf_le O)
          (fun p => freshKr fam h p.1 * freshKr fam h p.2) (fun q => freshKS fam h q.1 q.2) hKr2_abs hKS_abs]
    have hB : frobNormSq (S0 O) =
        ∑' v : Fin 4 → LatticeSite, (freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v := by
      change frobInner (S0 O) (S0 O) = _
      rw [hS0_eq O,
        frobInner_symProd_tsum_pfc T (df O) Bf (hdf_le O)
          (fun p => freshKS fam h p.1 p.2) (fun q => freshKS fam h q.1 q.2) hKS_abs hKS_abs]
    have hsA : Summable (fun v : Fin 4 → LatticeSite =>
        2 * ((freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v)) := by
      obtain ⟨sp, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hKr2_abs hKS_abs
      refine (Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_) (sp.mul_right Mq))).mul_left 2
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hsymQ_le O v) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsB : Summable (fun v : Fin 4 → LatticeSite =>
        (freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v) := by
      obtain ⟨sp, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hKS_abs hKS_abs
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_) (sp.mul_right Mq))
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hsymQ_le O v) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hA, hB, ← tsum_mul_left, ← hsA.tsum_sub hsB]
    exact tsum_congr fun v => by ring
  -- Combine all 3 pieces!
  have hstep_exp : stepSchurFreshQuart M fam m s r V =
      (1 / 8 : ℝ) * (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
          torusK fam h (m_c * L) i j * frobInner (D0 i) (D0 j)) +
      (1 / 8 : ℝ) * (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
          (∑ O : TorusSite m_c, torusQ smoothL5Profile1D L m_c O i * torusQ smoothL5Profile1D L m_c O j) *
            frobInner (D0 i) (D0 j)) +
      (1 / 8 : ℝ) * (∑ O : TorusSite m_c, (2 * frobInner ((r_vec O) ^ 2) (S0 O) - frobNormSq (S0 O))) := by
    unfold stepSchurFreshQuart
    dsimp only []
    have hsplitA : (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
          (torusK fam h (m_c * L) i j +
            ∑ w : TorusSite m_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j) *
            frobInner (D0 i) (D0 j)) =
        (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L), torusK fam h (m_c * L) i j * frobInner (D0 i) (D0 j)) +
        (∑ i : TorusSite (m_c * L), ∑ j : TorusSite (m_c * L),
          (∑ w : TorusSite m_c, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j) *
            frobInner (D0 i) (D0 j)) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    change (∑ i, ∑ j, (torusK fam h (m_c * L) i j +
        ∑ w, torusQ smoothL5Profile1D L m_c w i * torusQ smoothL5Profile1D L m_c w j) *
          frobInner (D0 i) (D0 j)) / 8 +
      (1 / 8 : ℝ) * ∑ O, (2 * frobInner ((r_vec O) ^ 2) (S0 O) - frobNormSq (S0 O)) = _
    rw [hsplitA]; ring
  rw [hstep_exp, hP1, hP2, hP3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun O _ => ?_
  have hs1 : Summable (fun v : Fin 4 → LatticeSite =>
      (1 / 8 : ℝ) * ((∑ o ∈ blockAnchorSites L (0, 0),
        ∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)) * symQ O v)) := by
    refine (summable_sum fun o ho => ?_).mul_left (1 / 8 : ℝ) |>.congr fun v => by rw [Finset.sum_mul]
    have hK_dom := (K_KD_weighted_tsum_le_pfc hL fam h o ho).1
    have hmarg : Summable (fun v : Fin 4 → LatticeSite =>
        ∑' j₀ : LatticeSite, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| *
          Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1)))) *
          (|freshKD fam h j₀ (v 2) (v 3)| *
          Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 2) + latDist (0, 0) (v 3))))) :=
      ((summable_prod_of_nonneg (fun _ => by positivity)).mp hK_dom.prod_symm).2
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_) (hmarg.mul_right Mq))
    rw [abs_mul]
    have hsr : Summable (fun j₀ : LatticeSite => ‖fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j₀ => ?_) (hK_dom.prod_symm.prod_factor v)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have he1 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1))) :=
        Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
      have he2 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 2) + latDist (0, 0) (v 3))) :=
        Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
      have hm1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg (freshKD fam h o (v 0) (v 1))) he1) (abs_nonneg (fam.K h o j₀))
      have hm2 := mul_le_mul hm1 (le_mul_of_one_le_right (abs_nonneg (freshKD fam h j₀ (v 2) (v 3))) he2)
        (abs_nonneg (freshKD fam h j₀ (v 2) (v 3))) (by positivity)
      simpa only [Prod.swap_prod_mk] using hm2
    have h1 : |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| ≤
        ∑' j₀ : LatticeSite, |fam.K h o j₀| * (|freshKD fam h o (v 0) (v 1)| *
          Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1)))) *
          (|freshKD fam h j₀ (v 2) (v 3)| *
          Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 2) + latDist (0, 0) (v 3)))) := by
      have hn : |∑' j₀ : LatticeSite, fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| ≤
          ∑' j₀ : LatticeSite, |fam.K h o j₀ * freshKD fam h o (v 0) (v 1) * freshKD fam h j₀ (v 2) (v 3)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsr
      refine hn.trans ((hsr.congr fun _ => Real.norm_eq_abs _).tsum_le_tsum (fun j₀ => ?_)
        (hK_dom.prod_symm.prod_factor v))
      rw [abs_mul, abs_mul]
      have he1 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 0) + latDist (0, 0) (v 1))) :=
        Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
      have he2 : 1 ≤ Real.exp ((3 * fam.m_op / 8) * (latDist (0, 0) (v 2) + latDist (0, 0) (v 3))) :=
        Real.one_le_exp (mul_nonneg (by linarith [fam.hm_op]) (add_nonneg (by unfold latDist; positivity) (by unfold latDist; positivity)))
      have hm1 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg (freshKD fam h o (v 0) (v 1))) he1) (abs_nonneg (fam.K h o j₀))
      exact mul_le_mul hm1 (le_mul_of_one_le_right (abs_nonneg (freshKD fam h j₀ (v 2) (v 3))) he2)
        (abs_nonneg (freshKD fam h j₀ (v 2) (v 3))) (by positivity)
    exact mul_le_mul h1 (hsymQ_le O v) (abs_nonneg _) (tsum_nonneg fun _ => by positivity)
  have hs2 : Summable (fun v : Fin 4 → LatticeSite =>
      (1 / 8 : ℝ) * ((∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
        blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
        freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v)) := by
    have hinner : Summable (fun v : Fin 4 → LatticeSite =>
        ∑ o₁ ∈ blockAnchorSites L (0, 0), ∑ o₂ ∈ blockAnchorSites L (0, 0),
          (blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂ *
            freshKD fam h o₁ (v 0) (v 1) * freshKD fam h o₂ (v 2) (v 3)) * symQ O v) := by
      refine summable_sum fun o₁ _ => summable_sum fun o₂ _ => ?_
      obtain ⟨sp, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) (hKD_abs o₁) (hKD_abs o₂)
      refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_)
        ((sp.mul_left (|blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂|)).mul_right Mq))
      rw [abs_mul, abs_mul, abs_mul]
      have hm := mul_le_mul_of_nonneg_left (hsymQ_le O v) (show (0 : ℝ) ≤
        |blockAvgKernel smoothL5Profile1D L (0, 0) o₁ * blockAvgKernel smoothL5Profile1D L (0, 0) o₂| *
        |freshKD fam h o₁ (v 0) (v 1)| * |freshKD fam h o₂ (v 2) (v 3)| by positivity)
      linarith
    refine (hinner.mul_left (1 / 8 : ℝ)).congr fun v => ?_
    congr 1; simp_rw [← Finset.sum_mul]
  have hs3 : Summable (fun v : Fin 4 → LatticeSite =>
      (1 / 8 : ℝ) * ((2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
        freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)) * symQ O v)) := by
    have hKr2_abs : Summable (fun p : LatticeSite × LatticeSite => |freshKr fam h p.1 * freshKr fam h p.2|) :=
      ((hKr_abs.mul_of_nonneg hKr_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr fun p => (abs_mul _ _).symm)
    obtain ⟨sp1, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hKr2_abs hKS_abs
    obtain ⟨sp2, _⟩ := pair_tsum_fin4_nonneg_pfc (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) hKS_abs hKS_abs
    refine ((Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun v => ?_)
        (((sp1.mul_left 2).add sp2).mul_right Mq))).mul_left (1 / 8 : ℝ))
    rw [abs_mul]
    have h1 : |2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) -
        freshKS fam h (v 0) (v 1) * freshKS fam h (v 2) (v 3)| ≤
        2 * (|freshKr fam h (v 0) * freshKr fam h (v 1)| * |freshKS fam h (v 2) (v 3)|) +
        |freshKS fam h (v 0) (v 1)| * |freshKS fam h (v 2) (v 3)| := by
      refine (abs_sub _ _).trans ?_
      rw [show 2 * freshKr fam h (v 0) * freshKr fam h (v 1) * freshKS fam h (v 2) (v 3) =
        2 * ((freshKr fam h (v 0) * freshKr fam h (v 1)) * freshKS fam h (v 2) (v 3)) by ring,
        abs_mul 2, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_mul (freshKr fam h (v 0) * freshKr fam h (v 1)),
        abs_mul (freshKS fam h (v 0) (v 1))]
    exact mul_le_mul h1 (hsymQ_le O v) (abs_nonneg _) (by positivity)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3]
  refine tsum_congr fun v => ?_
  change _ = S4_fresh_coeff fam h v * symQuarticTensor
    ((∑ a : Fin M.dim, (f (O + projTorus m_c (v 0)) a : ℂ) • T a) - ∑ a : Fin M.dim, (f O a : ℂ) • T a)
    ((∑ a : Fin M.dim, (f (O + projTorus m_c (v 1)) a : ℂ) • T a) - ∑ a : Fin M.dim, (f O a : ℂ) • T a)
    ((∑ a : Fin M.dim, (f (O + projTorus m_c (v 2)) a : ℂ) • T a) - ∑ a : Fin M.dim, (f O a : ℂ) • T a)
    ((∑ a : Fin M.dim, (f (O + projTorus m_c (v 3)) a : ℂ) • T a) - ∑ a : Fin M.dim, (f O a : ℂ) • T a)
  rw [hdV_eq O (v 0), hdV_eq O (v 1), hdV_eq O (v 2), hdV_eq O (v 3)]
  unfold S4_fresh_coeff; dsimp only [symQ]; ring

/-- **Generalized Exact Zero-Winding Torus Substitution Identity for `evalTorusQuart` (`n = 4`):**
holds for ANY decay rate `0 ≤ σ` (in particular `σ = fam.m_op / 4`)! -/
public theorem evalTorusQuart_subst_eq_gen {L d : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m : ℕ) [NeZero m]
    {σ : ℝ} (hσ : 0 ≤ σ)
    (c4 : (Fin 4 → Fin d) → FullPathCoeffSpace 4 σ)
    (hcoeff_eq : ∀ (a : Fin 4 → Fin d) (u : Fin 4 → LatticeSite),
      (fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4 a)).coeff u =
        fullHigherSubstCoeff L 4 (fam.P h) (0, 0) (fun _ => c4 a) u)
    (f : TorusSite m → Fin d → ℝ) :
    let Pf : TorusSite (m * L) → Fin d → ℝ :=
      fun x a => ∑ Y : TorusSite m, torusP fam h m x Y * f Y a
    evalTorusQuart (m * L) c4 Pf =
      evalTorusQuart m (fun a => fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4 a)) f := by
  intro Pf
  unfold evalTorusQuart
  rw [← (torusBlockProdEquiv_pfc m L).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun O _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
      invFun := fun o =>
        have ho := mem_blockAnchorSites o.2
        (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, hxy⟩ => by have := mem_blockAnchorSites hxy; ext <;> dsimp only <;> omega }
  have hblk_proj : ∀ p : Fin L × Fin L,
      torusBlockProdEquiv_pfc m L (O, p) =
        projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) (eBlk p).1) := fun p => by
    ext <;> dsimp only [torusBlockProdEquiv_pfc, Equiv.coe_fn_mk, projTorus, latAdd, latScale, liftSite, eBlk] <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
  have hsum_blk : (∑ p : Fin L × Fin L, ∑' r : Fin 4 → LatticeSite,
        (c4 a).coeff r * ∏ k : Fin 4, (Pf (torusBlockProdEquiv_pfc m L (O, p) + projTorus (m * L) (r k)) (a k) -
          Pf (torusBlockProdEquiv_pfc m L (O, p)) (a k))) =
      ∑ o ∈ blockAnchorSites L (0, 0), ∑' r : Fin 4 → LatticeSite,
        (c4 a).coeff r * ∏ k : Fin 4,
          (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
           Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k)) := by
    rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
    refine Finset.sum_congr rfl fun p _ => by rw [hblk_proj p]
  rw [hsum_blk]
  let B : ℝ := ∑ Y : TorusSite m, ∑ b : Fin d, |f Y b|
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hf_le : ∀ (Y : TorusSite m) (b : Fin d), |f Y b| ≤ B := fun Y b =>
    (Finset.single_le_sum (f := fun b' : Fin d => |f Y b'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun Y' : TorusSite m => ∑ b' : Fin d, |f Y' b'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ Y))
  have hdiff_f : ∀ (Y : TorusSite m) (b : Fin d), |f (O + Y) b - f O b| ≤ 2 * B := fun Y b =>
    (abs_sub _ _).trans (by linarith [hf_le (O + Y) b, hf_le O b])
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) ∧
      ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 := fun x => by
    have hts := fam_P_exp_tsum_pfc fam h x
    have ha : Summable (fun y : LatticeSite => |fam.P h x y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
    exact ⟨ha, (ha.tsum_le_tsum (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1).trans hts.2⟩
  have hsd_abs : ∀ (o r : LatticeSite),
      Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) ∧
      ∑' u : LatticeSite, |substKerDiff (fam.P h) o r u| ≤ 2 * fam.C0 := fun o r => by
    have h1 := hP_abs (o.1 + r.1, o.2 + r.2); have h2 := hP_abs o
    have hs : Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r u|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_sub _ _) (h1.1.add h2.1)
    refine ⟨hs, (hs.tsum_le_tsum (fun u => abs_sub _ _) (h1.1.add h2.1)).trans ?_⟩
    rw [h1.1.tsum_add h2.1]; linarith [h1.2, h2.2]
  have hsubst_shift : ∀ (o r u : LatticeSite),
      substKerDiff (fam.P h) (latAdd (latScale (L : ℤ) (liftSite O)) o) r (latAdd (liftSite O) u) =
      substKerDiff (fam.P h) o r u := fun o r u => by
    unfold substKerDiff
    have h1 : ((latAdd (latScale (L : ℤ) (liftSite O)) o).1 + r.1,
        (latAdd (latScale (L : ℤ) (liftSite O)) o).2 + r.2) =
        latAdd (o.1 + r.1, o.2 + r.2) (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h2 : latAdd (latScale (L : ℤ) (liftSite O)) o =
        latAdd o (latScale (L : ℤ) (liftSite O)) := by ext <;> simp [latAdd] <;> ring
    have h3 : latAdd (liftSite O) u = latAdd u (liftSite O) := by ext <;> simp [latAdd] <;> ring
    rw [h1, h2, h3, (fam_trans_inv hL fam h).2.2 (liftSite O) (o.1 + r.1, o.2 + r.2) u,
      (fam_trans_inv hL fam h).2.2 (liftSite O) o u]
  have hPf_diff : ∀ (o r : LatticeSite) (b : Fin d),
      Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) r) b -
      Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) b =
      ∑' u : LatticeSite, substKerDiff (fam.P h) o r u * (f (O + projTorus m u) b - f O b) := fun o r b => by
    rw [← projTorus_add_pfc]
    have h1 := torusP_diff_eq_tsum_substKerDiff_pfc hL fam h m (fun Y => f Y b) (liftSite O)
      (latAdd (latScale (L : ℤ) (liftSite O)) o) r
    have hO : projTorus m (liftSite O) = O := by
      rcases O with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
    rw [hO] at h1
    change _ = _
    rw [h1]; exact tsum_congr fun u => by rw [hsubst_shift o r u]
  have hc4_abs : Summable (fun r : Fin 4 → LatticeSite => |(c4 a).coeff r|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun r => by
      have hp : 0 ≤ pathParam r := by linarith [pathParam_ge_one r]
      have h1 : 1 ≤ pathWeight σ (pathParam r) := by
        unfold pathWeight; have := Real.one_le_exp (mul_nonneg hσ hp); nlinarith
      exact le_mul_of_one_le_right (abs_nonneg _) h1) (c4 a).summable
  have h4prod_abs : ∀ (o : LatticeSite) (r : Fin 4 → LatticeSite),
      Summable (fun u : Fin 4 → LatticeSite => |higherSubstKernel 4 (fam.P h) (0, 0) o r u|) ∧
      ∑' u : Fin 4 → LatticeSite, |higherSubstKernel 4 (fam.P h) (0, 0) o r u| ≤ (2 * fam.C0) ^ 4 := fun o r => by
    obtain ⟨hs, heq⟩ := tsum_fin4_prod_pfc (hsd_abs o (r 0)).1 (hsd_abs o (r 1)).1 (hsd_abs o (r 2)).1 (hsd_abs o (r 3)).1
    have hrew : ∀ u : Fin 4 → LatticeSite,
        |higherSubstKernel 4 (fam.P h) (0, 0) o r u| =
        |substKerDiff (fam.P h) o (r 0) (u 0) * substKerDiff (fam.P h) o (r 1) (u 1) *
         substKerDiff (fam.P h) o (r 2) (u 2) * substKerDiff (fam.P h) o (r 3) (u 3)| := fun u => by
      unfold higherSubstKernel; rw [Fin.prod_univ_four]; simp only [zero_add]
    refine ⟨hs.congr fun u => (hrew u).symm, ?_⟩
    rw [tsum_congr hrew, heq]
    have hC0 : 0 ≤ 2 * fam.C0 := by linarith [fam.hC0]
    have hm01 := mul_le_mul (hsd_abs o (r 0)).2 (hsd_abs o (r 1)).2 (tsum_nonneg fun _ => abs_nonneg _) hC0
    have hm012 := mul_le_mul hm01 (hsd_abs o (r 2)).2 (tsum_nonneg fun _ => abs_nonneg _) (by positivity)
    exact (mul_le_mul hm012 (hsd_abs o (r 3)).2 (tsum_nonneg fun _ => abs_nonneg _) (by positivity)).trans_eq (by ring)
  let eFin4 : (Fin 4 → LatticeSite) ≃ LatticeSite × LatticeSite × LatticeSite × LatticeSite :=
    { toFun := fun u => (u 0, u 1, u 2, u 3)
      invFun := fun t k => match k with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2.1 | ⟨3, _⟩ => t.2.2.2
      left_inv := fun u => by funext k; fin_cases k <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h4prod_eq : ∀ (o : LatticeSite) (r : Fin 4 → LatticeSite),
      (∏ k : Fin 4,
        (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
         Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k))) =
      ∑' u : Fin 4 → LatticeSite,
        higherSubstKernel 4 (fam.P h) (0, 0) o r u *
        ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := fun o r => by
    rw [Fin.prod_univ_four, hPf_diff o (r 0) (a 0), hPf_diff o (r 1) (a 1),
      hPf_diff o (r 2) (a 2), hPf_diff o (r 3) (a 3)]
    let g : Fin 4 → LatticeSite → ℝ := fun k u =>
      substKerDiff (fam.P h) o (r k) u * (f (O + projTorus m u) (a k) - f O (a k))
    have hg_abs : ∀ k : Fin 4, Summable (fun u : LatticeSite => |g k u|) := fun k =>
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
        dsimp only [g]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_f _ _) (abs_nonneg _))
        ((hsd_abs o (r k)).1.mul_right (2 * B))
    obtain ⟨_, heq23⟩ := tsum_prod_mul_pfc (hg_abs 2) (hg_abs 3)
    have h23_abs : Summable (fun t : LatticeSite × LatticeSite => |g 2 t.1 * g 3 t.2|) :=
      ((hg_abs 2).mul_of_nonneg (hg_abs 3) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr fun t => (abs_mul _ _).symm
    obtain ⟨_, heq123⟩ := tsum_prod_mul_pfc (hg_abs 1) h23_abs
    have h123_abs : Summable (fun t : LatticeSite × LatticeSite × LatticeSite => |g 1 t.1 * (g 2 t.2.1 * g 3 t.2.2)|) :=
      ((hg_abs 1).mul_of_nonneg h23_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr fun t => (abs_mul _ _).symm
    obtain ⟨_, heq0123⟩ := tsum_prod_mul_pfc (hg_abs 0) h123_abs
    rw [← eFin4.symm.tsum_eq]
    have hrew : (fun t : LatticeSite × LatticeSite × LatticeSite × LatticeSite =>
        higherSubstKernel 4 (fam.P h) (0, 0) o r (eFin4.symm t) *
        ∏ k : Fin 4, (f (O + projTorus m (eFin4.symm t k)) (a k) - f O (a k))) =
        fun t => g 0 t.1 * (g 1 t.2.1 * (g 2 t.2.2.1 * g 3 t.2.2.2)) := by
      ext t; unfold higherSubstKernel; rw [Fin.prod_univ_four, Fin.prod_univ_four]
      simp only [eFin4, Equiv.coe_fn_symm_mk, zero_add, Prod.mk.eta, g]; ring
    rw [hrew, heq0123, heq123, heq23]; dsimp only [g]; ring
  have hprod_abs : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (Fin 4 → LatticeSite) =>
        |(c4 a).coeff p.1 * higherSubstKernel 4 (fam.P h) (0, 0) o p.1 p.2|) := fun o _ => by
    refine (summable_prod_of_nonneg (fun _ => abs_nonneg _)).mpr ⟨fun r => ?_, ?_⟩
    · simp_rw [abs_mul]; exact (h4prod_abs o r).1.mul_left _
    · refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => abs_nonneg _) (fun r => ?_)
        (hc4_abs.mul_right ((2 * fam.C0) ^ 4))
      simp_rw [abs_mul, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (h4prod_abs o r).2 (abs_nonneg _)
  have hprod_f_abs : ∀ o ∈ blockAnchorSites L (0, 0),
      Summable (fun p : (Fin 4 → LatticeSite) × (Fin 4 → LatticeSite) =>
        |(c4 a).coeff p.1 * (higherSubstKernel 4 (fam.P h) (0, 0) o p.1 p.2 *
          ∏ k : Fin 4, (f (O + projTorus m (p.2 k)) (a k) - f O (a k)))|) := fun o ho => by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
      ((hprod_abs o ho).mul_right ((2 * B) ^ 4))
    rw [abs_mul, abs_mul, ← mul_assoc, ← abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
    have hm01 := mul_le_mul (hdiff_f (projTorus m (p.2 0)) (a 0)) (hdiff_f (projTorus m (p.2 1)) (a 1)) (abs_nonneg _) (by positivity)
    have hm012 := mul_le_mul hm01 (hdiff_f (projTorus m (p.2 2)) (a 2)) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hm012 (hdiff_f (projTorus m (p.2 3)) (a 3)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hswap : ∀ o ∈ blockAnchorSites L (0, 0),
      (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r *
        ∏ k : Fin 4,
          (Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o) + projTorus (m * L) (r k)) (a k) -
           Pf (projTorus (m * L) (latAdd (latScale (L : ℤ) (liftSite O)) o)) (a k))) =
      ∑' u : Fin 4 → LatticeSite,
        (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
        ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := fun o ho => by
    simp_rw [h4prod_eq o]
    have hp := Summable.of_abs (hprod_f_abs o ho)
    have hL : (∑' r, (c4 a).coeff r * ∑' u, higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) =
        ∑' r, ∑' u, (c4 a).coeff r * (higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) :=
      tsum_congr fun r => tsum_mul_left.symm
    have hcomm := Summable.tsum_comm' hp (fun r => hp.prod_factor r) (fun u => hp.prod_symm.prod_factor u)
    rw [hL, hcomm.symm]
    refine tsum_congr fun u => ?_
    have hfac : (fun r => (c4 a).coeff r * (higherSubstKernel 4 (fam.P h) (0, 0) o r u *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)))) =
        fun r => ((c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
          ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k)) := by ext r; ring
    rw [hfac, tsum_mul_right]
  rw [Finset.sum_congr rfl hswap]
  have hs_o_u : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun u : Fin 4 → LatticeSite =>
      (∑' r : Fin 4 → LatticeSite, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u) *
      ∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))) := fun o ho => by
    have hmarg : Summable (fun u : Fin 4 → LatticeSite =>
        ∑' r : Fin 4 → LatticeSite, |(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u|) :=
      ((summable_prod_of_nonneg (fun _ => abs_nonneg _)).mp (hprod_abs o ho).prod_symm).2
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => ?_)
      (hmarg.mul_right ((2 * B) ^ 4)))
    rw [abs_mul]
    have h1 : |∑' r, (c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u| ≤
        ∑' r, |(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u| := by
      have hn : Summable (fun r => ‖(c4 a).coeff r * higherSubstKernel 4 (fam.P h) (0, 0) o r u‖) :=
        ((hprod_abs o ho).prod_symm.prod_factor u).congr fun r => (Real.norm_eq_abs _).symm
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hn
    have h2 : |∏ k : Fin 4, (f (O + projTorus m (u k)) (a k) - f O (a k))| ≤ (2 * B) ^ 4 := by
      rw [Fin.prod_univ_four, abs_mul, abs_mul, abs_mul]
      have hm01 := mul_le_mul (hdiff_f (projTorus m (u 0)) (a 0)) (hdiff_f (projTorus m (u 1)) (a 1)) (abs_nonneg _) (by positivity)
      have hm012 := mul_le_mul hm01 (hdiff_f (projTorus m (u 2)) (a 2)) (abs_nonneg _) (by positivity)
      exact (mul_le_mul hm012 (hdiff_f (projTorus m (u 3)) (a 3)) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    exact mul_le_mul h1 h2 (abs_nonneg _) (tsum_nonneg fun _ => abs_nonneg _)
  rw [← Summable.tsum_finsetSum hs_o_u]
  refine tsum_congr fun u => by rw [← Finset.sum_mul, hcoeff_eq a u]; rfl

private lemma fullHigherSubstOp_weightedL1Smul_coeff_pfc {L : ℕ} {σ : ℝ}
    (P : LatticeSite → LatticeSite → ℝ) (c4 : FullPathCoeffSpace 4 σ)
    (hcoeff_eq : ∀ u, (fullHigherSubstOp L 4 P (0, 0) (fun _ => c4)).coeff u =
      fullHigherSubstCoeff L 4 P (0, 0) (fun _ => c4) u)
    (α : ℝ) (u : Fin 4 → LatticeSite) :
    (fullHigherSubstOp L 4 P (0, 0) (fun _ => weightedL1Smul α c4)).coeff u =
      fullHigherSubstCoeff L 4 P (0, 0) (fun _ => weightedL1Smul α c4) u ∧
    fullHigherSubstCoeff L 4 P (0, 0) (fun _ => weightedL1Smul α c4) u =
      α * (fullHigherSubstOp L 4 P (0, 0) (fun _ => c4)).coeff u := by
  have hsc : ∀ v : Fin 4 → LatticeSite,
      fullHigherSubstCoeff L 4 P (0, 0) (fun _ => weightedL1Smul α c4) v =
      α * fullHigherSubstCoeff L 4 P (0, 0) (fun _ => c4) v := fun v => by
    unfold fullHigherSubstCoeff weightedL1Smul
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun o _ => ?_
    rw [← tsum_mul_left]; exact tsum_congr fun rr => by ring
  have hs_c4 : Summable (fun v : Fin 4 → LatticeSite =>
      |fullHigherSubstCoeff L 4 P (0, 0) (fun _ => c4) v| * pathWeight σ (pathParam v)) :=
    (fullHigherSubstOp L 4 P (0, 0) (fun _ => c4)).summable.congr fun v => by rw [hcoeff_eq v]
  have hs_sm : Summable (fun v : Fin 4 → LatticeSite =>
      |fullHigherSubstCoeff L 4 P (0, 0) (fun _ => weightedL1Smul α c4) v| * pathWeight σ (pathParam v)) :=
    (hs_c4.mul_left |α|).congr fun v => by rw [hsc v, abs_mul]; ring
  refine ⟨?_, by rw [hsc u, hcoeff_eq u]⟩
  unfold fullHigherSubstOp
  simp only [hs_sm, ↓reduceDIte]

/-- Integrability and exact term-by-term expectation of `evalTorusQuadRaw` on any layer `r` of
the one-pin multi-layer Gaussian measure. -/
public theorem evalTorusQuadRaw_layer_expect
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin (s + 1)) (a : Fin M.dim)
    {σ : ℝ} (hσ : 0 ≤ σ) (c2 : FullQuadCoeffSpace σ) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let n := torusDim m L r.val
    let f : (Fin D → ℝ) → TorusSite n → ℝ :=
      fun z Y => extendPinnedScalar (fun p => z (eIdx (p, a))) r Y
    let C_P : ℝ := max 2 fam.C0
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
    let V_r : ℝ := 4 * (C_base * (C_P ^ 2) ^ r.val)
    Integrable (fun z => evalTorusQuadRaw n c2 (f z)) (centeredGaussProb Q) ∧
    (∀ (O : TorusSite n) (u v : LatticeSite),
      Integrable (fun z => (f z (O + projTorus n u) - f z O) * (f z (O + projTorus n v) - f z O))
        (centeredGaussProb Q) ∧
      (∫ z, |(f z (O + projTorus n u) - f z O) * (f z (O + projTorus n v) - f z O)|
        ∂(centeredGaussProb Q)) ≤ V_r) ∧
    (∫ z, evalTorusQuadRaw n c2 (f z) ∂(centeredGaussProb Q)) =
      ∑ O : TorusSite n, ∑' uu : LatticeSite × LatticeSite, c2.coeff uu *
        ∫ z, (f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O)
          ∂(centeredGaussProb Q) := by
  intro Q n f C_P C_base V_r
  obtain ⟨C, _, _, _, _, _, hB_eq⟩ := multiLayer_scalar_cov_eq_expect_pfc M spec m s eIdx
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  have hV_nn : 0 ≤ V_r := by
    have := covEnvConst_nonneg fam
    have : 0 ≤ C_P := by linarith [le_max_left (2 : ℝ) fam.C0]
    dsimp only [V_r, C_base]; positivity
  let cC : TorusSite n → MultiLayerUnpinnedSite m L s → ℝ :=
    fun Y p => extendPinnedScalar (Pi.single p 1) r Y
  let cC_d : TorusSite n → LatticeSite → MultiLayerUnpinnedSite m L s → ℝ :=
    fun O u p => cC (O + projTorus n u) p - cC O p
  have hlin_f : ∀ (z : Fin D → ℝ) (Y : TorusSite n),
      f z Y = ∑ p, cC Y p * z (eIdx (p, a)) := fun z Y => by
    dsimp only [f, cC]; unfold extendPinnedScalar
    split_ifs with hY
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r, Y⟩, hY⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hcov_r : ∀ (O : TorusSite n) (u v : LatticeSite),
      Integrable (fun z => (f z (O + projTorus n u) - f z O) * (f z (O + projTorus n v) - f z O))
        (centeredGaussProb Q) ∧
      (∫ z, |(f z (O + projTorus n u) - f z O) * (f z (O + projTorus n v) - f z O)|
        ∂(centeredGaussProb Q)) ≤ V_r := fun O u v => by
    have hpt : ∀ (u' v' : LatticeSite),
        (fun z : Fin D → ℝ => (f z (O + projTorus n u') - f z O) * (f z (O + projTorus n v') - f z O)) =
        fun z => (∑ p, cC_d O u' p * z (eIdx (p, a))) * (∑ q, cC_d O v' q * z (eIdx (q, a))) := fun u' v' => by
      funext z
      have hd : ∀ w, f z (O + projTorus n w) - f z O = ∑ p, cC_d O w p * z (eIdx (p, a)) := fun w => by
        rw [hlin_f, hlin_f, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by dsimp only [cC_d]; ring
      rw [hd u', hd v']
    have hint : ∀ u' v', Integrable (fun z => (f z (O + projTorus n u') - f z O) * (f z (O + projTorus n v') - f z O))
        (centeredGaussProb Q) := fun u' v' => by
      rw [hpt u' v']; exact (hB_eq (cC_d O u') (cC_d O v') a).1
    have hvar : ∀ w : LatticeSite,
        ∫ z, (f z (O + projTorus n w) - f z O) * (f z (O + projTorus n w) - f z O) ∂(centeredGaussProb Q) ≤ V_r := fun w => by
      have hiF : ∀ X Y : TorusSite n, Integrable (fun z => f z X * f z Y) (centeredGaussProb Q) := fun X Y => by
        have heq : (fun z => f z X * f z Y) =
            fun z => (∑ p, cC X p * z (eIdx (p, a))) * (∑ q, cC Y q * z (eIdx (q, a))) := funext fun z => by rw [hlin_f, hlin_f]
        rw [heq]; exact (hB_eq (cC X) (cC Y) a).1
      have hexp : (fun z => (f z (O + projTorus n w) - f z O) * (f z (O + projTorus n w) - f z O)) =
          fun z => f z (O + projTorus n w) * f z (O + projTorus n w) -
            f z (O + projTorus n w) * f z O - f z O * f z (O + projTorus n w) + f z O * f z O := funext fun z => by ring
      rw [hexp,
        integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hiF _ _) (hiF _ _)) (hiF _ _)) (hiF _ _),
        integral_sub_fun_pfc (integrable_sub_fun_pfc (hiF _ _) (hiF _ _)) (hiF _ _),
        integral_sub_fun_pfc (hiF _ _) (hiF _ _)]
      have hb : ∀ X Y : TorusSite n, |∫ z, f z X * f z Y ∂(centeredGaussProb Q)| ≤ V_r / 4 := fun X Y => by
        have h1 := hcov r X Y a a
        dsimp only [V_r, f] at h1 ⊢; linarith
      linarith [(le_abs_self _).trans (hb (O + projTorus n w) (O + projTorus n w)),
        (neg_le_abs _).trans (hb (O + projTorus n w) O),
        (neg_le_abs _).trans (hb O (O + projTorus n w)),
        (le_abs_self _).trans (hb O O)]
    refine ⟨hint u v, ?_⟩
    have hdom_pt : ∀ z : Fin D → ℝ,
        |(f z (O + projTorus n u) - f z O) * (f z (O + projTorus n v) - f z O)| ≤
        (1 / 2 : ℝ) * ((f z (O + projTorus n u) - f z O) * (f z (O + projTorus n u) - f z O) +
          (f z (O + projTorus n v) - f z O) * (f z (O + projTorus n v) - f z O)) := fun z => by
      rw [abs_mul]; nlinarith [sq_nonneg (|f z (O + projTorus n u) - f z O| - |f z (O + projTorus n v) - f z O|),
        sq_abs (f z (O + projTorus n u) - f z O), sq_abs (f z (O + projTorus n v) - f z O)]
    have hmono := integral_mono (hint u v).abs ((integrable_add_fun_pfc (hint u u) (hint v v)).const_mul (1 / 2 : ℝ)) hdom_pt
    rw [integral_const_mul, integral_add_fun_pfc (hint u u) (hint v v)] at hmono
    linarith [hvar u, hvar v]
  have hc2_abs : Summable (fun uu : LatticeSite × LatticeSite => |c2.coeff uu|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => by
      have hu : 0 ≤ (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
        have : (0 : ℝ) ≤ ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) := by
          exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
        linarith
      have hp1 : 1 ≤ pathWeight σ (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
        unfold pathWeight; have := Real.one_le_exp (mul_nonneg hσ hu); nlinarith
      have hp3 : 0 ≤ (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) * pathWeight σ 3 :=
        mul_nonneg (by positivity) (by unfold pathWeight; positivity)
      exact le_mul_of_one_le_right (abs_nonneg _) (by unfold quadPacketWeight; linarith)) c2.summable
  have hO_res : ∀ O : TorusSite n,
      Integrable (fun z => ∑' uu : LatticeSite × LatticeSite, c2.coeff uu *
        ((f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O))) (centeredGaussProb Q) ∧
      (∫ z, (∑' uu : LatticeSite × LatticeSite, c2.coeff uu *
          ((f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O))) ∂(centeredGaussProb Q)) =
        ∑' uu : LatticeSite × LatticeSite, c2.coeff uu *
          ∫ z, (f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O)
            ∂(centeredGaussProb Q) := fun O => by
    let g : (LatticeSite × LatticeSite) → (Fin D → ℝ) → ℝ := fun uu z =>
      c2.coeff uu * ((f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O))
    have hg_int : ∀ uu, Integrable (g uu) (centeredGaussProb Q) := fun uu =>
      (hcov_r O uu.1 uu.2).1.const_mul (c2.coeff uu)
    have hg_norm : ∀ uu, ∫ z, ‖g uu z‖ ∂(centeredGaussProb Q) ≤ |c2.coeff uu| * V_r := fun uu => by
      have heq : (fun z => ‖g uu z‖) = fun z => |c2.coeff uu| *
          |(f z (O + projTorus n uu.1) - f z O) * (f z (O + projTorus n uu.2) - f z O)| :=
        funext fun z => by dsimp only [g]; rw [Real.norm_eq_abs, abs_mul]
      rw [heq, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcov_r O uu.1 uu.2).2 (abs_nonneg _)
    have hsum_lint : ∑' uu : LatticeSite × LatticeSite, ∫⁻ z, ‖g uu z‖ₑ ∂(centeredGaussProb Q) ≠ ⊤ := by
      have hs_real : Summable (fun uu => ∫ z, ‖g uu z‖ ∂(centeredGaussProb Q)) :=
        Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hg_norm (hc2_abs.mul_right V_r)
      have heq_e : ∀ uu, (∫⁻ z, ‖g uu z‖ₑ ∂(centeredGaussProb Q)) =
          ENNReal.ofReal (∫ z, ‖g uu z‖ ∂(centeredGaussProb Q)) := fun uu =>
        (ofReal_integral_norm_eq_lintegral_enorm (hg_int uu)).symm
      simp_rw [heq_e, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs_real]
      exact ENNReal.ofReal_ne_top
    have hint_tsum : Integrable (fun z => ∑' uu, g uu z) (centeredGaussProb Q) := by
      let fL1 : (LatticeSite × LatticeSite) → Lp ℝ 1 (centeredGaussProb Q) :=
        fun uu => (hg_int uu).toL1 (g uu)
      have hL1_enorm : ∑' uu, ‖fL1 uu‖ₑ ≠ ⊤ := by
        have heq : ∀ uu, ‖fL1 uu‖ₑ = ∫⁻ z, ‖g uu z‖ₑ ∂(centeredGaussProb Q) := fun uu => by
          rw [Lp.enorm_def, eLpNorm_one_eq_lintegral_enorm (Lp.aestronglyMeasurable (fL1 uu))]
          exact lintegral_congr_ae ((hg_int uu).coeFn_toL1.mono fun z hz => by dsimp only [fL1]; rw [hz])
        simp_rw [heq]; exact hsum_lint
      have hcoe := Lp.coeFn_tsum hL1_enorm
      have hae_all : ∀ᵐ z ∂(centeredGaussProb Q), ∀ uu, fL1 uu z = g uu z :=
        ae_all_iff.mpr fun uu => (hg_int uu).coeFn_toL1
      have hae_eq : (⇑(∑' uu, fL1 uu) : (Fin D → ℝ) → ℝ) =ᵐ[centeredGaussProb Q] fun z => ∑' uu, g uu z := by
        filter_upwards [hcoe, hae_all] with z hz1 hz2
        rw [hz1]; exact tsum_congr fun uu => hz2 uu
      exact (L1.integrable_coeFn (∑' uu, fL1 uu)).congr hae_eq
    refine ⟨hint_tsum, ?_⟩
    rw [integral_tsum (fun uu => (hg_int uu).aestronglyMeasurable) hsum_lint]
    exact tsum_congr fun uu => integral_const_mul _ _
  unfold evalTorusQuadRaw
  refine ⟨integrable_finsetSum Finset.univ fun O _ => (hO_res O).1, hcov_r, ?_⟩
  rw [integral_finsetSum Finset.univ fun O _ => (hO_res O).1]
  exact Finset.sum_congr rfl fun O _ => (hO_res O).2

private lemma R_sum_abs_le_pfc
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) (O : TorusSite (torusDim m L r.castSucc.val * L)) (r₁ r₂ : LatticeSite) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let m_c := torusDim m L r.castSucc.val
    let n_f := m_c * L
    let h := s - 1 - r.val
    let f_pred : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
      fun z x a => ∑ Y : TorusSite m_c, torusP fam h m_c x Y *
        extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
    let C_P : ℝ := max 2 fam.C0
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
    let V_max : ℝ := 4 * (C_base * (C_P ^ 2) ^ r.succ.val)
    |∑ a : Fin M.dim, ∫ z,
      (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
      (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)| ≤
      (M.dim : ℝ) * V_max := by
  intro Q m_c n_f h f_pred C_P C_base V_max
  obtain ⟨C, _, _, _, _, _, hB_eq⟩ := multiLayer_scalar_cov_eq_expect_pfc M spec m s eIdx
  have hcov := multilayer_layer_cov_bound M hL fam hL_hist spec hbwt m s eIdx
  let f_fine : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
    fun z x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ x
  let f_coarse : (Fin D → ℝ) → TorusSite m_c → Fin M.dim → ℝ :=
    fun z Y a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
  let cF : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => extendPinnedScalar (Pi.single p 1) r.succ x
  let cC : TorusSite m_c → MultiLayerUnpinnedSite m L s → ℝ :=
    fun Y p => extendPinnedScalar (Pi.single p 1) r.castSucc Y
  let cP : TorusSite n_f → MultiLayerUnpinnedSite m L s → ℝ :=
    fun x p => ∑ Y : TorusSite m_c, torusP fam h m_c x Y * cC Y p
  let cP_d : TorusSite n_f → LatticeSite → MultiLayerUnpinnedSite m L s → ℝ :=
    fun O' off p => cP (O' + projTorus n_f off) p - cP O' p
  have hlin_fC : ∀ (z : Fin D → ℝ) (Y : TorusSite m_c) (a : Fin M.dim),
      f_coarse z Y a = ∑ p, cC Y p * z (eIdx (p, a)) := fun z Y a => by
    dsimp only [f_coarse, cC]; unfold extendPinnedScalar
    split_ifs with hY
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r.castSucc, Y⟩, hY⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_fF : ∀ (z : Fin D → ℝ) (x : TorusSite n_f) (a : Fin M.dim),
      f_fine z x a = ∑ p, cF x p * z (eIdx (p, a)) := fun z x a => by
    dsimp only [f_fine, cF]; unfold extendPinnedScalar
    split_ifs with hx
    · simp
    · rw [Finset.sum_eq_single ⟨⟨r.succ, x⟩, hx⟩]
      · simp
      · intro p _ hp; simp [Ne.symm hp]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hlin_fP : ∀ (z : Fin D → ℝ) (x : TorusSite n_f) (a : Fin M.dim),
      f_pred z x a = ∑ p, cP x p * z (eIdx (p, a)) := fun z x a => by
    dsimp only [f_pred, cP]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
    exact hlin_fC z Y a
  have hiP : ∀ (off₁ off₂ : LatticeSite) (a : Fin M.dim),
      Integrable (fun z => (f_pred z (O + projTorus n_f off₁) a - f_pred z O a) *
        (f_pred z (O + projTorus n_f off₂) a - f_pred z O a)) (centeredGaussProb Q) := fun off₁ off₂ a => by
    have heq : (fun z => (f_pred z (O + projTorus n_f off₁) a - f_pred z O a) *
          (f_pred z (O + projTorus n_f off₂) a - f_pred z O a)) =
        fun z => (∑ p, cP_d O off₁ p * z (eIdx (p, a))) * (∑ q, cP_d O off₂ q * z (eIdx (q, a))) := funext fun z => by
      have hd : ∀ w, f_pred z (O + projTorus n_f w) a - f_pred z O a = ∑ p, cP_d O w p * z (eIdx (p, a)) := fun w => by
        rw [hlin_fP, hlin_fP, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by dsimp only [cP_d]; ring
      rw [hd off₁, hd off₂]
    rw [heq]; exact (hB_eq (cP_d O off₁) (cP_d O off₂) a).1
  have hvarP_a : ∀ (off : LatticeSite) (a : Fin M.dim),
      ∫ z, (f_pred z (O + projTorus n_f off) a - f_pred z O a) *
        (f_pred z (O + projTorus n_f off) a - f_pred z O a) ∂(centeredGaussProb Q) ≤ V_max := fun off a => by
    have hcross := multiLayer_schur_cross_zero_pfc M hL fam spec hbwt m s eIdx r a
    have hiF : ∀ x y : TorusSite n_f, Integrable (fun z => f_fine z x a * f_fine z y a) (centeredGaussProb Q) := fun x y => by
      have heq : (fun z => f_fine z x a * f_fine z y a) =
          fun z => (∑ p, cF x p * z (eIdx (p, a))) * (∑ q, cF y q * z (eIdx (q, a))) := funext fun z => by rw [hlin_fF, hlin_fF]
      rw [heq]; exact (hB_eq (cF x) (cF y) a).1
    have hiFP : ∀ u v : TorusSite n_f,
        Integrable (fun z => f_pred z u a * (f_fine z v a - f_pred z v a)) (centeredGaussProb Q) ∧
        ∫ z, f_pred z u a * (f_fine z v a - f_pred z v a) ∂(centeredGaussProb Q) = 0 := fun u v => by
      have heq : (fun z => f_pred z u a * (f_fine z v a - f_pred z v a)) =
          fun z => (∑ p, cP u p * z (eIdx (p, a))) * (∑ q, (cF v q - cP v q) * z (eIdx (q, a))) := funext fun z => by
        rw [hlin_fP, hlin_fF, hlin_fP, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun q _ => by ring
      refine ⟨by rw [heq]; exact (hB_eq (cP u) (fun q => cF v q - cP v q) a).1, ?_⟩
      have hsum : (fun z => f_pred z u a * (f_fine z v a - f_pred z v a)) =
          fun z => ∑ Y : TorusSite m_c, torusP fam h m_c u Y * (f_coarse z Y a * (f_fine z v a - f_pred z v a)) := funext fun z => by
        dsimp only [f_pred, f_coarse]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun Y _ => by ring
      have hiY : ∀ Y : TorusSite m_c, Integrable (fun z => f_coarse z Y a * (f_fine z v a - f_pred z v a)) (centeredGaussProb Q) := fun Y => by
        have heqY : (fun z => f_coarse z Y a * (f_fine z v a - f_pred z v a)) =
            fun z => (∑ p, cC Y p * z (eIdx (p, a))) * (∑ q, (cF v q - cP v q) * z (eIdx (q, a))) := funext fun z => by
          rw [hlin_fC, hlin_fF, hlin_fP, ← Finset.sum_sub_distrib]; congr 1; refine Finset.sum_congr rfl fun q _ => by ring
        rw [heqY]; exact (hB_eq (cC Y) (fun q => cF v q - cP v q) a).1
      rw [hsum, integral_finsetSum Finset.univ fun Y _ => (hiY Y).const_mul _]
      exact Finset.sum_eq_zero fun Y _ => by
        rw [integral_const_mul]
        have h0 : (∫ z, f_coarse z Y a * (f_fine z v a - f_pred z v a) ∂(centeredGaussProb Q)) = 0 :=
          hcross r.val le_rfl Y v
        rw [h0, mul_zero]
    have horth : ∫ z, (f_pred z (O + projTorus n_f off) a - f_pred z O a) *
        ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
         (f_fine z O a - f_pred z O a)) ∂(centeredGaussProb Q) = 0 := by
      have hpt : (fun z => (f_pred z (O + projTorus n_f off) a - f_pred z O a) *
            ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
             (f_fine z O a - f_pred z O a))) =
          fun z => f_pred z (O + projTorus n_f off) a * (f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
            f_pred z (O + projTorus n_f off) a * (f_fine z O a - f_pred z O a) -
            f_pred z O a * (f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) +
            f_pred z O a * (f_fine z O a - f_pred z O a) := funext fun z => by ring
      rw [hpt,
        integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hiFP _ _).1 (hiFP _ _).1) (hiFP _ _).1) (hiFP _ _).1,
        integral_sub_fun_pfc (integrable_sub_fun_pfc (hiFP _ _).1 (hiFP _ _).1) (hiFP _ _).1,
        integral_sub_fun_pfc (hiFP _ _).1 (hiFP _ _).1,
        (hiFP _ _).2, (hiFP _ _).2, (hiFP _ _).2, (hiFP _ _).2]; ring
    have hiR_d : Integrable (fun z => ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
          (f_fine z O a - f_pred z O a)) *
        ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
          (f_fine z O a - f_pred z O a))) (centeredGaussProb Q) := by
      let cR : MultiLayerUnpinnedSite m L s → ℝ := fun p => (cF (O + projTorus n_f off) p - cP (O + projTorus n_f off) p) - (cF O p - cP O p)
      have hpt : (fun z => ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
            (f_fine z O a - f_pred z O a)) *
          ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
            (f_fine z O a - f_pred z O a))) =
          fun z => (∑ p, cR p * z (eIdx (p, a))) * (∑ q, cR q * z (eIdx (q, a))) := funext fun z => by
        have hd : ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) - (f_fine z O a - f_pred z O a)) =
            ∑ p, cR p * z (eIdx (p, a)) := by
          rw [hlin_fF, hlin_fP, hlin_fF, hlin_fP, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => by dsimp only [cR]; ring
        rw [hd]
      rw [hpt]; exact (hB_eq cR cR a).1
    have hiCross : Integrable (fun z => 2 * ((f_pred z (O + projTorus n_f off) a - f_pred z O a) *
        ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
         (f_fine z O a - f_pred z O a)))) (centeredGaussProb Q) := by
      have hpt : (fun z => (f_pred z (O + projTorus n_f off) a - f_pred z O a) *
            ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
             (f_fine z O a - f_pred z O a))) =
          fun z => f_pred z (O + projTorus n_f off) a * (f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
            f_pred z (O + projTorus n_f off) a * (f_fine z O a - f_pred z O a) -
            f_pred z O a * (f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) +
            f_pred z O a * (f_fine z O a - f_pred z O a) := funext fun z => by ring
      refine Integrable.const_mul ?_ 2
      rw [hpt]; exact integrable_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hiFP _ _).1 (hiFP _ _).1) (hiFP _ _).1) (hiFP _ _).1
    have hdecomp : (fun z => (f_fine z (O + projTorus n_f off) a - f_fine z O a) *
          (f_fine z (O + projTorus n_f off) a - f_fine z O a)) =
        fun z => ((f_pred z (O + projTorus n_f off) a - f_pred z O a) *
          (f_pred z (O + projTorus n_f off) a - f_pred z O a) +
          2 * ((f_pred z (O + projTorus n_f off) a - f_pred z O a) *
            ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
             (f_fine z O a - f_pred z O a)))) +
          ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
           (f_fine z O a - f_pred z O a)) *
          ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
           (f_fine z O a - f_pred z O a)) := funext fun z => by ring
    have hvarF_le : ∫ z, (f_fine z (O + projTorus n_f off) a - f_fine z O a) *
        (f_fine z (O + projTorus n_f off) a - f_fine z O a) ∂(centeredGaussProb Q) ≤ V_max := by
      have hpt : (fun z => (f_fine z (O + projTorus n_f off) a - f_fine z O a) *
            (f_fine z (O + projTorus n_f off) a - f_fine z O a)) =
          fun z => f_fine z (O + projTorus n_f off) a * f_fine z (O + projTorus n_f off) a -
            f_fine z (O + projTorus n_f off) a * f_fine z O a -
            f_fine z O a * f_fine z (O + projTorus n_f off) a +
            f_fine z O a * f_fine z O a := funext fun z => by ring
      rw [hpt,
        integral_add_fun_pfc (integrable_sub_fun_pfc (integrable_sub_fun_pfc (hiF _ _) (hiF _ _)) (hiF _ _)) (hiF _ _),
        integral_sub_fun_pfc (integrable_sub_fun_pfc (hiF _ _) (hiF _ _)) (hiF _ _),
        integral_sub_fun_pfc (hiF _ _) (hiF _ _)]
      have b1 := (le_abs_self _).trans (hcov r.succ (O + projTorus n_f off) (O + projTorus n_f off) a a)
      have b2 := (neg_le_abs _).trans (hcov r.succ (O + projTorus n_f off) O a a)
      have b3 := (neg_le_abs _).trans (hcov r.succ O (O + projTorus n_f off) a a)
      have b4 := (le_abs_self _).trans (hcov r.succ O O a a)
      dsimp only [V_max, f_fine] at b1 b2 b3 b4 ⊢; linarith
    have hR_nn : 0 ≤ ∫ z, ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
          (f_fine z O a - f_pred z O a)) *
        ((f_fine z (O + projTorus n_f off) a - f_pred z (O + projTorus n_f off) a) -
          (f_fine z O a - f_pred z O a)) ∂(centeredGaussProb Q) := integral_nonneg fun _ => mul_self_nonneg _
    rw [hdecomp, integral_add_fun_pfc (integrable_add_fun_pfc (hiP off off a) hiCross) hiR_d,
      integral_add_fun_pfc (hiP off off a) hiCross, integral_const_mul, horth, mul_zero, add_zero] at hvarF_le
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a : Fin M.dim, |∫ z, (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
          (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)|
      ≤ ∑ _a : Fin M.dim, V_max := by
        refine Finset.sum_le_sum fun a _ => ?_
        have h1 : |∫ z, (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
              (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)| ≤
            ∫ z, |(f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
              (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)| ∂(centeredGaussProb Q) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z => (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
              (f_pred z (O + projTorus n_f r₂) a - f_pred z O a))
        have h2 : ∫ z, |(f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
              (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)| ∂(centeredGaussProb Q) ≤
            (1 / 2 : ℝ) * ((∫ z, (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
                (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) ∂(centeredGaussProb Q)) +
              (∫ z, (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) *
                (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q))) := by
          have hdom : ∀ z, |(f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
                (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)| ≤
              (1 / 2 : ℝ) * ((f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
                  (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) +
                (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) *
                  (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)) := fun z => by
            rw [abs_mul]; nlinarith [sq_nonneg (|f_pred z (O + projTorus n_f r₁) a - f_pred z O a| -
              |f_pred z (O + projTorus n_f r₂) a - f_pred z O a|),
              sq_abs (f_pred z (O + projTorus n_f r₁) a - f_pred z O a),
              sq_abs (f_pred z (O + projTorus n_f r₂) a - f_pred z O a)]
          have hm := integral_mono (hiP r₁ r₂ a).abs ((integrable_add_fun_pfc (hiP r₁ r₁ a) (hiP r₂ r₂ a)).const_mul (1 / 2 : ℝ)) hdom
          rwa [integral_const_mul, integral_add_fun_pfc (hiP r₁ r₁ a) (hiP r₂ r₂ a)] at hm
        linarith [hvarP_a r₁ a, hvarP_a r₂ a]
    _ = (M.dim : ℝ) * V_max := by simp [Finset.sum_const, Finset.card_univ]

private lemma D_tor_sub_covDoubleDiff_le_pfc {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L) (h m_c : ℕ) [NeZero m_c]
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2)
    (O_c : TorusSite m_c) (o r₁ r₂ : LatticeSite) :
    let n_f := m_c * L
    let X : TorusSite n_f := projTorus n_f (latAdd (latScale (L : ℤ) (liftSite O_c)) o)
    |(torusC fam h m_c (X + projTorus n_f r₁) (X + projTorus n_f r₂) -
      torusC fam h m_c X (X + projTorus n_f r₂) -
      torusC fam h m_c (X + projTorus n_f r₁) X +
      torusC fam h m_c X X) - covDoubleDiff fam h o r₁ r₂| ≤
      4 * covEnvConst fam * Real.exp (-lam * (n_f : ℝ)) *
        Real.exp (lam * (latDist (0, 0) r₁ + latDist (0, 0) r₂)) := by
  intro n_f X
  let base : LatticeSite := latAdd (latScale (L : ℤ) (liftSite O_c)) o
  have hC_shift : ∀ a b : LatticeSite,
      fam.C_ker h (latAdd base a) (latAdd base b) = fam.C_ker h (latAdd o a) (latAdd o b) := fun a b => by
    have ha : latAdd base a = latAdd (latAdd o a) (latScale (L : ℤ) (liftSite O_c)) := by
      dsimp only [base]; unfold latAdd; ext <;> ring
    have hb : latAdd base b = latAdd (latAdd o b) (latScale (L : ℤ) (liftSite O_c)) := by
      dsimp only [base]; unfold latAdd; ext <;> ring
    rw [ha, hb]; exact (fam_trans_inv hL fam h).2.1 (liftSite O_c) (latAdd o a) (latAdd o b)
  have h0 : ∀ x : LatticeSite, latAdd x (0, 0) = x := fun ⟨_, _⟩ => by simp [latAdd]
  have hD_eq : covDoubleDiff fam h o r₁ r₂ =
      fam.C_ker h (latAdd base r₁) (latAdd base r₂) - fam.C_ker h base (latAdd base r₂) -
      fam.C_ker h (latAdd base r₁) base + fam.C_ker h base base := by
    have h1 := hC_shift r₁ r₂
    have h2 := hC_shift (0, 0) r₂; rw [h0 base, h0 o] at h2
    have h3 := hC_shift r₁ (0, 0); rw [h0 base, h0 o] at h3
    have h4 := hC_shift (0, 0) (0, 0); rw [h0 base, h0 o] at h4
    unfold covDoubleDiff; rw [← h1, ← h2, ← h3, ← h4]
  have hproj : ∀ a : LatticeSite, X + projTorus n_f a = projTorus n_f (latAdd base a) := fun a =>
    (projTorus_add_pfc n_f base a).symm
  have hdist : ∀ a b : LatticeSite, latDist (latAdd base a) (latAdd base b) ≤ latDist (0, 0) a + latDist (0, 0) b := fun a b => by
    unfold latDist latAdd; simp only [zero_sub, abs_neg]
    have h1 : |base.1 + a.1 - (base.1 + b.1)| ≤ |a.1| + |b.1| := by
      rw [show base.1 + a.1 - (base.1 + b.1) = a.1 - b.1 by ring]; exact abs_sub _ _
    have h2 : |base.2 + a.2 - (base.2 + b.2)| ≤ |a.2| + |b.2| := by
      rw [show base.2 + a.2 - (base.2 + b.2) = a.2 - b.2 by ring]; exact abs_sub _ _
    exact_mod_cast (by linarith : |base.1 + a.1 - (base.1 + b.1)| + |base.2 + a.2 - (base.2 + b.2)| ≤ (|a.1| + |a.2|) + (|b.1| + |b.2|))
  have hc_le : ∀ a b : LatticeSite,
      latDist (0, 0) a + latDist (0, 0) b ≤ latDist (0, 0) r₁ + latDist (0, 0) r₂ →
      |torusC fam h m_c (projTorus n_f (latAdd base a)) (projTorus n_f (latAdd base b)) -
        fam.C_ker h (latAdd base a) (latAdd base b)| ≤
      covEnvConst fam * Real.exp (-lam * (n_f : ℝ)) *
        Real.exp (lam * (latDist (0, 0) r₁ + latDist (0, 0) r₂)) := fun a b hle => by
    have h1 := torusC_sub_inf_unrestricted_le hL fam h m_c hlam_pos hlam_C (latAdd base a) (latAdd base b)
    have he : Real.exp (lam * latDist (latAdd base a) (latAdd base b)) ≤
        Real.exp (lam * (latDist (0, 0) r₁ + latDist (0, 0) r₂)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hdist a b).trans hle) hlam_pos.le)
    have hH := covEnvConst_nonneg fam
    exact h1.trans (mul_le_mul_of_nonneg_left he (by positivity))
  have h0_le : ∀ x : LatticeSite, 0 ≤ latDist (0, 0) x := fun x => by unfold latDist; positivity
  have hd0 : latDist (0, 0) (0, 0) = 0 := by simp [latDist]
  have e1 := hc_le r₁ r₂ le_rfl
  have e2 := hc_le (0, 0) r₂ (by rw [hd0, zero_add]; linarith [h0_le r₁])
  have e3 := hc_le r₁ (0, 0) (by rw [hd0, add_zero]; linarith [h0_le r₂])
  have e4 := hc_le (0, 0) (0, 0) (by rw [hd0, add_zero]; linarith [h0_le r₁, h0_le r₂])
  rw [h0 base] at e2 e3 e4
  rw [hD_eq, hproj r₁, hproj r₂]
  have hdiff_eq :
      (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f (latAdd base r₂)) -
        torusC fam h m_c X (projTorus n_f (latAdd base r₂)) -
        torusC fam h m_c (projTorus n_f (latAdd base r₁)) X +
        torusC fam h m_c X X) -
      (fam.C_ker h (latAdd base r₁) (latAdd base r₂) - fam.C_ker h base (latAdd base r₂) -
        fam.C_ker h (latAdd base r₁) base + fam.C_ker h base base) =
      (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f (latAdd base r₂)) -
        fam.C_ker h (latAdd base r₁) (latAdd base r₂)) -
      (torusC fam h m_c (projTorus n_f base) (projTorus n_f (latAdd base r₂)) -
        fam.C_ker h base (latAdd base r₂)) -
      (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f base) -
        fam.C_ker h (latAdd base r₁) base) +
      (torusC fam h m_c (projTorus n_f base) (projTorus n_f base) - fam.C_ker h base base) := by
    dsimp only [X, base]; ring
  rw [hdiff_eq]
  have t1 := abs_add_le ((torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f (latAdd base r₂)) -
      fam.C_ker h (latAdd base r₁) (latAdd base r₂)) -
    (torusC fam h m_c (projTorus n_f base) (projTorus n_f (latAdd base r₂)) - fam.C_ker h base (latAdd base r₂)) -
    (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f base) - fam.C_ker h (latAdd base r₁) base))
    (torusC fam h m_c (projTorus n_f base) (projTorus n_f base) - fam.C_ker h base base)
  have t2 := abs_sub ((torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f (latAdd base r₂)) -
      fam.C_ker h (latAdd base r₁) (latAdd base r₂)) -
    (torusC fam h m_c (projTorus n_f base) (projTorus n_f (latAdd base r₂)) - fam.C_ker h base (latAdd base r₂)))
    (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f base) - fam.C_ker h (latAdd base r₁) base)
  have t3 := abs_sub (torusC fam h m_c (projTorus n_f (latAdd base r₁)) (projTorus n_f (latAdd base r₂)) -
      fam.C_ker h (latAdd base r₁) (latAdd base r₂))
    (torusC fam h m_c (projTorus n_f base) (projTorus n_f (latAdd base r₂)) - fam.C_ker h base (latAdd base r₂))
  linarith

private lemma quartic_site_winding_err_le_pfc
    {d : ℕ} (hd : 0 < d) {J W H V μ lam nf : ℝ}
    (hJ_nn : 0 ≤ J) (hW_nn : 0 ≤ W) (hH_nn : 0 ≤ H) (hV_nn : 0 ≤ V)
    (hμ : 0 < μ) (hlam_pos : 0 < lam) (hlam_op : lam ≤ μ / 4)
    (c4 : FullPathCoeffSpace 4 (μ / 4))
    (F₁ F₂ R : LatticeSite → LatticeSite → ℝ)
    (hF₁ : ∀ a b, |F₁ a b| ≤ 4 * H) (hF₂ : ∀ a b, |F₂ a b| ≤ 4 * H)
    (hR : ∀ a b, |R a b| ≤ (d : ℝ) * V)
    (hdiff : ∀ r₁ r₂, |F₁ r₁ r₂ - F₂ r₁ r₂| ≤
      4 * H * Real.exp (-lam * nf) * Real.exp (lam * (latDist (0, 0) r₁ + latDist (0, 0) r₂))) :
    let wJ : ℝ := J / (d : ℝ)
    let wW : ℝ := W / (4 * (d : ℝ))
    let term : (LatticeSite → LatticeSite → ℝ) → (Fin 4 → LatticeSite) → ℝ := fun F rr =>
      c4.coeff rr *
        (J * (F (rr 0) (rr 1) * F (rr 2) (rr 3)) +
         (W / 4) * (F (rr 0) (rr 2) * F (rr 1) (rr 3) + F (rr 0) (rr 3) * F (rr 1) (rr 2)) +
         wJ * (F (rr 0) (rr 1) * R (rr 2) (rr 3) + F (rr 2) (rr 3) * R (rr 0) (rr 1)) +
         wW * (F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2) +
               F (rr 0) (rr 3) * R (rr 1) (rr 2) + F (rr 1) (rr 2) * R (rr 0) (rr 3)))
    |(∑' rr : Fin 4 → LatticeSite, term F₁ rr) - (∑' rr : Fin 4 → LatticeSite, term F₂ rr)| ≤
      (8 * (J + W / 2) * H * (4 * H + V) * Real.exp (-lam * nf)) * weightedL1Norm c4 := by
  intro wJ wW term
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hwJ_nn : 0 ≤ wJ := div_nonneg hJ_nn hd_pos.le
  have hwW_nn : 0 ≤ wW := div_nonneg hW_nn (by positivity)
  have hσ4 : 0 ≤ μ / 4 := (div_pos hμ (by norm_num)).le
  let M_err : ℝ := 8 * (J + W / 2) * H * (4 * H + V) * Real.exp (-lam * nf)
  have hM_err_nn : 0 ≤ M_err := by dsimp only [M_err]; positivity
  have hc4_abs : Summable (fun rr : Fin 4 → LatticeSite => |c4.coeff rr|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rr => by
      have hp : 0 ≤ pathParam rr := by linarith [pathParam_ge_one rr]
      have h1 : 1 ≤ pathWeight (μ / 4) (pathParam rr) := by
        unfold pathWeight; have := Real.one_le_exp (mul_nonneg hσ4 hp); nlinarith
      exact le_mul_of_one_le_right (abs_nonneg _) h1) c4.summable
  have hbd_sum : ∀ (F : LatticeSite → LatticeSite → ℝ), (∀ a b, |F a b| ≤ 4 * H) →
      Summable (term F) := fun F hF => by
    refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rr => ?_)
      (hc4_abs.mul_right (16 * H ^ 2 * (J + W / 2) + 8 * H * V * (J + W / 2))))
    dsimp only [term]; rw [abs_mul (c4.coeff rr), add_assoc (J * _ + _)]
    have hFF : ∀ a b c d', |F a b * F c d'| ≤ 16 * H ^ 2 := fun a b c d' => by
      rw [abs_mul]; exact (mul_le_mul (hF a b) (hF c d') (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hFR : ∀ a b c d', |F a b * R c d'| ≤ 4 * H * ((d : ℝ) * V) := fun a b c d' => by
      rw [abs_mul]; exact mul_le_mul (hF a b) (hR c d') (abs_nonneg _) (by positivity)
    have h1 : |J * (F (rr 0) (rr 1) * F (rr 2) (rr 3)) +
        (W / 4) * (F (rr 0) (rr 2) * F (rr 1) (rr 3) + F (rr 0) (rr 3) * F (rr 1) (rr 2))| ≤
        16 * H ^ 2 * (J + W / 2) := by
      have t1 := abs_add_le (J * (F (rr 0) (rr 1) * F (rr 2) (rr 3)))
        ((W / 4) * (F (rr 0) (rr 2) * F (rr 1) (rr 3) + F (rr 0) (rr 3) * F (rr 1) (rr 2)))
      rw [abs_mul J, abs_mul (W / 4), abs_of_nonneg hJ_nn, abs_of_nonneg (by positivity : 0 ≤ W / 4)] at t1
      have t2 := abs_add_le (F (rr 0) (rr 2) * F (rr 1) (rr 3)) (F (rr 0) (rr 3) * F (rr 1) (rr 2))
      have m1 := mul_le_mul_of_nonneg_left (hFF (rr 0) (rr 1) (rr 2) (rr 3)) hJ_nn
      have m2 := mul_le_mul_of_nonneg_left (t2.trans (add_le_add (hFF (rr 0) (rr 2) (rr 1) (rr 3)) (hFF (rr 0) (rr 3) (rr 1) (rr 2)))) (by positivity : 0 ≤ W / 4)
      linarith
    have h2 : |wJ * (F (rr 0) (rr 1) * R (rr 2) (rr 3) + F (rr 2) (rr 3) * R (rr 0) (rr 1)) +
        wW * (F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2) +
              F (rr 0) (rr 3) * R (rr 1) (rr 2) + F (rr 1) (rr 2) * R (rr 0) (rr 3))| ≤
        8 * H * V * (J + W / 2) := by
      have t1 := abs_add_le (wJ * (F (rr 0) (rr 1) * R (rr 2) (rr 3) + F (rr 2) (rr 3) * R (rr 0) (rr 1)))
        (wW * (F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2) +
               F (rr 0) (rr 3) * R (rr 1) (rr 2) + F (rr 1) (rr 2) * R (rr 0) (rr 3)))
      rw [abs_mul wJ, abs_mul wW, abs_of_nonneg hwJ_nn, abs_of_nonneg hwW_nn] at t1
      have t2 := abs_add_le (F (rr 0) (rr 1) * R (rr 2) (rr 3)) (F (rr 2) (rr 3) * R (rr 0) (rr 1))
      have t3 : |F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2) +
          F (rr 0) (rr 3) * R (rr 1) (rr 2) + F (rr 1) (rr 2) * R (rr 0) (rr 3)| ≤ 4 * (4 * H * ((d : ℝ) * V)) := by
        have s1 := abs_add_le (F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2) +
            F (rr 0) (rr 3) * R (rr 1) (rr 2)) (F (rr 1) (rr 2) * R (rr 0) (rr 3))
        have s2 := abs_add_le (F (rr 0) (rr 2) * R (rr 1) (rr 3) + F (rr 1) (rr 3) * R (rr 0) (rr 2)) (F (rr 0) (rr 3) * R (rr 1) (rr 2))
        have s3 := abs_add_le (F (rr 0) (rr 2) * R (rr 1) (rr 3)) (F (rr 1) (rr 3) * R (rr 0) (rr 2))
        linarith [hFR (rr 0) (rr 2) (rr 1) (rr 3), hFR (rr 1) (rr 3) (rr 0) (rr 2),
          hFR (rr 0) (rr 3) (rr 1) (rr 2), hFR (rr 1) (rr 2) (rr 0) (rr 3)]
      have hcomb : (2 * wJ + 4 * wW) * (4 * H * ((d : ℝ) * V)) = 8 * H * V * (J + W / 2) := by
        dsimp only [wJ, wW]; field_simp [hd_pos.ne']; ring
      have m1 := mul_le_mul_of_nonneg_left (t2.trans (add_le_add (hFR (rr 0) (rr 1) (rr 2) (rr 3)) (hFR (rr 2) (rr 3) (rr 0) (rr 1)))) hwJ_nn
      have m2 := mul_le_mul_of_nonneg_left t3 hwW_nn
      linarith
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
  rw [← (hbd_sum F₁ hF₁).tsum_sub (hbd_sum F₂ hF₂)]
  have hpt_rr : ∀ rr : Fin 4 → LatticeSite,
      |term F₁ rr - term F₂ rr| ≤ M_err * (|c4.coeff rr| * pathWeight (μ / 4) (pathParam rr)) := fun rr => by
    have hexp_le : ∀ i j : Fin 4, i ≠ j →
        Real.exp (lam * (latDist (0, 0) (rr i) + latDist (0, 0) (rr j))) ≤ pathWeight (μ / 4) (pathParam rr) := fun i j hij => by
      have hS : latDist (0, 0) (rr i) + latDist (0, 0) (rr j) ≤ pathParam rr := by
        unfold pathParam latDist; simp only [zero_sub, abs_neg]
        have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity : ∀ k ∈ Finset.univ, k ∉ ({i, j} : Finset (Fin 4)) → (0 : ℝ) ≤ ((|(rr k).1| + |(rr k).2| : ℤ) : ℝ))
        rw [Finset.sum_pair hij] at hsum; linarith
      have hp : 0 ≤ pathParam rr := by linarith [pathParam_ge_one rr]
      have he : Real.exp (lam * (latDist (0, 0) (rr i) + latDist (0, 0) (rr j))) ≤
          Real.exp ((μ / 4) * pathParam rr) :=
        Real.exp_le_exp.mpr (by nlinarith [hlam_pos, hlam_op, hS, hp])
      have hpw : Real.exp ((μ / 4) * pathParam rr) ≤ pathWeight (μ / 4) (pathParam rr) := by
        unfold pathWeight; exact le_mul_of_one_le_right (Real.exp_pos _).le (by nlinarith)
      exact he.trans hpw
    let E_rr : ℝ := 4 * H * Real.exp (-lam * nf) * pathWeight (μ / 4) (pathParam rr)
    have hE_rr_nn : 0 ≤ E_rr := by dsimp only [E_rr]; exact mul_nonneg (by positivity) (pathWeight_pathParam_pos _ rr).le
    have hd_pair : ∀ i j : Fin 4, i ≠ j → |F₁ (rr i) (rr j) - F₂ (rr i) (rr j)| ≤ E_rr := fun i j hij =>
      (hdiff (rr i) (rr j)).trans (mul_le_mul_of_nonneg_left (hexp_le i j hij) (by positivity))
    have hd_sq : ∀ i j k l : Fin 4, i ≠ j → k ≠ l →
        |F₁ (rr i) (rr j) * F₁ (rr k) (rr l) - F₂ (rr i) (rr j) * F₂ (rr k) (rr l)| ≤ 8 * H * E_rr := fun i j k l hij hkl => by
      have hsp : F₁ (rr i) (rr j) * F₁ (rr k) (rr l) - F₂ (rr i) (rr j) * F₂ (rr k) (rr l) =
          (F₁ (rr i) (rr j) - F₂ (rr i) (rr j)) * F₁ (rr k) (rr l) +
          F₂ (rr i) (rr j) * (F₁ (rr k) (rr l) - F₂ (rr k) (rr l)) := by ring
      rw [hsp]
      have htri := abs_add_le ((F₁ (rr i) (rr j) - F₂ (rr i) (rr j)) * F₁ (rr k) (rr l))
        (F₂ (rr i) (rr j) * (F₁ (rr k) (rr l) - F₂ (rr k) (rr l)))
      rw [abs_mul, abs_mul] at htri
      have m1 := mul_le_mul (hd_pair i j hij) (hF₁ (rr k) (rr l)) (abs_nonneg _) hE_rr_nn
      have m2 := mul_le_mul (hF₂ (rr i) (rr j)) (hd_pair k l hkl) (abs_nonneg _) (by positivity)
      linarith
    have hd_R : ∀ i j k l : Fin 4, i ≠ j →
        |(F₁ (rr i) (rr j) - F₂ (rr i) (rr j)) * R (rr k) (rr l)| ≤ ((d : ℝ) * V) * E_rr := fun i j k l hij => by
      rw [abs_mul]; exact (mul_le_mul (hd_pair i j hij) (hR (rr k) (rr l)) (abs_nonneg _) hE_rr_nn).trans_eq (by ring)
    have hfac : term F₁ rr - term F₂ rr = c4.coeff rr *
        ((J * (F₁ (rr 0) (rr 1) * F₁ (rr 2) (rr 3) - F₂ (rr 0) (rr 1) * F₂ (rr 2) (rr 3)) +
          (W / 4) * ((F₁ (rr 0) (rr 2) * F₁ (rr 1) (rr 3) - F₂ (rr 0) (rr 2) * F₂ (rr 1) (rr 3)) +
                     (F₁ (rr 0) (rr 3) * F₁ (rr 1) (rr 2) - F₂ (rr 0) (rr 3) * F₂ (rr 1) (rr 2)))) +
         (wJ * ((F₁ (rr 0) (rr 1) - F₂ (rr 0) (rr 1)) * R (rr 2) (rr 3) +
                (F₁ (rr 2) (rr 3) - F₂ (rr 2) (rr 3)) * R (rr 0) (rr 1)) +
          wW * ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) +
                (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2) +
                (F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2) +
                (F₁ (rr 1) (rr 2) - F₂ (rr 1) (rr 2)) * R (rr 0) (rr 3)))) := by
      dsimp only [term]; ring
    rw [hfac, abs_mul (c4.coeff rr)]
    have hb1 : |J * (F₁ (rr 0) (rr 1) * F₁ (rr 2) (rr 3) - F₂ (rr 0) (rr 1) * F₂ (rr 2) (rr 3)) +
        (W / 4) * ((F₁ (rr 0) (rr 2) * F₁ (rr 1) (rr 3) - F₂ (rr 0) (rr 2) * F₂ (rr 1) (rr 3)) +
                   (F₁ (rr 0) (rr 3) * F₁ (rr 1) (rr 2) - F₂ (rr 0) (rr 3) * F₂ (rr 1) (rr 2)))| ≤
        (J + W / 2) * (8 * H * E_rr) := by
      have t1 := abs_add_le (J * (F₁ (rr 0) (rr 1) * F₁ (rr 2) (rr 3) - F₂ (rr 0) (rr 1) * F₂ (rr 2) (rr 3)))
        ((W / 4) * ((F₁ (rr 0) (rr 2) * F₁ (rr 1) (rr 3) - F₂ (rr 0) (rr 2) * F₂ (rr 1) (rr 3)) +
                    (F₁ (rr 0) (rr 3) * F₁ (rr 1) (rr 2) - F₂ (rr 0) (rr 3) * F₂ (rr 1) (rr 2))))
      rw [abs_mul J, abs_mul (W / 4), abs_of_nonneg hJ_nn, abs_of_nonneg (by positivity : 0 ≤ W / 4)] at t1
      have t2 := abs_add_le (F₁ (rr 0) (rr 2) * F₁ (rr 1) (rr 3) - F₂ (rr 0) (rr 2) * F₂ (rr 1) (rr 3))
        (F₁ (rr 0) (rr 3) * F₁ (rr 1) (rr 2) - F₂ (rr 0) (rr 3) * F₂ (rr 1) (rr 2))
      have h0123 := mul_le_mul_of_nonneg_left (hd_sq 0 1 2 3 (by decide) (by decide)) hJ_nn
      have h0213 := mul_le_mul_of_nonneg_left
        (t2.trans (add_le_add (hd_sq 0 2 1 3 (by decide) (by decide)) (hd_sq 0 3 1 2 (by decide) (by decide))))
        (by positivity : 0 ≤ W / 4)
      linarith
    have hb2 : |wJ * ((F₁ (rr 0) (rr 1) - F₂ (rr 0) (rr 1)) * R (rr 2) (rr 3) +
            (F₁ (rr 2) (rr 3) - F₂ (rr 2) (rr 3)) * R (rr 0) (rr 1)) +
        wW * ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) +
              (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2) +
              (F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2) +
              (F₁ (rr 1) (rr 2) - F₂ (rr 1) (rr 2)) * R (rr 0) (rr 3))| ≤
        2 * (J + W / 2) * (V * E_rr) := by
      have t1 := abs_add_le
        (wJ * ((F₁ (rr 0) (rr 1) - F₂ (rr 0) (rr 1)) * R (rr 2) (rr 3) + (F₁ (rr 2) (rr 3) - F₂ (rr 2) (rr 3)) * R (rr 0) (rr 1)))
        (wW * ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) + (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2) +
               (F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2) + (F₁ (rr 1) (rr 2) - F₂ (rr 1) (rr 2)) * R (rr 0) (rr 3)))
      rw [abs_mul wJ, abs_mul wW, abs_of_nonneg hwJ_nn, abs_of_nonneg hwW_nn] at t1
      have t2 := abs_add_le ((F₁ (rr 0) (rr 1) - F₂ (rr 0) (rr 1)) * R (rr 2) (rr 3))
        ((F₁ (rr 2) (rr 3) - F₂ (rr 2) (rr 3)) * R (rr 0) (rr 1))
      have t3 : |(F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) +
          (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2) +
          (F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2) +
          (F₁ (rr 1) (rr 2) - F₂ (rr 1) (rr 2)) * R (rr 0) (rr 3)| ≤ 4 * (((d : ℝ) * V) * E_rr) := by
        have s1 := abs_add_le ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) +
            (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2) +
            (F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2))
          ((F₁ (rr 1) (rr 2) - F₂ (rr 1) (rr 2)) * R (rr 0) (rr 3))
        have s2 := abs_add_le ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3) +
            (F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2))
          ((F₁ (rr 0) (rr 3) - F₂ (rr 0) (rr 3)) * R (rr 1) (rr 2))
        have s3 := abs_add_le ((F₁ (rr 0) (rr 2) - F₂ (rr 0) (rr 2)) * R (rr 1) (rr 3))
          ((F₁ (rr 1) (rr 3) - F₂ (rr 1) (rr 3)) * R (rr 0) (rr 2))
        linarith [hd_R 0 2 1 3 (by decide), hd_R 1 3 0 2 (by decide), hd_R 0 3 1 2 (by decide), hd_R 1 2 0 3 (by decide)]
      have hcomb : (2 * wJ + 4 * wW) * (((d : ℝ) * V) * E_rr) = 2 * (J + W / 2) * (V * E_rr) := by
        dsimp only [wJ, wW]; field_simp [hd_pos.ne']
      have h2J := mul_le_mul_of_nonneg_left (t2.trans (add_le_add (hd_R 0 1 2 3 (by decide)) (hd_R 2 3 0 1 (by decide)))) hwJ_nn
      have h4W := mul_le_mul_of_nonneg_left t3 hwW_nn
      linarith
    have htot := (abs_add_le _ _).trans (add_le_add hb1 hb2)
    refine (mul_le_mul_of_nonneg_left htot (abs_nonneg _)).trans_eq ?_
    dsimp only [M_err, E_rr]; ring
  have hsr : Summable (fun rr : Fin 4 → LatticeSite => ‖term F₁ rr - term F₂ rr‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun rr => by rw [Real.norm_eq_abs]; exact hpt_rr rr) (c4.summable.mul_left M_err)
  calc |∑' rr, (term F₁ rr - term F₂ rr)|
      ≤ ∑' rr, ‖term F₁ rr - term F₂ rr‖ := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsr
    _ ≤ ∑' rr, M_err * (|c4.coeff rr| * pathWeight (μ / 4) (pathParam rr)) :=
        hsr.tsum_le_tsum (fun rr => by rw [Real.norm_eq_abs]; exact hpt_rr rr) (c4.summable.mul_left M_err)
    _ = M_err * weightedL1Norm c4 := by rw [tsum_mul_left]; rfl

/-- **End-to-End Schur-Step Quartic Bulk Comparison (Winding Bound):**
for EVERY layer `r : Fin s` (`m_c = torusDim m L r`, `n_f = m_c * L`, `h = s - 1 - r`),
EVERY quarter-rate quartic list `c4 : FullPathCoeffSpace 4 (fam.m_op / 4)`, and EVERY
`0 < lam ≤ min (fam.m_C / 2) (fam.m_op / 4)`:
the difference between the exact Schur-step quartic expectation increment
`E[evalTorusQuart n_f (liftColorQuart T c4) X_{r+1}] - E[evalTorusQuart m_c (liftColorQuart T (T_h c4)) X_r]`
and the bulk source
`m_c² * quarticToConst M T fam h c4 + ∑_a E[evalTorusQuadRaw m_c (quarticToQuadContr M T hL fam h c4) (X_r · a)]`
is bounded in absolute value by
`n_f² * (8 * (J + W / 2) * H * (4 H + V_max)) * ‖c4‖ * exp(-lam * n_f)`! -/
public theorem evalTorusQuart_schur_step_bulk_cmp
    (M : PCMGroupRep) {L : ℕ} (hL : 6 ≤ L) [NeZero L]
    (fam : ScalarBlockOperatorFamily smoothL5Profile1D L)
    (hL_hist : fam.C_hist / (fam.m_op ^ 2 * (L : ℝ)) ≤ 1 / 1350)
    (spec : GroupObsSpec M L)
    (hbwt : ∀ p : Fin L × Fin L, spec.b_wt p = smoothL5BumpWeight L p)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (m : ℕ) [NeZero m] (s : ℕ) {D : ℕ}
    (eIdx : MultiLayerUnpinnedSite m L s × Fin M.dim ≃ Fin D)
    (r : Fin s) (c4 : FullPathCoeffSpace 4 (fam.m_op / 4))
    (hcoeff_eq : ∀ u, (fullHigherSubstOp L 4 (fam.P (s - 1 - r.val)) (0, 0) (fun _ => c4)).coeff u =
      fullHigherSubstCoeff L 4 (fam.P (s - 1 - r.val)) (0, 0) (fun _ => c4) u)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_C : lam ≤ fam.m_C / 2) (hlam_op : lam ≤ fam.m_op / 4) :
    let Q := multiLayerFullMatrix spec m s eIdx
    let m_c := torusDim m L r.castSucc.val
    let n_f := m_c * L
    let h := s - 1 - r.val
    let f_fine : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
      fun z x a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.succ x
    let f_coarse : (Fin D → ℝ) → TorusSite m_c → Fin M.dim → ℝ :=
      fun z Y a => extendPinnedScalar (fun p => z (eIdx (p, a))) r.castSucc Y
    let c4_next := fullHigherSubstOp L 4 (fam.P h) (0, 0) (fun _ => c4)
    let C_P : ℝ := max 2 fam.C0
    let C_base : ℝ := 5400 * (m : ℝ) ^ 4 + covEnvConst fam
    let V_max : ℝ := 4 * (C_base * (C_P ^ 2) ^ r.succ.val)
    Integrable (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_fine z)) (centeredGaussProb Q) ∧
    Integrable (fun z => evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z)) (centeredGaussProb Q) ∧
    (∀ a : Fin M.dim, Integrable (fun z =>
      evalTorusQuadRaw m_c (quarticToQuadContr M T hL fam h c4) (fun Y => f_coarse z Y a)) (centeredGaussProb Q)) ∧
    |(∫ z, evalTorusQuart n_f (liftColorQuart T c4) (f_fine z) ∂(centeredGaussProb Q)) -
     (∫ z, evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z) ∂(centeredGaussProb Q)) -
     (((m_c : ℝ) ^ 2) * quarticToConst M T fam h c4 +
      ∑ a : Fin M.dim, ∫ z, evalTorusQuadRaw m_c (quarticToQuadContr M T hL fam h c4)
        (fun Y => f_coarse z Y a) ∂(centeredGaussProb Q))| ≤
      ((n_f : ℝ) ^ 2) *
        (8 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) * covEnvConst fam *
          (4 * covEnvConst fam + V_max)) *
        weightedL1Norm c4 * Real.exp (-lam * (n_f : ℝ)) := by
  intro Q m_c n_f h f_fine f_coarse c4_next C_P C_base V_max
  have hσ4 : 0 ≤ fam.m_op / 4 := (div_pos fam.hm_op (by norm_num)).le
  have hσ2 : 0 ≤ fam.m_op / 2 := (half_pos fam.hm_op).le
  have hd_pos : (0 : ℝ) < (M.dim : ℝ) := by exact_mod_cast M.dim_pos
  have hJ_nn : 0 ≤ lieCasimirSqNorm T := frobNormSq_nonneg_pfc (lieCasimirMat T)
  have hW_nn : 0 ≤ lieAnticommSqSum T :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      frobNormSq_nonneg_pfc (T a * T b + T b * T a)
  have hH_nn : 0 ≤ covEnvConst fam := covEnvConst_nonneg fam
  have hV_nn : 0 ≤ V_max := by
    have : 0 ≤ C_P := by linarith [le_max_left (2 : ℝ) fam.C0]
    dsimp only [V_max, C_base]; positivity
  -- Step 1: exact polarized Schur-step identity + exact zero-winding substitution for `f_pred`.
  let f_pred : (Fin D → ℝ) → TorusSite n_f → Fin M.dim → ℝ :=
    fun z x a => ∑ Y : TorusSite m_c, torusP fam h m_c x Y * f_coarse z Y a
  have hdiff := evalTorusQuart_liftColor_schur_diff_expect M hL fam hL_hist spec hbwt T hskew
    m s eIdx r hσ4 c4
  have hsubst_pt : ∀ z : Fin D → ℝ,
      evalTorusQuart n_f (liftColorQuart T c4) (f_pred z) =
      evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z) := fun z => by
    have h1 := evalTorusQuart_subst_eq_gen hL fam h m_c hσ4 (liftColorQuart T c4)
      (fun a u => (fullHigherSubstOp_weightedL1Smul_coeff_pfc (fam.P h) c4 hcoeff_eq _ u).1) (f_coarse z)
    rw [h1]
    unfold evalTorusQuart
    refine Finset.sum_congr rfl fun O _ => Finset.sum_congr rfl fun a _ => tsum_congr fun u => ?_
    congr 1
    have h2 := fullHigherSubstOp_weightedL1Smul_coeff_pfc (fam.P h) c4 hcoeff_eq
      (symQuarticTensor (T (a 0)) (T (a 1)) (T (a 2)) (T (a 3))) u
    exact h2.1.trans h2.2
  have hint_fine : Integrable (fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_fine z)) (centeredGaussProb Q) := hdiff.1
  have hint_coarse : Integrable (fun z => evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z)) (centeredGaussProb Q) := by
    have hfun : (fun z => evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z)) =
        fun z => evalTorusQuart n_f (liftColorQuart T c4) (f_pred z) := funext fun z => (hsubst_pt z).symm
    rw [hfun]; exact hdiff.2.1
  let c2 := quarticToQuadContr M T hL fam h c4
  have hraw := fun a : Fin M.dim =>
    evalTorusQuadRaw_layer_expect M hL fam hL_hist spec hbwt m s eIdx r.castSucc a hσ2 c2
  refine ⟨hint_fine, hint_coarse, fun a => (hraw a).1, ?_⟩
  have hVr_le : 4 * (C_base * (C_P ^ 2) ^ r.castSucc.val) ≤ V_max := by
    have h1 : (1 : ℝ) ≤ C_P ^ 2 := by have : (2 : ℝ) ≤ C_P := le_max_left 2 fam.C0; nlinarith
    have hCbase_nn : 0 ≤ C_base := by dsimp only [C_base]; positivity
    dsimp only [V_max]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by simp)) hCbase_nn) (by norm_num)
  have hint_pred_eq : (∫ z, evalTorusQuart m_c (liftColorQuart T c4_next) (f_coarse z) ∂(centeredGaussProb Q)) =
      ∫ z, evalTorusQuart n_f (liftColorQuart T c4) (f_pred z) ∂(centeredGaussProb Q) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => (hsubst_pt z).symm)
  rw [hint_pred_eq, hdiff.2.2]
  -- Step 2: Reindex `TorusSite n_f` as `TorusSite m_c × blockAnchorSites L (0, 0)`.
  let eBlk : (Fin L × Fin L) ≃ blockAnchorSites L (0, 0) :=
    { toFun := fun p => ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
        simp only [blockAnchorSites, Finset.mem_product, Finset.mem_Ico, mul_zero, zero_add, mul_one]
        exact ⟨⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.1.isLt⟩,
          ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr p.2.isLt⟩⟩⟩
      invFun := fun o =>
        have ho := mem_blockAnchorSites o.2
        (⟨o.1.1.toNat, by omega⟩, ⟨o.1.2.toNat, by omega⟩)
      left_inv := fun ⟨_, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨_, _⟩, hxy⟩ => by have := mem_blockAnchorSites hxy; ext <;> dsimp only <;> omega }
  let Xsite : TorusSite m_c → LatticeSite → TorusSite n_f :=
    fun O_c o => projTorus n_f (latAdd (latScale (L : ℤ) (liftSite O_c)) o)
  have hblk_proj : ∀ (O_c : TorusSite m_c) (p : Fin L × Fin L),
      torusBlockProdEquiv_pfc m_c L (O_c, p) = Xsite O_c (eBlk p).1 := fun O_c p => by
    ext <;> dsimp only [torusBlockProdEquiv_pfc, Equiv.coe_fn_mk, Xsite, projTorus, latAdd, latScale, liftSite, eBlk] <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul] <;> ring
  let D_tor : TorusSite n_f → LatticeSite → LatticeSite → ℝ := fun O r₁ r₂ =>
    torusC fam h m_c (O + projTorus n_f r₁) (O + projTorus n_f r₂) -
    torusC fam h m_c O (O + projTorus n_f r₂) -
    torusC fam h m_c (O + projTorus n_f r₁) O +
    torusC fam h m_c O O
  let R_sum : TorusSite n_f → LatticeSite → LatticeSite → ℝ := fun O r₁ r₂ =>
    ∑ a : Fin M.dim, ∫ z,
      (f_pred z (O + projTorus n_f r₁) a - f_pred z O a) *
      (f_pred z (O + projTorus n_f r₂) a - f_pred z O a) ∂(centeredGaussProb Q)
  have hR_le : ∀ (O : TorusSite n_f) (r₁ r₂ : LatticeSite), |R_sum O r₁ r₂| ≤ (M.dim : ℝ) * V_max := fun O r₁ r₂ =>
    R_sum_abs_le_pfc M hL fam hL_hist spec hbwt m s eIdx r O r₁ r₂
  have hP_abs : ∀ x : LatticeSite, Summable (fun y : LatticeSite => |fam.P h x y|) ∧
      ∑' y : LatticeSite, |fam.P h x y| ≤ fam.C0 := fun x => by
    have hts := fam_P_exp_tsum_pfc fam h x
    have ha : Summable (fun y : LatticeSite => |fam.P h x y|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun y =>
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1
    exact ⟨ha, (ha.tsum_le_tsum (fun y =>
      le_mul_of_one_le_right (abs_nonneg _)
        (Real.one_le_exp (mul_nonneg fam.hm_op.le (by unfold siteDistToCoarse; positivity)))) hts.1).trans hts.2⟩
  have hsd_abs : ∀ (o r0 : LatticeSite),
      Summable (fun u : LatticeSite => |substKerDiff (fam.P h) o r0 u|) ∧
      ∑' u : LatticeSite, |substKerDiff (fam.P h) o r0 u| ≤ 2 * fam.C0 := fun o r0 => by
    have h1 := hP_abs (o.1 + r0.1, o.2 + r0.2); have h2 := hP_abs o
    have hs := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => abs_sub _ _) (h1.1.add h2.1)
    refine ⟨hs, (hs.tsum_le_tsum (fun u => abs_sub _ _) (h1.1.add h2.1)).trans ?_⟩
    rw [h1.1.tsum_add h2.1]; linarith [h1.2, h2.2]
  have hR_expand : ∀ (O_c : TorusSite m_c) (o r₁ r₂ r₃ r₄ : LatticeSite),
      covDoubleDiff fam h o r₁ r₂ * R_sum (Xsite O_c o) r₃ r₄ =
      ∑ a : Fin M.dim, ∑' uu : LatticeSite × LatticeSite,
        (anchoredQuarticPacket fam h (0, 0) o r₁ r₂ r₃ r₄).coeff uu *
        ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
          (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q) := fun O_c o r₁ r₂ r₃ r₄ => by
    dsimp only [R_sum]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfp : ∀ (z : Fin D → ℝ) (r0 : LatticeSite),
        f_pred z (Xsite O_c o + projTorus n_f r0) a - f_pred z (Xsite O_c o) a =
        ∑' u : LatticeSite, substKerDiff (fam.P h) o r0 u *
          (f_coarse z (O_c + projTorus m_c u) a - f_coarse z O_c a) := fun z r0 => by
      dsimp only [f_pred, Xsite]; rw [← projTorus_add_pfc]
      have h1 := torusP_diff_eq_tsum_substKerDiff_pfc hL fam h m_c (fun Y => f_coarse z Y a) (liftSite O_c)
        (latAdd (latScale (L : ℤ) (liftSite O_c)) o) r0
      have hO : projTorus m_c (liftSite O_c) = O_c := by
        rcases O_c with ⟨O1, O2⟩; unfold projTorus liftSite; ext <;> simp
      rw [hO] at h1
      change _ = _
      rw [h1]; refine tsum_congr fun u => ?_
      congr 1; unfold substKerDiff
      have ha1 : ((latAdd (latScale (L : ℤ) (liftSite O_c)) o).1 + r0.1,
          (latAdd (latScale (L : ℤ) (liftSite O_c)) o).2 + r0.2) =
          latAdd (o.1 + r0.1, o.2 + r0.2) (latScale (L : ℤ) (liftSite O_c)) := by ext <;> simp [latAdd] <;> ring
      have ha2 : latAdd (latScale (L : ℤ) (liftSite O_c)) o =
          latAdd o (latScale (L : ℤ) (liftSite O_c)) := by ext <;> simp [latAdd] <;> ring
      have ha3 : latAdd (liftSite O_c) u = latAdd u (liftSite O_c) := by ext <;> simp [latAdd] <;> ring
      rw [ha1, ha2, ha3, (fam_trans_inv hL fam h).2.2 (liftSite O_c) (o.1 + r0.1, o.2 + r0.2) u,
        (fam_trans_inv hL fam h).2.2 (liftSite O_c) o u]
    have hprod_pt : ∀ z : Fin D → ℝ,
        (f_pred z (Xsite O_c o + projTorus n_f r₃) a - f_pred z (Xsite O_c o) a) *
        (f_pred z (Xsite O_c o + projTorus n_f r₄) a - f_pred z (Xsite O_c o) a) =
        ∑' uu : LatticeSite × LatticeSite,
          (substKerDiff (fam.P h) o r₃ uu.1 * substKerDiff (fam.P h) o r₄ uu.2) *
          ((f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
           (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a)) := fun z => by
      rw [hfp z r₃, hfp z r₄]
      let Bz : ℝ := 2 * ∑ Y : TorusSite m_c, |f_coarse z Y a|
      have hBz_le : ∀ u : LatticeSite, |f_coarse z (O_c + projTorus m_c u) a - f_coarse z O_c a| ≤ Bz := fun u => by
        have hY : ∀ Y : TorusSite m_c, |f_coarse z Y a| ≤ ∑ Y' : TorusSite m_c, |f_coarse z Y' a| := fun Y =>
          Finset.single_le_sum (f := fun Y' : TorusSite m_c => |f_coarse z Y' a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ Y)
        dsimp only [Bz]; exact (abs_sub _ _).trans (by linarith [hY (O_c + projTorus m_c u), hY O_c])
      have hs3 : Summable (fun u => |substKerDiff (fam.P h) o r₃ u * (f_coarse z (O_c + projTorus m_c u) a - f_coarse z O_c a)|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBz_le u) (abs_nonneg _)) ((hsd_abs o r₃).1.mul_right Bz)
      have hs4 : Summable (fun u => |substKerDiff (fam.P h) o r₄ u * (f_coarse z (O_c + projTorus m_c u) a - f_coarse z O_c a)|) :=
        Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun u => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hBz_le u) (abs_nonneg _)) ((hsd_abs o r₄).1.mul_right Bz)
      obtain ⟨_, ep⟩ := tsum_prod_mul_pfc hs3 hs4
      rw [← ep]; exact tsum_congr fun ⟨u₁, u₂⟩ => by ring
    simp_rw [hprod_pt]
    let g : (LatticeSite × LatticeSite) → (Fin D → ℝ) → ℝ := fun uu z =>
      (substKerDiff (fam.P h) o r₃ uu.1 * substKerDiff (fam.P h) o r₄ uu.2) *
      ((f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
       (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a))
    have hg_int : ∀ uu, Integrable (g uu) (centeredGaussProb Q) := fun uu =>
      ((hraw a).2.1 O_c uu.1 uu.2).1.const_mul _
    have hpair_abs : Summable (fun uu : LatticeSite × LatticeSite =>
        |substKerDiff (fam.P h) o r₃ uu.1 * substKerDiff (fam.P h) o r₄ uu.2|) :=
      ((hsd_abs o r₃).1.mul_of_nonneg (hsd_abs o r₄).1 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)).congr
        fun uu => (abs_mul _ _).symm
    have hsum_lint : ∑' uu : LatticeSite × LatticeSite, ∫⁻ z, ‖g uu z‖ₑ ∂(centeredGaussProb Q) ≠ ⊤ := by
      have hs_real : Summable (fun uu => ∫ z, ‖g uu z‖ ∂(centeredGaussProb Q)) := by
        refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun uu => ?_)
          (hpair_abs.mul_right V_max)
        have heq : (fun z => ‖g uu z‖) = fun z => |substKerDiff (fam.P h) o r₃ uu.1 * substKerDiff (fam.P h) o r₄ uu.2| *
            |(f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a)| :=
          funext fun z => by dsimp only [g]; rw [Real.norm_eq_abs, abs_mul]
        rw [heq, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (((hraw a).2.1 O_c uu.1 uu.2).2.trans hVr_le) (abs_nonneg _)
      have heq_e : ∀ uu, (∫⁻ z, ‖g uu z‖ₑ ∂(centeredGaussProb Q)) =
          ENNReal.ofReal (∫ z, ‖g uu z‖ ∂(centeredGaussProb Q)) := fun uu =>
        (ofReal_integral_norm_eq_lintegral_enorm (hg_int uu)).symm
      simp_rw [heq_e, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hs_real]
      exact ENNReal.ofReal_ne_top
    rw [integral_tsum (fun uu => (hg_int uu).aestronglyMeasurable) hsum_lint, ← tsum_mul_left]
    refine tsum_congr fun uu => ?_
    dsimp only [g]; rw [integral_const_mul, anchoredQuarticPacket_coeff]
    have hlat : ∀ x : LatticeSite, latAdd (0, 0) x = x := fun ⟨_, _⟩ => by simp [latAdd]
    rw [hlat uu.1, hlat uu.2]; ring
  -- Step 3: Exact identity for the bulk `covDoubleDiff` sum.
  let wJ : ℝ := lieCasimirSqNorm T / (M.dim : ℝ)
  let wW : ℝ := lieAnticommSqSum T / (4 * (M.dim : ℝ))
  have hwJ_nn : 0 ≤ wJ := div_nonneg hJ_nn hd_pos.le
  have hwW_nn : 0 ≤ wW := div_nonneg hW_nn (by positivity)
  let bulk_term : TorusSite m_c → LatticeSite → (Fin 4 → LatticeSite) → ℝ := fun O_c o rr =>
    c4.coeff rr *
      (lieCasimirSqNorm T * (covDoubleDiff fam h o (rr 0) (rr 1) * covDoubleDiff fam h o (rr 2) (rr 3)) +
       (lieAnticommSqSum T / 4) *
         (covDoubleDiff fam h o (rr 0) (rr 2) * covDoubleDiff fam h o (rr 1) (rr 3) +
          covDoubleDiff fam h o (rr 0) (rr 3) * covDoubleDiff fam h o (rr 1) (rr 2)) +
       wJ * (covDoubleDiff fam h o (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
             covDoubleDiff fam h o (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
       wW * (covDoubleDiff fam h o (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
             covDoubleDiff fam h o (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
             covDoubleDiff fam h o (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
             covDoubleDiff fam h o (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3)))
  have hH_bds := fam_C_uniform_H_bounds fam h m_c hlam_pos hlam_C
  have hDinf_le : ∀ o r₁ r₂, |covDoubleDiff fam h o r₁ r₂| ≤ 4 * covEnvConst fam := fun o r₁ r₂ => by
    unfold covDoubleDiff
    have t1 := abs_add_le (fam.C_ker h (latAdd o r₁) (latAdd o r₂) - fam.C_ker h o (latAdd o r₂) - fam.C_ker h (latAdd o r₁) o) (fam.C_ker h o o)
    have t2 := abs_sub (fam.C_ker h (latAdd o r₁) (latAdd o r₂) - fam.C_ker h o (latAdd o r₂)) (fam.C_ker h (latAdd o r₁) o)
    have t3 := abs_sub (fam.C_ker h (latAdd o r₁) (latAdd o r₂)) (fam.C_ker h o (latAdd o r₂))
    linarith [hH_bds.1 (latAdd o r₁) (latAdd o r₂), hH_bds.1 o (latAdd o r₂), hH_bds.1 (latAdd o r₁) o, hH_bds.1 o o]
  have hDtor_le : ∀ O r₁ r₂, |D_tor O r₁ r₂| ≤ 4 * covEnvConst fam := fun O r₁ r₂ => by
    dsimp only [D_tor]
    have t1 := abs_add_le (torusC fam h m_c (O + projTorus n_f r₁) (O + projTorus n_f r₂) -
      torusC fam h m_c O (O + projTorus n_f r₂) - torusC fam h m_c (O + projTorus n_f r₁) O) (torusC fam h m_c O O)
    have t2 := abs_sub (torusC fam h m_c (O + projTorus n_f r₁) (O + projTorus n_f r₂) -
      torusC fam h m_c O (O + projTorus n_f r₂)) (torusC fam h m_c (O + projTorus n_f r₁) O)
    have t3 := abs_sub (torusC fam h m_c (O + projTorus n_f r₁) (O + projTorus n_f r₂)) (torusC fam h m_c O (O + projTorus n_f r₂))
    linarith [hH_bds.2.1 (O + projTorus n_f r₁) (O + projTorus n_f r₂), hH_bds.2.1 O (O + projTorus n_f r₂),
      hH_bds.2.1 (O + projTorus n_f r₁) O, hH_bds.2.1 O O]
  have hc4_abs : Summable (fun rr : Fin 4 → LatticeSite => |c4.coeff rr|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rr => by
      have hp : 0 ≤ pathParam rr := by linarith [pathParam_ge_one rr]
      have h1 : 1 ≤ pathWeight (fam.m_op / 4) (pathParam rr) := by
        unfold pathWeight; have := Real.one_le_exp (mul_nonneg hσ4 hp); nlinarith
      exact le_mul_of_one_le_right (abs_nonneg _) h1) c4.summable
  have hcomb_R : (2 * wJ + 4 * wW) * (4 * covEnvConst fam * ((M.dim : ℝ) * V_max)) =
      8 * covEnvConst fam * V_max * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := by
    dsimp only [wJ, wW]; field_simp [hd_pos.ne']; ring
  have hsum_F_part1 : ∀ (F : LatticeSite → LatticeSite → ℝ),
      (∀ a b, |F a b| ≤ 4 * covEnvConst fam) →
      ∀ rr : Fin 4 → LatticeSite,
      |lieCasimirSqNorm T * (F (rr 0) (rr 1) * F (rr 2) (rr 3)) +
        (lieAnticommSqSum T / 4) * (F (rr 0) (rr 2) * F (rr 1) (rr 3) + F (rr 0) (rr 3) * F (rr 1) (rr 2))| ≤
      16 * (covEnvConst fam) ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := fun F hF rr => by
    have hFF : ∀ a b c d, |F a b * F c d| ≤ 16 * (covEnvConst fam) ^ 2 := fun a b c d => by
      rw [abs_mul]; exact (mul_le_mul (hF a b) (hF c d) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have t1 := abs_add_le (lieCasimirSqNorm T * (F (rr 0) (rr 1) * F (rr 2) (rr 3)))
      ((lieAnticommSqSum T / 4) * (F (rr 0) (rr 2) * F (rr 1) (rr 3) + F (rr 0) (rr 3) * F (rr 1) (rr 2)))
    rw [abs_mul (lieCasimirSqNorm T), abs_mul (lieAnticommSqSum T / 4),
      abs_of_nonneg hJ_nn, abs_of_nonneg (by positivity : 0 ≤ lieAnticommSqSum T / 4)] at t1
    have t2 := abs_add_le (F (rr 0) (rr 2) * F (rr 1) (rr 3)) (F (rr 0) (rr 3) * F (rr 1) (rr 2))
    nlinarith [hFF (rr 0) (rr 1) (rr 2) (rr 3), hFF (rr 0) (rr 2) (rr 1) (rr 3), hFF (rr 0) (rr 3) (rr 1) (rr 2)]
  have hsum_F_part2 : ∀ (O : TorusSite n_f) (F : LatticeSite → LatticeSite → ℝ),
      (∀ a b, |F a b| ≤ 4 * covEnvConst fam) →
      ∀ rr : Fin 4 → LatticeSite,
      |wJ * (F (rr 0) (rr 1) * R_sum O (rr 2) (rr 3) + F (rr 2) (rr 3) * R_sum O (rr 0) (rr 1)) +
        wW * (F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) + F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
              F (rr 0) (rr 3) * R_sum O (rr 1) (rr 2) + F (rr 1) (rr 2) * R_sum O (rr 0) (rr 3))| ≤
      8 * covEnvConst fam * V_max * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) := fun O F hF rr => by
    have hFR : ∀ a b c d, |F a b * R_sum O c d| ≤ 4 * covEnvConst fam * ((M.dim : ℝ) * V_max) := fun a b c d => by
      rw [abs_mul]; exact mul_le_mul (hF a b) (hR_le O c d) (abs_nonneg _) (by positivity)
    have t1 := abs_add_le (wJ * (F (rr 0) (rr 1) * R_sum O (rr 2) (rr 3) + F (rr 2) (rr 3) * R_sum O (rr 0) (rr 1)))
      (wW * (F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) + F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
             F (rr 0) (rr 3) * R_sum O (rr 1) (rr 2) + F (rr 1) (rr 2) * R_sum O (rr 0) (rr 3)))
    rw [abs_mul wJ, abs_mul wW, abs_of_nonneg hwJ_nn, abs_of_nonneg hwW_nn] at t1
    have t2 := abs_add_le (F (rr 0) (rr 1) * R_sum O (rr 2) (rr 3)) (F (rr 2) (rr 3) * R_sum O (rr 0) (rr 1))
    have t3 : |F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) + F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
        F (rr 0) (rr 3) * R_sum O (rr 1) (rr 2) + F (rr 1) (rr 2) * R_sum O (rr 0) (rr 3)| ≤
        4 * (4 * covEnvConst fam * ((M.dim : ℝ) * V_max)) := by
      have s1 := abs_add_le (F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) + F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
          F (rr 0) (rr 3) * R_sum O (rr 1) (rr 2)) (F (rr 1) (rr 2) * R_sum O (rr 0) (rr 3))
      have s2 := abs_add_le (F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) + F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2))
        (F (rr 0) (rr 3) * R_sum O (rr 1) (rr 2))
      have s3 := abs_add_le (F (rr 0) (rr 2) * R_sum O (rr 1) (rr 3)) (F (rr 1) (rr 3) * R_sum O (rr 0) (rr 2))
      linarith [hFR (rr 0) (rr 2) (rr 1) (rr 3), hFR (rr 1) (rr 3) (rr 0) (rr 2),
        hFR (rr 0) (rr 3) (rr 1) (rr 2), hFR (rr 1) (rr 2) (rr 0) (rr 3)]
    nlinarith [hFR (rr 0) (rr 1) (rr 2) (rr 3), hFR (rr 2) (rr 3) (rr 0) (rr 1), hcomb_R]
  have hbulk_eq : (∑ O_c : TorusSite m_c, ∑ o ∈ blockAnchorSites L (0, 0),
        ∑' rr : Fin 4 → LatticeSite, bulk_term O_c o rr) =
      ((m_c : ℝ) ^ 2) * quarticToConst M T fam h c4 +
      ∑ a : Fin M.dim, ∫ z, evalTorusQuadRaw m_c c2 (fun Y => f_coarse z Y a) ∂(centeredGaussProb Q) := by
    have hconst_s : ∀ o : LatticeSite, Summable (fun rr : Fin 4 → LatticeSite => c4.coeff rr *
        (lieCasimirSqNorm T * (covDoubleDiff fam h o (rr 0) (rr 1) * covDoubleDiff fam h o (rr 2) (rr 3)) +
         (lieAnticommSqSum T / 4) *
           (covDoubleDiff fam h o (rr 0) (rr 2) * covDoubleDiff fam h o (rr 1) (rr 3) +
            covDoubleDiff fam h o (rr 0) (rr 3) * covDoubleDiff fam h o (rr 1) (rr 2)))) := fun o =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rr => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_F_part1 (covDoubleDiff fam h o) (hDinf_le o) rr) (abs_nonneg _))
        (hc4_abs.mul_right (16 * (covEnvConst fam) ^ 2 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2))))
    have hquad_s : ∀ (O_c : TorusSite m_c) (o : LatticeSite), Summable (fun rr : Fin 4 → LatticeSite => c4.coeff rr *
        (wJ * (covDoubleDiff fam h o (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
               covDoubleDiff fam h o (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
         wW * (covDoubleDiff fam h o (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
               covDoubleDiff fam h o (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
               covDoubleDiff fam h o (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
               covDoubleDiff fam h o (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3)))) := fun O_c o =>
      Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun rr => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hsum_F_part2 (Xsite O_c o) (covDoubleDiff fam h o) (hDinf_le o) rr) (abs_nonneg _))
        (hc4_abs.mul_right (8 * covEnvConst fam * V_max * (lieCasimirSqNorm T + lieAnticommSqSum T / 2))))
    have hsplit_O : ∀ (O_c : TorusSite m_c) (o : LatticeSite),
        (∑' rr : Fin 4 → LatticeSite, bulk_term O_c o rr) =
        (∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
          (lieCasimirSqNorm T * (covDoubleDiff fam h o (rr 0) (rr 1) * covDoubleDiff fam h o (rr 2) (rr 3)) +
           (lieAnticommSqSum T / 4) *
             (covDoubleDiff fam h o (rr 0) (rr 2) * covDoubleDiff fam h o (rr 1) (rr 3) +
              covDoubleDiff fam h o (rr 0) (rr 3) * covDoubleDiff fam h o (rr 1) (rr 2)))) +
        (∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
          (wJ * (covDoubleDiff fam h o (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
                 covDoubleDiff fam h o (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
           wW * (covDoubleDiff fam h o (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
                 covDoubleDiff fam h o (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
                 covDoubleDiff fam h o (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
                 covDoubleDiff fam h o (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3)))) := fun O_c o => by
      rw [← (hconst_s o).tsum_add (hquad_s O_c o)]
      exact tsum_congr fun rr => by dsimp only [bulk_term]; ring
    simp_rw [hsplit_O, Finset.sum_add_distrib]
    congr 1
    · have hcard : (Fintype.card (TorusSite m_c) : ℝ) = (m_c : ℝ) ^ 2 := by
        rw [show Fintype.card (TorusSite m_c) = m_c * m_c by simp [TorusSite, Fintype.card_prod, ZMod.card]]; push_cast; ring
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; rfl
    · have hraw_eq : ∀ a : Fin M.dim,
          (∫ z, evalTorusQuadRaw m_c c2 (fun Y => f_coarse z Y a) ∂(centeredGaussProb Q)) =
          ∑ O : TorusSite m_c, ∑' uu : LatticeSite × LatticeSite, c2.coeff uu *
            ∫ z, (f_coarse z (O + projTorus m_c uu.1) a - f_coarse z O a) *
              (f_coarse z (O + projTorus m_c uu.2) a - f_coarse z O a) ∂(centeredGaussProb Q) :=
        fun a => (hraw a).2.2
      simp_rw [hraw_eq]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun O_c _ => ?_
      have hE_le : ∀ (a : Fin M.dim) (uu : LatticeSite × LatticeSite),
          |∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
            (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)| ≤ V_max := fun a uu => by
        have hn : |∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)| ≤
            ∫ z, |(f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a)| ∂(centeredGaussProb Q) := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z => (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a))
        exact (hn.trans ((hraw a).2.1 O_c uu.1 uu.2).2).trans hVr_le
      have h6_s := (sixPair_packet_weighted_sum M T hL fam h c4).1
      let pkt6 : LatticeSite → (Fin 4 → LatticeSite) → (LatticeSite × LatticeSite) → ℝ := fun o rr uu =>
        wJ * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 1) (rr 2) (rr 3)).coeff uu +
              (anchoredQuarticPacket fam h (0, 0) o (rr 2) (rr 3) (rr 0) (rr 1)).coeff uu) +
        wW * ((anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 2) (rr 1) (rr 3)).coeff uu +
              (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 3) (rr 0) (rr 2)).coeff uu +
              (anchoredQuarticPacket fam h (0, 0) o (rr 0) (rr 3) (rr 1) (rr 2)).coeff uu +
              (anchoredQuarticPacket fam h (0, 0) o (rr 1) (rr 2) (rr 0) (rr 3)).coeff uu)
      have h1_le_qw : ∀ uu : LatticeSite × LatticeSite, (1 : ℝ) ≤ quadPacketWeight (fam.m_op / 2) uu := fun uu => by
        have hu : 0 ≤ (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
          have : (0 : ℝ) ≤ ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ) := by
            exact_mod_cast add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
          linarith
        have hp1 : 1 ≤ pathWeight (fam.m_op / 2) (1 + ((|uu.1.1| + |uu.1.2| + |uu.2.1| + |uu.2.2| : ℤ) : ℝ)) := by
          unfold pathWeight; have := Real.one_le_exp (mul_nonneg hσ2 hu); nlinarith
        have hp3 : 0 ≤ (|(uu.1.1 * uu.2.1 + uu.1.2 * uu.2.2 : ℤ)| : ℝ) * pathWeight (fam.m_op / 2) 3 :=
          mul_nonneg (by positivity) (by unfold pathWeight; positivity)
        unfold quadPacketWeight; linarith
      have hprod_o_a_abs : ∀ o ∈ blockAnchorSites L (0, 0), ∀ a : Fin M.dim,
          Summable (fun p : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) =>
            |c4.coeff p.1 * pkt6 o p.1 p.2 *
              ∫ z, (f_coarse z (O_c + projTorus m_c p.2.1) a - f_coarse z O_c a) *
                (f_coarse z (O_c + projTorus m_c p.2.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)|) := fun o ho a => by
        refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun p => ?_)
          ((h6_s o ho).mul_right V_max)
        rw [abs_mul]
        exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (h1_le_qw p.2)) (hE_le a p.2) (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)
      have hprod_o_a : ∀ o ∈ blockAnchorSites L (0, 0), ∀ a : Fin M.dim,
          Summable (fun p : (Fin 4 → LatticeSite) × (LatticeSite × LatticeSite) =>
            c4.coeff p.1 * pkt6 o p.1 p.2 *
              ∫ z, (f_coarse z (O_c + projTorus m_c p.2.1) a - f_coarse z O_c a) *
                (f_coarse z (O_c + projTorus m_c p.2.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)) := fun o ho a =>
        Summable.of_abs (hprod_o_a_abs o ho a)
      have hstep_o : ∀ o ∈ blockAnchorSites L (0, 0),
          (∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
            (wJ * (covDoubleDiff fam h o (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
                   covDoubleDiff fam h o (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
             wW * (covDoubleDiff fam h o (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
                   covDoubleDiff fam h o (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
                   covDoubleDiff fam h o (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
                   covDoubleDiff fam h o (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3)))) =
          ∑ a : Fin M.dim, ∑' uu : LatticeSite × LatticeSite,
            (∑' rr : Fin 4 → LatticeSite, c4.coeff rr * pkt6 o rr uu) *
              ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
                (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q) := fun o ho => by
        have hrr_eq : ∀ rr : Fin 4 → LatticeSite,
            c4.coeff rr *
              (wJ * (covDoubleDiff fam h o (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
                     covDoubleDiff fam h o (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
               wW * (covDoubleDiff fam h o (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
                     covDoubleDiff fam h o (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
                     covDoubleDiff fam h o (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
                     covDoubleDiff fam h o (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3))) =
            ∑ a : Fin M.dim, ∑' uu : LatticeSite × LatticeSite,
              c4.coeff rr * pkt6 o rr uu *
                ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
                  (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q) := fun rr => by
          rw [hR_expand O_c o (rr 0) (rr 1) (rr 2) (rr 3), hR_expand O_c o (rr 2) (rr 3) (rr 0) (rr 1),
            hR_expand O_c o (rr 0) (rr 2) (rr 1) (rr 3), hR_expand O_c o (rr 1) (rr 3) (rr 0) (rr 2),
            hR_expand O_c o (rr 0) (rr 3) (rr 1) (rr 2), hR_expand O_c o (rr 1) (rr 2) (rr 0) (rr 3)]
          have hs_p : ∀ (r₁ r₂ r₃ r₄ : LatticeSite) (a : Fin M.dim),
              Summable (fun uu : LatticeSite × LatticeSite =>
                (anchoredQuarticPacket fam h (0, 0) o r₁ r₂ r₃ r₄).coeff uu *
                  ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
                    (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)) := fun r₁ r₂ r₃ r₄ a => by
            refine Summable.of_abs (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun uu => ?_)
              ((anchoredQuarticPacket fam h (0, 0) o r₁ r₂ r₃ r₄).summable.mul_right V_max))
            rw [abs_mul]
            exact mul_le_mul (le_mul_of_one_le_right (abs_nonneg _) (h1_le_qw uu)) (hE_le a uu) (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) (quadPacketWeight_pos _ _).le)
          simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [mul_add wJ, mul_add wW, mul_add wW, mul_add wW,
            ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
            ← (hs_p (rr 0) (rr 1) (rr 2) (rr 3) a |>.mul_left wJ).tsum_add (hs_p (rr 2) (rr 3) (rr 0) (rr 1) a |>.mul_left wJ),
            ← (hs_p (rr 0) (rr 2) (rr 1) (rr 3) a |>.mul_left wW).tsum_add (hs_p (rr 1) (rr 3) (rr 0) (rr 2) a |>.mul_left wW),
            ← ((hs_p (rr 0) (rr 2) (rr 1) (rr 3) a |>.mul_left wW).add (hs_p (rr 1) (rr 3) (rr 0) (rr 2) a |>.mul_left wW)).tsum_add
               (hs_p (rr 0) (rr 3) (rr 1) (rr 2) a |>.mul_left wW),
            ← (((hs_p (rr 0) (rr 2) (rr 1) (rr 3) a |>.mul_left wW).add (hs_p (rr 1) (rr 3) (rr 0) (rr 2) a |>.mul_left wW)).add
               (hs_p (rr 0) (rr 3) (rr 1) (rr 2) a |>.mul_left wW)).tsum_add (hs_p (rr 1) (rr 2) (rr 0) (rr 3) a |>.mul_left wW)]
          have hsL := ((hs_p (rr 0) (rr 1) (rr 2) (rr 3) a |>.mul_left wJ).add (hs_p (rr 2) (rr 3) (rr 0) (rr 1) a |>.mul_left wJ))
          have hsR := ((((hs_p (rr 0) (rr 2) (rr 1) (rr 3) a |>.mul_left wW).add (hs_p (rr 1) (rr 3) (rr 0) (rr 2) a |>.mul_left wW)).add
              (hs_p (rr 0) (rr 3) (rr 1) (rr 2) a |>.mul_left wW)).add (hs_p (rr 1) (rr 2) (rr 0) (rr 3) a |>.mul_left wW))
          rw [← hsL.tsum_add hsR, ← tsum_mul_left]
          exact tsum_congr fun uu => by dsimp only [pkt6]; ring
        simp_rw [hrr_eq]
        rw [Summable.tsum_finsetSum fun a _ => summable_tsum_of_abs_pfc (hprod_o_a_abs o ho a)]
        refine Finset.sum_congr rfl fun a _ => ?_
        let gQ : (Fin 4 → LatticeSite) → (LatticeSite × LatticeSite) → ℝ := fun rr uu =>
          c4.coeff rr * pkt6 o rr uu *
            ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)
        have hcommQ : (∑' rr : Fin 4 → LatticeSite, ∑' uu : LatticeSite × LatticeSite, gQ rr uu) =
            ∑' uu : LatticeSite × LatticeSite, ∑' rr : Fin 4 → LatticeSite, gQ rr uu :=
          (Summable.tsum_comm' (f := gQ) (hprod_o_a o ho a) (fun rr => (hprod_o_a o ho a).prod_factor rr)
            (fun uu => (hprod_o_a o ho a).prod_symm.prod_factor uu)).symm
        change (∑' rr, ∑' uu, gQ rr uu) = _
        rw [hcommQ]
        exact tsum_congr fun uu => tsum_mul_right
      rw [Finset.sum_congr rfl hstep_o, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs_o_uu : ∀ o ∈ blockAnchorSites L (0, 0), Summable (fun uu : LatticeSite × LatticeSite =>
          (∑' rr : Fin 4 → LatticeSite, c4.coeff rr * pkt6 o rr uu) *
            ∫ z, (f_coarse z (O_c + projTorus m_c uu.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c uu.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q)) := fun o ho =>
        (summable_tsum_of_abs_pfc (f := fun p : (LatticeSite × LatticeSite) × (Fin 4 → LatticeSite) =>
          c4.coeff p.2 * pkt6 o p.2 p.1 *
            ∫ z, (f_coarse z (O_c + projTorus m_c p.1.1) a - f_coarse z O_c a) *
              (f_coarse z (O_c + projTorus m_c p.1.2) a - f_coarse z O_c a) ∂(centeredGaussProb Q))
          (hprod_o_a_abs o ho a).prod_symm).congr fun uu => by dsimp only []; exact tsum_mul_right
      rw [← Summable.tsum_finsetSum hs_o_uu]
      refine tsum_congr fun uu => ?_
      rw [← Finset.sum_mul]; rfl
  -- Step 4: Subtract bulk sum and bound each `(O_c, o)` via `D_tor_sub_covDoubleDiff_le_pfc`.
  have htor_reindex : (∑ O : TorusSite n_f, ∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
        (lieCasimirSqNorm T * (D_tor O (rr 0) (rr 1) * D_tor O (rr 2) (rr 3)) +
         (lieAnticommSqSum T / 4) *
           (D_tor O (rr 0) (rr 2) * D_tor O (rr 1) (rr 3) +
            D_tor O (rr 0) (rr 3) * D_tor O (rr 1) (rr 2)) +
         (lieCasimirSqNorm T / (M.dim : ℝ)) *
           (D_tor O (rr 0) (rr 1) * R_sum O (rr 2) (rr 3) +
            D_tor O (rr 2) (rr 3) * R_sum O (rr 0) (rr 1)) +
         (lieAnticommSqSum T / (4 * (M.dim : ℝ))) *
           (D_tor O (rr 0) (rr 2) * R_sum O (rr 1) (rr 3) +
            D_tor O (rr 1) (rr 3) * R_sum O (rr 0) (rr 2) +
            D_tor O (rr 0) (rr 3) * R_sum O (rr 1) (rr 2) +
            D_tor O (rr 1) (rr 2) * R_sum O (rr 0) (rr 3)))) =
      ∑ O_c : TorusSite m_c, ∑ o ∈ blockAnchorSites L (0, 0), ∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
        (lieCasimirSqNorm T * (D_tor (Xsite O_c o) (rr 0) (rr 1) * D_tor (Xsite O_c o) (rr 2) (rr 3)) +
         (lieAnticommSqSum T / 4) *
           (D_tor (Xsite O_c o) (rr 0) (rr 2) * D_tor (Xsite O_c o) (rr 1) (rr 3) +
            D_tor (Xsite O_c o) (rr 0) (rr 3) * D_tor (Xsite O_c o) (rr 1) (rr 2)) +
         wJ * (D_tor (Xsite O_c o) (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
               D_tor (Xsite O_c o) (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
         wW * (D_tor (Xsite O_c o) (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
               D_tor (Xsite O_c o) (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
               D_tor (Xsite O_c o) (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
               D_tor (Xsite O_c o) (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3))) := by
    rw [← (torusBlockProdEquiv_pfc m_c L).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun O_c _ => ?_
    rw [← Finset.sum_coe_sort (blockAnchorSites L (0, 0)), ← eBlk.sum_comp]
    refine Finset.sum_congr rfl fun p _ => by rw [hblk_proj O_c p]
  rw [htor_reindex, ← hbulk_eq, ← Finset.sum_sub_distrib]
  let M_err : ℝ := 8 * (lieCasimirSqNorm T + lieAnticommSqSum T / 2) * covEnvConst fam *
    (4 * covEnvConst fam + V_max) * Real.exp (-lam * (n_f : ℝ))
  have hsite_err : ∀ (O_c : TorusSite m_c) (o : LatticeSite),
      |(∑' rr : Fin 4 → LatticeSite, c4.coeff rr *
          (lieCasimirSqNorm T * (D_tor (Xsite O_c o) (rr 0) (rr 1) * D_tor (Xsite O_c o) (rr 2) (rr 3)) +
           (lieAnticommSqSum T / 4) *
             (D_tor (Xsite O_c o) (rr 0) (rr 2) * D_tor (Xsite O_c o) (rr 1) (rr 3) +
              D_tor (Xsite O_c o) (rr 0) (rr 3) * D_tor (Xsite O_c o) (rr 1) (rr 2)) +
           wJ * (D_tor (Xsite O_c o) (rr 0) (rr 1) * R_sum (Xsite O_c o) (rr 2) (rr 3) +
                 D_tor (Xsite O_c o) (rr 2) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 1)) +
           wW * (D_tor (Xsite O_c o) (rr 0) (rr 2) * R_sum (Xsite O_c o) (rr 1) (rr 3) +
                 D_tor (Xsite O_c o) (rr 1) (rr 3) * R_sum (Xsite O_c o) (rr 0) (rr 2) +
                 D_tor (Xsite O_c o) (rr 0) (rr 3) * R_sum (Xsite O_c o) (rr 1) (rr 2) +
                 D_tor (Xsite O_c o) (rr 1) (rr 2) * R_sum (Xsite O_c o) (rr 0) (rr 3)))) -
       (∑' rr : Fin 4 → LatticeSite, bulk_term O_c o rr)| ≤
      M_err * weightedL1Norm c4 := fun O_c o =>
    quartic_site_winding_err_le_pfc M.dim_pos hJ_nn hW_nn hH_nn hV_nn fam.hm_op hlam_pos hlam_op
      c4 (D_tor (Xsite O_c o)) (covDoubleDiff fam h o) (R_sum (Xsite O_c o))
      (hDtor_le (Xsite O_c o)) (hDinf_le o) (hR_le (Xsite O_c o))
      (fun r₁ r₂ => D_tor_sub_covDoubleDiff_le_pfc hL fam h m_c hlam_pos hlam_C O_c o r₁ r₂)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsum_bd : ∑ O_c : TorusSite m_c, |(∑ o ∈ blockAnchorSites L (0, 0), _) - (∑ o ∈ blockAnchorSites L (0, 0), _)| ≤
      ∑ _O_c : TorusSite m_c, ∑ _o ∈ blockAnchorSites L (0, 0), M_err * weightedL1Norm c4 :=
    Finset.sum_le_sum fun O_c _ => by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o _ => hsite_err O_c o)
  refine hsum_bd.trans_eq ?_
  have hcard_mc : (Fintype.card (TorusSite m_c) : ℝ) = (m_c : ℝ) ^ 2 := by
    rw [show Fintype.card (TorusSite m_c) = m_c * m_c by simp [TorusSite, Fintype.card_prod, ZMod.card]]; push_cast; ring
  have hcard_L : ((blockAnchorSites L (0, 0)).card : ℝ) = (L : ℝ) ^ 2 := card_blockAnchorSites_pfc L
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_mc, hcard_L]
  dsimp only [M_err, n_f]; push_cast; ring

end PCMMassGap
