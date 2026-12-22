-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Matrix.Spectrum
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.PinnedCellHessian
public import PCMMassGap.Proofs.GeneralObsKernel
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.ScreeningAnalysisV8

/-!
# Section 2.1 Concrete Subcell Hessian Matrix, Measurable Square Root & Joint Current Bridge

Proves directly in Lean, with ZERO external assumptions:
1. **Orthonormal tangent basis & Lie-algebra closure (`basisPair`, `linCombPair`, `linCombPair_isInLieAlg`):**
   maps real coefficient vectors `a : Fin 2 × Fin M.dim → ℝ` isometrically onto `𝔤²` via
   `GeneralObsKernel.lie_exp_mem_range`.
2. **Concrete symmetric subcell Hessian matrix (`cellHessianMat M C₀ T`):**
   defined via polarization of `pinnedCellHessian` on `Fin (2 * M.dim)`, proved symmetric,
   exact quadratic form `⟨v, H_c v⟩ = pinnedCellHessian M C₀ (linCombPair T v)`, and entrywise
   `AEStronglyMeasurable` on `M.productHaar {x // x ∈ ringSites R L}`.
3. **Exact two-sided spectral bounds on `subcellCovMat := (h + 1) • 1 - H_c`:**
   - lower bound `I ≤ (h + 1) • 1 - H_c` from `concretePinnedHessianSup M β R ≤ h` ONLY (no `0 ≤ H_c`!),
   - uniform upper bound `(h + 1) • 1 - H_c ≤ M_hi • I` with
     `M_hi := (h + 1) + β + 8 * (R : ℝ)² * β² * (M.repDim : ℝ)`.
4. **Canonical measurable bounded square root `subcellSqrtMat` & FULL discharge of `RingGaussianBridge`:**
   - `concrete_pinnedCellHessian_eq_v_sub_var_joint` discharges ALL THREE hypotheses
     (`hcoeff_meas`, `hcoeff_bdd`, `hcov_match`) of `RingGaussianBridge.pinnedCellHessian_eq_v_sub_var_joint`,
     establishing `pinnedCellHessian M C A₁ A₂ = (h + 1) * ‖a‖² - Var_{joint}(J_A)` unconditionally!
   - `integral_jointCurrentOfField_sq_eq` proves that for ANY staggered edge field `(F₁, F₂)` and
     cell-anchor coefficients `F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ`,
     `∫ p, (jointCurrentOfField M C h T F₁ F₂ F_anc p)² ∂(jointCellMeasure M C)` equals
     `ringExpect M C (fun ω_ring => (ringFieldCurrent M C F₁ F₂ ω_ring)² + L⁻² ∑_c ((h + 1) ‖F_anc c‖² - H_c(F_anc c)))`,
     matching `transverse_bound_of_moment_bound` term-for-term!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Orthonormal Tangent Basis & Isometric Linear Combinations in `𝔤²` -/

/-- Basis pair `(T a, 0)` (for `μ = 0`) or `(0, T a)` (for `μ = 1`) indexed by `Fin 2 × Fin M.dim`. -/
def basisPair {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (i : Fin 2 × Fin M.dim) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ × Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  if i.1 = 0 then (T i.2, 0) else (0, T i.2)

/-- Real linear combination `(∑_b a(0, b) T_b, ∑_b a(1, b) T_b)` in `𝔤²`. -/
def linCombPair {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (a : Fin 2 × Fin M.dim → ℝ) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ × Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  (∑ b : Fin M.dim, ((a (0, b) : ℝ) : ℂ) • T b,
   ∑ b : Fin M.dim, ((a (1, b) : ℝ) : ℂ) • T b)

private lemma frobInner_sum_left {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner (∑ i ∈ s, A i) B = ∑ i ∈ s, frobInner (A i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold frobInner
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]

private lemma frobInner_sum_right {N : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin N) (Fin N) ℂ) (B : ι → Matrix (Fin N) (Fin N) ℂ) :
    frobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, frobInner A (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    unfold frobInner
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]

private lemma frobInner_smul_real_left {N : ℕ} (t : ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner ((t : ℂ) • A) B = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma frobInner_smul_real_right {N : ℕ} (t : ℝ)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobInner A ((t : ℂ) • B) = t * frobInner A B := by
  unfold frobInner
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- Isometric Frobenius norm of a single `𝔤` linear combination in an orthonormal basis `T`. -/
public lemma frobNormSq_linComb {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (c : Fin M.dim → ℝ) :
    frobNormSq (∑ a : Fin M.dim, ((c a : ℝ) : ℂ) • T a) = ∑ a : Fin M.dim, (c a) ^ 2 := by
  unfold frobNormSq
  rw [frobInner_sum_left]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [frobInner_smul_real_left, frobInner_sum_right]
  have hinner : (∑ b : Fin M.dim, frobInner (T a) (((c b : ℝ) : ℂ) • T b)) = c a := by
    have h1 : ∀ b : Fin M.dim,
        frobInner (T a) (((c b : ℝ) : ℂ) • T b) = if b = a then c a else 0 := by
      intro b
      rw [frobInner_smul_real_right, horth a b]
      by_cases h : b = a
      · subst h; simp
      · have hne : a ≠ b := Ne.symm h
        simp [h, hne]
    rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_ite_eq']
    simp
  rw [hinner, sq]

/-- Isometric Frobenius norm of `linCombPair T a` in `𝔤²`. -/
public lemma linCombPair_frobNormSq {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (a : Fin 2 × Fin M.dim → ℝ) :
    frobNormSq (linCombPair T a).1 + frobNormSq (linCombPair T a).2 =
      ∑ i : Fin 2 × Fin M.dim, (a i) ^ 2 := by
  unfold linCombPair
  rw [frobNormSq_linComb T horth, frobNormSq_linComb T horth, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Every real linear combination in an orthonormal Lie basis lies in `IsInLieAlg M` (via
`GeneralObsKernel.lie_exp_mem_range`). -/
public lemma linComb_isInLieAlg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (c : Fin M.dim → ℝ) :
    IsInLieAlg M (∑ a : Fin M.dim, ((c a : ℝ) : ℂ) • T a) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hskew a, smul_neg]
  · intro t
    have hmem : ((t : ℂ) • ∑ a : Fin M.dim, ((c a : ℝ) : ℂ) • T a) ∈
        Submodule.span ℝ (Set.range T) := by
      have hreal : ((t : ℂ) • ∑ a : Fin M.dim, ((c a : ℝ) : ℂ) • T a) =
          t • ∑ a : Fin M.dim, (c a) • T a := rfl
      rw [hreal]
      refine Submodule.smul_mem _ t (Submodule.sum_mem _ fun a _ => ?_)
      exact Submodule.smul_mem _ (c a) (Submodule.subset_span ⟨a, rfl⟩)
    exact lie_exp_mem_range M T horth hexp _ hmem

/-- Every `linCombPair T a` has both components in `IsInLieAlg M`. -/
public lemma linCombPair_isInLieAlg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (a : Fin 2 × Fin M.dim → ℝ) :
    IsInLieAlg M (linCombPair T a).1 ∧ IsInLieAlg M (linCombPair T a).2 :=
  ⟨linComb_isInLieAlg M T hskew horth hexp _, linComb_isInLieAlg M T hskew horth hexp _⟩

/-! ### 2. Polarized Bilinear Subcell Hessian & Concrete Symmetric Matrix `cellHessianMat` -/

/-- Polarized bilinear form of `pinnedCellHessian M C₀`:
`H(A, B) = (1/4) (H(A + B) - H(A - B))`. -/
noncomputable def pinnedCellHessianBilin (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) : ℝ :=
  (1 / 4 : ℝ) * (pinnedCellHessian M C₀ (A₁ + B₁) (A₂ + B₂) -
    pinnedCellHessian M C₀ (A₁ - B₁) (A₂ - B₂))

/-- Concrete `(2 * M.dim) × (2 * M.dim)` symmetric Hessian matrix `H_c` of an `R × R` pinned cell
`C₀` in the orthonormal tangent basis `T`. -/
noncomputable def cellHessianMat (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    let pi := basisPair T (finProdFinEquiv.symm i)
    let pj := basisPair T (finProdFinEquiv.symm j)
    pinnedCellHessianBilin M C₀ pi.1 pi.2 pj.1 pj.2

/-- Explicit symmetric bilinear contact observable corresponding to `pinnedCellContact`. -/
noncomputable def pinnedCellContactBilin (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) : ℝ :=
  -((1 : ℝ) / (2 * (R : ℝ) ^ 2)) * (
    (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (A₁ * B₁ + B₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (A₂ * B₂ + B₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re))

private lemma pinnedCellCurrent_neg (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) :
    pinnedCellCurrent M C₀ (-A₁) (-A₂) ω = -pinnedCellCurrent M C₀ A₁ A₂ ω := by
  unfold pinnedCellCurrent
  have h1 : ∀ p, ((M.ρ (ω p))ᴴ * (-A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re =
      -((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re := fun p => by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  have h2 : ∀ p, ((M.ρ (ω p))ᴴ * (-A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re =
      -((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re := fun p => by
    rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  simp_rw [h1, h2, mul_neg, Finset.sum_neg_distrib]
  ring

private lemma pinnedCellCurrent_add (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) :
    pinnedCellCurrent M C₀ (A₁ + B₁) (A₂ + B₂) ω =
      pinnedCellCurrent M C₀ A₁ A₂ ω + pinnedCellCurrent M C₀ B₁ B₂ ω :=
  pinnedCellCurrentOfField_add M C₀ (fun _ => A₁) (fun _ => A₂) (fun _ => B₁) (fun _ => B₂) ω

private lemma pinnedCellCurrent_sub (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) :
    pinnedCellCurrent M C₀ (A₁ - B₁) (A₂ - B₂) ω =
      pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellCurrent M C₀ B₁ B₂ ω := by
  rw [sub_eq_add_neg, sub_eq_add_neg, pinnedCellCurrent_add, pinnedCellCurrent_neg]
  ring

private lemma pinnedCellCurrent_smul (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (t : ℝ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) :
    pinnedCellCurrent M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂) ω =
      t * pinnedCellCurrent M C₀ A₁ A₂ ω := by
  unfold pinnedCellCurrent
  have h1 : ∀ p, ((M.ρ (ω p))ᴴ * ((t : ℂ) • A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re =
      t * ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re := fun p => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2 : ∀ p, ((M.ρ (ω p))ᴴ * ((t : ℂ) • A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re =
      t * ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re := fun p => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  simp_rw [h1, h2]
  have hs1 : (∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C₀.horizCoupling p *
        (t * ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re)) =
      t * ∑ p ∈ cellHorizEdges R,
      horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  have hs2 : (∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C₀.vertCoupling p *
        (t * ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
      t * ∑ p ∈ cellVertEdges R,
      vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [hs1, hs2]; ring

private lemma continuous_pinnedCellBoltzmann_cell (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) :
    Continuous (pinnedCellBoltzmann M C₀) := by
  refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
    (fun e => continuous_const (y := C₀.horizCoupling e))
    (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
  intro p
  unfold PinnedCellData.extendConfig
  by_cases hp : p ∈ cellInterior R
  · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
  · simp only [hp, dite_false]; exact continuous_const

private lemma continuous_extend_cell_at (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (p : LatticeSite) :
    Continuous (fun η : {x // x ∈ cellInterior R} → M.G => C₀.extendConfig η p) := by
  unfold PinnedCellData.extendConfig
  by_cases hp : p ∈ cellInterior R
  · simp only [hp, dite_true]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
  · simp only [hp, dite_false]; exact continuous_const

private lemma continuous_mat_trace_re_local {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace.re) := by
  have htr : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A.trace) := by
    unfold Matrix.trace Matrix.diag
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
  exact Complex.continuous_re.comp htr

private lemma continuous_conjTranspose_local {N : ℕ} :
    Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Aᴴ) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp (continuous_apply j))

private lemma continuous_pinnedCellCurrent_cell (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellCurrent M C₀ A₁ A₂ (C₀.extendConfig η)) := by
  unfold pinnedCellCurrent
  refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (R : ℝ)))) (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := horizEdgeWeight R p * C₀.horizCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₁))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1 + 1, p.2)))
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := vertEdgeWeight R p * C₀.vertCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₂))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1, p.2 + 1)))

private lemma continuous_pinnedCellContact_cell (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellContact M C₀ A₁ A₂ (C₀.extendConfig η)) := by
  unfold pinnedCellContact
  refine Continuous.mul (continuous_const (y := -((1 : ℝ) / ((R : ℝ) ^ 2)))) (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := horizEdgeWeight R p * C₀.horizCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₁ * A₁))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1 + 1, p.2)))
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := vertEdgeWeight R p * C₀.vertCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₂ * A₂))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1, p.2 + 1)))

private lemma continuous_pinnedCellContactBilin_cell (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun η => pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂ (C₀.extendConfig η)) := by
  unfold pinnedCellContactBilin
  refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (2 * (R : ℝ) ^ 2)))) (Continuous.add ?_ ?_)
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := horizEdgeWeight R p * C₀.horizCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₁ * B₁ + B₁ * A₁))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1 + 1, p.2)))
  · refine continuous_finsetSum _ fun p _ => Continuous.mul
      (continuous_const (y := vertEdgeWeight R p * C₀.vertCoupling p)) ?_
    refine continuous_mat_trace_re_local.comp ?_
    exact ((continuous_conjTranspose_local.comp (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ p))).matrix_mul
      (continuous_const (y := A₂ * B₂ + B₂ * A₂))).matrix_mul
      (M.ρ_continuous.comp (continuous_extend_cell_at M C₀ (p.1, p.2 + 1)))

private lemma pinnedCellExpect_add_cont (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η))) :
    pinnedCellExpect M C₀ (fun ω => f ω + g ω) =
      pinnedCellExpect M C₀ f + pinnedCellExpect M C₀ g := by
  unfold pinnedCellExpect
  have hB := continuous_pinnedCellBoltzmann_cell M C₀
  have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIg : Integrable (fun η => pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) + g (C₀.extendConfig η))) =
      fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η) +
        pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η) := by
    funext η; ring
  rw [hrew, integral_add hIf hIg, mul_add]

private lemma pinnedCellExpect_sub_cont (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (f g : LatticeConfig M.G → ℝ)
    (hf : Continuous (fun η => f (C₀.extendConfig η)))
    (hg : Continuous (fun η => g (C₀.extendConfig η))) :
    pinnedCellExpect M C₀ (fun ω => f ω - g ω) =
      pinnedCellExpect M C₀ f - pinnedCellExpect M C₀ g := by
  unfold pinnedCellExpect
  have hB := continuous_pinnedCellBoltzmann_cell M C₀
  have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIg : Integrable (fun η => pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η))
      (M.productHaar {x // x ∈ cellInterior R}) :=
    (hB.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (f (C₀.extendConfig η) - g (C₀.extendConfig η))) =
      fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η) -
        pinnedCellBoltzmann M C₀ η * g (C₀.extendConfig η) := by
    funext η; ring
  rw [hrew, integral_sub hIf hIg, mul_sub]

private lemma pinnedCellExpect_const_mul_cont (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (c : ℝ) (f : LatticeConfig M.G → ℝ) :
    pinnedCellExpect M C₀ (fun ω => c * f ω) = c * pinnedCellExpect M C₀ f := by
  unfold pinnedCellExpect
  have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (c * f (C₀.extendConfig η))) =
      fun η => c * (pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)) := by
    funext η; ring
  rw [hrew, integral_const_mul]
  ring

/-- Explicit bilinear formula for `pinnedCellHessianBilin`: equals
`E[pinnedCellContactBilin(A, B)] - Cov(X(A), X(B))`! -/
public lemma pinnedCellHessianBilin_eq (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ A₁ A₂ B₁ B₂ =
      pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂) -
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)) *
        (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) := by
  have hK_pol : ∀ ω,
      (1 / 4 : ℝ) * (pinnedCellContact M C₀ (A₁ + B₁) (A₂ + B₂) ω -
        pinnedCellContact M C₀ (A₁ - B₁) (A₂ - B₂) ω) =
      pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂ ω := by
    intro ω
    unfold pinnedCellContact pinnedCellContactBilin
    have h1 : ∀ (X Y U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (Uᴴ * ((X + Y) * (X + Y)) * V).trace.re - (Uᴴ * ((X - Y) * (X - Y)) * V).trace.re =
        2 * (Uᴴ * (X * Y + Y * X) * V).trace.re := by
      intro X Y U V
      have hmat : (X + Y) * (X + Y) - (X - Y) * (X - Y) = (2 : ℂ) • (X * Y + Y * X) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, two_smul]
        abel
      have htr : Uᴴ * ((X + Y) * (X + Y)) * V - Uᴴ * ((X - Y) * (X - Y)) * V =
          (2 : ℂ) • (Uᴴ * (X * Y + Y * X) * V) := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, hmat, Matrix.mul_smul, Matrix.smul_mul]
      rw [← Complex.sub_re, ← Matrix.trace_sub, htr, Matrix.trace_smul, smul_eq_mul]
      simp
    have hH : (∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₁ + B₁) * (A₁ + B₁)) * M.ρ (ω (p.1 + 1, p.2))).trace.re) -
        (∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₁ - B₁) * (A₁ - B₁)) * M.ρ (ω (p.1 + 1, p.2))).trace.re) =
        2 * ∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (A₁ * B₁ + B₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h := h1 A₁ B₁ (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2)))
      linear_combination (horizEdgeWeight R p * C₀.horizCoupling p) * h
    have hV : (∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₂ + B₂) * (A₂ + B₂)) * M.ρ (ω (p.1, p.2 + 1))).trace.re) -
        (∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₂ - B₂) * (A₂ - B₂)) * M.ρ (ω (p.1, p.2 + 1))).trace.re) =
        2 * ∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (A₂ * B₂ + B₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have h := h1 A₂ B₂ (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1)))
      linear_combination (vertEdgeWeight R p * C₀.vertCoupling p) * h
    have hcomb : -((1 : ℝ) / (R : ℝ) ^ 2) * ((∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₁ + B₁) * (A₁ + B₁)) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
        (∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₂ + B₂) * (A₂ + B₂)) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) -
      -((1 : ℝ) / (R : ℝ) ^ 2) * ((∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₁ - B₁) * (A₁ - B₁)) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
        (∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * ((A₂ - B₂) * (A₂ - B₂)) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
      -((1 : ℝ) / (R : ℝ) ^ 2) * (2 * ∑ p ∈ cellHorizEdges R,
          horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (A₁ * B₁ + B₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re +
        2 * ∑ p ∈ cellVertEdges R,
          vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (A₂ * B₂ + B₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re) := by
      linear_combination -((1 : ℝ) / (R : ℝ) ^ 2) * (hH + hV)
    rw [hcomb]
    ring
  have hm_add : pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ + B₁) (A₂ + B₂)) =
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂) +
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂) := by
    have hfun : pinnedCellCurrent M C₀ (A₁ + B₁) (A₂ + B₂) =
        fun ω => pinnedCellCurrent M C₀ A₁ A₂ ω + pinnedCellCurrent M C₀ B₁ B₂ ω :=
      funext (pinnedCellCurrent_add M C₀ A₁ A₂ B₁ B₂)
    rw [hfun]
    exact pinnedCellExpect_add_cont M C₀ _ _
      (continuous_pinnedCellCurrent_cell M C₀ A₁ A₂)
      (continuous_pinnedCellCurrent_cell M C₀ B₁ B₂)
  have hm_sub : pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ - B₁) (A₂ - B₂)) =
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂) -
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂) := by
    have hfun : pinnedCellCurrent M C₀ (A₁ - B₁) (A₂ - B₂) =
        fun ω => pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellCurrent M C₀ B₁ B₂ ω :=
      funext (pinnedCellCurrent_sub M C₀ A₁ A₂ B₁ B₂)
    rw [hfun]
    exact pinnedCellExpect_sub_cont M C₀ _ _
      (continuous_pinnedCellCurrent_cell M C₀ A₁ A₂)
      (continuous_pinnedCellCurrent_cell M C₀ B₁ B₂)
  have hK_exp : (1 / 4 : ℝ) * (pinnedCellExpect M C₀ (pinnedCellContact M C₀ (A₁ + B₁) (A₂ + B₂)) -
      pinnedCellExpect M C₀ (pinnedCellContact M C₀ (A₁ - B₁) (A₂ - B₂))) =
      pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂) := by
    rw [← pinnedCellExpect_sub_cont M C₀ _ _
        (continuous_pinnedCellContact_cell M C₀ (A₁ + B₁) (A₂ + B₂))
        (continuous_pinnedCellContact_cell M C₀ (A₁ - B₁) (A₂ - B₂)),
      ← pinnedCellExpect_const_mul_cont]
    congr 1; funext ω; exact hK_pol ω
  have hV_exp : (1 / 4 : ℝ) * (
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ (A₁ + B₁) (A₂ + B₂) ω -
          pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ + B₁) (A₂ + B₂))) ^ 2) -
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ (A₁ - B₁) (A₂ - B₂) ω -
          pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ - B₁) (A₂ - B₂))) ^ 2)) =
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)) *
        (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) := by
    rw [← pinnedCellExpect_sub_cont M C₀ _ _
        ((continuous_pinnedCellCurrent_cell M C₀ (A₁ + B₁) (A₂ + B₂)).sub continuous_const |>.pow 2)
        ((continuous_pinnedCellCurrent_cell M C₀ (A₁ - B₁) (A₂ - B₂)).sub continuous_const |>.pow 2),
      ← pinnedCellExpect_const_mul_cont]
    congr 1; funext ω
    rw [pinnedCellCurrent_add, pinnedCellCurrent_sub, hm_add, hm_sub]
    ring
  unfold pinnedCellHessianBilin pinnedCellHessian
  dsimp only
  linarith [hK_exp, hV_exp]

public lemma pinnedCellHessianBilin_symm (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ A₁ A₂ B₁ B₂ = pinnedCellHessianBilin M C₀ B₁ B₂ A₁ A₂ := by
  rw [pinnedCellHessianBilin_eq, pinnedCellHessianBilin_eq]
  congr 1
  · congr 1; funext ω; unfold pinnedCellContactBilin
    rw [add_comm (A₁ * B₁) (B₁ * A₁), add_comm (A₂ * B₂) (B₂ * A₂)]
  · congr 1; funext ω; ring

public lemma pinnedCellHessianBilin_diag (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ A₁ A₂ A₁ A₂ = pinnedCellHessian M C₀ A₁ A₂ := by
  rw [pinnedCellHessianBilin_eq]
  unfold pinnedCellHessian
  dsimp only
  congr 1
  · congr 1; funext ω; unfold pinnedCellContactBilin pinnedCellContact
    have h2 : ∀ (X U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (Uᴴ * (X * X + X * X) * V).trace.re = 2 * (Uᴴ * (X * X) * V).trace.re := fun X U V => by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]; ring
    simp_rw [h2]
    have hs1 : (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          (2 * ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re)) =
        2 * ∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hs2 : (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          (2 * ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
        2 * ∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hs1, hs2]; ring
  · congr 1; funext ω; ring

private lemma pinnedCellHessianBilin_add_left (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (A₁ A₂ A₁' A₂' B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ (A₁ + A₁') (A₂ + A₂') B₁ B₂ =
      pinnedCellHessianBilin M C₀ A₁ A₂ B₁ B₂ + pinnedCellHessianBilin M C₀ A₁' A₂' B₁ B₂ := by
  rw [pinnedCellHessianBilin_eq, pinnedCellHessianBilin_eq, pinnedCellHessianBilin_eq]
  have hK : pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ (A₁ + A₁') (A₂ + A₂') B₁ B₂) =
      pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂) +
      pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ A₁' A₂' B₁ B₂) := by
    rw [← pinnedCellExpect_add_cont M C₀ _ _
      (continuous_pinnedCellContactBilin_cell M C₀ A₁ A₂ B₁ B₂)
      (continuous_pinnedCellContactBilin_cell M C₀ A₁' A₂' B₁ B₂)]
    congr 1; funext ω; unfold pinnedCellContactBilin
    have htr : ∀ (X X' Y U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (Uᴴ * ((X + X') * Y + Y * (X + X')) * V).trace.re =
        (Uᴴ * (X * Y + Y * X) * V).trace.re + (Uᴴ * (X' * Y + Y * X') * V).trace.re := by
      intro X X' Y U V
      have hmat : (X + X') * Y + Y * (X + X') = (X * Y + Y * X) + (X' * Y + Y * X') := by
        rw [Matrix.add_mul, Matrix.mul_add]; abel
      rw [hmat, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    simp_rw [htr, mul_add, Finset.sum_add_distrib]; ring
  have hm : pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ + A₁') (A₂ + A₂')) =
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂) +
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁' A₂') := by
    have hfun : pinnedCellCurrent M C₀ (A₁ + A₁') (A₂ + A₂') =
        fun ω => pinnedCellCurrent M C₀ A₁ A₂ ω + pinnedCellCurrent M C₀ A₁' A₂' ω :=
      funext (pinnedCellCurrent_add M C₀ A₁ A₂ A₁' A₂')
    rw [hfun]
    exact pinnedCellExpect_add_cont M C₀ _ _
      (continuous_pinnedCellCurrent_cell M C₀ A₁ A₂)
      (continuous_pinnedCellCurrent_cell M C₀ A₁' A₂')
  have hV : pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellCurrent M C₀ (A₁ + A₁') (A₂ + A₂') ω -
        pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ (A₁ + A₁') (A₂ + A₂'))) *
      (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) =
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)) *
        (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) +
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ A₁' A₂' ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁' A₂')) *
        (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) := by
    rw [← pinnedCellExpect_add_cont M C₀ _ _
      (((continuous_pinnedCellCurrent_cell M C₀ A₁ A₂).sub continuous_const).mul
        ((continuous_pinnedCellCurrent_cell M C₀ B₁ B₂).sub continuous_const))
      (((continuous_pinnedCellCurrent_cell M C₀ A₁' A₂').sub continuous_const).mul
        ((continuous_pinnedCellCurrent_cell M C₀ B₁ B₂).sub continuous_const))]
    congr 1; funext ω
    rw [pinnedCellCurrent_add, hm]; ring
  linarith [hK, hV]

private lemma pinnedCellHessianBilin_smul_left (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (t : ℝ)
    (A₁ A₂ B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂) B₁ B₂ =
      t * pinnedCellHessianBilin M C₀ A₁ A₂ B₁ B₂ := by
  rw [pinnedCellHessianBilin_eq, pinnedCellHessianBilin_eq]
  have hK : pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂) B₁ B₂) =
      t * pinnedCellExpect M C₀ (pinnedCellContactBilin M C₀ A₁ A₂ B₁ B₂) := by
    rw [← pinnedCellExpect_const_mul_cont]
    congr 1; funext ω; unfold pinnedCellContactBilin
    have htr : ∀ (X Y U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
        (Uᴴ * (((t : ℂ) • X) * Y + Y * ((t : ℂ) • X)) * V).trace.re =
        t * (Uᴴ * (X * Y + Y * X) * V).trace.re := fun X Y U V => by
      rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_add, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    simp_rw [htr]
    have hs1 : (∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          (t * ((M.ρ (ω p))ᴴ * (A₁ * B₁ + B₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re)) =
        t * ∑ p ∈ cellHorizEdges R,
        horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (A₁ * B₁ + B₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    have hs2 : (∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          (t * ((M.ρ (ω p))ᴴ * (A₂ * B₂ + B₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
        t * ∑ p ∈ cellVertEdges R,
        vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (A₂ * B₂ + B₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hs1, hs2]; ring
  have hm : pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂)) =
      t * pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂) := by
    have hfun : pinnedCellCurrent M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂) =
        fun ω => t * pinnedCellCurrent M C₀ A₁ A₂ ω :=
      funext (pinnedCellCurrent_smul M C₀ t A₁ A₂)
    rw [hfun, pinnedCellExpect_const_mul_cont]
  have hV : pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellCurrent M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂) ω -
        pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ ((t : ℂ) • A₁) ((t : ℂ) • A₂))) *
      (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) =
      t * pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)) *
        (pinnedCellCurrent M C₀ B₁ B₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ B₁ B₂))) := by
    rw [← pinnedCellExpect_const_mul_cont]
    congr 1; funext ω; rw [pinnedCellCurrent_smul, hm]; ring
  rw [hK, hV]; ring

private lemma pinnedCellHessianBilin_zero_left (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ 0 0 B₁ B₂ = 0 := by
  have h := pinnedCellHessianBilin_smul_left M C₀ 0 0 0 B₁ B₂
  simpa using h

private lemma pinnedCellHessianBilin_sum_left {ι : Type*} (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (s : Finset ι)
    (A₁ A₂ : ι → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (B₁ B₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessianBilin M C₀ (∑ i ∈ s, A₁ i) (∑ i ∈ s, A₂ i) B₁ B₂ =
      ∑ i ∈ s, pinnedCellHessianBilin M C₀ (A₁ i) (A₂ i) B₁ B₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pinnedCellHessianBilin_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      pinnedCellHessianBilin_add_left, ih]

/-- `cellHessianMat M C₀ T` is real symmetric (`IsHermitian`). -/
public lemma cellHessianMat_isHermitian (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    (cellHessianMat M C₀ T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [Matrix.transpose_apply, cellHessianMat, Matrix.of_apply]
  exact pinnedCellHessianBilin_symm M C₀ _ _ _ _

/-- Exact quadratic form of `cellHessianMat M C₀ T`:
`⟨v, cellHessianMat M C₀ T * v⟩ = pinnedCellHessian M C₀ (linCombPair T (v ∘ finProdFinEquiv))`! -/
public theorem cellHessianMat_quad_eq (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (v : Fin (2 * M.dim) → ℝ) :
    dotProduct v ((cellHessianMat M C₀ T).mulVec v) =
      pinnedCellHessian M C₀ (linCombPair T (v ∘ finProdFinEquiv)).1
        (linCombPair T (v ∘ finProdFinEquiv)).2 := by
  let a : Fin 2 × Fin M.dim → ℝ := v ∘ finProdFinEquiv
  have hpair_sum :
      (linCombPair T a).1 =
        ∑ i : Fin (2 * M.dim), ((v i : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm i)).1 ∧
      (linCombPair T a).2 =
        ∑ i : Fin (2 * M.dim), ((v i : ℝ) : ℂ) • (basisPair T (finProdFinEquiv.symm i)).2 := by
    constructor
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, basisPair,
        ↓reduceIte, linCombPair, a, Function.comp_apply]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, smul_zero, Finset.sum_const_zero, add_zero]
    · rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, basisPair,
        ↓reduceIte, linCombPair, a, Function.comp_apply]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte, smul_zero, Finset.sum_const_zero, zero_add]
  rw [← pinnedCellHessianBilin_diag, hpair_sum.1, hpair_sum.2, pinnedCellHessianBilin_sum_left]
  simp only [dotProduct, Matrix.mulVec, cellHessianMat, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pinnedCellHessianBilin_smul_left, pinnedCellHessianBilin_symm,
    pinnedCellHessianBilin_sum_left, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pinnedCellHessianBilin_smul_left, pinnedCellHessianBilin_symm]
  ring

/-! ### 3. Two-Sided Spectral Bounds on `(h + 1) • 1 - cellHessianMat M C₀ T` -/

/-- Uniform upper bound `H_c ≤ h • 1` on `cellHessianMat M C₀ T` directly from
`concretePinnedHessianSup M β R ≤ h` (NO `0 ≤ H_c` assumed!). -/
public theorem cellHessianMat_le_h (M : PCMGroupRep) (_hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) {R : ℕ} (hR : 1 ≤ R)
    (C₀ : PinnedCellData M β R)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (v : Fin (2 * M.dim) → ℝ) :
    dotProduct v ((cellHessianMat M C₀ T).mulVec v) ≤ h * dotProduct v v := by
  have hnn : 0 ≤ dotProduct v v := by
    unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  by_cases hv0 : dotProduct v v = 0
  · have hv_zero : v = 0 := by
      funext i
      have hsq : v i * v i ≤ dotProduct v v :=
        Finset.single_le_sum (f := fun j => v j * v j) (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
      have h0 : v i * v i = 0 := le_antisymm (by linarith) (mul_self_nonneg (v i))
      exact mul_self_eq_zero.mp h0
    subst hv_zero
    simp
  · have hv_pos : 0 < dotProduct v v := lt_of_le_of_ne hnn (Ne.symm hv0)
    set r := Real.sqrt (dotProduct v v)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv_pos
    let u : Fin (2 * M.dim) → ℝ := fun i => r⁻¹ * v i
    have hu_norm : dotProduct u u = 1 := by
      unfold dotProduct u
      have hfac : (∑ i : Fin (2 * M.dim), r⁻¹ * v i * (r⁻¹ * v i)) =
          (r ^ 2)⁻¹ * ∑ i : Fin (2 * M.dim), v i * v i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfac, show (∑ i, v i * v i) = dotProduct v v from rfl,
        Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
    have hu_frob : frobNormSq (linCombPair T (u ∘ finProdFinEquiv)).1 +
        frobNormSq (linCombPair T (u ∘ finProdFinEquiv)).2 = 1 := by
      rw [linCombPair_frobNormSq T horth]
      change (∑ i : Fin 2 × Fin M.dim, (u (finProdFinEquiv i)) ^ 2) = 1
      have heq : (∑ i : Fin 2 × Fin M.dim, (u (finProdFinEquiv i)) ^ 2) = dotProduct u u := by
        rw [Equiv.sum_comp finProdFinEquiv (fun j => (u j) ^ 2)]
        unfold dotProduct; refine Finset.sum_congr rfl fun j _ => sq _
      rw [heq, hu_norm]
    have hu_lie := linCombPair_isInLieAlg M T hskew horth hexp (u ∘ finProdFinEquiv)
    have hu_mem : pinnedCellHessian M C₀ (linCombPair T (u ∘ finProdFinEquiv)).1
        (linCombPair T (u ∘ finProdFinEquiv)).2 ∈ pinnedCellHessianSet M β R :=
      ⟨C₀, _, _, hu_lie.1, hu_lie.2, hu_frob, rfl⟩
    have hu_le : dotProduct u ((cellHessianMat M C₀ T).mulVec u) ≤ h := by
      rw [cellHessianMat_quad_eq]
      exact le_trans (le_csSup (bddAbove_pinnedCellHessianSet M hβ.le hR) hu_mem) hsup
    have hscale : dotProduct v ((cellHessianMat M C₀ T).mulVec v) =
        dotProduct v v * dotProduct u ((cellHessianMat M C₀ T).mulVec u) := by
      have hr2 : r ^ 2 = dotProduct v v := Real.sq_sqrt hv_pos.le
      rw [← hr2]
      simp only [dotProduct, Matrix.mulVec, u]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp [hr_pos.ne']
    rw [hscale]
    nlinarith

private lemma abs_re_trace_unitary_mul_le {N : ℕ}
    (A U V : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    |(Uᴴ * A * V).trace.re| ≤ Real.sqrt (N : ℝ) * Real.sqrt (frobNormSq A) := by
  have h1 : (Uᴴ * A * V).trace.re = frobInner U (A * V) := by
    unfold frobInner; rw [Matrix.mul_assoc]
  rw [h1]
  -- Cauchy-Schwarz for `frobInner`
  have hcs : (frobInner U (A * V)) ^ 2 ≤ frobNormSq U * frobNormSq (A * V) := by
    have hnn : ∀ t : ℝ, 0 ≤ frobNormSq ((t : ℂ) • U + A * V) := fun t => by
      unfold frobNormSq frobInner
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (((t : ℂ) • U + A * V) k i).re,
        sq_nonneg (((t : ℂ) • U + A * V) k i).im]
    have hcomm : frobInner (A * V) U = frobInner U (A * V) := by
      unfold frobInner
      have h : ((A * V)ᴴ * U).trace = star (Uᴴ * (A * V)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul Uᴴ (A * V),
          Matrix.conjTranspose_conjTranspose]
      rw [h, Complex.star_def, Complex.conj_re]
    have hexp : ∀ t : ℝ, frobNormSq ((t : ℂ) • U + A * V) =
        frobNormSq U * t ^ 2 + 2 * frobInner U (A * V) * t + frobNormSq (A * V) := fun t => by
      unfold frobNormSq
      have haddL : ∀ X Y Z : Matrix (Fin N) (Fin N) ℂ, frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
        intro X Y Z; unfold frobInner; rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
      have haddR : ∀ X Y Z : Matrix (Fin N) (Fin N) ℂ, frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
        intro X Y Z; unfold frobInner; rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      rw [haddL, haddR, haddR, frobInner_smul_real_left, frobInner_smul_real_left,
        frobInner_smul_real_right, frobInner_smul_real_right, hcomm]
      ring
    have hU_norm : frobNormSq U = (N : ℝ) := by
      unfold frobNormSq frobInner; rw [hU, Matrix.trace_one]; simp
    by_cases hN : N = 0
    · subst hN
      have h0 : frobInner U (A * V) = 0 := by unfold frobInner; simp [Matrix.trace]
      rw [h0, hU_norm]; norm_num
    · have hUpos : 0 < frobNormSq U := by rw [hU_norm]; exact_mod_cast Nat.pos_of_ne_zero hN
      have hmin := hnn (-frobInner U (A * V) / frobNormSq U)
      rw [hexp] at hmin
      have hrew : frobNormSq U * (-frobInner U (A * V) / frobNormSq U) ^ 2 +
          2 * frobInner U (A * V) * (-frobInner U (A * V) / frobNormSq U) + frobNormSq (A * V) =
          (frobNormSq U * frobNormSq (A * V) - frobInner U (A * V) ^ 2) / frobNormSq U := by
        field_simp [hUpos.ne']; ring
      rw [hrew] at hmin
      have := mul_nonneg hmin hUpos.le
      rw [div_mul_cancel₀ _ hUpos.ne'] at this
      linarith
  have hU_norm : frobNormSq U = (N : ℝ) := by
    unfold frobNormSq frobInner; rw [hU, Matrix.trace_one]; simp
  have hAV_norm : frobNormSq (A * V) = frobNormSq A := by
    have hVmem : V ∈ Matrix.unitaryGroup (Fin N) ℂ := Matrix.mem_unitaryGroup_iff'.mpr hV
    have hVV : V * Vᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hVmem
    unfold frobNormSq frobInner
    have htr : ((A * V)ᴴ * (A * V)).trace = (Aᴴ * A).trace := by
      calc ((A * V)ᴴ * (A * V)).trace
          = (Vᴴ * (Aᴴ * A * V)).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = ((Aᴴ * A * V) * Vᴴ).trace := Matrix.trace_mul_comm _ _
        _ = (Aᴴ * A * (V * Vᴴ)).trace := by rw [Matrix.mul_assoc]
        _ = (Aᴴ * A).trace := by rw [hVV, Matrix.mul_one]
    rw [htr]
  rw [hU_norm, hAV_norm] at hcs
  have hsq : |frobInner U (A * V)| ≤ Real.sqrt ((N : ℝ) * frobNormSq A) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
  rwa [Real.sqrt_mul (Nat.cast_nonneg N)] at hsq

private lemma sum_horizEdgeWeight_local (R : ℕ) (hR : 1 ≤ R) :
    ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p = (R : ℝ) ^ 2 := by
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
  unfold cellHorizEdges horizEdgeWeight
  rw [Finset.sum_product]
  have h1 : (∑ x ∈ Finset.Ico (0 : ℤ) (R : ℤ),
      ∑ y ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (if (x, y).2 = 0 ∨ (x, y).2 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
      ∑ _x ∈ Finset.Ico (0 : ℤ) (R : ℤ), (R : ℝ) :=
    Finset.sum_congr rfl fun _ _ => hIcc
  rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by rw [Int.card_Ico]; omega
  rw [hcard]; ring

private lemma sum_vertEdgeWeight_local (R : ℕ) (hR : 1 ≤ R) :
    ∑ p ∈ cellVertEdges R, vertEdgeWeight R p = (R : ℝ) ^ 2 := by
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
  unfold cellVertEdges vertEdgeWeight
  rw [Finset.sum_product]
  have h1 : (∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
      ∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ),
        (if (x, _y).1 = 0 ∨ (x, _y).1 = (R : ℤ) then (1 / 2 : ℝ) else 1)) =
      ∑ x ∈ Finset.Icc (0 : ℤ) (R : ℤ),
        (R : ℝ) * (if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ _y ∈ Finset.Ico (0 : ℤ) (R : ℤ),
      if x = 0 ∨ x = (R : ℤ) then (1 / 2 : ℝ) else 1) = _
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.Ico (0 : ℤ) (R : ℤ)).card = R := by rw [Int.card_Ico]; omega
    rw [hcard]
  rw [h1, ← Finset.mul_sum, hIcc]; ring

/-- Uniform lower bound on `pinnedCellHessian M C₀ A₁ A₂` for skew-Hermitian `A₁, A₂`:
`-(β + 8 * R² * β² * M.repDim) * (‖A₁‖² + ‖A₂‖²) ≤ pinnedCellHessian M C₀ A₁ A₂`. -/
public theorem pinnedCellHessian_lower_bound (M : PCMGroupRep) {β : ℝ} (hβ : 0 ≤ β)
    {R : ℕ} (hR : 1 ≤ R) (C₀ : PinnedCellData M β R)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hA₁ : A₁ᴴ = -A₁) (hA₂ : A₂ᴴ = -A₂) :
    -(β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)) * (frobNormSq A₁ + frobNormSq A₂) ≤
      pinnedCellHessian M C₀ A₁ A₂ := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hZpos : 0 < pinnedCellZ M C₀ := pinnedCellZ_pos M C₀
  have hB := continuous_pinnedCellBoltzmann_cell M C₀
  have hhw : ∀ p, 0 ≤ horizEdgeWeight R p := fun p => by unfold horizEdgeWeight; split_ifs <;> norm_num
  have hvw : ∀ p, 0 ≤ vertEdgeWeight R p := fun p => by unfold vertEdgeWeight; split_ifs <;> norm_num
  have hK_abs : ∀ ω, |pinnedCellContact M C₀ A₁ A₂ ω| ≤ β * (frobNormSq A₁ + frobNormSq A₂) := by
    intro ω
    unfold pinnedCellContact
    rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos (sq_pos_of_pos hRpos)]
    have hs1 : |∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
        (R : ℝ) ^ 2 * β * frobNormSq A₁ := by
      calc _ ≤ ∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p *
              ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * β * frobNormSq A₁ := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hhw p)]
            have h1 := mul_le_mul (C₀.horiz_bound p)
              (abs_re_trace_contact_le A₁ (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2))) hA₁
                (M.ρ_unitary _) (M.ρ_unitary _)) (abs_nonneg _) hβ
            have h2 := mul_le_mul_of_nonneg_left h1 (hhw p); linarith
        _ = (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p) * (β * frobNormSq A₁) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = (R : ℝ) ^ 2 * β * frobNormSq A₁ := by rw [sum_horizEdgeWeight_local R hR]; ring
    have hs2 : |∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
        (R : ℝ) ^ 2 * β * frobNormSq A₂ := by
      calc _ ≤ ∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p *
              ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * β * frobNormSq A₂ := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hvw p)]
            have h1 := mul_le_mul (C₀.vert_bound p)
              (abs_re_trace_contact_le A₂ (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1))) hA₂
                (M.ρ_unitary _) (M.ρ_unitary _)) (abs_nonneg _) hβ
            have h2 := mul_le_mul_of_nonneg_left h1 (hvw p); linarith
        _ = (∑ p ∈ cellVertEdges R, vertEdgeWeight R p) * (β * frobNormSq A₂) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = (R : ℝ) ^ 2 * β * frobNormSq A₂ := by rw [sum_vertEdgeWeight_local R hR]; ring
    have hsum : |(∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
            ((M.ρ (ω p))ᴴ * (A₁ * A₁) * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
          (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
            ((M.ρ (ω p))ᴴ * (A₂ * A₂) * M.ρ (ω (p.1, p.2 + 1))).trace.re)| ≤
        (R : ℝ) ^ 2 * β * (frobNormSq A₁ + frobNormSq A₂) := by
      have := le_trans (abs_add_le _ _) (add_le_add hs1 hs2); linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one (sq_nonneg (R : ℝ)))
    have hrhs : 1 / (R : ℝ) ^ 2 * ((R : ℝ) ^ 2 * β * (frobNormSq A₁ + frobNormSq A₂)) =
        β * (frobNormSq A₁ + frobNormSq A₂) := by field_simp [hRpos.ne']
    linarith
  set M_X := (R : ℝ) * β * Real.sqrt (M.repDim : ℝ) *
    (Real.sqrt (frobNormSq A₁) + Real.sqrt (frobNormSq A₂))
  have hX_abs : ∀ ω, |pinnedCellCurrent M C₀ A₁ A₂ ω| ≤ M_X := by
    intro ω
    unfold pinnedCellCurrent
    rw [abs_mul, abs_neg, abs_div, abs_one, abs_of_pos hRpos]
    have hs1 : |∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
          ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re| ≤
        (R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₁)) := by
      calc _ ≤ ∑ p ∈ cellHorizEdges R, |horizEdgeWeight R p * C₀.horizCoupling p *
              ((M.ρ (ω p))ᴴ * A₁ * M.ρ (ω (p.1 + 1, p.2))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellHorizEdges R,
              horizEdgeWeight R p * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₁)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hhw p)]
            have h1 := mul_le_mul (C₀.horiz_bound p)
              (abs_re_trace_unitary_mul_le A₁ (M.ρ (ω p)) (M.ρ (ω (p.1 + 1, p.2)))
                (M.ρ_unitary _) (M.ρ_unitary _)) (abs_nonneg _) hβ
            have h2 := mul_le_mul_of_nonneg_left h1 (hhw p); linarith
        _ = (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p) *
              (β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₁))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = (R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₁)) := by
            rw [sum_horizEdgeWeight_local R hR]; ring
    have hs2 : |∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
          ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re| ≤
        (R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₂)) := by
      calc _ ≤ ∑ p ∈ cellVertEdges R, |vertEdgeWeight R p * C₀.vertCoupling p *
              ((M.ρ (ω p))ᴴ * A₂ * M.ρ (ω (p.1, p.2 + 1))).trace.re| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ cellVertEdges R,
              vertEdgeWeight R p * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₂)) := by
            refine Finset.sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hvw p)]
            have h1 := mul_le_mul (C₀.vert_bound p)
              (abs_re_trace_unitary_mul_le A₂ (M.ρ (ω p)) (M.ρ (ω (p.1, p.2 + 1)))
                (M.ρ_unitary _) (M.ρ_unitary _)) (abs_nonneg _) hβ
            have h2 := mul_le_mul_of_nonneg_left h1 (hvw p); linarith
        _ = (∑ p ∈ cellVertEdges R, vertEdgeWeight R p) *
              (β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₂))) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
        _ = (R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₂)) := by
            rw [sum_vertEdgeWeight_local R hR]; ring
    have hsum := le_trans (abs_add_le _ _) (add_le_add hs1 hs2)
    have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hRpos.le)
    have hrhs : 1 / (R : ℝ) * ((R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₁)) +
        (R : ℝ) ^ 2 * β * (Real.sqrt (M.repDim : ℝ) * Real.sqrt (frobNormSq A₂))) = M_X := by
      dsimp only [M_X]; field_simp [hRpos.ne']
    linarith
  have hexp_le : ∀ (f : LatticeConfig M.G → ℝ) (B : ℝ),
      Continuous (fun η => f (C₀.extendConfig η)) → (∀ ω, f ω ≤ B) →
      pinnedCellExpect M C₀ f ≤ B := by
    intro f B hf hle
    unfold pinnedCellExpect
    have hIf : Integrable (fun η => pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB.mul hf).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIB : Integrable (fun η => pinnedCellBoltzmann M C₀ η * B)
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ η, pinnedCellBoltzmann M C₀ η * f (C₀.extendConfig η)
          ∂(M.productHaar {x // x ∈ cellInterior R})) ≤ pinnedCellZ M C₀ * B := by
      calc _ ≤ ∫ η, pinnedCellBoltzmann M C₀ η * B ∂(M.productHaar {x // x ∈ cellInterior R}) :=
            integral_mono hIf hIB fun η => mul_le_mul_of_nonneg_left (hle _) (Real.exp_pos _).le
        _ = pinnedCellZ M C₀ * B := integral_mul_const _ _
    calc (pinnedCellZ M C₀)⁻¹ * _ ≤ (pinnedCellZ M C₀)⁻¹ * (pinnedCellZ M C₀ * B) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hZpos.le)
      _ = B := by field_simp [hZpos.ne']
  have hK_lo : -(β * (frobNormSq A₁ + frobNormSq A₂)) ≤
      pinnedCellExpect M C₀ (pinnedCellContact M C₀ A₁ A₂) := by
    have hneg := hexp_le (fun ω => -pinnedCellContact M C₀ A₁ A₂ ω)
      (β * (frobNormSq A₁ + frobNormSq A₂))
      (continuous_pinnedCellContact_cell M C₀ A₁ A₂).neg
      (fun ω => neg_le.mp (neg_le_of_abs_le (hK_abs ω)))
    have hrew : pinnedCellExpect M C₀ (fun ω => -pinnedCellContact M C₀ A₁ A₂ ω) =
        -pinnedCellExpect M C₀ (pinnedCellContact M C₀ A₁ A₂) := by
      have hfun : (fun ω => -pinnedCellContact M C₀ A₁ A₂ ω) =
          fun ω => (-1 : ℝ) * pinnedCellContact M C₀ A₁ A₂ ω := by funext ω; ring
      rw [hfun, pinnedCellExpect_const_mul_cont]; ring
    linarith
  have hmX_abs : |pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)| ≤ M_X := by
    have hhi := hexp_le (pinnedCellCurrent M C₀ A₁ A₂) M_X
      (continuous_pinnedCellCurrent_cell M C₀ A₁ A₂) (fun ω => le_of_abs_le (hX_abs ω))
    have hlo := hexp_le (fun ω => -pinnedCellCurrent M C₀ A₁ A₂ ω) M_X
      (continuous_pinnedCellCurrent_cell M C₀ A₁ A₂).neg
      (fun ω => neg_le.mp (neg_le_of_abs_le (hX_abs ω)))
    have hrew : pinnedCellExpect M C₀ (fun ω => -pinnedCellCurrent M C₀ A₁ A₂ ω) =
        -pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂) := by
      have hfun : (fun ω => -pinnedCellCurrent M C₀ A₁ A₂ ω) =
          fun ω => (-1 : ℝ) * pinnedCellCurrent M C₀ A₁ A₂ ω := by funext ω; ring
      rw [hfun, pinnedCellExpect_const_mul_cont]; ring
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hVar_hi : pinnedCellExpect M C₀ (fun ω =>
      (pinnedCellCurrent M C₀ A₁ A₂ ω - pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)) ^ 2) ≤
      (2 * M_X) ^ 2 := by
    refine hexp_le _ _ (((continuous_pinnedCellCurrent_cell M C₀ A₁ A₂).sub continuous_const).pow 2)
      fun ω => ?_
    have hdiff : |pinnedCellCurrent M C₀ A₁ A₂ ω -
        pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ A₁ A₂)| ≤ 2 * M_X := by
      have := le_trans (abs_sub _ _) (add_le_add (hX_abs ω) hmX_abs); linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rwa [sq_abs] at hsq
  have hMX_sq : (2 * M_X) ^ 2 ≤
      8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) * (frobNormSq A₁ + frobNormSq A₂) := by
    have hnnA1 : 0 ≤ frobNormSq A₁ := by
      unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A₁ k i).re, sq_nonneg (A₁ k i).im]
    have hnnA2 : 0 ≤ frobNormSq A₂ := by
      unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_nonneg fun k _ => ?_
      simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      nlinarith [sq_nonneg (A₂ k i).re, sq_nonneg (A₂ k i).im]
    have hsum_sq : (Real.sqrt (frobNormSq A₁) + Real.sqrt (frobNormSq A₂)) ^ 2 ≤
        2 * (frobNormSq A₁ + frobNormSq A₂) := by
      have hsq1 : Real.sqrt (frobNormSq A₁) ^ 2 = frobNormSq A₁ := Real.sq_sqrt hnnA1
      have hsq2 : Real.sqrt (frobNormSq A₂) ^ 2 = frobNormSq A₂ := Real.sq_sqrt hnnA2
      nlinarith [sq_nonneg (Real.sqrt (frobNormSq A₁) - Real.sqrt (frobNormSq A₂))]
    have hrep_sq : Real.sqrt (M.repDim : ℝ) ^ 2 = (M.repDim : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hexp : (2 * M_X) ^ 2 =
        4 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) *
          (Real.sqrt (frobNormSq A₁) + Real.sqrt (frobNormSq A₂)) ^ 2 := by
      dsimp only [M_X]
      calc (2 * ((R : ℝ) * β * Real.sqrt (M.repDim : ℝ) *
              (Real.sqrt (frobNormSq A₁) + Real.sqrt (frobNormSq A₂)))) ^ 2
          = 4 * (R : ℝ) ^ 2 * β ^ 2 * (Real.sqrt (M.repDim : ℝ)) ^ 2 *
              (Real.sqrt (frobNormSq A₁) + Real.sqrt (frobNormSq A₂)) ^ 2 := by ring
        _ = _ := by rw [hrep_sq]
    rw [hexp]
    have hfac : 0 ≤ 4 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsum_sq hfac]
  unfold pinnedCellHessian
  dsimp only
  linarith

/-! ### 4. Concrete Subcell Covariance Matrix, Measurable Square Root & Full `[Liu, (6.6)]` Discharge -/

/-- Explicit uniform upper bound `M_hi ≥ 1` on `(h + 1) • 1 - H_c(ω_ring)`. -/
noncomputable def subcellCovUpper (M : PCMGroupRep) (β : ℝ) (R : ℕ) (h : ℝ) : ℝ :=
  (h + 1) + β + 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ)

/-- Concrete subcell covariance matrix `M_c(ω_ring) = (h + 1) • 1 - H_c(ω_ring)` on `Fin (2 * M.dim)`. -/
noncomputable def subcellCovMat (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  (h + 1) • (1 : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) -
    cellHessianMat M (restrictSubcell C ω_ring c) T

/-- Canonical measurable, bounded, symmetric square root `C_c(ω_ring) = ((h + 1) I - H_c(ω_ring))^{1/2} ≥ I`
constructed via `RingGaussianBridge.symmPosDefSqrt`! -/
noncomputable def subcellSqrtMat (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  symmPosDefSqrt (subcellCovUpper M β R h) (subcellCovMat M C h T ω_ring c)

/-- Complete spectral, algebraic, measurability, and uniform-bound specification of `subcellSqrtMat`! -/
public theorem subcellSqrtMat_spec (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (c : Fin L × Fin L) :
    (∀ ω_ring, (subcellSqrtMat M C h T ω_ring c).IsHermitian) ∧
    (∀ ω_ring, subcellSqrtMat M C h T ω_ring c * subcellSqrtMat M C h T ω_ring c =
      subcellCovMat M C h T ω_ring c) ∧
    (∀ ω_ring v, ∑ i : Fin (2 * M.dim), v i ^ 2 ≤
      ∑ i : Fin (2 * M.dim), v i * ((subcellSqrtMat M C h T ω_ring c).mulVec v i)) ∧
    (∀ i j, AEStronglyMeasurable (fun ω_ring => subcellSqrtMat M C h T ω_ring c i j)
      (M.productHaar {x // x ∈ ringSites R L})) ∧
    (∀ ω_ring i j, |subcellSqrtMat M C h T ω_ring c i j| ≤
      Real.sqrt (subcellCovUpper M β R h)) := by
  have hMhi_ge1 : 1 ≤ subcellCovUpper M β R h := by
    unfold subcellCovUpper
    have h1 : 0 ≤ 8 * (R : ℝ) ^ 2 * β ^ 2 * (M.repDim : ℝ) := by positivity
    linarith
  have hMsym : ∀ ω_ring, (subcellCovMat M C h T ω_ring c).IsHermitian := fun ω_ring => by
    unfold subcellCovMat
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, (cellHessianMat_isHermitian M (restrictSubcell C ω_ring c) T).eq]
    simp
  have hMlo : ∀ ω_ring v,
      dotProduct v v ≤ dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v) := fun ω_ring v => by
    unfold subcellCovMat
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hle := cellHessianMat_le_h M hM hβ hR (restrictSubcell C ω_ring c) T
      hskew horth hexp hsup v
    linarith
  have hMhi_le : ∀ ω_ring v,
      dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v) ≤
        subcellCovUpper M β R h * dotProduct v v := fun ω_ring v => by
    unfold subcellCovMat subcellCovUpper
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, cellHessianMat_quad_eq]
    have hlie := linCombPair_isInLieAlg M T hskew horth hexp (v ∘ finProdFinEquiv)
    have hlo := pinnedCellHessian_lower_bound M hβ.le hR (restrictSubcell C ω_ring c)
      _ _ hlie.1.1 hlie.2.1
    have hfrob : frobNormSq (linCombPair T (v ∘ finProdFinEquiv)).1 +
        frobNormSq (linCombPair T (v ∘ finProdFinEquiv)).2 = dotProduct v v := by
      rw [linCombPair_frobNormSq T horth]
      change (∑ i : Fin 2 × Fin M.dim, (v (finProdFinEquiv i)) ^ 2) = dotProduct v v
      rw [Equiv.sum_comp finProdFinEquiv (fun j => (v j) ^ 2)]
      unfold dotProduct; refine Finset.sum_congr rfl fun j _ => sq _
    rw [hfrob] at hlo
    linarith
  have hM_meas : ∀ i j, AEStronglyMeasurable (fun ω_ring => subcellCovMat M C h T ω_ring c i j)
      (M.productHaar {x // x ∈ ringSites R L}) := fun i j => by
    unfold subcellCovMat cellHessianMat pinnedCellHessianBilin
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
    refine aestronglyMeasurable_const.sub ?_
    refine (((subcell_hessian_bm M C _ _ c).1).sub ((subcell_hessian_bm M C _ _ c).1)).const_mul _
  have hspec := fun ω_ring => tendsto_symmSqrtApprox_and_spec (subcellCovUpper M β R h) hMhi_ge1
    (subcellCovMat M C h T ω_ring c) (hMsym ω_ring) (hMlo ω_ring) (hMhi_le ω_ring)
  refine ⟨fun ω => (hspec ω).2.1, fun ω => (hspec ω).2.2.1, fun ω => (hspec ω).2.2.2,
    fun i j => aestronglyMeasurable_symmPosDefSqrt (subcellCovUpper M β R h) hMhi_ge1
      (fun ω => subcellCovMat M C h T ω c) hM_meas hMsym hMlo hMhi_le i j, ?_⟩
  -- Uniform entrywise bound `|C_c i j| ≤ √M_hi` from `∑_k (C_c i k)² = (C_c * C_c) i i = M_c i i ≤ M_hi`!
  intro ω i j
  have hsym := (hspec ω).2.1
  have hsq := (hspec ω).2.2.1
  have hdiag_eq : ∑ k : Fin (2 * M.dim), (subcellSqrtMat M C h T ω c i k) ^ 2 =
      subcellCovMat M C h T ω c i i := by
    have hsq_ii := congrFun (congrFun hsq i) i
    unfold subcellSqrtMat
    rw [← hsq_ii, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hki : symmPosDefSqrt (subcellCovUpper M β R h) (subcellCovMat M C h T ω c) k i =
        symmPosDefSqrt (subcellCovUpper M β R h) (subcellCovMat M C h T ω c) i k := by
      have h1 := congrFun (congrFun hsym.eq i) k
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    rw [hki, sq]
  have hdiag_le : subcellCovMat M C h T ω c i i ≤ subcellCovUpper M β R h := by
    let ei : Fin (2 * M.dim) → ℝ := fun k => if k = i then 1 else 0
    have h1 := hMhi_le ω ei
    have hdot1 : dotProduct ei ei = 1 := by simp [dotProduct, ei]
    have hdot2 : dotProduct ei ((subcellCovMat M C h T ω c).mulVec ei) =
        subcellCovMat M C h T ω c i i := by
      simp [dotProduct, Matrix.mulVec, ei]
    rw [hdot1, hdot2, mul_one] at h1
    exact h1
  have hsq_le : (subcellSqrtMat M C h T ω c i j) ^ 2 ≤ subcellCovUpper M β R h :=
    le_trans (Finset.single_le_sum (f := fun k => (subcellSqrtMat M C h T ω c i k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j)) (by linarith [hdiag_eq, hdiag_le])
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq_le

/-- Concrete single-noise joint current `J(F)` on `jointCellMeasure M C` for an arbitrary
staggered edge field `(F₁, F₂)` and cell-anchor tangent coordinates `F_anc`:
`J(F)(ω_ring, n) = ringFieldCurrent M C F₁ F₂ ω_ring + L⁻¹ ∑_c ⟨C_c(ω_ring) (F_anc c), n_c⟩`! -/
noncomputable def jointCurrentOfField (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (F_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) : ℝ :=
  ringFieldCurrent M C F₁ F₂ p.1 +
    (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
      ((subcellSqrtMat M C h T p.1 idx.1).mulVec ((F_anc idx.1) ∘ finProdFinEquiv.symm)
        (finProdFinEquiv idx.2)) * p.2 idx

/-- FULL concrete discharge of `[Liu, (6.6)]` (`eq:totalvar`) on `jointCellMeasure M C` with
ZERO remaining assumptions (`hcoeff_meas`, `hcoeff_bdd`, `hcov_match` all proved directly!):
for ANY constant tangent coordinates `a : Fin 2 × Fin M.dim → ℝ` with `A = linCombPair T a`,
`pinnedCellHessian M C A.1 A.2 = (h + 1) * ∑ i, (a i)² - Var_{jointCellMeasure M C}(J_A)`! -/
public theorem concrete_pinnedCellHessian_eq_v_sub_var_joint
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (a : Fin 2 × Fin M.dim → ℝ) :
    let A := linCombPair T a
    let J_A := jointCurrentOfField M C h T (fun _ => A.1) (fun _ => A.2) (fun _ => a)
    let mJ := ∫ p, J_A p ∂(jointCellMeasure M C)
    pinnedCellHessian M C A.1 A.2 =
      (h + 1) * (∑ i : Fin 2 × Fin M.dim, (a i) ^ 2) -
        ∫ p, (J_A p - mJ) ^ 2 ∂(jointCellMeasure M C) := by
  intro A J_A mJ
  let coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ := fun ω_ring idx =>
    (subcellSqrtMat M C h T ω_ring idx.1).mulVec (a ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hcoeff_meas : ∀ idx : CellNoiseIdx M L,
      AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
        (M.productHaar {x // x ∈ ringSites R L}) := fun idx => by
    dsimp only [coeff, Matrix.mulVec, dotProduct]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
      ((hspec idx.1).2.2.2.1 (finProdFinEquiv idx.2) k).mul_const _
  have hcoeff_bdd : ∃ K : ℝ, ∀ ω_ring idx, ‖coeff ω_ring idx‖ ≤ K := by
    refine ⟨Real.sqrt (subcellCovUpper M β R h) * ∑ k : Fin (2 * M.dim), |a (finProdFinEquiv.symm k)|,
      fun ω_ring idx => ?_⟩
    rw [Real.norm_eq_abs]
    dsimp only [coeff, Matrix.mulVec, dotProduct]
    calc |∑ k : Fin (2 * M.dim), subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
            a (finProdFinEquiv.symm k)|
        ≤ ∑ k : Fin (2 * M.dim), |subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
            a (finProdFinEquiv.symm k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin (2 * M.dim), Real.sqrt (subcellCovUpper M β R h) * |a (finProdFinEquiv.symm k)| := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((hspec idx.1).2.2.2.2 ω_ring _ k) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum]
  have hcov_match : ∀ ω_ring c,
      (∑ i : Fin 2 × Fin M.dim, (coeff ω_ring (c, i)) ^ 2) =
        (h + 1) * (∑ i : Fin 2 × Fin M.dim, (a i) ^ 2) -
          pinnedCellHessian M (restrictSubcell C ω_ring c) A.1 A.2 := by
    intro ω_ring c
    set v : Fin (2 * M.dim) → ℝ := a ∘ finProdFinEquiv.symm
    set Cmat := subcellSqrtMat M C h T ω_ring c
    have hsum_eq : (∑ i : Fin 2 × Fin M.dim, (coeff ω_ring (c, i)) ^ 2) =
        dotProduct (Cmat.mulVec v) (Cmat.mulVec v) := by
      dsimp only [coeff]
      rw [Equiv.sum_comp finProdFinEquiv (fun j => (Cmat.mulVec v j) ^ 2)]
      unfold dotProduct; refine Finset.sum_congr rfl fun j _ => sq _
    have hsym : Cmatᵀ = Cmat := by
      have h1 := (hspec c).1 ω_ring
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have hsq : Cmat * Cmat = subcellCovMat M C h T ω_ring c := (hspec c).2.1 ω_ring
    have hquad : dotProduct (Cmat.mulVec v) (Cmat.mulVec v) =
        dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v) := by
      have htr : dotProduct (Cmat.mulVec v) (Cmat.mulVec v) =
          dotProduct v ((Cmatᵀ * Cmat).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [htr, hsym, hsq]
    have hvv : dotProduct v v = ∑ i : Fin 2 × Fin M.dim, (a i) ^ 2 := by
      unfold dotProduct v
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun i _ => by simp [sq]
    have hv_back : v ∘ finProdFinEquiv = a := by funext i; simp [v]
    rw [hsum_eq, hquad]
    unfold subcellCovMat
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hvv, cellHessianMat_quad_eq, hv_back]
  exact pinnedCellHessian_eq_v_sub_var_joint M hR hL C A.1 A.2
    ((h + 1) * ∑ i : Fin 2 × Fin M.dim, (a i) ^ 2) coeff hcoeff_meas hcoeff_bdd hcov_match

private lemma ringFieldCurrent_bm (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    AEStronglyMeasurable (ringFieldCurrent M C F₁ F₂)
      (M.productHaar {x // x ∈ ringSites R L}) ∧
    ∃ C_j : ℝ, ∀ ω_ring, ‖ringFieldCurrent M C F₁ F₂ ω_ring‖ ≤ C_j := by
  let μR := M.productHaar {x // x ∈ ringSites R L}
  have hcell : ∀ c : Fin L × Fin L,
      AEStronglyMeasurable (fun ω_ring =>
        pinnedCellExpect M (restrictSubcell C ω_ring c)
          (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
            (fun q => F₁ (subcellShiftSite R c q))
            (fun q => F₂ (subcellShiftSite R c q)))) μR ∧
      ∃ C_c : ℝ, ∀ ω_ring, ‖pinnedCellExpect M (restrictSubcell C ω_ring c)
        (pinnedCellCurrentOfField M (restrictSubcell C ω_ring c)
          (fun q => F₁ (subcellShiftSite R c q))
          (fun q => F₂ (subcellShiftSite R c q)))‖ ≤ C_c := by
    intro c
    have hcont_subB : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellBoltzmann M (restrictSubcell C p.1 c) p.2) :=
      continuous_pinnedCellBoltzmann_of_ext
        (X := ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G))
        M (fun p => restrictSubcell C p.1 c) Prod.snd
        (fun e => continuous_const (y := C.horizCoupling (subcellShiftSite R c e)))
        (fun e => continuous_const (y := C.vertCoupling (subcellShiftSite R c e)))
        (continuous_extend_subcell_joint M C c)
    have hcont_subX : Continuous (fun p : ({y // y ∈ ringSites R L} → M.G) × ({y // y ∈ cellInterior R} → M.G) =>
        pinnedCellCurrentOfField M (restrictSubcell C p.1 c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C p.1 c).extendConfig p.2)) := by
      unfold pinnedCellCurrentOfField
      refine Continuous.mul (continuous_const (y := -((1 : ℝ) / (R : ℝ)))) (Continuous.add ?_ ?_)
      · refine continuous_finsetSum _ fun q _ => Continuous.mul
          (continuous_const (y := horizEdgeWeight R q * C.horizCoupling (subcellShiftSite R c q))) ?_
        refine continuous_mat_trace_re_local.comp ?_
        exact ((continuous_conjTranspose_local.comp
            (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
          (continuous_const (y := F₁ (subcellShiftSite R c q)))).matrix_mul
          (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1 + 1, q.2)))
      · refine continuous_finsetSum _ fun q _ => Continuous.mul
          (continuous_const (y := vertEdgeWeight R q * C.vertCoupling (subcellShiftSite R c q))) ?_
        refine continuous_mat_trace_re_local.comp ?_
        exact ((continuous_conjTranspose_local.comp
            (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c q))).matrix_mul
          (continuous_const (y := F₂ (subcellShiftSite R c q)))).matrix_mul
          (M.ρ_continuous.comp (continuous_extend_subcell_joint M C c (q.1, q.2 + 1)))
    have hbm_Z := subcell_Z_bm M C c
    have hnum := bounded_measurable_integral_compact_prod μR (M.productHaar {q // q ∈ cellInterior R})
      (fun ω η => pinnedCellBoltzmann M (restrictSubcell C ω c) η *
        pinnedCellCurrentOfField M (restrictSubcell C ω c)
          (fun q => F₁ (subcellShiftSite R c q)) (fun q => F₂ (subcellShiftSite R c q))
          ((restrictSubcell C ω c).extendConfig η))
      (hcont_subB.mul hcont_subX)
    obtain ⟨c_lo, hc_lo_pos, hc_lo⟩ := hbm_Z.2.2
    obtain ⟨C_num, hC_num⟩ := hnum.2
    refine ⟨hbm_Z.1.aemeasurable.inv.aestronglyMeasurable.mul hnum.1,
      c_lo⁻¹ * max 0 C_num, fun ω_ring => ?_⟩
    unfold pinnedCellExpect
    rw [norm_mul, norm_inv, Real.norm_eq_abs, abs_of_pos (pinnedCellZ_pos M _)]
    exact mul_le_mul (inv_anti₀ hc_lo_pos (hc_lo ω_ring))
      (le_trans (hC_num ω_ring) (le_max_right _ _)) (norm_nonneg _) (by positivity)
  choose Cc hCc using fun c => (hcell c).2
  refine ⟨(Finset.aestronglyMeasurable_fun_sum Finset.univ fun c _ => (hcell c).1).const_mul _,
    (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, max 0 (Cc c), fun ω_ring => ?_⟩
  unfold ringFieldCurrent
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun c _ => le_trans (hCc c ω_ring) (le_max_right _ _)))
    (by positivity)

/-- Exact `L²(jointCellMeasure M C)` second-moment bridge for arbitrary staggered edge fields
`(F₁, F₂)` and cell-anchor coordinates `F_anc` — matches `transverse_bound_of_moment_bound`
(`TransverseBoundMain.lean`) TERM-FOR-TERM! -/
public theorem integral_jointCurrentOfField_sq_eq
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
    (∫ p, (jointCurrentOfField M C h T F₁ F₂ F_anc p) ^ 2 ∂(jointCellMeasure M C)) =
      ringExpect M C (fun ω_ring =>
        (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
          ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
            pinnedCellHessian M (restrictSubcell C ω_ring c)
              (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2)) := by
  have : IsProbabilityMeasure (ringProbMeasure M C) := ringProbMeasure_isProb M hR hL C
  have : IsProbabilityMeasure (jointCellMeasure M C) := jointCellMeasure_isProb M hR hL C
  have hac : ringProbMeasure M C ≪ M.productHaar {x // x ∈ ringSites R L} :=
    withDensity_absolutelyContinuous _ _
  have hbm_j := ringFieldCurrent_bm M C F₁ F₂
  have hj_ring : AEStronglyMeasurable (ringFieldCurrent M C F₁ F₂) (ringProbMeasure M C) :=
    hbm_j.1.mono_ac hac
  obtain ⟨Cj, hCj⟩ := hbm_j.2
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  let coeff : ({x // x ∈ ringSites R L} → M.G) → CellNoiseIdx M L → ℝ := fun ω_ring idx =>
    (subcellSqrtMat M C h T ω_ring idx.1).mulVec ((F_anc idx.1) ∘ finProdFinEquiv.symm)
      (finProdFinEquiv idx.2)
  have hcoeff_ring : ∀ idx, AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
      (ringProbMeasure M C) := fun idx => by
    have hm : AEStronglyMeasurable (fun ω_ring => coeff ω_ring idx)
        (M.productHaar {x // x ∈ ringSites R L}) := by
      dsimp only [coeff, Matrix.mulVec, dotProduct]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ =>
        ((hspec idx.1).2.2.2.1 (finProdFinEquiv idx.2) k).mul_const _
    exact hm.mono_ac hac
  let K : ℝ := Real.sqrt (subcellCovUpper M β R h) *
    ∑ c : Fin L × Fin L, ∑ k : Fin (2 * M.dim), |F_anc c (finProdFinEquiv.symm k)|
  have hcoeff_bdd : ∀ ω_ring idx, ‖coeff ω_ring idx‖ ≤ K := by
    intro ω_ring idx
    rw [Real.norm_eq_abs]
    dsimp only [coeff, Matrix.mulVec, dotProduct, K]
    have h1 : |∑ k : Fin (2 * M.dim),
          subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
            F_anc idx.1 (finProdFinEquiv.symm k)| ≤
        Real.sqrt (subcellCovUpper M β R h) *
          ∑ k : Fin (2 * M.dim), |F_anc idx.1 (finProdFinEquiv.symm k)| := by
      calc _ ≤ ∑ k : Fin (2 * M.dim), |subcellSqrtMat M C h T ω_ring idx.1 (finProdFinEquiv idx.2) k *
              F_anc idx.1 (finProdFinEquiv.symm k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin (2 * M.dim), Real.sqrt (subcellCovUpper M β R h) *
              |F_anc idx.1 (finProdFinEquiv.symm k)| := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right ((hspec idx.1).2.2.2.2 ω_ring _ k) (abs_nonneg _)
        _ = _ := by rw [← Finset.mul_sum]
    have h2 : (∑ k : Fin (2 * M.dim), |F_anc idx.1 (finProdFinEquiv.symm k)|) ≤
        ∑ c : Fin L × Fin L, ∑ k : Fin (2 * M.dim), |F_anc c (finProdFinEquiv.symm k)| :=
      Finset.single_le_sum (f := fun c => ∑ k : Fin (2 * M.dim), |F_anc c (finProdFinEquiv.symm k)|)
        (fun c _ => Finset.sum_nonneg fun k _ => abs_nonneg _) (Finset.mem_univ idx.1)
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  have hsq_int : Integrable (fun p => (jointCurrentOfField M C h T F₁ F₂ F_anc p) ^ 2)
      (jointCellMeasure M C) := by
    unfold jointCellMeasure
    have hexp : (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (jointCurrentOfField M C h T F₁ F₂ F_anc p) ^ 2) =
        fun p => (ringFieldCurrent M C F₁ F₂ p.1) ^ 2 +
          (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L,
            (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx +
          ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
      funext p
      unfold jointCurrentOfField
      have hlin_sq : (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) ^ 2 =
          ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
            (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      have hcross : ringFieldCurrent M C F₁ F₂ p.1 * (∑ idx : CellNoiseIdx M L, coeff p.1 idx * p.2 idx) =
          ∑ idx : CellNoiseIdx M L, (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx _ => by ring
      change (ringFieldCurrent M C F₁ F₂ p.1 + (L : ℝ)⁻¹ * ∑ idx, coeff p.1 idx * p.2 idx) ^ 2 = _
      calc (ringFieldCurrent M C F₁ F₂ p.1 + (L : ℝ)⁻¹ * ∑ idx, coeff p.1 idx * p.2 idx) ^ 2
          = (ringFieldCurrent M C F₁ F₂ p.1) ^ 2 +
            (2 * (L : ℝ)⁻¹) * (ringFieldCurrent M C F₁ F₂ p.1 * ∑ idx, coeff p.1 idx * p.2 idx) +
            ((L : ℝ) ^ 2)⁻¹ * (∑ idx, coeff p.1 idx * p.2 idx) ^ 2 := by ring
        _ = _ := by rw [hcross, hlin_sq]
    rw [hexp]
    have hT1 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (ringFieldCurrent M C F₁ F₂ p.1) ^ 2) ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) :=
      (Integrable.of_bound (hj_ring.pow 2) ((max 0 Cj) ^ 2)
        (Filter.Eventually.of_forall fun ω => by
          dsimp only [Pi.pow_apply]
          rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
            (le_trans (hCj ω) (le_max_right _ _)) 2)).comp_fst _
    have hT2 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        (2 * (L : ℝ)⁻¹) * ∑ idx : CellNoiseIdx M L,
          (ringFieldCurrent M C F₁ F₂ p.1 * coeff p.1 idx) * p.2 idx)
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun idx _ => ?_).const_mul _
      have hc : Integrable (fun ω => ringFieldCurrent M C F₁ F₂ ω * coeff ω idx) (ringProbMeasure M C) :=
        Integrable.of_bound (hj_ring.mul (hcoeff_ring idx)) (max 0 Cj * max 0 K)
          (Filter.Eventually.of_forall fun ω => by
            rw [norm_mul]
            exact mul_le_mul (le_trans (hCj ω) (le_max_right _ _))
              (le_trans (hcoeff_bdd ω idx) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
      exact hc.mul_prod (cellGaussian_integrable_coord M L idx)
    have hT3 : Integrable (fun p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ) =>
        ((L : ℝ) ^ 2)⁻¹ * ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
          (coeff p.1 i * coeff p.1 j) * (p.2 i * p.2 j))
        ((ringProbMeasure M C).prod (cellGaussianMeasure M L)) := by
      refine (integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ => ?_).const_mul _
      have hc : Integrable (fun ω => coeff ω i * coeff ω j) (ringProbMeasure M C) :=
        Integrable.of_bound ((hcoeff_ring i).mul (hcoeff_ring j)) (max 0 K * max 0 K)
          (Filter.Eventually.of_forall fun ω => by
            rw [norm_mul]
            exact mul_le_mul (le_trans (hcoeff_bdd ω i) (le_max_right _ _))
              (le_trans (hcoeff_bdd ω j) (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _))
      exact hc.mul_prod (cellGaussian_integrable_coord_mul M L i j)
    exact (hT1.add hT2).add hT3
  unfold jointCellMeasure
  rw [integral_prod _ hsq_int]
  have hinner : ∀ ω_ring : {x // x ∈ ringSites R L} → M.G,
      (∫ n : CellNoiseIdx M L → ℝ, (jointCurrentOfField M C h T F₁ F₂ F_anc (ω_ring, n)) ^ 2
        ∂(cellGaussianMeasure M L)) =
      (ringFieldCurrent M C F₁ F₂ ω_ring) ^ 2 +
      ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        ((h + 1) * (∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2) -
          pinnedCellHessian M (restrictSubcell C ω_ring c)
            (linCombPair T (F_anc c)).1 (linCombPair T (F_anc c)).2) := by
    intro ω_ring
    set jv := ringFieldCurrent M C F₁ F₂ ω_ring
    set g : (CellNoiseIdx M L → ℝ) → ℝ := fun n => ∑ idx : CellNoiseIdx M L, coeff ω_ring idx * n idx
    have hexp : (fun n => (jointCurrentOfField M C h T F₁ F₂ F_anc (ω_ring, n)) ^ 2) =
        fun n => jv ^ 2 + (2 * jv * (L : ℝ)⁻¹) * g n + ((L : ℝ) ^ 2)⁻¹ * (g n) ^ 2 := by
      funext n; unfold jointCurrentOfField; dsimp only [jv, g, coeff]; ring
    have hg_int : Integrable g (cellGaussianMeasure M L) :=
      integrable_finsetSum Finset.univ fun idx _ =>
        (cellGaussian_integrable_coord M L idx).const_mul (coeff ω_ring idx)
    have hg2_int : Integrable (fun n => (g n) ^ 2) (cellGaussianMeasure M L) := by
      have hmem : MemLp g 2 (cellGaussianMeasure M L) :=
        memLp_finsetSum Finset.univ fun idx _ => by
          have hmp := measurePreserving_eval (fun _ : CellNoiseIdx M L => gaussianReal 0 1) idx
          exact ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).comp_measurePreserving hmp).const_mul (coeff ω_ring idx)
      exact hmem.integrable_sq
    have h12 : Integrable (fun n => jv ^ 2 + (2 * jv * (L : ℝ)⁻¹) * g n) (cellGaussianMeasure M L) :=
      (integrable_const _).add (hg_int.const_mul _)
    rw [hexp, integral_add h12 (hg2_int.const_mul _),
      integral_add (integrable_const _) (hg_int.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
      integral_cellGaussian_linear M L (coeff ω_ring), mul_zero, add_zero,
      integral_cellGaussian_linear_sq M L (coeff ω_ring)]
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    set v : Fin (2 * M.dim) → ℝ := (F_anc c) ∘ finProdFinEquiv.symm
    set Cmat := subcellSqrtMat M C h T ω_ring c
    have hsum_eq : (∑ i : Fin 2 × Fin M.dim, (coeff ω_ring (c, i)) ^ 2) =
        dotProduct (Cmat.mulVec v) (Cmat.mulVec v) := by
      dsimp only [coeff]
      rw [Equiv.sum_comp finProdFinEquiv (fun j => (Cmat.mulVec v j) ^ 2)]
      unfold dotProduct; refine Finset.sum_congr rfl fun j _ => sq _
    have hsym : Cmatᵀ = Cmat := by
      have h1 := (hspec c).1 ω_ring
      rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    have hsq : Cmat * Cmat = subcellCovMat M C h T ω_ring c := (hspec c).2.1 ω_ring
    have hquad : dotProduct (Cmat.mulVec v) (Cmat.mulVec v) =
        dotProduct v ((subcellCovMat M C h T ω_ring c).mulVec v) := by
      have htr : dotProduct (Cmat.mulVec v) (Cmat.mulVec v) =
          dotProduct v ((Cmatᵀ * Cmat).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [htr, hsym, hsq]
    have hvv : dotProduct v v = ∑ i : Fin 2 × Fin M.dim, (F_anc c i) ^ 2 := by
      unfold dotProduct v
      rw [← Equiv.sum_comp finProdFinEquiv]
      refine Finset.sum_congr rfl fun i _ => by simp [sq]
    have hv_back : v ∘ finProdFinEquiv = F_anc c := by funext i; simp [v]
    rw [hsum_eq, hquad]
    unfold subcellCovMat
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, hvv, cellHessianMat_quad_eq, hv_back]
  simp_rw [hinner]
  exact integral_ringProbMeasure_eq_ringExpect M C _

end PCMMassGap
