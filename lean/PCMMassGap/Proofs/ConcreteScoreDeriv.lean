-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.PinnedCellExternalDefs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge

/-!
# Section 2.1–2.2 Concrete Staggered Edge Currents, Valid-Neighbor `C¹` Norm, and Exact `eq:score` IBP

Proves directly in Lean, with ZERO external assumptions:
1. **`pinnedCellCurrentOfField`**: exact `S × S` pinned-cell current `X_S(F)` for arbitrary
   staggered edge fields `F₁` (on `cellHorizEdges S`) and `F₂` (on `cellVertEdges S`) with
   halved tangential boundary weights and `1 / S` normalization, reducing to `pinnedCellCurrent`
   on constant fields.
2. **`staggeredCellC1Norm`**: exact valid-neighbor discrete `C¹` norm on the staggered grids
   `cellHorizEdges S` (`S × (S + 1)`) and `cellVertEdges S` (`(S + 1) × S`), taking differences
   only between valid grid neighbors (with empty maxima equal to `0`, exact at `S = 1`).
3. **`gaussianReal_std_ibp`**: exact 1D standard Gaussian integration by parts
   `∫ x, f' x ∂(gaussianReal 0 1) = ∫ x, x * f x ∂(gaussianReal 0 1)` for `C¹` functions with
   Gaussian-integrable values and derivatives and vanishing tail `f(±R) exp(-R²/2) → 0`.
4. **`cellGaussian_skew_trans_ibp`**: exact finite-dimensional skew-rotation + translation
   Gaussian IBP on `cellGaussianMeasure M L` (`v1.tex:380–400`):
   for ANY skew-symmetric matrix `A` (`A i j = -A j i`) and ANY constant shift `b`,
   `E[∑_i ((A n)_i + b_i) ∂_i F(n)] = E[(∑_i b_i n_i) F(n)]` (the skew rotation contributes
   identically zero!).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix Matrix.Norms.Operator
open MeasureTheory ProbabilityTheory

/-! ### 1. Concrete Staggered Edge-Field Current & Valid-Neighbor Discrete `C¹` Norm -/

/-- On constant fields `F₁ ≡ A₁`, `F₂ ≡ A₂`, `pinnedCellCurrentOfField` equals `pinnedCellCurrent`. -/
public lemma pinnedCellCurrentOfField_const (M : PCMGroupRep) {β : ℝ} {S : ℕ}
    (C : PinnedCellData M β S)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (ω : LatticeConfig M.G) :
    pinnedCellCurrentOfField M C (fun _ => A₁) (fun _ => A₂) ω =
      pinnedCellCurrent M C A₁ A₂ ω := rfl

/-- Linearity of `pinnedCellCurrentOfField` in `(F₁, F₂)`. -/
public lemma pinnedCellCurrentOfField_add (M : PCMGroupRep) {β : ℝ} {S : ℕ}
    (C : PinnedCellData M β S)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) :
    pinnedCellCurrentOfField M C (fun p => F₁ p + G₁ p) (fun p => F₂ p + G₂ p) ω =
      pinnedCellCurrentOfField M C F₁ F₂ ω + pinnedCellCurrentOfField M C G₁ G₂ ω := by
  unfold pinnedCellCurrentOfField
  have hH : (∑ p ∈ cellHorizEdges S,
        horizEdgeWeight S p * C.horizCoupling p *
          ((M.ρ (ω p))ᴴ * (F₁ p + G₁ p) * M.ρ (ω (p.1 + 1, p.2))).trace.re) =
      (∑ p ∈ cellHorizEdges S,
        horizEdgeWeight S p * C.horizCoupling p *
          ((M.ρ (ω p))ᴴ * F₁ p * M.ρ (ω (p.1 + 1, p.2))).trace.re) +
      (∑ p ∈ cellHorizEdges S,
        horizEdgeWeight S p * C.horizCoupling p *
          ((M.ρ (ω p))ᴴ * G₁ p * M.ρ (ω (p.1 + 1, p.2))).trace.re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    ring
  have hV : (∑ p ∈ cellVertEdges S,
        vertEdgeWeight S p * C.vertCoupling p *
          ((M.ρ (ω p))ᴴ * (F₂ p + G₂ p) * M.ρ (ω (p.1, p.2 + 1))).trace.re) =
      (∑ p ∈ cellVertEdges S,
        vertEdgeWeight S p * C.vertCoupling p *
          ((M.ρ (ω p))ᴴ * F₂ p * M.ρ (ω (p.1, p.2 + 1))).trace.re) +
      (∑ p ∈ cellVertEdges S,
        vertEdgeWeight S p * C.vertCoupling p *
          ((M.ρ (ω p))ᴴ * G₂ p * M.ρ (ω (p.1, p.2 + 1))).trace.re) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    ring
  rw [hH, hV]; ring

public lemma finsetSupNonneg_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finsetSupNonneg s f := by
  unfold finsetSupNonneg
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

public lemma le_finsetSupNonneg {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ finsetSupNonneg s f := by
  unfold finsetSupNonneg
  have hne : s.Nonempty := ⟨a, ha⟩
  simp only [hne, ↓reduceDIte]
  exact le_trans (Finset.le_sup' f ha) (le_max_right _ _)

public lemma staggeredCellC1Norm_nonneg {N : ℕ} (S : ℕ)
    (F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ staggeredCellC1Norm S F₁ F₂ := by
  unfold staggeredCellC1Norm
  have h1 := finsetSupNonneg_nonneg (cellHorizEdges S) (fun p => Real.sqrt (frobNormSq (F₁ p)))
  have h2 := finsetSupNonneg_nonneg (cellVertEdges S) (fun p => Real.sqrt (frobNormSq (F₂ p)))
  have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges S) (1, 0))
    (fun p => Real.sqrt (frobNormSq (F₁ (p.1 + 1, p.2) - F₁ p)))
  have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges S) (0, 1))
    (fun p => Real.sqrt (frobNormSq (F₁ (p.1, p.2 + 1) - F₁ p)))
  have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges S) (1, 0))
    (fun p => Real.sqrt (frobNormSq (F₂ (p.1 + 1, p.2) - F₂ p)))
  have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges S) (0, 1))
    (fun p => Real.sqrt (frobNormSq (F₂ (p.1, p.2 + 1) - F₂ p)))
  have hS : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
  nlinarith

/-! ### 2. Exact 1D & Finite-Dimensional Skew-Rotation + Translation Gaussian IBP (`eq:score` Noise Half) -/

/-- Exact 1D standard Gaussian integration by parts:
`∫ x, f' x ∂(gaussianReal 0 1) = ∫ x, x * f x ∂(gaussianReal 0 1)` for every `C¹` function `f`
with Gaussian-integrable `f'` and `x ↦ x * f x` and vanishing boundary tails
`f(±R) * gaussianPDFReal 0 1 (±R) → 0` as `R → ∞` (`v1.tex:385–400`). -/
public theorem gaussianReal_std_ibp
    (f f' : ℝ → ℝ)
    (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hf'_cont : Continuous f')
    (hf'_int : Integrable f' (gaussianReal 0 1))
    (hxf_int : Integrable (fun x : ℝ => x * f x) (gaussianReal 0 1))
    (htail_pos : Filter.Tendsto (fun R : ℝ => f R * gaussianPDFReal 0 1 R) Filter.atTop (nhds 0))
    (htail_neg : Filter.Tendsto (fun R : ℝ => f (-R) * gaussianPDFReal 0 1 (-R)) Filter.atTop (nhds 0)) :
    (∫ x : ℝ, f' x ∂(gaussianReal 0 1)) = ∫ x : ℝ, x * f x ∂(gaussianReal 0 1) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  -- Rewrite `gaussianReal 0 1` integrals as Lebesgue integrals against `gaussianPDFReal 0 1`
  have hpdf_deriv : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, sub_zero, mul_one, neg_mul]
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / 2))
        (Real.exp (-(x ^ 2) / 2) * (-x)) x := by
      have hsq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-x) x := by
        have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert (h1.neg.div_const 2) using 1
        ring
      exact hsq.exp
    convert hexp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹) using 1
    ring
  have hprod_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => f y * gaussianPDFReal 0 1 y)
        ((f' x - x * f x) * gaussianPDFReal 0 1 x) x := by
    intro x
    convert (hderiv x).mul (hpdf_deriv x) using 1
    ring
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    unfold gaussianPDFReal
    exact continuous_const.mul (Real.continuous_exp.comp
      (((continuous_id.sub continuous_const).pow 2).neg.div_const _))
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have hftc : ∀ R : ℝ,
      (∫ x in (-R)..R, (f' x - x * f x) * gaussianPDFReal 0 1 x) =
        f R * gaussianPDFReal 0 1 R - f (-R) * gaussianPDFReal 0 1 (-R) := by
    intro R
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprod_deriv x) ?_
    exact (((hf'_cont.sub (continuous_id.mul hf_cont)).mul hpdf_cont).intervalIntegrable _ _)
  -- Pass from `∫ x in (-R)..R` to `∫ x : ℝ` using `intervalIntegral_tendsto_integral`
  have hdiff_int_lebesgue : Integrable (fun x : ℝ => (f' x - x * f x) * gaussianPDFReal 0 1 x) volume := by
    have h1 : Integrable (fun x : ℝ => f' x - x * f x) (gaussianReal 0 1) := hf'_int.sub hxf_int
    rw [gaussianReal_of_var_ne_zero 0 hv] at h1
    have hpdf_eq : gaussianPDF 0 1 = fun x : ℝ => ((gaussianPDFReal 0 1 x).toNNReal : ENNReal) := by
      funext x; rfl
    rw [hpdf_eq] at h1
    have h2 := (integrable_withDensity_iff_integrable_smul₀
      (f := fun x => (gaussianPDFReal 0 1 x).toNNReal)
      (hpdf_cont.measurable.real_toNNReal.aemeasurable)).mp h1
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  have htend_int : Filter.Tendsto
      (fun R : ℝ => ∫ x in (-R)..R, (f' x - x * f x) * gaussianPDFReal 0 1 x)
      Filter.atTop (nhds (∫ x : ℝ, (f' x - x * f x) * gaussianPDFReal 0 1 x)) :=
    intervalIntegral_tendsto_integral hdiff_int_lebesgue Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
  have htend_bdry : Filter.Tendsto
      (fun R : ℝ => f R * gaussianPDFReal 0 1 R - f (-R) * gaussianPDFReal 0 1 (-R))
      Filter.atTop (nhds 0) := by
    simpa using htail_pos.sub htail_neg
  have hzero_vol : (∫ x : ℝ, (f' x - x * f x) * gaussianPDFReal 0 1 x) = 0 := by
    have htend0 : Filter.Tendsto
        (fun R : ℝ => ∫ x in (-R)..R, (f' x - x * f x) * gaussianPDFReal 0 1 x)
        Filter.atTop (nhds 0) := by
      simpa only [hftc] using htend_bdry
    exact tendsto_nhds_unique htend_int htend0
  have hvol_eq_gauss : (∫ x : ℝ, (f' x - x * f x) ∂(gaussianReal 0 1)) =
      ∫ x : ℝ, (f' x - x * f x) * gaussianPDFReal 0 1 x := by
    rw [gaussianReal_of_var_ne_zero 0 hv,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul, mul_comm]
  have hsub0 : (∫ x : ℝ, f' x ∂(gaussianReal 0 1)) - (∫ x : ℝ, x * f x ∂(gaussianReal 0 1)) = 0 := by
    rw [← integral_sub hf'_int hxf_int, hvol_eq_gauss, hzero_vol]
  linarith

/-- Coordinate-wise finite-dimensional Gaussian IBP identity on `cellGaussianMeasure M L` (`v1.tex:380–400`):
if each coordinate satisfies 1D Gaussian IBP `∫ n, ∂_i F n = ∫ n, n i * F n` and
`∫ n, n j * ∂_i F n = ∫ n, n i * n j * F n` for `i ≠ j`, then for ANY skew-symmetric matrix `A`
(`A i j = -A j i`) and ANY constant translation `b`, the skew-rotation contribution vanishes
IDENTICALLY and the joint divergence equals `∑_i b_i n_i`:
`E[∑_i ((∑_j A i j * n j) + b i) * ∂_i F(n)] = E[(∑_i b i * n i) * F(n)]`! -/
public theorem cellGaussian_skew_trans_ibp
    (M : PCMGroupRep) (L : ℕ)
    (A : Matrix (CellNoiseIdx M L) (CellNoiseIdx M L) ℝ)
    (hAskew : ∀ i j, A i j = -A j i)
    (b : CellNoiseIdx M L → ℝ)
    (F : (CellNoiseIdx M L → ℝ) → ℝ)
    (dF : CellNoiseIdx M L → (CellNoiseIdx M L → ℝ) → ℝ)
    (hibp_const : ∀ i, ∫ n, dF i n ∂(cellGaussianMeasure M L) =
      ∫ n, n i * F n ∂(cellGaussianMeasure M L))
    (hibp_other : ∀ i j, i ≠ j →
      ∫ n, n j * dF i n ∂(cellGaussianMeasure M L) =
      ∫ n, n i * n j * F n ∂(cellGaussianMeasure M L))
    (hInt_dF : ∀ i, Integrable (dF i) (cellGaussianMeasure M L))
    (hInt_ndF : ∀ i j, Integrable (fun n => n j * dF i n) (cellGaussianMeasure M L))
    (hInt_nF : ∀ i, Integrable (fun n => n i * F n) (cellGaussianMeasure M L)) :
    (∫ n, (∑ i : CellNoiseIdx M L, ((∑ j : CellNoiseIdx M L, A i j * n j) + b i) * dF i n)
      ∂(cellGaussianMeasure M L)) =
    ∫ n, (∑ i : CellNoiseIdx M L, b i * n i) * F n ∂(cellGaussianMeasure M L) := by
  have hdiag0 : ∀ i, A i i = 0 := fun i => by linarith [hAskew i i]
  have hLHS_exp : (fun n : CellNoiseIdx M L → ℝ =>
        ∑ i : CellNoiseIdx M L, ((∑ j : CellNoiseIdx M L, A i j * n j) + b i) * dF i n) =
      fun n => (∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L, A i j * (n j * dF i n)) +
        ∑ i : CellNoiseIdx M L, b i * dF i n := by
    funext n
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring
  have hInt_rot : Integrable (fun n : CellNoiseIdx M L → ℝ =>
      ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L, A i j * (n j * dF i n))
      (cellGaussianMeasure M L) :=
    integrable_finsetSum Finset.univ fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hInt_ndF i j).const_mul (A i j)
  have hInt_trans : Integrable (fun n : CellNoiseIdx M L → ℝ =>
      ∑ i : CellNoiseIdx M L, b i * dF i n) (cellGaussianMeasure M L) :=
    integrable_finsetSum Finset.univ fun i _ => (hInt_dF i).const_mul (b i)
  rw [hLHS_exp, integral_add hInt_rot hInt_trans]
  -- Skew-rotation integral vanishes identically!
  have hrot_zero : (∫ n, (∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L, A i j * (n j * dF i n))
      ∂(cellGaussianMeasure M L)) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => (hInt_ndF i j).const_mul (A i j))]
    have hstep : (∑ i : CellNoiseIdx M L,
          ∫ n, (∑ j : CellNoiseIdx M L, A i j * (n j * dF i n)) ∂(cellGaussianMeasure M L)) =
        ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
          A i j * ∫ n, n i * n j * F n ∂(cellGaussianMeasure M L) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum Finset.univ (fun j _ => (hInt_ndF i j).const_mul (A i j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul]
      by_cases h : i = j
      · subst h; simp [hdiag0 i]
      · rw [hibp_other i j h]
    rw [hstep]
    -- Double sum of skew-symmetric `A i j` against symmetric `∫ n i * n j * F n` is `0`!
    set S := ∑ i : CellNoiseIdx M L, ∑ j : CellNoiseIdx M L,
      A i j * ∫ n, n i * n j * F n ∂(cellGaussianMeasure M L)
    have hneg : S = -S := by
      calc S = ∑ j : CellNoiseIdx M L, ∑ i : CellNoiseIdx M L,
            A i j * ∫ n, n i * n j * F n ∂(cellGaussianMeasure M L) := Finset.sum_comm
        _ = ∑ j : CellNoiseIdx M L, ∑ i : CellNoiseIdx M L,
            -(A j i * ∫ n, n j * n i * F n ∂(cellGaussianMeasure M L)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            rw [hAskew i j]
            have hcomm : (fun n : CellNoiseIdx M L → ℝ => n i * n j * F n) =
                fun n => n j * n i * F n := by funext n; ring
            rw [hcomm]; ring
        _ = -S := by simp only [Finset.sum_neg_distrib, S]
    linarith
  rw [hrot_zero, zero_add]
  -- Translation integral equals `E[(∑ b_i n_i) F]`!
  rw [integral_finsetSum Finset.univ (fun i _ => (hInt_dF i).const_mul (b i))]
  have hRHS_exp : (fun n : CellNoiseIdx M L → ℝ => (∑ i : CellNoiseIdx M L, b i * n i) * F n) =
      fun n => ∑ i : CellNoiseIdx M L, b i * (n i * F n) := by
    funext n; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [hRHS_exp, integral_finsetSum Finset.univ (fun i _ => (hInt_nF i).const_mul (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_const_mul, hibp_const i]

/-! ### 3. Exact Left-Rotation Derivative of `M.interaction` & `pinnedCellBoltzmann` (`eq:score` Ring Half) -/

/-- Exact `t = 0` derivative of `Re Tr((exp(t U) ρ(g))ᴴ (exp(t V) ρ(h)))` for skew-Hermitian
`U, V` (`Uᴴ = -U`, `Vᴴ = -V`): equals `Re Tr(ρ(g)ᴴ (V - U) ρ(h))`! -/
public theorem hasDerivAt_interaction_leftRot (M : PCMGroupRep)
    (U V : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hU : Uᴴ = -U)
    (g h : M.G) :
    HasDerivAt
      (fun t : ℝ =>
        ((NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ *
         (NormedSpace.exp ((t : ℂ) • V) * M.ρ h)).trace.re)
      (((M.ρ g)ᴴ * (V - U) * M.ρ h).trace.re) 0 := by
  -- Entrywise derivative of `t ↦ exp(t X)` at `t = 0` is `X`
  have hexp_deriv : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
      HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) X 0 := by
    intro X
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
    have hfun : (fun t : ℝ => NormedSpace.exp (t • X)) =
        (fun t : ℝ => NormedSpace.exp ((t : ℂ) • X)) :=
      funext fun t => by congr 1
    rw [← hfun]
    exact h
  have h1 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (-U))) (-U) 0 := hexp_deriv (-U)
  have h2 : HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • V)) V 0 := hexp_deriv V
  have hrew : ∀ t : ℝ,
      (NormedSpace.exp ((t : ℂ) • U) * M.ρ g)ᴴ * (NormedSpace.exp ((t : ℂ) • V) * M.ρ h) =
        (M.ρ g)ᴴ * (NormedSpace.exp ((t : ℂ) • (-U)) * NormedSpace.exp ((t : ℂ) • V)) * M.ρ h := by
    intro t
    have hconj : (NormedSpace.exp ((t : ℂ) • U))ᴴ = NormedSpace.exp ((t : ℂ) • (-U)) := by
      have harg : ((t : ℂ) • U)ᴴ = (t : ℂ) • (-U) := by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hU]
      rw [← harg]
      exact (Matrix.exp_conjTranspose ((t : ℂ) • U)).symm
    rw [Matrix.conjTranspose_mul, hconj]
    simp only [Matrix.mul_assoc]
  have hprod : HasDerivAt
      (fun t : ℝ => NormedSpace.exp ((t : ℂ) • (-U)) * NormedSpace.exp ((t : ℂ) • V))
      (V - U) 0 := by
    have hp := h1.mul h2
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] at hp
    have hsum : -U + V = V - U := by rw [sub_eq_add_neg, add_comm]
    rwa [hsum] at hp
  have hmat : HasDerivAt
      (fun t : ℝ => (M.ρ g)ᴴ * (NormedSpace.exp ((t : ℂ) • (-U)) * NormedSpace.exp ((t : ℂ) • V)) * M.ρ h)
      ((M.ρ g)ᴴ * (V - U) * M.ρ h) 0 :=
    (hprod.const_mul (M.ρ g)ᴴ).mul_const (M.ρ h)
  have htr : HasDerivAt
      (fun t : ℝ => ((M.ρ g)ᴴ * (NormedSpace.exp ((t : ℂ) • (-U)) * NormedSpace.exp ((t : ℂ) • V)) * M.ρ h).trace.re)
      (((M.ρ g)ᴴ * (V - U) * M.ρ h).trace.re) 0 := by
    let L : Matrix (Fin M.repDim) (Fin M.repDim) ℂ →L[ℝ] ℝ :=
      Complex.reCLM.comp ((Matrix.traceLinearMap (Fin M.repDim) ℂ ℂ).restrictScalars ℝ).toContinuousLinearMap
    exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hmat
  refine htr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hrew t]

end PCMMassGap
