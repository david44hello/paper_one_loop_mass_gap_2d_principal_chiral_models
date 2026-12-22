-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteEqDerivAndCellBounds29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.ConcreteCellResiduals29
public import PCMMassGap.Proofs.ConcreteCellDerivBounds29
public import PCMMassGap.Proofs.ConcreteCellHigherDerivs29

/-!
# Section 2.1–2.2 Exact `r = 1` Subcell Hessian Derivative & Uniform `E_c(u)` Bound Across All Subcells

Proves directly in Lean (pure standard axioms):
1. **`pinnedCellFieldHessianBilin_eq_split`:** Exact algebraic identity
   `H_c(F, G) = E_c[K_c(F, G)] - E_c[X_c(F) X_c(G)] + E_c[X_c(F)] E_c[X_c(G)]`.
2. **`hasDerivAt_subcellBondSum_ringRot_gen`, `hasDerivAt_subcellCurrent_ringRot_gen`,
   `hasDerivAt_subcellCurrentProd_ringRot_gen`, `hasDerivAt_subcellFieldHessianBilin_ringRot_gen`:**
   Exact `r = 1` ring rotation derivatives under the unified boundary-match hypothesis `hmatch`
   (covering BOTH interior constant-subtracted subcells `w = u - U₀` AND outer boundary-vanishing
   subcells `w = u`).
3. **`staggeredCellC1Norm_endpointAvgBracket_le`:** Exact discrete `C¹` stability of the
   endpoint-averaged bracket `B_u F`: `N₁_c(B_u F) ≤ 4 * N₁_c(F) * (sup_c |u| + L⁻¹ N₁_c(d_S u))`.
4. **`abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1`:** Concrete `[Liu, Prop. 5.1]` (`p = 8`)
   `r = 1` cell Hessian derivative bound `|∂_u H_c(F, G)| ≤ C (β √d + L_8)³ N₁_c(F) N₁_c(G) (sup_c |u| + L⁻¹ N₁_c(d_S u))`.
5. **`subcell_u_osc_le_grad` & `subcell_u_bdry_le_grad`:** Exact discrete FTC bounds
   `‖u(R c + q) - u(R c)‖_HS ≤ 2 L⁻¹ N₁_c(d_S u)` on every subcell, and `‖u(R c + q)‖_HS ≤ 2 L⁻¹ N₁_c(d_S u)`
   on every boundary-touching subcell when `u = 0` on `cellBoundary (R * L)`.
6. **`subcellSqrtResidual_frob_le_of_liu_5_1`:** Uniform Frobenius norm bound on the square-root
   derivative residual `E_c(u) = ∂_u C_c - [A_c, C_c]` across ALL `L²` subcells `c : Fin L × Fin L`
   (both interior AND boundary-touching), giving the exact `L⁻¹ N₁_c(d_S u)` factor for `eq:res1`!
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory

/-! ### 1. Exact Algebraic Split of `pinnedCellFieldHessianBilin` & Matrix Norm Helpers -/

public lemma frobNormSq_nonneg_hd {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner; rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  simp only [Matrix.conjTranspose_apply, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (A k i).re, sq_nonneg (A k i).im]

public lemma sqrt_frobNormSq_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have hcomm : frobInner B A = frobInner A B := by
    unfold frobInner
    have h : (Bᴴ * A).trace = star (Aᴴ * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [h, Complex.star_def, Complex.conj_re]
  have hadd : frobNormSq (A + B) = frobNormSq A + 2 * frobInner A B + frobNormSq B := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, Complex.add_re]
    change (Aᴴ * A).trace.re + (Aᴴ * B).trace.re + ((Bᴴ * A).trace.re + (Bᴴ * B).trace.re) = _
    have hc : (Bᴴ * A).trace.re = (Aᴴ * B).trace.re := hcomm
    linarith
  have hcs := le_trans (le_abs_self (frobInner A B)) (abs_frobInner_le_sqrt_mul A B)
  have hle : frobNormSq (A + B) ≤ (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 := by
    rw [hadd, add_sq, Real.sq_sqrt (frobNormSq_nonneg_hd A), Real.sq_sqrt (frobNormSq_nonneg_hd B)]
    linarith
  have hs := Real.sqrt_le_sqrt hle
  rwa [Real.sqrt_sq (by positivity)] at hs

public lemma sqrt_frobNormSq_neg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (-A)) = Real.sqrt (frobNormSq A) := by
  congr 1; unfold frobNormSq frobInner
  rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

public lemma sqrt_frobNormSq_sub_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A - B)) ≤ Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  rw [sub_eq_add_neg]; simpa only [sqrt_frobNormSq_neg] using sqrt_frobNormSq_add_le A (-B)

public lemma sqrt_frobNormSq_smul {N : ℕ} (r : ℝ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq ((r : ℂ) • A)) = |r| * Real.sqrt (frobNormSq A) := by
  have h : frobNormSq ((r : ℂ) • A) = r ^ 2 * frobNormSq A := by
    unfold frobNormSq frobInner
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
      Matrix.trace_smul, Complex.star_def, Complex.conj_ofReal, smul_eq_mul, smul_eq_mul,
      Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

public lemma sqrt_frobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A * B)) ≤ Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  rw [← Real.sqrt_mul (frobNormSq_nonneg_hd A)]
  exact Real.sqrt_le_sqrt (frobNormSq_mul_le A B)

public lemma sqrt_frobNormSq_matAd_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (matAd A B)) ≤ 2 * Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
  unfold matAd
  have h1 := sqrt_frobNormSq_sub_le (A * B) (B * A)
  have h2 := sqrt_frobNormSq_mul_le A B
  have h3 := sqrt_frobNormSq_mul_le B A
  linarith

public lemma pinnedCellFieldHessianBilin_eq_split (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R)
    (F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellFieldHessianBilin M C₀ F₁ F₂ G₁ G₂ =
      pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂) -
      pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ F₁ F₂ ω * pinnedCellCurrentOfField M C₀ G₁ G₂ ω) +
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁ F₂) *
      pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ G₁ G₂) := by
  let μI := M.productHaar {x // x ∈ cellInterior R}
  set XF := pinnedCellCurrentOfField M C₀ F₁ F₂
  set XG := pinnedCellCurrentOfField M C₀ G₁ G₂
  set mF := pinnedCellExpect M C₀ XF
  set mG := pinnedCellExpect M C₀ XG
  have hB : Continuous (pinnedCellBoltzmann M C₀) := by
    refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
      (fun e => continuous_const (y := C₀.horizCoupling e))
      (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
    intro p; unfold PinnedCellData.extendConfig
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
    · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)
  have hCF := continuous_pinnedCellCurrentOfField_ext M C₀ F₁ F₂
  have hCG := continuous_pinnedCellCurrentOfField_ext M C₀ G₁ G₂
  have hI_W : Integrable (pinnedCellBoltzmann M C₀) μI :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_F : Integrable (fun η => pinnedCellBoltzmann M C₀ η * XF (C₀.extendConfig η)) μI :=
    (hB.mul hCF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_G : Integrable (fun η => pinnedCellBoltzmann M C₀ η * XG (C₀.extendConfig η)) μI :=
    (hB.mul hCG).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI_FG : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) * XG (C₀.extendConfig η))) μI :=
    (hB.mul (hCF.mul hCG)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZpos := pinnedCellZ_pos M C₀
  have hcov : pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG)) =
      pinnedCellExpect M C₀ (fun ω => XF ω * XG ω) - mF * mG := by
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η *
          ((XF (C₀.extendConfig η) - mF) * (XG (C₀.extendConfig η) - mG))) =
        fun η => ((pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) * XG (C₀.extendConfig η)) -
          mF * (pinnedCellBoltzmann M C₀ η * XG (C₀.extendConfig η))) -
          mG * (pinnedCellBoltzmann M C₀ η * XF (C₀.extendConfig η))) +
          (mF * mG) * pinnedCellBoltzmann M C₀ η := by funext η; ring
    have h1 : Integrable (fun η => pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) * XG (C₀.extendConfig η)) -
        mF * (pinnedCellBoltzmann M C₀ η * XG (C₀.extendConfig η))) μI := hI_FG.sub (hI_G.const_mul _)
    have h2 : Integrable (fun η => (pinnedCellBoltzmann M C₀ η * (XF (C₀.extendConfig η) * XG (C₀.extendConfig η)) -
        mF * (pinnedCellBoltzmann M C₀ η * XG (C₀.extendConfig η))) -
        mG * (pinnedCellBoltzmann M C₀ η * XF (C₀.extendConfig η))) μI := h1.sub (hI_F.const_mul _)
    unfold pinnedCellExpect
    change (pinnedCellZ M C₀)⁻¹ * ∫ η, _ ∂μI = _
    rw [hrew, integral_add h2 (hI_W.const_mul _), integral_sub h1 (hI_F.const_mul _),
      integral_sub hI_FG (hI_G.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
    have hmF' : ∫ η, pinnedCellBoltzmann M C₀ η * XF (C₀.extendConfig η) ∂μI = pinnedCellZ M C₀ * mF := by
      dsimp only [mF, pinnedCellExpect, μI]; field_simp [hZpos.ne']
    have hmG' : ∫ η, pinnedCellBoltzmann M C₀ η * XG (C₀.extendConfig η) ∂μI = pinnedCellZ M C₀ * mG := by
      dsimp only [mG, pinnedCellExpect, μI]; field_simp [hZpos.ne']
    have hZ0 : ∫ η, pinnedCellBoltzmann M C₀ η ∂μI = pinnedCellZ M C₀ := rfl
    rw [hmF', hmG', hZ0]
    dsimp only [μI]
    field_simp [hZpos.ne']
    ring
  unfold pinnedCellFieldHessianBilin
  change pinnedCellExpect M C₀ (pinnedCellFieldContactBilin M C₀ F₁ F₂ G₁ G₂) -
    pinnedCellExpect M C₀ (fun ω => (XF ω - mF) * (XG ω - mG)) = _
  rw [hcov]
  ring

/-! ### 2. Unified `hmatch` Rotation Derivatives of Bond Sums, Currents, Products & `H_c(F, G)` -/

open scoped Matrix.Norms.Operator in
private lemma continuous_exp_smul_entry_hd1 {N : ℕ} (X : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    Continuous (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := by
  have hdiff : Differentiable ℝ (fun t : ℝ => (NormedSpace.exp ((t : ℂ) • X)) i j) := fun t => by
    have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X t
    let ev : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun A => A i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hfun : (fun s : ℝ => (NormedSpace.exp (s • X)) i j) =
        (fun s : ℝ => (NormedSpace.exp ((s : ℂ) • X)) i j) := funext fun s => by congr 1
    exact hfun ▸ (ev.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd).differentiableAt
  exact hdiff.continuous

private lemma continuous_rot_edge_trace (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C₀ : PinnedCellData M β R) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (q₁ q₂ : LatticeSite) (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
       (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) := by
  have hext_ij : ∀ q (i j : Fin M.repDim),
      Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
        (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q)) * M.ρ (C₀.extendConfig p.2 q)) i j) := by
    intro q i j
    have hrho : Continuous (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) => M.ρ (C₀.extendConfig p.2 q)) := by
      refine M.ρ_continuous.comp ?_
      unfold PinnedCellData.extendConfig
      by_cases hq : q ∈ cellInterior R
      · simp only [hq, ↓reduceDIte]
        exact (continuous_apply (⟨q, hq⟩ : {q // q ∈ cellInterior R})).comp continuous_snd
      · simp only [hq, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues q)
    simp_rw [Matrix.mul_apply]
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_exp_smul_entry_hd1 (u (subcellShiftSite R c q)) i k).comp continuous_fst).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hrho))
  have hrew : (fun p : ℝ × ({q // q ∈ cellInterior R} → M.G) =>
      ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁))ᴴ * A *
       (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂))).trace.re) =
      fun p => ∑ i : Fin M.repDim, ∑ j : Fin M.repDim, ∑ k : Fin M.repDim,
        (star ((NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₁)) * M.ρ (C₀.extendConfig p.2 q₁)) k i) *
          A k j *
          (NormedSpace.exp ((p.1 : ℂ) • u (subcellShiftSite R c q₂)) * M.ρ (C₀.extendConfig p.2 q₂)) j i).re := by
    funext p
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hrew]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_finsetSum _ fun k _ => Complex.continuous_re.comp ?_
  exact ((continuous_star.comp (hext_ij q₁ k i)).mul continuous_const).mul (hext_ij q₂ j i)

/-- Rotated horizontal/vertical bond-sum matrix derivative under `u`:
`M_H' p = M_H p * u(R c + p + e₁) - u(R c + p) * M_H p`,
`M_V' p = M_V p * u(R c + p + e₂) - u(R c + p) * M_V p`. -/
def subcellBondSumRotDeriv {N L : ℕ} (R : ℕ) (c : Fin L × Fin L)
    (u M_H M_V : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    (LatticeSite → Matrix (Fin N) (Fin N) ℂ) × (LatticeSite → Matrix (Fin N) (Fin N) ℂ) :=
  (fun p => M_H p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * M_H p,
   fun p => M_V p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * M_V p)

/-- Exact `hmatch` rotation derivative of `E_c[pinnedCellBondSum M C₀ M_H M_V]` (`v1.tex:480`). -/
public theorem hasDerivAt_subcellBondSum_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G)
    (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    let C₀ := restrictSubcell C ω_ring c
    let M' := subcellBondSumRotDeriv R c u M_H M_V
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
        (pinnedCellBondSum M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) M_H M_V))
      (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M'.1 M'.2) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
            pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) -
          pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V) *
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)))
      0 := by
  intro C₀ M' dSu₁c dSu₂c
  change HasDerivAt
    (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
      (pinnedCellBondSum M C₀ M_H M_V)) _ 0
  let yRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    ((R : ℝ) ^ 2)⁻¹ * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * M_H p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * M_V p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let yRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η
    ((R : ℝ) ^ 2)⁻¹ * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * M'.1 p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * M'.2 p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  refine hasDerivAt_subcellExpect_ringRot_gen M hR hL C c u hu hmatch ω_ring
    (pinnedCellBondSum M C₀ M_H M_V) (pinnedCellBondSum M C₀ M'.1 M'.2) yRot yRot' ?_ ?_ ?_ ?_ ?_ ?_
  · intro t η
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
    unfold pinnedCellBondSum; dsimp only [yRot, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  · intro η; dsimp only [yRot, pinnedCellBondSum]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl
  · intro η; dsimp only [yRot', pinnedCellBondSum]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl
  · intro η t
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (M_H p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (M_V p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul ((R : ℝ) ^ 2)⁻¹
  · refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1 + 1, p.2) (M_H p)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1, p.2 + 1) (M_V p)
  · refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1 + 1, p.2) (M'.1 p)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1, p.2 + 1) (M'.2 p)

/-- Helper: algebraic identity for `xRot' 0` of a subcell current `X_c(F)`. -/
private lemma current_rotDeriv_at_zero (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C₀ : PinnedCellData M β R) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (ω : LatticeConfig M.G) :
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q);
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((M.ρ (ω p))ᴴ * (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
         M.ρ (ω (p.1 + 1, p.2))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((M.ρ (ω p))ᴴ * (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
         M.ρ (ω (p.1, p.2 + 1))).trace.re)) =
    pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω := by
  intro F₁c F₂c dSu₁c dSu₂c BuF₁c BuF₂c
  have hR_ne : (R : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : R ≠ 0)).ne'
  have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : L ≠ 0)).ne'
  have hshH : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hshV : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have htrS : ∀ (r : ℝ) (U V A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (U * ((r : ℂ) • A) * V).trace.re = r * (U * A * V).trace.re := fun r U V A => by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  dsimp only [pinnedCellCurrentOfField, pinnedCellFieldContactBilin, BuF₁c, BuF₂c,
    endpointAvgBracketField, dSu₁c, dSu₂c, discreteGradField]
  have hsplitH : (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
      ((M.ρ (ω p))ᴴ * (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
       M.ρ (ω (p.1 + 1, p.2))).trace.re) =
    (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
      ((M.ρ (ω p))ᴴ * matAd (F₁c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2))) *
       M.ρ (ω (p.1 + 1, p.2))).trace.re) +
    ((1 / 2 : ℝ) / ((R : ℝ) * (L : ℝ))) * ∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
      ((M.ρ (ω p))ᴴ *
       (((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) -
          u (subcellShiftSite R c p))) * F₁c p +
        F₁c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) -
          u (subcellShiftSite R c p)))) *
       M.ρ (ω (p.1 + 1, p.2))).trace.re := by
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
      ((M.ρ (ω p))ᴴ * (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
       M.ρ (ω (p.1, p.2 + 1))).trace.re) =
    (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
      ((M.ρ (ω p))ᴴ * matAd (F₂c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1))) *
       M.ρ (ω (p.1, p.2 + 1))).trace.re) +
    ((1 / 2 : ℝ) / ((R : ℝ) * (L : ℝ))) * ∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
      ((M.ρ (ω p))ᴴ *
       (((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) -
          u (subcellShiftSite R c p))) * F₂c p +
        F₂c p * ((((R * L : ℕ) : ℝ) : ℂ) • (u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) -
          u (subcellShiftSite R c p)))) *
       M.ρ (ω (p.1, p.2 + 1))).trace.re := by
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

/-- Exact `hmatch` rotation derivative of `E_c[X_c(F)]` (generalizing `hbdry` to `hmatch`, so it
works on BOTH interior constant-subtracted subcells AND boundary subcells!). -/
public theorem hasDerivAt_subcellCurrent_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let C₀ := restrictSubcell C ω_ring c
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
        (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c))
      (pinnedCellExpect M C₀ (fun ω =>
          pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
          (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) -
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ F₁c F₂c) *
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)))
      0 := by
  intro C₀ F₁c F₂c dSu₁c dSu₂c BuF₁c BuF₂c
  change HasDerivAt
    (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
      (pinnedCellCurrentOfField M C₀ F₁c F₂c)) _ 0
  let yRot : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * F₁c p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * F₂c p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let yRot' : ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p) *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ *
         (F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p) *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  refine hasDerivAt_subcellExpect_ringRot_gen M hR hL C c u hu hmatch ω_ring
    (pinnedCellCurrentOfField M C₀ F₁c F₂c)
    (fun ω => pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω)
    yRot yRot' ?_ ?_ ?_ ?_ ?_ ?_
  · intro t η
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
    unfold pinnedCellCurrentOfField; dsimp only [yRot, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  · intro η; dsimp only [yRot, pinnedCellCurrentOfField]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl
  · intro η; dsimp only [yRot']
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    exact current_rotDeriv_at_zero M hR hL C₀ c u F₁ F₂ (C₀.extendConfig η)
  · intro η t
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (F₁c p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (F₂c p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul (-(1 / (R : ℝ)))
  · refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1 + 1, p.2) (F₁c p)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1, p.2 + 1) (F₂c p)
  · refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1 + 1, p.2) _
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1, p.2 + 1) _

/-- Exact `hmatch` rotation derivative of `E_c[X_c(F) * X_c(G)]` (`v1.tex:480`). -/
public theorem hasDerivAt_subcellCurrentProd_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let C₀ := restrictSubcell C ω_ring c
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let G₁c := fun q => G₁ (subcellShiftSite R c q)
    let G₂c := fun q => G₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    let BuG₁c := fun q => (endpointAvgBracketField u G₁ G₂).1 (subcellShiftSite R c q)
    let BuG₂c := fun q => (endpointAvgBracketField u G₁ G₂).2 (subcellShiftSite R c q)
    HasDerivAt
      (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c ω *
        pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) G₁c G₂c ω))
      (pinnedCellExpect M C₀ (fun ω =>
          (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω) *
            pinnedCellCurrentOfField M C₀ G₁c G₂c ω +
          pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
            (pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c ω +
            (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c G₁c G₂c ω)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω =>
            (pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
              pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c ω) -
          pinnedCellExpect M C₀ (fun ω =>
            pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω) *
          pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c)))
      0 := by
  intro C₀ F₁c F₂c G₁c G₂c dSu₁c dSu₂c BuF₁c BuF₂c BuG₁c BuG₂c
  change HasDerivAt
    (fun t : ℝ => pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
      pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω)) _ 0
  let mkRot : (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      (LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) →
      ℝ → ({q // q ∈ cellInterior R} → M.G) → ℝ := fun H₁ H₂ t η =>
    let ω := C₀.extendConfig η;
    -((1 : ℝ) / (R : ℝ)) * (
      (∑ p ∈ cellHorizEdges R, horizEdgeWeight R p * C₀.horizCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * H₁ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1 + 1, p.2))) *
          M.ρ (ω (p.1 + 1, p.2)))).trace.re) +
      (∑ p ∈ cellVertEdges R, vertEdgeWeight R p * C₀.vertCoupling p *
        ((NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c p)) * M.ρ (ω p))ᴴ * H₂ p *
         (NormedSpace.exp ((t : ℂ) • u (subcellShiftSite R c (p.1, p.2 + 1))) *
          M.ρ (ω (p.1, p.2 + 1)))).trace.re))
  let fRot := mkRot F₁c F₂c
  let gRot := mkRot G₁c G₂c
  let fRot' := mkRot
    (fun p => F₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * F₁c p)
    (fun p => F₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * F₂c p)
  let gRot' := mkRot
    (fun p => G₁c p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * G₁c p)
    (fun p => G₂c p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * G₂c p)
  have hmk_eq : ∀ H₁ H₂ t η,
      pinnedCellCurrentOfField M C₀ H₁ H₂
        ((restrictSubcell C (ringRotFlow M u hu t ω_ring) c).extendConfig (subcellRotFlow M c u hu t η)) =
      mkRot H₁ H₂ t η := fun H₁ H₂ t η => by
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
    unfold pinnedCellCurrentOfField; dsimp only [mkRot, C₀]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hH_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1 + 1, p.2) (hH_sites p hp).2]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η p (hV_sites p hp).1,
          rho_restrictSubcell_rot_of_match M C c u hu hmatch t ω_ring η (p.1, p.2 + 1) (hV_sites p hp).2]
  have hmk_cont : ∀ H₁ H₂, Continuous (Function.uncurry (mkRot H₁ H₂)) := fun H₁ H₂ => by
    refine Continuous.mul continuous_const (Continuous.add ?_ ?_)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1 + 1, p.2) (H₁ p)
    · refine continuous_finsetSum _ fun p _ => Continuous.mul continuous_const ?_
      exact continuous_rot_edge_trace M C₀ c u p (p.1, p.2 + 1) (H₂ p)
  have hmk_deriv : ∀ H₁ H₂ η t, HasDerivAt (fun s => mkRot H₁ H₂ s η)
      (mkRot
        (fun p => H₁ p * u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p) * H₁ p)
        (fun p => H₂ p * u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p) * H₂ p)
        t η) t := fun H₁ H₂ η t => by
    have hH := HasDerivAt.fun_sum (u := cellHorizEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (H₁ p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1 + 1, p.2)) t).const_mul
        (horizEdgeWeight R p * C₀.horizCoupling p)
    have hV := HasDerivAt.fun_sum (u := cellVertEdges R) fun p _ =>
      (hasDerivAt_edgeTest_leftRot_at M (H₂ p)
        (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
        (hu (subcellShiftSite R c p)).1 (C₀.extendConfig η p) (C₀.extendConfig η (p.1, p.2 + 1)) t).const_mul
        (vertEdgeWeight R p * C₀.vertCoupling p)
    exact (hH.add hV).const_mul (-(1 / (R : ℝ)))
  refine hasDerivAt_subcellExpect_ringRot_gen M hR hL C c u hu hmatch ω_ring
    (fun ω => pinnedCellCurrentOfField M C₀ F₁c F₂c ω * pinnedCellCurrentOfField M C₀ G₁c G₂c ω)
    (fun ω => (pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω) *
        pinnedCellCurrentOfField M C₀ G₁c G₂c ω +
      pinnedCellCurrentOfField M C₀ F₁c F₂c ω *
        (pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c ω +
        (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c G₁c G₂c ω))
    (fun t η => fRot t η * gRot t η)
    (fun t η => fRot' t η * gRot t η + fRot t η * gRot' t η) ?_ ?_ ?_ ?_ ?_ ?_
  · intro t η; dsimp only [fRot, gRot]; rw [hmk_eq F₁c F₂c t η, hmk_eq G₁c G₂c t η]
  · intro η; dsimp only [fRot, gRot, mkRot, pinnedCellCurrentOfField]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]; rfl
  · intro η; dsimp only [fRot, gRot, fRot', gRot', mkRot]
    simp only [Complex.ofReal_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    rw [current_rotDeriv_at_zero M hR hL C₀ c u F₁ F₂ (C₀.extendConfig η),
        current_rotDeriv_at_zero M hR hL C₀ c u G₁ G₂ (C₀.extendConfig η)]
    rfl
  · intro η t; exact (hmk_deriv F₁c F₂c η t).mul (hmk_deriv G₁c G₂c η t)
  · exact (hmk_cont F₁c F₂c).mul (hmk_cont G₁c G₂c)
  · exact ((hmk_cont _ _).mul (hmk_cont G₁c G₂c)).add ((hmk_cont F₁c F₂c).mul (hmk_cont _ _))

/-- Exact `r = 1` ring rotation derivative of `pinnedCellFieldHessianBilin` under `hmatch`! -/
public theorem hasDerivAt_subcellFieldHessianBilin_ringRot_gen (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
    (u F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
      u (subcellShiftSite R c q) = 0)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) :
    let C₀ := restrictSubcell C ω_ring c
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let G₁c := fun q => G₁ (subcellShiftSite R c q)
    let G₂c := fun q => G₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    let BuG₁c := fun q => (endpointAvgBracketField u G₁ G₂).1 (subcellShiftSite R c q)
    let BuG₂c := fun q => (endpointAvgBracketField u G₁ G₂).2 (subcellShiftSite R c q)
    let KH := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₁c p * G₁c p + G₁c p * F₁c p)
    let KV := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₂c p * G₂c p + G₂c p * F₂c p)
    let K' := subcellBondSumRotDeriv R c u KH KV
    let XF := pinnedCellCurrentOfField M C₀ F₁c F₂c
    let XG := pinnedCellCurrentOfField M C₀ G₁c G₂c
    let XU := pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c
    let dXF := fun ω => pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c ω
    let dXG := fun ω => pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c ω +
      (L : ℝ)⁻¹ * pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c G₁c G₂c ω
    HasDerivAt
      (fun t : ℝ => pinnedCellFieldHessianBilin M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
        F₁c F₂c G₁c G₂c)
      ((pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ K'.1 K'.2) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω) -
          pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU)) -
       (pinnedCellExpect M C₀ (fun ω => dXF ω * XG ω + XF ω * dXG ω) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => (XF ω * XG ω) * XU ω) -
          pinnedCellExpect M C₀ (fun ω => XF ω * XG ω) * pinnedCellExpect M C₀ XU)) +
       ((pinnedCellExpect M C₀ dXF - (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XF ω * XU ω) -
          pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU)) * pinnedCellExpect M C₀ XG +
        pinnedCellExpect M C₀ XF * (pinnedCellExpect M C₀ dXG -
          (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XG ω * XU ω) -
            pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU))))
      0 := by
  intro C₀ F₁c F₂c G₁c G₂c dSu₁c dSu₂c BuF₁c BuF₂c BuG₁c BuG₂c KH KV K' XF XG XU dXF dXG
  have hfun : (fun t : ℝ => pinnedCellFieldHessianBilin M
        (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c G₁c G₂c) =
      fun t =>
        pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
          (pinnedCellBondSum M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) KH KV) -
        pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) (fun ω =>
          pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c ω *
          pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) G₁c G₂c ω) +
        pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
          (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c) *
        pinnedCellExpect M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c)
          (pinnedCellCurrentOfField M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) G₁c G₂c) := by
    funext t
    rw [pinnedCellFieldHessianBilin_eq_split]
    congr 2; congr 1; funext ω
    exact pinnedCellFieldContactBilin_eq_bondSum M _ F₁c F₂c G₁c G₂c ω
  rw [hfun]
  have hd1 := hasDerivAt_subcellBondSum_ringRot_gen M hR hL C c u hu hmatch ω_ring KH KV
  have hd2 := hasDerivAt_subcellCurrentProd_ringRot_gen M hR hL C c u F₁ F₂ G₁ G₂ hu hmatch ω_ring
  have hdF := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c u F₁ F₂ hu hmatch ω_ring
  have hdG := hasDerivAt_subcellCurrent_ringRot_gen M hR hL C c u G₁ G₂ hu hmatch ω_ring
  have hd3 := hdF.mul hdG
  simp only [ringRotFlow_zero] at hd3
  exact (hd1.sub hd2).add hd3

/-! ### 3. Discrete `C¹` Norm Bound on `B_u F` & `[Liu, Prop. 5.1]` `r = 1` Derivative Bound -/

/-- Subcell sup norm of a site-valued potential `u` on subcell `c`: `sup_{q ∈ cellSites R} ‖u(R c + q)‖_HS`. -/
noncomputable def subcellSiteSup {N : ℕ} (R L : ℕ) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  finsetSupNonneg (cellSites R) (fun q => Real.sqrt (frobNormSq (u (subcellShiftSite R c q))))

public lemma subcellSiteSup_nonneg {N : ℕ} (R L : ℕ) (c : Fin L × Fin L)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ subcellSiteSup R L c u :=
  finsetSupNonneg_nonneg _ _

public lemma le_subcellSiteSup {N : ℕ} {R L : ℕ} {c : Fin L × Fin L}
    {u : LatticeSite → Matrix (Fin N) (Fin N) ℂ} {q : LatticeSite} (hq : q ∈ cellSites R) :
    Real.sqrt (frobNormSq (u (subcellShiftSite R c q))) ≤ subcellSiteSup R L c u := by
  unfold subcellSiteSup
  exact le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (u (subcellShiftSite R c q)))) hq

private lemma finsetSupNonneg_le_of_forall {α : Type*} {s : Finset α} {f : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ a ∈ s, f a ≤ B) :
    finsetSupNonneg s f ≤ B := by
  unfold finsetSupNonneg
  split_ifs with h
  · exact max_le hB (Finset.sup'_le h f hf)
  · exact hB

/-- Exact discrete `C¹` stability of the endpoint-averaged bracket `B_u F` on subcell `c`:
`staggeredCellC1Norm R (B_u F)_c ≤ 4 * staggeredCellC1Norm R F_c * (subcellSiteSup R L c u + L⁻¹ * staggeredCellC1Norm R dSu_c)`! -/
public theorem staggeredCellC1Norm_endpointAvgBracket_le {N : ℕ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (c : Fin L × Fin L)
    (u F₁ F₂ : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    let F₁c := fun q => F₁ (subcellShiftSite R c q)
    let F₂c := fun q => F₂ (subcellShiftSite R c q)
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    let BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
    let BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
    staggeredCellC1Norm R BuF₁c BuF₂c ≤
      4 * staggeredCellC1Norm R F₁c F₂c *
        (subcellSiteSup R L c u + (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c) := by
  intro F₁c F₂c dSu₁c dSu₂c BuF₁c BuF₂c
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  set U := subcellSiteSup R L c u
  set G := (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c u
  have hG_nn : 0 ≤ G := mul_nonneg (inv_nonneg.mpr hL_pos.le) (staggeredCellC1Norm_nonneg R dSu₁c dSu₂c)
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
  have hshH : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hshV : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  -- Helper: bound `R * ‖u(R c + q') - u(R c + q)‖_HS ≤ G` for horizontal or vertical edge
  have hstepH : ∀ p ∈ cellHorizEdges R,
      (R : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) ≤ G := by
    intro p hp
    have h1 : Real.sqrt (frobNormSq (dSu₁c p)) ≤ staggeredCellC1Norm R dSu₁c dSu₂c := by
      unfold staggeredCellC1Norm
      have hle := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (dSu₁c q))) hp
      have h2 := finsetSupNonneg_nonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (dSu₂c q)))
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1 + 1, q.2) - dSu₁c q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1, q.2 + 1) - dSu₁c q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1 + 1, q.2) - dSu₂c q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1, q.2 + 1) - dSu₂c q)))
      nlinarith
    have heq : Real.sqrt (frobNormSq (dSu₁c p)) =
        (R : ℝ) * (L : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) := by
      dsimp only [dSu₁c, discreteGradField]
      rw [← hshH p, sqrt_frobNormSq_smul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    rw [heq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
    have hsimp : (L : ℝ)⁻¹ * ((R : ℝ) * (L : ℝ) *
        Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)))) =
        (R : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) := by
      field_simp [hL_pos.ne']
    linarith
  have hstepV : ∀ p ∈ cellVertEdges R,
      (R : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) ≤ G := by
    intro p hp
    have h1 : Real.sqrt (frobNormSq (dSu₂c p)) ≤ staggeredCellC1Norm R dSu₁c dSu₂c := by
      unfold staggeredCellC1Norm
      have hle := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (dSu₂c q))) hp
      have h2 := finsetSupNonneg_nonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (dSu₁c q)))
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1 + 1, q.2) - dSu₁c q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1, q.2 + 1) - dSu₁c q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1 + 1, q.2) - dSu₂c q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1, q.2 + 1) - dSu₂c q)))
      nlinarith
    have heq : Real.sqrt (frobNormSq (dSu₂c p)) =
        (R : ℝ) * (L : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) := by
      dsimp only [dSu₂c, discreteGradField]
      rw [← hshV p, sqrt_frobNormSq_smul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    rw [heq] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
    have hsimp : (L : ℝ)⁻¹ * ((R : ℝ) * (L : ℝ) *
        Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)))) =
        (R : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) := by
      field_simp [hL_pos.ne']
    linarith
  set sH := finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (F₁c p)))
  set sV := finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (F₂c p)))
  set dH1 := finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
    (fun p => Real.sqrt (frobNormSq (F₁c (p.1 + 1, p.2) - F₁c p)))
  set dH2 := finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
    (fun p => Real.sqrt (frobNormSq (F₁c (p.1, p.2 + 1) - F₁c p)))
  set dV1 := finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
    (fun p => Real.sqrt (frobNormSq (F₂c (p.1 + 1, p.2) - F₂c p)))
  set dV2 := finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
    (fun p => Real.sqrt (frobNormSq (F₂c (p.1, p.2 + 1) - F₂c p)))
  have hsH_nn : 0 ≤ sH := finsetSupNonneg_nonneg _ _
  have hsV_nn : 0 ≤ sV := finsetSupNonneg_nonneg _ _
  have hdH1_nn : 0 ≤ dH1 := finsetSupNonneg_nonneg _ _
  have hdH2_nn : 0 ≤ dH2 := finsetSupNonneg_nonneg _ _
  have hdV1_nn : 0 ≤ dV1 := finsetSupNonneg_nonneg _ _
  have hdV2_nn : 0 ≤ dV2 := finsetSupNonneg_nonneg _ _
  -- 1. Sup bounds on `BuF₁c` and `BuF₂c`
  have havgH : ∀ p ∈ cellHorizEdges R,
      Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))) ≤ U := fun p hp => by
    rw [← hshH p, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := sqrt_frobNormSq_add_le (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1 + 1, p.2)))
    have h2 := le_subcellSiteSup (L := L) (c := c) (u := u) (hH_sites p hp).1
    have h3 := le_subcellSiteSup (L := L) (c := c) (u := u) (hH_sites p hp).2
    linarith
  have havgV : ∀ p ∈ cellVertEdges R,
      Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))) ≤ U := fun p hp => by
    rw [← hshV p, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := sqrt_frobNormSq_add_le (u (subcellShiftSite R c p)) (u (subcellShiftSite R c (p.1, p.2 + 1)))
    have h2 := le_subcellSiteSup (L := L) (c := c) (u := u) (hV_sites p hp).1
    have h3 := le_subcellSiteSup (L := L) (c := c) (u := u) (hV_sites p hp).2
    linarith
  have hsup1 : finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (BuF₁c p))) ≤ 2 * sH * U :=
    finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
      dsimp only [BuF₁c, endpointAvgBracketField]
      have h1 := sqrt_frobNormSq_matAd_le (F₁c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))
      have h2 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁c q))) hp
      have h3 := havgH p hp
      nlinarith [Real.sqrt_nonneg (frobNormSq (F₁c p))]
  have hsup2 : finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (BuF₂c p))) ≤ 2 * sV * U :=
    finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
      dsimp only [BuF₂c, endpointAvgBracketField]
      have h1 := sqrt_frobNormSq_matAd_le (F₂c p) (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
        u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))
      have h2 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂c q))) hp
      have h3 := havgV p hp
      nlinarith [Real.sqrt_nonneg (frobNormSq (F₂c p))]
  -- Helper: bilinear difference `[A', B'] - [A, B] = [A' - A, B'] + [A, B' - B]`
  have hmatAd_diff : ∀ (A A' B B' : Matrix (Fin N) (Fin N) ℂ),
      Real.sqrt (frobNormSq (matAd A' B' - matAd A B)) ≤
        2 * Real.sqrt (frobNormSq (A' - A)) * Real.sqrt (frobNormSq B') +
        2 * Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq (B' - B)) := fun A A' B B' => by
    have heq : matAd A' B' - matAd A B = matAd (A' - A) B' + matAd A (B' - B) := by
      unfold matAd; noncomm_ring
    rw [heq]
    exact le_trans (sqrt_frobNormSq_add_le _ _)
      (add_le_add (sqrt_frobNormSq_matAd_le _ _) (sqrt_frobNormSq_matAd_le _ _))
  -- 2. Four neighbor-difference bounds (scaled by `R`)
  have hR_dH1 : (R : ℝ) * finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1 + 1, p.2) - BuF₁c p))) ≤
      2 * ((R : ℝ) * dH1) * U + 2 * sH * G := by
    have hle : finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1 + 1, p.2) - BuF₁c p))) ≤
        2 * dH1 * U + 2 * sH * (G / (R : ℝ)) :=
      finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpH, hp'H⟩
        simp only [add_zero] at hp'H
        dsimp only [BuF₁c, endpointAvgBracketField]
        have hd := hmatAd_diff (F₁c p) (F₁c (p.1 + 1, p.2))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
            u ((subcellShiftSite R c (p.1 + 1, p.2)).1 + 1, (subcellShiftSite R c (p.1 + 1, p.2)).2)))
        have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁c (q.1 + 1, q.2) - F₁c q))) hp
        have h2 := havgH (p.1 + 1, p.2) hp'H
        have h3 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁c q))) hpH
        have hdiff_u : Real.sqrt (frobNormSq (
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
              u ((subcellShiftSite R c (p.1 + 1, p.2)).1 + 1, (subcellShiftSite R c (p.1 + 1, p.2)).2)) -
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
              u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))) ≤ G / (R : ℝ) := by
          rw [← hshH p, ← hshH (p.1 + 1, p.2), ← smul_sub]
          have hrew : (u (subcellShiftSite R c (p.1 + 1, p.2)) + u (subcellShiftSite R c (p.1 + 1 + 1, p.2))) -
              (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1 + 1, p.2))) =
              (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) +
              (u (subcellShiftSite R c (p.1 + 1 + 1, p.2)) - u (subcellShiftSite R c (p.1 + 1, p.2))) := by abel
          rw [hrew, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hs1 := hstepH p hpH
          have hs2 := hstepH (p.1 + 1, p.2) hp'H
          have htri := sqrt_frobNormSq_add_le
            (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))
            (u (subcellShiftSite R c (p.1 + 1 + 1, p.2)) - u (subcellShiftSite R c (p.1 + 1, p.2)))
          have hRtri := mul_le_mul_of_nonneg_left htri hR_pos.le
          rw [le_div_iff₀ hR_pos]
          linarith
        have hm1 : 2 * Real.sqrt (frobNormSq (F₁c (p.1 + 1, p.2) - F₁c p)) *
            Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
              u ((subcellShiftSite R c (p.1 + 1, p.2)).1 + 1, (subcellShiftSite R c (p.1 + 1, p.2)).2)))) ≤
            2 * dH1 * U := by
          have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) hdH1_nn; linarith
        have hm2 : 2 * Real.sqrt (frobNormSq (F₁c p)) *
            Real.sqrt (frobNormSq (
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
                u ((subcellShiftSite R c (p.1 + 1, p.2)).1 + 1, (subcellShiftSite R c (p.1 + 1, p.2)).2)) -
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
                u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))) ≤
            2 * sH * (G / (R : ℝ)) := by
          have := mul_le_mul h3 hdiff_u (Real.sqrt_nonneg _) hsH_nn; linarith
        linarith
    have hmul := mul_le_mul_of_nonneg_left hle hR_pos.le
    have hsimp : (R : ℝ) * (2 * dH1 * U + 2 * sH * (G / (R : ℝ))) = 2 * ((R : ℝ) * dH1) * U + 2 * sH * G := by
      field_simp [hR_pos.ne']
    linarith
  have hR_dH2 : (R : ℝ) * finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1, p.2 + 1) - BuF₁c p))) ≤
      2 * ((R : ℝ) * dH2) * U + 2 * sH * G := by
    have hle : finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1, p.2 + 1) - BuF₁c p))) ≤
        2 * dH2 * U + 2 * sH * (G / (R : ℝ)) :=
      finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpH, hp'H⟩
        simp only [add_zero] at hp'H
        dsimp only [BuF₁c, endpointAvgBracketField]
        have hd := hmatAd_diff (F₁c p) (F₁c (p.1, p.2 + 1))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
            u ((subcellShiftSite R c (p.1, p.2 + 1)).1 + 1, (subcellShiftSite R c (p.1, p.2 + 1)).2)))
        have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁c (q.1, q.2 + 1) - F₁c q))) hp
        have h2 := havgH (p.1, p.2 + 1) hp'H
        have h3 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₁c q))) hpH
        have hpV1 : p ∈ cellVertEdges R := by
          unfold cellHorizEdges at hpH hp'H; unfold cellVertEdges
          rcases Finset.mem_product.mp hpH with ⟨h1', h2'⟩
          rcases Finset.mem_product.mp hp'H with ⟨_, h4'⟩
          rcases Finset.mem_Ico.mp h1' with ⟨a1, b1⟩
          rcases Finset.mem_Icc.mp h2' with ⟨a2, _⟩
          rcases Finset.mem_Icc.mp h4' with ⟨_, b4⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨a1, by omega⟩, Finset.mem_Ico.mpr ⟨a2, by omega⟩⟩
        have hpV2 : (p.1 + 1, p.2) ∈ cellVertEdges R := by
          unfold cellHorizEdges at hpH hp'H; unfold cellVertEdges
          rcases Finset.mem_product.mp hpH with ⟨h1', h2'⟩
          rcases Finset.mem_product.mp hp'H with ⟨_, h4'⟩
          rcases Finset.mem_Ico.mp h1' with ⟨a1, b1⟩
          rcases Finset.mem_Icc.mp h2' with ⟨a2, _⟩
          rcases Finset.mem_Icc.mp h4' with ⟨_, b4⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨a2, by omega⟩⟩
        have hdiff_u : Real.sqrt (frobNormSq (
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
              u ((subcellShiftSite R c (p.1, p.2 + 1)).1 + 1, (subcellShiftSite R c (p.1, p.2 + 1)).2)) -
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
              u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))) ≤ G / (R : ℝ) := by
          rw [← hshH p, ← hshH (p.1, p.2 + 1), ← smul_sub]
          have hrew : (u (subcellShiftSite R c (p.1, p.2 + 1)) + u (subcellShiftSite R c (p.1 + 1, p.2 + 1))) -
              (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1 + 1, p.2))) =
              (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) +
              (u (subcellShiftSite R c (p.1 + 1, p.2 + 1)) - u (subcellShiftSite R c (p.1 + 1, p.2))) := by abel
          rw [hrew, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hs1 := hstepV p hpV1
          have hs2 := hstepV (p.1 + 1, p.2) hpV2
          have htri := sqrt_frobNormSq_add_le
            (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))
            (u (subcellShiftSite R c (p.1 + 1, p.2 + 1)) - u (subcellShiftSite R c (p.1 + 1, p.2)))
          have hRtri := mul_le_mul_of_nonneg_left htri hR_pos.le
          rw [le_div_iff₀ hR_pos]
          linarith
        have hm1 : 2 * Real.sqrt (frobNormSq (F₁c (p.1, p.2 + 1) - F₁c p)) *
            Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
              u ((subcellShiftSite R c (p.1, p.2 + 1)).1 + 1, (subcellShiftSite R c (p.1, p.2 + 1)).2)))) ≤
            2 * dH2 * U := by
          have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) hdH2_nn; linarith
        have hm2 : 2 * Real.sqrt (frobNormSq (F₁c p)) *
            Real.sqrt (frobNormSq (
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
                u ((subcellShiftSite R c (p.1, p.2 + 1)).1 + 1, (subcellShiftSite R c (p.1, p.2 + 1)).2)) -
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
                u ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2)))) ≤
            2 * sH * (G / (R : ℝ)) := by
          have := mul_le_mul h3 hdiff_u (Real.sqrt_nonneg _) hsH_nn; linarith
        linarith
    have hmul := mul_le_mul_of_nonneg_left hle hR_pos.le
    have hsimp : (R : ℝ) * (2 * dH2 * U + 2 * sH * (G / (R : ℝ))) = 2 * ((R : ℝ) * dH2) * U + 2 * sH * G := by
      field_simp [hR_pos.ne']
    linarith
  have hR_dV1 : (R : ℝ) * finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1 + 1, p.2) - BuF₂c p))) ≤
      2 * ((R : ℝ) * dV1) * U + 2 * sV * G := by
    have hle : finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1 + 1, p.2) - BuF₂c p))) ≤
        2 * dV1 * U + 2 * sV * (G / (R : ℝ)) :=
      finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpV, hp'V⟩
        simp only [add_zero] at hp'V
        dsimp only [BuF₂c, endpointAvgBracketField]
        have hd := hmatAd_diff (F₂c p) (F₂c (p.1 + 1, p.2))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
            u ((subcellShiftSite R c (p.1 + 1, p.2)).1, (subcellShiftSite R c (p.1 + 1, p.2)).2 + 1)))
        have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂c (q.1 + 1, q.2) - F₂c q))) hp
        have h2 := havgV (p.1 + 1, p.2) hp'V
        have h3 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂c q))) hpV
        have hpH1 : p ∈ cellHorizEdges R := by
          unfold cellVertEdges at hpV hp'V; unfold cellHorizEdges
          rcases Finset.mem_product.mp hpV with ⟨h1', h2'⟩
          rcases Finset.mem_product.mp hp'V with ⟨h3', _⟩
          rcases Finset.mem_Icc.mp h1' with ⟨a1, _⟩
          rcases Finset.mem_Icc.mp h3' with ⟨_, b3⟩
          rcases Finset.mem_Ico.mp h2' with ⟨a2, b2⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨a1, by omega⟩, Finset.mem_Icc.mpr ⟨a2, by omega⟩⟩
        have hpH2 : (p.1, p.2 + 1) ∈ cellHorizEdges R := by
          unfold cellVertEdges at hpV hp'V; unfold cellHorizEdges
          rcases Finset.mem_product.mp hpV with ⟨h1', h2'⟩
          rcases Finset.mem_product.mp hp'V with ⟨h3', _⟩
          rcases Finset.mem_Icc.mp h1' with ⟨a1, _⟩
          rcases Finset.mem_Icc.mp h3' with ⟨_, b3⟩
          rcases Finset.mem_Ico.mp h2' with ⟨a2, b2⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨a1, by omega⟩, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        have hdiff_u : Real.sqrt (frobNormSq (
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
              u ((subcellShiftSite R c (p.1 + 1, p.2)).1, (subcellShiftSite R c (p.1 + 1, p.2)).2 + 1)) -
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
              u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))) ≤ G / (R : ℝ) := by
          rw [← hshV p, ← hshV (p.1 + 1, p.2), ← smul_sub]
          have hrew : (u (subcellShiftSite R c (p.1 + 1, p.2)) + u (subcellShiftSite R c (p.1 + 1, p.2 + 1))) -
              (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1, p.2 + 1))) =
              (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p)) +
              (u (subcellShiftSite R c (p.1 + 1, p.2 + 1)) - u (subcellShiftSite R c (p.1, p.2 + 1))) := by abel
          rw [hrew, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hs1 := hstepH p hpH1
          have hs2 := hstepH (p.1, p.2 + 1) hpH2
          have htri := sqrt_frobNormSq_add_le
            (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))
            (u (subcellShiftSite R c (p.1 + 1, p.2 + 1)) - u (subcellShiftSite R c (p.1, p.2 + 1)))
          have hRtri := mul_le_mul_of_nonneg_left htri hR_pos.le
          rw [le_div_iff₀ hR_pos]
          linarith
        have hm1 : 2 * Real.sqrt (frobNormSq (F₂c (p.1 + 1, p.2) - F₂c p)) *
            Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
              u ((subcellShiftSite R c (p.1 + 1, p.2)).1, (subcellShiftSite R c (p.1 + 1, p.2)).2 + 1)))) ≤
            2 * dV1 * U := by
          have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) hdV1_nn; linarith
        have hm2 : 2 * Real.sqrt (frobNormSq (F₂c p)) *
            Real.sqrt (frobNormSq (
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1 + 1, p.2)) +
                u ((subcellShiftSite R c (p.1 + 1, p.2)).1, (subcellShiftSite R c (p.1 + 1, p.2)).2 + 1)) -
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
                u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))) ≤
            2 * sV * (G / (R : ℝ)) := by
          have := mul_le_mul h3 hdiff_u (Real.sqrt_nonneg _) hsV_nn; linarith
        linarith
    have hmul := mul_le_mul_of_nonneg_left hle hR_pos.le
    have hsimp : (R : ℝ) * (2 * dV1 * U + 2 * sV * (G / (R : ℝ))) = 2 * ((R : ℝ) * dV1) * U + 2 * sV * G := by
      field_simp [hR_pos.ne']
    linarith
  have hR_dV2 : (R : ℝ) * finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1, p.2 + 1) - BuF₂c p))) ≤
      2 * ((R : ℝ) * dV2) * U + 2 * sV * G := by
    have hle : finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1, p.2 + 1) - BuF₂c p))) ≤
        2 * dV2 * U + 2 * sV * (G / (R : ℝ)) :=
      finsetSupNonneg_le_of_forall (by positivity) fun p hp => by
        rcases Finset.mem_filter.mp hp with ⟨hpV, hp'V⟩
        simp only [add_zero] at hp'V
        dsimp only [BuF₂c, endpointAvgBracketField]
        have hd := hmatAd_diff (F₂c p) (F₂c (p.1, p.2 + 1))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) + u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))
          (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
            u ((subcellShiftSite R c (p.1, p.2 + 1)).1, (subcellShiftSite R c (p.1, p.2 + 1)).2 + 1)))
        have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂c (q.1, q.2 + 1) - F₂c q))) hp
        have h2 := havgV (p.1, p.2 + 1) hp'V
        have h3 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (F₂c q))) hpV
        have hdiff_u : Real.sqrt (frobNormSq (
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
              u ((subcellShiftSite R c (p.1, p.2 + 1)).1, (subcellShiftSite R c (p.1, p.2 + 1)).2 + 1)) -
            ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
              u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))) ≤ G / (R : ℝ) := by
          rw [← hshV p, ← hshV (p.1, p.2 + 1), ← smul_sub]
          have hrew : (u (subcellShiftSite R c (p.1, p.2 + 1)) + u (subcellShiftSite R c (p.1, p.2 + 1 + 1))) -
              (u (subcellShiftSite R c p) + u (subcellShiftSite R c (p.1, p.2 + 1))) =
              (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p)) +
              (u (subcellShiftSite R c (p.1, p.2 + 1 + 1)) - u (subcellShiftSite R c (p.1, p.2 + 1))) := by abel
          rw [hrew, sqrt_frobNormSq_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hs1 := hstepV p hpV
          have hs2 := hstepV (p.1, p.2 + 1) hp'V
          have htri := sqrt_frobNormSq_add_le
            (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))
            (u (subcellShiftSite R c (p.1, p.2 + 1 + 1)) - u (subcellShiftSite R c (p.1, p.2 + 1)))
          have hRtri := mul_le_mul_of_nonneg_left htri hR_pos.le
          rw [le_div_iff₀ hR_pos]
          linarith
        have hm1 : 2 * Real.sqrt (frobNormSq (F₂c (p.1, p.2 + 1) - F₂c p)) *
            Real.sqrt (frobNormSq (((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
              u ((subcellShiftSite R c (p.1, p.2 + 1)).1, (subcellShiftSite R c (p.1, p.2 + 1)).2 + 1)))) ≤
            2 * dV2 * U := by
          have := mul_le_mul h1 h2 (Real.sqrt_nonneg _) hdV2_nn; linarith
        have hm2 : 2 * Real.sqrt (frobNormSq (F₂c p)) *
            Real.sqrt (frobNormSq (
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c (p.1, p.2 + 1)) +
                u ((subcellShiftSite R c (p.1, p.2 + 1)).1, (subcellShiftSite R c (p.1, p.2 + 1)).2 + 1)) -
              ((1 / 2 : ℝ) : ℂ) • (u (subcellShiftSite R c p) +
                u ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1)))) ≤
            2 * sV * (G / (R : ℝ)) := by
          have := mul_le_mul h3 hdiff_u (Real.sqrt_nonneg _) hsV_nn; linarith
        linarith
    have hmul := mul_le_mul_of_nonneg_left hle hR_pos.le
    have hsimp : (R : ℝ) * (2 * dV2 * U + 2 * sV * (G / (R : ℝ))) = 2 * ((R : ℝ) * dV2) * U + 2 * sV * G := by
      field_simp [hR_pos.ne']
    linarith
  -- Combine all 6 pieces
  unfold staggeredCellC1Norm
  have hnn1 : 0 ≤ (sH + sV) * U := mul_nonneg (add_nonneg hsH_nn hsV_nn) hU_nn
  have hnn2 : 0 ≤ (R : ℝ) * (dH1 + dH2 + dV1 + dV2) * U :=
    mul_nonneg (mul_nonneg hR_pos.le (by linarith)) hU_nn
  have hnn3 : 0 ≤ (R : ℝ) * (dH1 + dH2 + dV1 + dV2) * G :=
    mul_nonneg (mul_nonneg hR_pos.le (by linarith)) hG_nn
  have hRHS : 4 * (sH + sV + (R : ℝ) * (dH1 + dH2 + dV1 + dV2)) * (U + G) =
      4 * ((sH + sV) * U) + 4 * ((R : ℝ) * (dH1 + dH2 + dV1 + dV2) * U) +
      4 * (sH + sV) * G + 4 * ((R : ℝ) * (dH1 + dH2 + dV1 + dV2) * G) := by ring
  change finsetSupNonneg (cellHorizEdges R) (fun p => Real.sqrt (frobNormSq (BuF₁c p))) +
    finsetSupNonneg (cellVertEdges R) (fun p => Real.sqrt (frobNormSq (BuF₂c p))) +
    (R : ℝ) * (finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1 + 1, p.2) - BuF₁c p))) +
      finsetSupNonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq (BuF₁c (p.1, p.2 + 1) - BuF₁c p))) +
      finsetSupNonneg (validGridNeighbors (cellVertEdges R) (1, 0))
      (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1 + 1, p.2) - BuF₂c p))) +
      finsetSupNonneg (validGridNeighbors (cellVertEdges R) (0, 1))
      (fun p => Real.sqrt (frobNormSq (BuF₂c (p.1, p.2 + 1) - BuF₂c p)))) ≤
    4 * (sH + sV + (R : ℝ) * (dH1 + dH2 + dV1 + dV2)) * (U + G)
  linarith

/-- **EXACT `r = 1` Subcell Hessian Derivative Bound from `[Liu, Prop. 5.1]` (`v1.tex:445–470`):**
under the unified boundary-match hypothesis `hmatch` (covering BOTH interior constant-subtracted
subcells AND outer boundary-vanishing subcells),
`|ringDeriv M u hu (fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c) F₁c F₂c G₁c G₂c) ω_ring|`
is bounded by `C * (β √repDim + L8)³ * N₁_c(F) * N₁_c(G) * (subcellSiteSup R L c u + L⁻¹ N₁_c(d_S u))`
(where `L8 = C_8 (1 + β repDim) log(2 + R)`)! -/
public theorem abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ C_8 : ℝ, 0 < C_8 ∧
      ∀ (β : ℝ), 0 < β → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L)) (c : Fin L × Fin L)
        (u F₁ F₂ G₁ G₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x))
        (_hmatch : ∀ q ∈ cellBoundary R, subcellShiftSite R c q ∉ ringSites R L →
          u (subcellShiftSite R c q) = 0)
        (_hF₁ : ∀ e, IsInLieAlg M (F₁ e)) (_hF₂ : ∀ e, IsInLieAlg M (F₂ e))
        (_hG₁ : ∀ e, IsInLieAlg M (G₁ e)) (_hG₂ : ∀ e, IsInLieAlg M (G₂ e))
        (_hBuF₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u F₁ F₂).1 e))
        (_hBuF₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u F₁ F₂).2 e))
        (_hBuG₁ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).1 e))
        (_hBuG₂ : ∀ e, IsInLieAlg M ((endpointAvgBracketField u G₁ G₂).2 e))
        (_hdSu₁ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).1 e))
        (_hdSu₂ : ∀ e, IsInLieAlg M ((discreteGradField (R * L) u).2 e))
        (ω_ring : {x // x ∈ ringSites R L} → M.G),
        let F₁c := fun q => F₁ (subcellShiftSite R c q)
        let F₂c := fun q => F₂ (subcellShiftSite R c q)
        let G₁c := fun q => G₁ (subcellShiftSite R c q)
        let G₂c := fun q => G₂ (subcellShiftSite R c q)
        let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
        let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        |ringDeriv M u hu (fun ω =>
            pinnedCellFieldHessianBilin M (restrictSubcell C ω c) F₁c F₂c G₁c G₂c) ω_ring| ≤
          32 * M_sc * (1 + M_sc ^ 2) *
            staggeredCellC1Norm R F₁c F₂c * staggeredCellC1Norm R G₁c G₂c *
            (subcellSiteSup R L c u + (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c) := by
  obtain ⟨C_8, hC8_pos, hL8_bd⟩ := abs_pinnedCellExpect_three_currents_le_of_liu_5_1 M hM hLiu
  refine ⟨C_8, hC8_pos, fun β hβ R L hR hL C c u F₁ F₂ G₁ G₂ hu hmatch
      hF₁ hF₂ hG₁ hG₂ hBuF₁ hBuF₂ hBuG₁ hBuG₂ hdSu₁ hdSu₂ ω_ring => ?_⟩
  set C₀ := restrictSubcell C ω_ring c
  set F₁c := fun q => F₁ (subcellShiftSite R c q)
  set F₂c := fun q => F₂ (subcellShiftSite R c q)
  set G₁c := fun q => G₁ (subcellShiftSite R c q)
  set G₂c := fun q => G₂ (subcellShiftSite R c q)
  set dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
  set dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
  set BuF₁c := fun q => (endpointAvgBracketField u F₁ F₂).1 (subcellShiftSite R c q)
  set BuF₂c := fun q => (endpointAvgBracketField u F₁ F₂).2 (subcellShiftSite R c q)
  set BuG₁c := fun q => (endpointAvgBracketField u G₁ G₂).1 (subcellShiftSite R c q)
  set BuG₂c := fun q => (endpointAvgBracketField u G₁ G₂).2 (subcellShiftSite R c q)
  set KH := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₁c p * G₁c p + G₁c p * F₁c p)
  set KV := fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (F₂c p * G₂c p + G₂c p * F₂c p)
  set K' := subcellBondSumRotDeriv R c u KH KV
  set XF := pinnedCellCurrentOfField M C₀ F₁c F₂c
  set XG := pinnedCellCurrentOfField M C₀ G₁c G₂c
  set XU := pinnedCellCurrentOfField M C₀ dSu₁c dSu₂c
  set XBuF := pinnedCellCurrentOfField M C₀ BuF₁c BuF₂c
  set XBuG := pinnedCellCurrentOfField M C₀ BuG₁c BuG₂c
  set K_UF := pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c F₁c F₂c
  set K_UG := pinnedCellFieldContactBilin M C₀ dSu₁c dSu₂c G₁c G₂c
  set L8 := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set B_sc := 4 * β * Real.sqrt (M.repDim : ℝ)
  set M_sc := B_sc + L8
  set NF := staggeredCellC1Norm R F₁c F₂c
  set NG := staggeredCellC1Norm R G₁c G₂c
  set NU := staggeredCellC1Norm R dSu₁c dSu₂c
  set U := subcellSiteSup R L c u
  set G_n := (L : ℝ)⁻¹ * NU
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
    linarith)
  have hL8_nn : 0 ≤ L8 := by positivity
  have hBsc_nn : 0 ≤ B_sc := by positivity
  have hMsc_nn : 0 ≤ M_sc := by positivity
  have hNF_nn : 0 ≤ NF := staggeredCellC1Norm_nonneg R F₁c F₂c
  have hNG_nn : 0 ≤ NG := staggeredCellC1Norm_nonneg R G₁c G₂c
  have hNU_nn : 0 ≤ NU := staggeredCellC1Norm_nonneg R dSu₁c dSu₂c
  have hU_nn : 0 ≤ U := subcellSiteSup_nonneg R L c u
  have hGn_nn : 0 ≤ G_n := by positivity
  -- Exact derivative value via `hasDerivAt_subcellFieldHessianBilin_ringRot_gen`
  have hd := hasDerivAt_subcellFieldHessianBilin_ringRot_gen M hR hL C c u F₁ F₂ G₁ G₂ hu hmatch ω_ring
  dsimp only
  unfold ringDeriv
  change |deriv (fun t => pinnedCellFieldHessianBilin M
      (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) F₁c F₂c G₁c G₂c) 0| ≤ _
  rw [hd.deriv]
  -- Helper: bound `|E_c[f1 * f2 * f3]|` for up to 3 continuous observables using `pinnedCellExpect_prod8_le`
  have h1_c8 : (pinnedCellExpect M C₀ (fun _ => |(1 : ℝ)| ^ 8)) ^ (1 / (8 : ℝ)) = 1 := by
    simp only [abs_one, one_pow, pinnedCellExpect_const, Real.one_rpow]
  have hE1 : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M (H₁ e)) → (∀ e, IsInLieAlg M (H₂ e)) →
      |pinnedCellExpect M C₀ (pinnedCellCurrentOfField M C₀ H₁ H₂)| ≤
        L8 * staggeredCellC1Norm R H₁ H₂ := by
    intro H₁ H₂ h1 h2
    have hp8 := pinnedCellExpect_prod8_le M C₀ (pinnedCellCurrentOfField M C₀ H₁ H₂)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (continuous_pinnedCellCurrentOfField_ext M C₀ H₁ H₂)
      continuous_const continuous_const continuous_const continuous_const
      continuous_const continuous_const continuous_const
    simp only [mul_one, h1_c8] at hp8
    exact le_trans hp8 (hL8_bd β hβ R hR C₀ H₁ H₂ h1 h2)
  have hE2 : ∀ (H₁ H₂ J₁ J₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M (H₁ e)) → (∀ e, IsInLieAlg M (H₂ e)) →
      (∀ e, IsInLieAlg M (J₁ e)) → (∀ e, IsInLieAlg M (J₂ e)) →
      |pinnedCellExpect M C₀ (fun ω =>
        pinnedCellCurrentOfField M C₀ H₁ H₂ ω * pinnedCellCurrentOfField M C₀ J₁ J₂ ω)| ≤
        L8 ^ 2 * staggeredCellC1Norm R H₁ H₂ * staggeredCellC1Norm R J₁ J₂ := by
    intro H₁ H₂ J₁ J₂ h1 h2 h3 h4
    have hp8 := pinnedCellExpect_prod8_le M C₀
      (pinnedCellCurrentOfField M C₀ H₁ H₂) (pinnedCellCurrentOfField M C₀ J₁ J₂)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (continuous_pinnedCellCurrentOfField_ext M C₀ H₁ H₂)
      (continuous_pinnedCellCurrentOfField_ext M C₀ J₁ J₂)
      continuous_const continuous_const continuous_const
      continuous_const continuous_const continuous_const
    simp only [mul_one, h1_c8] at hp8
    have hb1 := hL8_bd β hβ R hR C₀ H₁ H₂ h1 h2
    have hb2 := hL8_bd β hβ R hR C₀ J₁ J₂ h3 h4
    have hnn1 : 0 ≤ (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) :=
      Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
    have hnn2 : 0 ≤ (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ J₁ J₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) :=
      Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
    have hm := mul_le_mul hb1 hb2 hnn2 (mul_nonneg hL8_nn (staggeredCellC1Norm_nonneg R H₁ H₂))
    linarith only [hp8, hm]
  have hE3 : ∀ (H₁ H₂ J₁ J₂ P₁ P₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ e, IsInLieAlg M (H₁ e)) → (∀ e, IsInLieAlg M (H₂ e)) →
      (∀ e, IsInLieAlg M (J₁ e)) → (∀ e, IsInLieAlg M (J₂ e)) →
      (∀ e, IsInLieAlg M (P₁ e)) → (∀ e, IsInLieAlg M (P₂ e)) →
      |pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrentOfField M C₀ H₁ H₂ ω * pinnedCellCurrentOfField M C₀ J₁ J₂ ω) *
          pinnedCellCurrentOfField M C₀ P₁ P₂ ω)| ≤
        L8 ^ 3 * staggeredCellC1Norm R H₁ H₂ * staggeredCellC1Norm R J₁ J₂ * staggeredCellC1Norm R P₁ P₂ := by
    intro H₁ H₂ J₁ J₂ P₁ P₂ h1 h2 h3 h4 h5 h6
    have hp8 := pinnedCellExpect_prod8_le M C₀
      (pinnedCellCurrentOfField M C₀ H₁ H₂) (pinnedCellCurrentOfField M C₀ J₁ J₂)
      (pinnedCellCurrentOfField M C₀ P₁ P₂)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (continuous_pinnedCellCurrentOfField_ext M C₀ H₁ H₂)
      (continuous_pinnedCellCurrentOfField_ext M C₀ J₁ J₂)
      (continuous_pinnedCellCurrentOfField_ext M C₀ P₁ P₂)
      continuous_const continuous_const continuous_const continuous_const continuous_const
    simp only [mul_one, h1_c8] at hp8
    have hb1 := hL8_bd β hβ R hR C₀ H₁ H₂ h1 h2
    have hb2 := hL8_bd β hβ R hR C₀ J₁ J₂ h3 h4
    have hb3 := hL8_bd β hβ R hR C₀ P₁ P₂ h5 h6
    have hnn1 : 0 ≤ (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) :=
      Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
    have hnn2 : 0 ≤ (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ J₁ J₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) :=
      Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
    have hnn3 : 0 ≤ (pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ P₁ P₂ ω| ^ 8)) ^ (1 / (8 : ℝ)) :=
      Real.rpow_nonneg (pinnedCellExpect_nonneg M C₀ _ fun _ => by positivity) _
    have hm1 := mul_le_mul hb1 hb2 hnn2 (mul_nonneg hL8_nn (staggeredCellC1Norm_nonneg R H₁ H₂))
    have hm2 := mul_le_mul hm1 hb3 hnn3
      (mul_nonneg (mul_nonneg hL8_nn (staggeredCellC1Norm_nonneg R H₁ H₂))
        (mul_nonneg hL8_nn (staggeredCellC1Norm_nonneg R J₁ J₂)))
    linarith only [hp8, hm2]
  -- Helper: pointwise bound on `pinnedCellBondSum` times 0 or 1 current
  have hEB0 : ∀ (M_H M_V : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : ℝ),
      0 ≤ K →
      (∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K) →
      (∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K) →
      |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ M_H M_V)| ≤ B_sc * K := fun M_H M_V K hK hH hV => by
    have h1 := abs_pinnedCellExpect_le M C₀ (pinnedCellBondSum M C₀ M_H M_V)
      (continuous_pinnedCellBondSum_ext M C₀ M_H M_V)
    have h2 := pinnedCellExpect_mono M C₀ (fun ω => |pinnedCellBondSum M C₀ M_H M_V ω|) (fun _ => B_sc * K)
      (continuous_abs.comp (continuous_pinnedCellBondSum_ext M C₀ M_H M_V)) continuous_const
      (fun ω => abs_pinnedCellBondSum_le M hβ hR C₀ M_H M_V K hK hH hV ω)
    rw [pinnedCellExpect_const] at h2
    exact le_trans h1 h2
  have hEB1 : ∀ (M_H M_V H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (K : ℝ),
      0 ≤ K →
      (∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (M_H p)) ≤ K) →
      (∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (M_V p)) ≤ K) →
      (∀ e, IsInLieAlg M (H₁ e)) → (∀ e, IsInLieAlg M (H₂ e)) →
      |pinnedCellExpect M C₀ (fun ω =>
        pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ H₁ H₂ ω)| ≤
        B_sc * K * (L8 * staggeredCellC1Norm R H₁ H₂) := by
    intro M_H M_V H₁ H₂ K hK hH hV h1 h2
    have hcontB := continuous_pinnedCellBondSum_ext M C₀ M_H M_V
    have hcontX := continuous_pinnedCellCurrentOfField_ext M C₀ H₁ H₂
    have ha := abs_pinnedCellExpect_le M C₀
      (fun ω => pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ H₁ H₂ ω)
      (hcontB.mul hcontX)
    have hm := pinnedCellExpect_mono M C₀
      (fun ω => |pinnedCellBondSum M C₀ M_H M_V ω * pinnedCellCurrentOfField M C₀ H₁ H₂ ω|)
      (fun ω => (B_sc * K) * |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|)
      (continuous_abs.comp (hcontB.mul hcontX)) (continuous_const.mul (continuous_abs.comp hcontX))
      (fun ω => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_pinnedCellBondSum_le M hβ hR C₀ M_H M_V K hK hH hV ω) (abs_nonneg _))
    have hcm : pinnedCellExpect M C₀ (fun ω => (B_sc * K) * |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|) =
        (B_sc * K) * pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|) := by
      unfold pinnedCellExpect
      have hrew : (fun η => pinnedCellBoltzmann M C₀ η * ((B_sc * K) * |pinnedCellCurrentOfField M C₀ H₁ H₂ (C₀.extendConfig η)|)) =
          fun η => (B_sc * K) * (pinnedCellBoltzmann M C₀ η * |pinnedCellCurrentOfField M C₀ H₁ H₂ (C₀.extendConfig η)|) := by
        funext η; ring
      rw [hrew, integral_const_mul]; ring
    have hXabs : pinnedCellExpect M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|) ≤
        L8 * staggeredCellC1Norm R H₁ H₂ := by
      have hp8 := pinnedCellExpect_prod8_le M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|)
        (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
        (continuous_abs.comp hcontX)
        continuous_const continuous_const continuous_const continuous_const
        continuous_const continuous_const continuous_const
      simp only [mul_one, h1_c8, abs_abs] at hp8
      have hnn := pinnedCellExpect_nonneg M C₀ (fun ω => |pinnedCellCurrentOfField M C₀ H₁ H₂ ω|) (fun _ => abs_nonneg _)
      rw [abs_of_nonneg hnn] at hp8
      exact le_trans hp8 (hL8_bd β hβ R hR C₀ H₁ H₂ h1 h2)
    rw [hcm] at hm
    exact le_trans (le_trans ha hm) (mul_le_mul_of_nonneg_left hXabs (by positivity))
  -- Pointwise matrix bounds on `KH, KV, K', K_UF, K_UG`
  have hle_norm : ∀ (H₁ H₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ),
      (∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (H₁ p)) ≤ staggeredCellC1Norm R H₁ H₂) ∧
      (∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (H₂ p)) ≤ staggeredCellC1Norm R H₁ H₂) := fun H₁ H₂ => by
    constructor
    · intro p hp; unfold staggeredCellC1Norm
      have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (H₁ q))) hp
      have h2 := finsetSupNonneg_nonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (H₂ q)))
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (H₁ (q.1 + 1, q.2) - H₁ q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (H₁ (q.1, q.2 + 1) - H₁ q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (H₂ (q.1 + 1, q.2) - H₂ q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (H₂ (q.1, q.2 + 1) - H₂ q)))
      nlinarith
    · intro p hp; unfold staggeredCellC1Norm
      have h1 := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (H₂ q))) hp
      have h2 := finsetSupNonneg_nonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (H₁ q)))
      have h3 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (H₁ (q.1 + 1, q.2) - H₁ q)))
      have h4 := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (H₁ (q.1, q.2 + 1) - H₁ q)))
      have h5 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (H₂ (q.1 + 1, q.2) - H₂ q)))
      have h6 := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (H₂ (q.1, q.2 + 1) - H₂ q)))
      nlinarith
  have hsym_prod_le : ∀ (A B : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (a b : ℝ),
      0 ≤ a → 0 ≤ b → Real.sqrt (frobNormSq A) ≤ a → Real.sqrt (frobNormSq B) ≤ b →
      Real.sqrt (frobNormSq (((-(1 / 2 : ℝ) : ℝ) : ℂ) • (A * B + B * A))) ≤ a * b := fun A B a b ha hb hA hB => by
    rw [sqrt_frobNormSq_smul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h1 := sqrt_frobNormSq_add_le (A * B) (B * A)
    have h2 := sqrt_frobNormSq_mul_le A B
    have h3 := sqrt_frobNormSq_mul_le B A
    nlinarith [Real.sqrt_nonneg (frobNormSq A), Real.sqrt_nonneg (frobNormSq B)]
  have hKH : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (KH p)) ≤ NF * NG := fun p hp =>
    hsym_prod_le _ _ NF NG hNF_nn hNG_nn ((hle_norm F₁c F₂c).1 p hp) ((hle_norm G₁c G₂c).1 p hp)
  have hKV : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (KV p)) ≤ NF * NG := fun p hp =>
    hsym_prod_le _ _ NF NG hNF_nn hNG_nn ((hle_norm F₁c F₂c).2 p hp) ((hle_norm G₁c G₂c).2 p hp)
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
  have hK'H : ∀ p ∈ cellHorizEdges R, Real.sqrt (frobNormSq (K'.1 p)) ≤ 2 * NF * NG * U := fun p hp => by
    dsimp only [K', subcellBondSumRotDeriv]
    have h1 := sqrt_frobNormSq_sub_le (KH p * u (subcellShiftSite R c (p.1 + 1, p.2))) (u (subcellShiftSite R c p) * KH p)
    have h2 := sqrt_frobNormSq_mul_le (KH p) (u (subcellShiftSite R c (p.1 + 1, p.2)))
    have h3 := sqrt_frobNormSq_mul_le (u (subcellShiftSite R c p)) (KH p)
    have h4 := hKH p hp
    have h5 := le_subcellSiteSup (L := L) (c := c) (u := u) (hH_sites p hp).1
    have h6 := le_subcellSiteSup (L := L) (c := c) (u := u) (hH_sites p hp).2
    nlinarith [Real.sqrt_nonneg (frobNormSq (KH p)),
      Real.sqrt_nonneg (frobNormSq (u (subcellShiftSite R c p))),
      Real.sqrt_nonneg (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2))))]
  have hK'V : ∀ p ∈ cellVertEdges R, Real.sqrt (frobNormSq (K'.2 p)) ≤ 2 * NF * NG * U := fun p hp => by
    dsimp only [K', subcellBondSumRotDeriv]
    have h1 := sqrt_frobNormSq_sub_le (KV p * u (subcellShiftSite R c (p.1, p.2 + 1))) (u (subcellShiftSite R c p) * KV p)
    have h2 := sqrt_frobNormSq_mul_le (KV p) (u (subcellShiftSite R c (p.1, p.2 + 1)))
    have h3 := sqrt_frobNormSq_mul_le (u (subcellShiftSite R c p)) (KV p)
    have h4 := hKV p hp
    have h5 := le_subcellSiteSup (L := L) (c := c) (u := u) (hV_sites p hp).1
    have h6 := le_subcellSiteSup (L := L) (c := c) (u := u) (hV_sites p hp).2
    nlinarith [Real.sqrt_nonneg (frobNormSq (KV p)),
      Real.sqrt_nonneg (frobNormSq (u (subcellShiftSite R c p))),
      Real.sqrt_nonneg (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1))))]
  -- Now bound each piece of the derivative!
  have hterm_K' : |pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ K'.1 K'.2)| ≤ B_sc * (2 * NF * NG * U) :=
    hEB0 K'.1 K'.2 (2 * NF * NG * U) (by positivity) hK'H hK'V
  have hterm_K_XU : |(L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω)| ≤
      B_sc * L8 * NF * NG * G_n := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have h1 := hEB1 KH KV dSu₁c dSu₂c (NF * NG) (by positivity) hKH hKV (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
    have hrew : (L : ℝ)⁻¹ * (B_sc * (NF * NG) * (L8 * NU)) = B_sc * L8 * NF * NG * G_n := by
      dsimp only [G_n]; ring
    linarith
  have hterm_K_EXU : |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU)| ≤
      B_sc * L8 * NF * NG * G_n := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le), abs_mul]
    have h1 := hEB0 KH KV (NF * NG) (by positivity) hKH hKV
    have h2 := hE1 dSu₁c dSu₂c (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hL_pos.le)
    have hrew : (L : ℝ)⁻¹ * (B_sc * (NF * NG) * (L8 * NU)) = B_sc * L8 * NF * NG * G_n := by
      dsimp only [G_n]; ring
    linarith
  have hBuF_n : staggeredCellC1Norm R BuF₁c BuF₂c ≤ 4 * NF * (U + G_n) :=
    staggeredCellC1Norm_endpointAvgBracket_le hR hL c u F₁ F₂
  have hBuG_n : staggeredCellC1Norm R BuG₁c BuG₂c ≤ 4 * NG * (U + G_n) :=
    staggeredCellC1Norm_endpointAvgBracket_le hR hL c u G₁ G₂
  -- Helper: linear additivity of `pinnedCellExpect` on continuous functions
  have hE_add : ∀ (a b : LatticeConfig M.G → ℝ),
      Continuous (fun η => a (C₀.extendConfig η)) → Continuous (fun η => b (C₀.extendConfig η)) →
      pinnedCellExpect M C₀ (fun ω => a ω + b ω) = pinnedCellExpect M C₀ a + pinnedCellExpect M C₀ b := by
    intro a b ha hb
    have hB : Continuous (pinnedCellBoltzmann M C₀) := by
      refine continuous_pinnedCellBoltzmann_of_ext M (fun _ => C₀) id
        (fun e => continuous_const (y := C₀.horizCoupling e))
        (fun e => continuous_const (y := C₀.vertCoupling e)) ?_
      intro p; unfold PinnedCellData.extendConfig
      by_cases hp : p ∈ cellInterior R
      · simp only [hp, ↓reduceDIte]; exact continuous_apply (⟨p, hp⟩ : {x // x ∈ cellInterior R})
      · simp only [hp, ↓reduceDIte]; exact continuous_const (y := C₀.pinValues p)
    unfold pinnedCellExpect
    have hIa : Integrable (fun η => pinnedCellBoltzmann M C₀ η * a (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB.mul ha).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIb : Integrable (fun η => pinnedCellBoltzmann M C₀ η * b (C₀.extendConfig η))
        (M.productHaar {x // x ∈ cellInterior R}) :=
      (hB.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (a (C₀.extendConfig η) + b (C₀.extendConfig η))) =
        fun η => pinnedCellBoltzmann M C₀ η * a (C₀.extendConfig η) +
          pinnedCellBoltzmann M C₀ η * b (C₀.extendConfig η) := by funext η; ring
    rw [hrew, integral_add hIa hIb, mul_add]
  have hE_cmul : ∀ (r : ℝ) (a : LatticeConfig M.G → ℝ),
      pinnedCellExpect M C₀ (fun ω => r * a ω) = r * pinnedCellExpect M C₀ a := fun r a => by
    unfold pinnedCellExpect
    have hrew : (fun η => pinnedCellBoltzmann M C₀ η * (r * a (C₀.extendConfig η))) =
        fun η => r * (pinnedCellBoltzmann M C₀ η * a (C₀.extendConfig η)) := by funext η; ring
    rw [hrew, integral_const_mul]; ring
  have hKUF_eq : K_UF = pinnedCellBondSum M C₀
      (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₁c p * F₁c p + F₁c p * dSu₁c p))
      (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₂c p * F₂c p + F₂c p * dSu₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSu₁c dSu₂c F₁c F₂c ω
  have hKUG_eq : K_UG = pinnedCellBondSum M C₀
      (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₁c p * G₁c p + G₁c p * dSu₁c p))
      (fun p => ((-(1 / 2 : ℝ) : ℝ) : ℂ) • (dSu₂c p * G₂c p + G₂c p * dSu₂c p)) :=
    funext fun ω => pinnedCellFieldContactBilin_eq_bondSum M C₀ dSu₁c dSu₂c G₁c G₂c ω
  have hcont_XF := continuous_pinnedCellCurrentOfField_ext M C₀ F₁c F₂c
  have hcont_XG := continuous_pinnedCellCurrentOfField_ext M C₀ G₁c G₂c
  have hcont_XBuF := continuous_pinnedCellCurrentOfField_ext M C₀ BuF₁c BuF₂c
  have hcont_XBuG := continuous_pinnedCellCurrentOfField_ext M C₀ BuG₁c BuG₂c
  have hcont_KUF : Continuous (fun η => K_UF (C₀.extendConfig η)) := by
    rw [hKUF_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hcont_KUG : Continuous (fun η => K_UG (C₀.extendConfig η)) := by
    rw [hKUG_eq]; exact continuous_pinnedCellBondSum_ext M C₀ _ _
  have hterm_dXF_XG : |pinnedCellExpect M C₀ (fun ω =>
      (XBuF ω + (L : ℝ)⁻¹ * K_UF ω) * XG ω + XF ω * (XBuG ω + (L : ℝ)⁻¹ * K_UG ω))| ≤
      (8 * L8 ^ 2 + 2 * B_sc * L8) * NF * NG * (U + G_n) := by
    have hrew : (fun ω => (XBuF ω + (L : ℝ)⁻¹ * K_UF ω) * XG ω + XF ω * (XBuG ω + (L : ℝ)⁻¹ * K_UG ω)) =
        fun ω => (XBuF ω * XG ω + (L : ℝ)⁻¹ * (K_UF ω * XG ω)) +
          (XF ω * XBuG ω + (L : ℝ)⁻¹ * (K_UG ω * XF ω)) := by funext ω; ring
    rw [hrew, hE_add _ _ ((hcont_XBuF.mul hcont_XG).add (continuous_const.mul (hcont_KUF.mul hcont_XG)))
        ((hcont_XF.mul hcont_XBuG).add (continuous_const.mul (hcont_KUG.mul hcont_XF))),
      hE_add _ _ (hcont_XBuF.mul hcont_XG) (continuous_const.mul (hcont_KUF.mul hcont_XG)),
      hE_add _ _ (hcont_XF.mul hcont_XBuG) (continuous_const.mul (hcont_KUG.mul hcont_XF)),
      hE_cmul, hE_cmul]
    have h1 : |pinnedCellExpect M C₀ (fun ω => XBuF ω * XG ω)| ≤ 4 * L8 ^ 2 * NF * NG * (U + G_n) := by
      have hb := hE2 BuF₁c BuF₂c G₁c G₂c (fun _ => hBuF₁ _) (fun _ => hBuF₂ _) (fun _ => hG₁ _) (fun _ => hG₂ _)
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBuF_n hNG_nn) (sq_nonneg L8)
      linarith only [hb, hm]
    have h2 : |pinnedCellExpect M C₀ (fun ω => XF ω * XBuG ω)| ≤ 4 * L8 ^ 2 * NF * NG * (U + G_n) := by
      have hb := hE2 F₁c F₂c BuG₁c BuG₂c (fun _ => hF₁ _) (fun _ => hF₂ _) (fun _ => hBuG₁ _) (fun _ => hBuG₂ _)
      have hm := mul_le_mul_of_nonneg_left hBuG_n (mul_nonneg (sq_nonneg L8) hNF_nn)
      linarith only [hb, hm]
    have h3 : |(L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => K_UF ω * XG ω)| ≤ B_sc * L8 * NF * NG * G_n := by
      rw [hKUF_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have hb := hEB1 _ _ G₁c G₂c (NU * NF) (by positivity)
        (fun p hp => hsym_prod_le _ _ NU NF hNU_nn hNF_nn ((hle_norm dSu₁c dSu₂c).1 p hp) ((hle_norm F₁c F₂c).1 p hp))
        (fun p hp => hsym_prod_le _ _ NU NF hNU_nn hNF_nn ((hle_norm dSu₁c dSu₂c).2 p hp) ((hle_norm F₁c F₂c).2 p hp))
        (fun _ => hG₁ _) (fun _ => hG₂ _)
      have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (B_sc * (NU * NF) * (L8 * NG)) = B_sc * L8 * NF * NG * G_n := by
        dsimp only [G_n]; ring
      linarith
    have h4 : |(L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => K_UG ω * XF ω)| ≤ B_sc * L8 * NF * NG * G_n := by
      rw [hKUG_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have hb := hEB1 _ _ F₁c F₂c (NU * NG) (by positivity)
        (fun p hp => hsym_prod_le _ _ NU NG hNU_nn hNG_nn ((hle_norm dSu₁c dSu₂c).1 p hp) ((hle_norm G₁c G₂c).1 p hp))
        (fun p hp => hsym_prod_le _ _ NU NG hNU_nn hNG_nn ((hle_norm dSu₁c dSu₂c).2 p hp) ((hle_norm G₁c G₂c).2 p hp))
        (fun _ => hF₁ _) (fun _ => hF₂ _)
      have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (B_sc * (NU * NG) * (L8 * NF)) = B_sc * L8 * NF * NG * G_n := by
        dsimp only [G_n]; ring
      linarith
    refine le_trans (le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) (abs_add_le _ _))) ?_
    have hUnn : 0 ≤ B_sc * L8 * NF * NG * U := by positivity
    linarith only [h1, h2, h3, h4, hUnn]
  have hterm_3curr : |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => (XF ω * XG ω) * XU ω) -
      pinnedCellExpect M C₀ (fun ω => XF ω * XG ω) * pinnedCellExpect M C₀ XU)| ≤
      2 * L8 ^ 3 * NF * NG * G_n := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
    have h1 := hE3 F₁c F₂c G₁c G₂c dSu₁c dSu₂c (fun _ => hF₁ _) (fun _ => hF₂ _)
      (fun _ => hG₁ _) (fun _ => hG₂ _) (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
    have h2 := hE2 F₁c F₂c G₁c G₂c (fun _ => hF₁ _) (fun _ => hF₂ _) (fun _ => hG₁ _) (fun _ => hG₂ _)
    have h3 := hE1 dSu₁c dSu₂c (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
    have h23 : |pinnedCellExpect M C₀ (fun ω => XF ω * XG ω) * pinnedCellExpect M C₀ XU| ≤
        L8 ^ 3 * NF * NG * NU := by
      rw [abs_mul]
      have hm := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
      linarith
    have hsub := le_trans (abs_sub _ _) (add_le_add h1 h23)
    have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL_pos.le)
    have hrew : (L : ℝ)⁻¹ * (L8 ^ 3 * NF * NG * NU + L8 ^ 3 * NF * NG * NU) = 2 * L8 ^ 3 * NF * NG * G_n := by
      dsimp only [G_n]; ring
    linarith
  have hterm_prodF : |(pinnedCellExpect M C₀ (fun ω => XBuF ω + (L : ℝ)⁻¹ * K_UF ω) -
      (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XF ω * XU ω) -
        pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU)) * pinnedCellExpect M C₀ XG| ≤
      (4 * L8 ^ 2 + B_sc * L8 + 2 * L8 ^ 3) * NF * NG * (U + G_n) := by
    rw [abs_mul, hE_add _ _ hcont_XBuF (continuous_const.mul hcont_KUF), hE_cmul]
    have h1 : |pinnedCellExpect M C₀ XBuF| ≤ 4 * L8 * NF * (U + G_n) := by
      have hb := hE1 BuF₁c BuF₂c (fun _ => hBuF₁ _) (fun _ => hBuF₂ _)
      have hm := mul_le_mul_of_nonneg_left hBuF_n hL8_nn
      linarith only [hb, hm]
    have h2 : |(L : ℝ)⁻¹ * pinnedCellExpect M C₀ K_UF| ≤ B_sc * NF * G_n := by
      rw [hKUF_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have hb := hEB0 _ _ (NU * NF) (by positivity)
        (fun p hp => hsym_prod_le _ _ NU NF hNU_nn hNF_nn ((hle_norm dSu₁c dSu₂c).1 p hp) ((hle_norm F₁c F₂c).1 p hp))
        (fun p hp => hsym_prod_le _ _ NU NF hNU_nn hNF_nn ((hle_norm dSu₁c dSu₂c).2 p hp) ((hle_norm F₁c F₂c).2 p hp))
      have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (B_sc * (NU * NF)) = B_sc * NF * G_n := by dsimp only [G_n]; ring
      linarith
    have h3 : |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XF ω * XU ω) -
        pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU)| ≤ 2 * L8 ^ 2 * NF * G_n := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have ha := hE2 F₁c F₂c dSu₁c dSu₂c (fun _ => hF₁ _) (fun _ => hF₂ _) (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
      have hb1 := hE1 F₁c F₂c (fun _ => hF₁ _) (fun _ => hF₂ _)
      have hb2 := hE1 dSu₁c dSu₂c (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
      have hab : |pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU| ≤ L8 ^ 2 * NF * NU := by
        rw [abs_mul]; have hm := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity); linarith
      have hsub := le_trans (abs_sub _ _) (add_le_add ha hab)
      have hm := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (L8 ^ 2 * NF * NU + L8 ^ 2 * NF * NU) = 2 * L8 ^ 2 * NF * G_n := by
        dsimp only [G_n]; ring
      linarith
    have hG1 := hE1 G₁c G₂c (fun _ => hG₁ _) (fun _ => hG₂ _)
    have hL_tot : |pinnedCellExpect M C₀ XBuF + (L : ℝ)⁻¹ * pinnedCellExpect M C₀ K_UF -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XF ω * XU ω) -
          pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU)| ≤
        (4 * L8 + B_sc + 2 * L8 ^ 2) * NF * (U + G_n) := by
      refine le_trans (le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)) ?_
      have hU1 : 0 ≤ (B_sc + 2 * L8 ^ 2) * NF * U := by positivity
      linarith only [h1, h2, h3, hU1]
    have hm := mul_le_mul hL_tot hG1 (abs_nonneg _) (by positivity)
    linarith only [hm]
  have hterm_prodG : |pinnedCellExpect M C₀ XF *
      (pinnedCellExpect M C₀ (fun ω => XBuG ω + (L : ℝ)⁻¹ * K_UG ω) -
      (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XG ω * XU ω) -
        pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU))| ≤
      (4 * L8 ^ 2 + B_sc * L8 + 2 * L8 ^ 3) * NF * NG * (U + G_n) := by
    rw [abs_mul, hE_add _ _ hcont_XBuG (continuous_const.mul hcont_KUG), hE_cmul]
    have h1 : |pinnedCellExpect M C₀ XBuG| ≤ 4 * L8 * NG * (U + G_n) := by
      have hb := hE1 BuG₁c BuG₂c (fun _ => hBuG₁ _) (fun _ => hBuG₂ _)
      have hm := mul_le_mul_of_nonneg_left hBuG_n hL8_nn
      linarith only [hb, hm]
    have h2 : |(L : ℝ)⁻¹ * pinnedCellExpect M C₀ K_UG| ≤ B_sc * NG * G_n := by
      rw [hKUG_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have hb := hEB0 _ _ (NU * NG) (by positivity)
        (fun p hp => hsym_prod_le _ _ NU NG hNU_nn hNG_nn ((hle_norm dSu₁c dSu₂c).1 p hp) ((hle_norm G₁c G₂c).1 p hp))
        (fun p hp => hsym_prod_le _ _ NU NG hNU_nn hNG_nn ((hle_norm dSu₁c dSu₂c).2 p hp) ((hle_norm G₁c G₂c).2 p hp))
      have hm := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (B_sc * (NU * NG)) = B_sc * NG * G_n := by dsimp only [G_n]; ring
      linarith
    have h3 : |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XG ω * XU ω) -
        pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU)| ≤ 2 * L8 ^ 2 * NG * G_n := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      have ha := hE2 G₁c G₂c dSu₁c dSu₂c (fun _ => hG₁ _) (fun _ => hG₂ _) (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
      have hb1 := hE1 G₁c G₂c (fun _ => hG₁ _) (fun _ => hG₂ _)
      have hb2 := hE1 dSu₁c dSu₂c (fun _ => hdSu₁ _) (fun _ => hdSu₂ _)
      have hab : |pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU| ≤ L8 ^ 2 * NG * NU := by
        rw [abs_mul]; have hm := mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity); linarith
      have hsub := le_trans (abs_sub _ _) (add_le_add ha hab)
      have hm := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hL_pos.le)
      have hrew' : (L : ℝ)⁻¹ * (L8 ^ 2 * NG * NU + L8 ^ 2 * NG * NU) = 2 * L8 ^ 2 * NG * G_n := by
        dsimp only [G_n]; ring
      linarith
    have hF1 := hE1 F₁c F₂c (fun _ => hF₁ _) (fun _ => hF₂ _)
    have hR_tot : |pinnedCellExpect M C₀ XBuG + (L : ℝ)⁻¹ * pinnedCellExpect M C₀ K_UG -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XG ω * XU ω) -
          pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU)| ≤
        (4 * L8 + B_sc + 2 * L8 ^ 2) * NG * (U + G_n) := by
      refine le_trans (le_trans (abs_sub _ _) (add_le_add (abs_add_le _ _) le_rfl)) ?_
      have hU1 : 0 ≤ (B_sc + 2 * L8 ^ 2) * NG * U := by positivity
      linarith only [h1, h2, h3, hU1]
    have hm := mul_le_mul hF1 hR_tot (abs_nonneg _) (by positivity)
    linarith only [hm]
  -- Combine all 7 terms into `32 * M_sc * (1 + M_sc²) * NF * NG * (U + G_n)`!
  have hcomb :
      |(pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ K'.1 K'.2) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω) -
          pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU)) -
       (pinnedCellExpect M C₀ (fun ω => (XBuF ω + (L : ℝ)⁻¹ * K_UF ω) * XG ω +
          XF ω * (XBuG ω + (L : ℝ)⁻¹ * K_UG ω)) -
        (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => (XF ω * XG ω) * XU ω) -
          pinnedCellExpect M C₀ (fun ω => XF ω * XG ω) * pinnedCellExpect M C₀ XU)) +
       ((pinnedCellExpect M C₀ (fun ω => XBuF ω + (L : ℝ)⁻¹ * K_UF ω) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XF ω * XU ω) -
            pinnedCellExpect M C₀ XF * pinnedCellExpect M C₀ XU)) * pinnedCellExpect M C₀ XG +
        pinnedCellExpect M C₀ XF * (pinnedCellExpect M C₀ (fun ω => XBuG ω + (L : ℝ)⁻¹ * K_UG ω) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => XG ω * XU ω) -
            pinnedCellExpect M C₀ XG * pinnedCellExpect M C₀ XU)))| ≤
      (2 * B_sc + 6 * B_sc * L8 + 16 * L8 ^ 2 + 6 * L8 ^ 3) * NF * NG * (U + G_n) := by
    have hK_cov : |(L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω) -
        pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU)| ≤
        2 * B_sc * L8 * NF * NG * G_n := by
      have hrew : (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω) -
          pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU) =
          (L : ℝ)⁻¹ * pinnedCellExpect M C₀ (fun ω => pinnedCellBondSum M C₀ KH KV ω * XU ω) -
          (L : ℝ)⁻¹ * (pinnedCellExpect M C₀ (pinnedCellBondSum M C₀ KH KV) * pinnedCellExpect M C₀ XU) := by ring
      rw [hrew]
      exact le_trans (abs_sub _ _) (by linarith only [hterm_K_XU, hterm_K_EXU])
    refine le_trans (le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add (abs_sub _ _) (abs_sub _ _))) (abs_add_le _ _))) ?_
    have hnnA : 0 ≤ 2 * B_sc * NF * NG * G_n := by positivity
    have hnnB : 0 ≤ 2 * B_sc * L8 * NF * NG * U := by positivity
    have hnnC : 0 ≤ 2 * L8 ^ 3 * NF * NG * U := by positivity
    linarith only [hterm_K', hK_cov, hterm_dXF_XG, hterm_3curr, hterm_prodF, hterm_prodG, hnnA, hnnB, hnnC]
  have hpoly : 2 * B_sc + 6 * B_sc * L8 + 16 * L8 ^ 2 + 6 * L8 ^ 3 ≤ 32 * M_sc * (1 + M_sc ^ 2) := by
    have hM_eq : M_sc = B_sc + L8 := rfl
    have h1 : 2 * B_sc ≤ 2 * M_sc := by linarith only [hM_eq, hL8_nn]
    have h2 : 6 * B_sc * L8 + 16 * L8 ^ 2 ≤ 16 * M_sc ^ 2 := by
      have : M_sc ^ 2 = B_sc ^ 2 + 2 * B_sc * L8 + L8 ^ 2 := by rw [hM_eq]; ring
      nlinarith only [this, hBsc_nn, hL8_nn]
    have h3 : 6 * L8 ^ 3 ≤ 6 * M_sc ^ 3 := by
      have : M_sc ^ 3 = B_sc ^ 3 + 3 * B_sc ^ 2 * L8 + 3 * B_sc * L8 ^ 2 + L8 ^ 3 := by rw [hM_eq]; ring
      have h1' : 0 ≤ B_sc ^ 3 := pow_nonneg hBsc_nn 3
      have h2' : 0 ≤ 3 * B_sc ^ 2 * L8 := by positivity
      have h3' : 0 ≤ 3 * B_sc * L8 ^ 2 := by positivity
      linarith only [this, h1', h2', h3']
    have h4 : 16 * M_sc ^ 2 ≤ 16 * M_sc + 16 * M_sc ^ 3 := by
      have hnn : 0 ≤ M_sc * (M_sc - 1) ^ 2 := mul_nonneg hMsc_nn (sq_nonneg _)
      have hexp : M_sc * (M_sc - 1) ^ 2 = M_sc ^ 3 - 2 * M_sc ^ 2 + M_sc := by ring
      linarith only [hnn, hexp, hMsc_nn, pow_nonneg hMsc_nn 3]
    have hrhs : 32 * M_sc * (1 + M_sc ^ 2) = 32 * M_sc + 32 * M_sc ^ 3 := by ring
    linarith only [h1, h2, h3, h4, hrhs, hMsc_nn, pow_nonneg hMsc_nn 3]
  have hfin := mul_le_mul_of_nonneg_right hpoly (by positivity : 0 ≤ NF * NG * (U + G_n))
  linarith only [hcomb, hfin]

/-! ### 4. Discrete FTC Subcell Oscillation Bounds & Uniform `E_c(u)` Bound Across All `L²` Subcells -/

/-- Discrete FTC on subcell `c`: for ANY `q₁, q₂ ∈ cellSites R`,
`‖u(R c + q₂) - u(R c + q₁)‖_HS ≤ 2 * L⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c`! -/
public theorem subcell_u_diff_le_grad {N : ℕ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (c : Fin L × Fin L) (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ)
    {q₁ q₂ : LatticeSite} (hq₁ : q₁ ∈ cellSites R) (hq₂ : q₂ ∈ cellSites R) :
    let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
    let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
    Real.sqrt (frobNormSq (u (subcellShiftSite R c q₂) - u (subcellShiftSite R c q₁))) ≤
      2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c := by
  intro dSu₁c dSu₂c
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hR)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  set NU := staggeredCellC1Norm R dSu₁c dSu₂c
  have hNU_nn : 0 ≤ NU := staggeredCellC1Norm_nonneg R dSu₁c dSu₂c
  have hshH : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1 + 1, p.2) = ((subcellShiftSite R c p).1 + 1, (subcellShiftSite R c p).2) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hshV : ∀ p : LatticeSite,
      subcellShiftSite R c (p.1, p.2 + 1) = ((subcellShiftSite R c p).1, (subcellShiftSite R c p).2 + 1) :=
    fun p => by unfold subcellShiftSite; ext <;> ring
  have hstepH : ∀ p ∈ cellHorizEdges R,
      Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) ≤
      NU / ((R : ℝ) * (L : ℝ)) := fun p hp => by
    have h1 : Real.sqrt (frobNormSq (dSu₁c p)) ≤ NU := by
      unfold NU staggeredCellC1Norm
      have ha := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (dSu₁c q))) hp
      have hb := finsetSupNonneg_nonneg (cellVertEdges R) (fun q => Real.sqrt (frobNormSq (dSu₂c q)))
      have hc := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1 + 1, q.2) - dSu₁c q)))
      have hd := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1, q.2 + 1) - dSu₁c q)))
      have he := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1 + 1, q.2) - dSu₂c q)))
      have hf := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1, q.2 + 1) - dSu₂c q)))
      nlinarith
    have heq : Real.sqrt (frobNormSq (dSu₁c p)) =
        (R : ℝ) * (L : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1 + 1, p.2)) - u (subcellShiftSite R c p))) := by
      dsimp only [dSu₁c, discreteGradField]
      rw [← hshH p, sqrt_frobNormSq_smul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    rw [heq] at h1
    rw [le_div_iff₀ (mul_pos hR_pos hL_pos)]; linarith
  have hstepV : ∀ p ∈ cellVertEdges R,
      Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) ≤
      NU / ((R : ℝ) * (L : ℝ)) := fun p hp => by
    have h1 : Real.sqrt (frobNormSq (dSu₂c p)) ≤ NU := by
      unfold NU staggeredCellC1Norm
      have ha := le_finsetSupNonneg (f := fun q => Real.sqrt (frobNormSq (dSu₂c q))) hp
      have hb := finsetSupNonneg_nonneg (cellHorizEdges R) (fun q => Real.sqrt (frobNormSq (dSu₁c q)))
      have hc := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1 + 1, q.2) - dSu₁c q)))
      have hd := finsetSupNonneg_nonneg (validGridNeighbors (cellHorizEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₁c (q.1, q.2 + 1) - dSu₁c q)))
      have he := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (1, 0))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1 + 1, q.2) - dSu₂c q)))
      have hf := finsetSupNonneg_nonneg (validGridNeighbors (cellVertEdges R) (0, 1))
        (fun q => Real.sqrt (frobNormSq (dSu₂c (q.1, q.2 + 1) - dSu₂c q)))
      nlinarith
    have heq : Real.sqrt (frobNormSq (dSu₂c p)) =
        (R : ℝ) * (L : ℝ) * Real.sqrt (frobNormSq (u (subcellShiftSite R c (p.1, p.2 + 1)) - u (subcellShiftSite R c p))) := by
      dsimp only [dSu₂c, discreteGradField]
      rw [← hshV p, sqrt_frobNormSq_smul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
    rw [heq] at h1
    rw [le_div_iff₀ (mul_pos hR_pos hL_pos)]; linarith
  -- Horizontal walk from `(a, y)` to `(b, y)` for `0 ≤ a ≤ b ≤ R` and `0 ≤ y ≤ R`
  have hwalkH : ∀ (y : ℤ) (a : ℤ) (k : ℕ), 0 ≤ y → y ≤ (R : ℤ) → 0 ≤ a → a + (k : ℤ) ≤ (R : ℤ) →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c (a + (k : ℤ), y)) - u (subcellShiftSite R c (a, y)))) ≤
        (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) := by
    intro y a k hy1 hy2 ha
    induction k with
    | zero =>
      intro _; simp [frobNormSq, frobInner]
    | succ k ih =>
      intro hk
      have hsplit : u (subcellShiftSite R c (a + ((k + 1 : ℕ) : ℤ), y)) - u (subcellShiftSite R c (a, y)) =
          (u (subcellShiftSite R c (a + (k : ℤ) + 1, y)) - u (subcellShiftSite R c (a + (k : ℤ), y))) +
          (u (subcellShiftSite R c (a + (k : ℤ), y)) - u (subcellShiftSite R c (a, y))) := by
        push_cast; abel
      rw [hsplit]
      have hmem : (a + (k : ℤ), y) ∈ cellHorizEdges R := by
        unfold cellHorizEdges
        exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩
      have h1 := sqrt_frobNormSq_add_le
        (u (subcellShiftSite R c (a + (k : ℤ) + 1, y)) - u (subcellShiftSite R c (a + (k : ℤ), y)))
        (u (subcellShiftSite R c (a + (k : ℤ), y)) - u (subcellShiftSite R c (a, y)))
      have h2 := hstepH (a + (k : ℤ), y) hmem
      have h3 := ih (by omega)
      push_cast; linarith
  have hwalkV : ∀ (x : ℤ) (a : ℤ) (k : ℕ), 0 ≤ x → x ≤ (R : ℤ) → 0 ≤ a → a + (k : ℤ) ≤ (R : ℤ) →
      Real.sqrt (frobNormSq (u (subcellShiftSite R c (x, a + (k : ℤ))) - u (subcellShiftSite R c (x, a)))) ≤
        (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) := by
    intro x a k hx1 hx2 ha
    induction k with
    | zero =>
      intro _; simp [frobNormSq, frobInner]
    | succ k ih =>
      intro hk
      have hsplit : u (subcellShiftSite R c (x, a + ((k + 1 : ℕ) : ℤ))) - u (subcellShiftSite R c (x, a)) =
          (u (subcellShiftSite R c (x, a + (k : ℤ) + 1)) - u (subcellShiftSite R c (x, a + (k : ℤ)))) +
          (u (subcellShiftSite R c (x, a + (k : ℤ))) - u (subcellShiftSite R c (x, a))) := by
        push_cast; abel
      rw [hsplit]
      have hmem : (x, a + (k : ℤ)) ∈ cellVertEdges R := by
        unfold cellVertEdges
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      have h1 := sqrt_frobNormSq_add_le
        (u (subcellShiftSite R c (x, a + (k : ℤ) + 1)) - u (subcellShiftSite R c (x, a + (k : ℤ))))
        (u (subcellShiftSite R c (x, a + (k : ℤ))) - u (subcellShiftSite R c (x, a)))
      have h2 := hstepV (x, a + (k : ℤ)) hmem
      have h3 := ih (by omega)
      push_cast; linarith
  unfold cellSites at hq₁ hq₂
  rcases Finset.mem_product.mp hq₁ with ⟨hx1, hy1⟩
  rcases Finset.mem_product.mp hq₂ with ⟨hx2, hy2⟩
  rcases Finset.mem_Icc.mp hx1 with ⟨hx1_lo, hx1_hi⟩
  rcases Finset.mem_Icc.mp hy1 with ⟨hy1_lo, hy1_hi⟩
  rcases Finset.mem_Icc.mp hx2 with ⟨hx2_lo, hx2_hi⟩
  rcases Finset.mem_Icc.mp hy2 with ⟨hy2_lo, hy2_hi⟩
  have hseg1 : Real.sqrt (frobNormSq (u (subcellShiftSite R c (q₂.1, q₁.2)) - u (subcellShiftSite R c q₁))) ≤
      (L : ℝ)⁻¹ * NU := by
    rcases le_total q₁.1 q₂.1 with hle | hle
    · set k : ℕ := (q₂.1 - q₁.1).toNat
      have hk : q₁.1 + (k : ℤ) = q₂.1 := by omega
      have hkr : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k ≤ R)
      have hw := hwalkH q₁.2 q₁.1 k hy1_lo hy1_hi hx1_lo (by omega)
      rw [hk] at hw
      have h1 : (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) ≤ (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hkr (by positivity)
      have h2 : (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) = (L : ℝ)⁻¹ * NU := by field_simp [hR_pos.ne']
      linarith
    · set k : ℕ := (q₁.1 - q₂.1).toNat
      have hk : q₂.1 + (k : ℤ) = q₁.1 := by omega
      have hkr : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k ≤ R)
      have hw := hwalkH q₁.2 q₂.1 k hy1_lo hy1_hi hx2_lo (by omega)
      rw [hk] at hw
      have hneg : u (subcellShiftSite R c (q₂.1, q₁.2)) - u (subcellShiftSite R c q₁) =
          -(u (subcellShiftSite R c q₁) - u (subcellShiftSite R c (q₂.1, q₁.2))) := by abel
      rw [hneg, sqrt_frobNormSq_neg]
      have h1 : (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) ≤ (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hkr (by positivity)
      have h2 : (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) = (L : ℝ)⁻¹ * NU := by field_simp [hR_pos.ne']
      linarith
  have hseg2 : Real.sqrt (frobNormSq (u (subcellShiftSite R c q₂) - u (subcellShiftSite R c (q₂.1, q₁.2)))) ≤
      (L : ℝ)⁻¹ * NU := by
    rcases le_total q₁.2 q₂.2 with hle | hle
    · set k : ℕ := (q₂.2 - q₁.2).toNat
      have hk : q₁.2 + (k : ℤ) = q₂.2 := by omega
      have hkr : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k ≤ R)
      have hw := hwalkV q₂.1 q₁.2 k hx2_lo hx2_hi hy1_lo (by omega)
      rw [hk] at hw
      have h1 : (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) ≤ (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hkr (by positivity)
      have h2 : (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) = (L : ℝ)⁻¹ * NU := by field_simp [hR_pos.ne']
      linarith
    · set k : ℕ := (q₁.2 - q₂.2).toNat
      have hk : q₂.2 + (k : ℤ) = q₁.2 := by omega
      have hkr : (k : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : k ≤ R)
      have hw := hwalkV q₂.1 q₂.2 k hx2_lo hx2_hi hy2_lo (by omega)
      rw [hk] at hw
      have hneg : u (subcellShiftSite R c q₂) - u (subcellShiftSite R c (q₂.1, q₁.2)) =
          -(u (subcellShiftSite R c (q₂.1, q₁.2)) - u (subcellShiftSite R c q₂)) := by abel
      rw [hneg, sqrt_frobNormSq_neg]
      have h1 : (k : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) ≤ (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) :=
        mul_le_mul_of_nonneg_right hkr (by positivity)
      have h2 : (R : ℝ) * (NU / ((R : ℝ) * (L : ℝ))) = (L : ℝ)⁻¹ * NU := by field_simp [hR_pos.ne']
      linarith
  have hsplit : u (subcellShiftSite R c q₂) - u (subcellShiftSite R c q₁) =
      (u (subcellShiftSite R c q₂) - u (subcellShiftSite R c (q₂.1, q₁.2))) +
      (u (subcellShiftSite R c (q₂.1, q₁.2)) - u (subcellShiftSite R c q₁)) := by abel
  rw [hsplit]
  have htri := sqrt_frobNormSq_add_le
    (u (subcellShiftSite R c q₂) - u (subcellShiftSite R c (q₂.1, q₁.2)))
    (u (subcellShiftSite R c (q₂.1, q₁.2)) - u (subcellShiftSite R c q₁))
  linarith

/-- On ANY subcell `c`, subtracting the corner anchor `u(R c)` makes `subcellSiteSup` at most `2 L⁻¹ N₁_c(d_S u)`! -/
public lemma subcell_u_osc_le_grad {N : ℕ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (c : Fin L × Fin L) (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ) :
    subcellSiteSup R L c (fun x => u x - u (subcellShiftSite R c (0, 0))) ≤
      2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have h0 : (0, 0) ∈ cellSites R := by
    unfold cellSites
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine finsetSupNonneg_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hL_pos.le)) (staggeredCellC1Norm_nonneg _ _ _)) ?_
  intro q hq
  exact subcell_u_diff_le_grad hR hL c u h0 hq

/-- On ANY boundary-touching subcell (`¬ interiorSubcell L c`) when `u = 0` on `cellBoundary (R * L)`,
`subcellSiteSup R L c u ≤ 2 L⁻¹ N₁_c(d_S u)` (NO constant subtraction needed)! -/
public lemma subcell_u_bdry_le_grad {N : ℕ} {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (c : Fin L × Fin L) (hnot : ¬ interiorSubcell L c)
    (u : LatticeSite → Matrix (Fin N) (Fin N) ℂ)
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0) :
    subcellSiteSup R L c u ≤
      2 * (L : ℝ)⁻¹ * staggeredCellC1Norm R
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  -- Pick a site `q₀ ∈ cellSites R` whose shifted site lies on `cellBoundary (R * L)`
  have hq0 : ∃ q₀ ∈ cellSites R, u (subcellShiftSite R c q₀) = 0 := by
    have hcases : c.1.1 = 0 ∨ c.1.1 + 1 = L ∨ c.2.1 = 0 ∨ c.2.1 + 1 = L := by
      unfold interiorSubcell at hnot; have h1 := c.1.2; have h2 := c.2.2; omega
    have hmem_site : ∀ x y : ℤ, 0 ≤ x → x ≤ (R : ℤ) → 0 ≤ y → y ≤ (R : ℤ) →
        (x, y) ∈ cellSites R := fun x y hx1 hx2 hy1 hy2 =>
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hx2⟩, Finset.mem_Icc.mpr ⟨hy1, hy2⟩⟩
    have hmem_big : ∀ q ∈ cellSites R, subcellShiftSite R c q ∈ cellSites (R * L) := fun q hq => by
      unfold cellSites at hq; rcases Finset.mem_product.mp hq with ⟨h1, h2⟩
      rcases Finset.mem_Icc.mp h1 with ⟨a1, b1⟩; rcases Finset.mem_Icc.mp h2 with ⟨a2, b2⟩
      unfold subcellShiftSite cellSites; have hc1 := c.1.2; have hc2 := c.2.2
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, Finset.mem_Icc.mpr ⟨by omega, ?_⟩⟩
      · push_cast; nlinarith
      · push_cast; nlinarith
    rcases hcases with h | h | h | h
    · refine ⟨(0, 0), hmem_site 0 0 le_rfl (by omega) le_rfl (by omega), hbdry _ ?_⟩
      exact Finset.mem_filter.mpr ⟨hmem_big _ (hmem_site 0 0 le_rfl (by omega) le_rfl (by omega)),
        Or.inl (by unfold subcellShiftSite; simp [h])⟩
    · refine ⟨((R : ℤ), 0), hmem_site (R : ℤ) 0 (by omega) le_rfl le_rfl (by omega), hbdry _ ?_⟩
      exact Finset.mem_filter.mpr ⟨hmem_big _ (hmem_site (R : ℤ) 0 (by omega) le_rfl le_rfl (by omega)),
        Or.inr (Or.inl (by unfold subcellShiftSite; dsimp only; push_cast; nlinarith))⟩
    · refine ⟨(0, 0), hmem_site 0 0 le_rfl (by omega) le_rfl (by omega), hbdry _ ?_⟩
      exact Finset.mem_filter.mpr ⟨hmem_big _ (hmem_site 0 0 le_rfl (by omega) le_rfl (by omega)),
        Or.inr (Or.inr (Or.inl (by unfold subcellShiftSite; simp [h])))⟩
    · refine ⟨(0, (R : ℤ)), hmem_site 0 (R : ℤ) le_rfl (by omega) (by omega) le_rfl, hbdry _ ?_⟩
      exact Finset.mem_filter.mpr ⟨hmem_big _ (hmem_site 0 (R : ℤ) le_rfl (by omega) (by omega) le_rfl),
        Or.inr (Or.inr (Or.inr (by unfold subcellShiftSite; dsimp only; push_cast; nlinarith)))⟩
  rcases hq0 with ⟨q₀, hq₀_mem, hq₀_zero⟩
  refine finsetSupNonneg_le_of_forall
    (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hL_pos.le)) (staggeredCellC1Norm_nonneg _ _ _)) ?_
  intro q hq
  have hd := subcell_u_diff_le_grad hR hL c u hq₀_mem hq
  rwa [hq₀_zero, sub_zero] at hd

/-- **UNIFORM `E_c(u)` FROBENIUS BOUND ACROSS ALL `L²` SUBCELLS (`v1.tex:445–470`)**:
combines `subcellSqrtResidual_interior_frob_le` (on `interiorSubcell L c`, subtracting `U₀ = u(R c)`)
AND `subcellSqrtResidual_frob_le` + `subcell_u_bdry_le_grad` (on boundary-touching subcells where
`u = 0` on `cellBoundary (R * L)`), giving ONE uniform `[Liu, Prop. 5.1]` bound on
`√(realFrobNormSq (subcellSqrtDeriv M C h T u hu ω_ring c - [adMatrix M T (u(R c)), C_c]))`
proportional to `L⁻¹ * staggeredCellC1Norm R (d_S u)_c` on EVERY subcell `c : Fin L × Fin L`! -/
public theorem subcellSqrtResidual_frob_le_of_liu_5_1
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M) (hLiu : LiuMomentBound) :
    ∃ C_8 C_2 : ℝ, 0 < C_8 ∧ 0 < C_2 ∧
      ∀ (β h : ℝ), 0 < β → 0 ≤ h → ∀ (R L : ℕ), 1 ≤ R → 1 ≤ L →
      ∀ (C : PinnedCellData M β (R * L))
        (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (_hskew : ∀ a, (T a)ᴴ = -T a)
        (_horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
        (_hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
        (_hspan : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
          Xᴴ = -X → (∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • X)) →
          X ∈ Submodule.span ℝ (Set.range T))
        (_hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
        (_hsup : concretePinnedHessianSup M β R ≤ h)
        (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
        (hu : ∀ x, IsInLieAlg M (u x))
        (_hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
        (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L),
        let dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
        let dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
        let L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
        let M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
        let H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
        let Cc := subcellSqrtMat M C h T ω_ring c
        let Ac := adMatrix M T (u (subcellShiftSite R c (0, 0)))
        let Ec := subcellSqrtDeriv M C h T u hu ω_ring c - (Ac * Cc - Cc * Ac)
        Real.sqrt (realFrobNormSq Ec) ≤
          (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc) *
            ((L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c) := by
  obtain ⟨C_8, hC8_pos, hd1_bd⟩ := abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1 M hM hLiu
  obtain ⟨C_2, hC2_pos, hH_bd⟩ := abs_pinnedCellFieldHessianBilin_le_of_liu_5_1 M hM hLiu
  refine ⟨C_8, C_2, hC8_pos, hC2_pos, fun β h hβ hh R L hR hL C T hskew horth hexp hspan hclosed hsup
      u hu hbdry ω_ring c => ?_⟩
  set dSu₁c := fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q)
  set dSu₂c := fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q)
  set L8 : ℝ := C_8 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))
  set M_sc : ℝ := 4 * β * Real.sqrt (M.repDim : ℝ) + L8
  set H_sc : ℝ := β + (C_2 * (1 + β * (M.repDim : ℝ)) * Real.log (2 + (R : ℝ))) ^ 2
  set G_n : ℝ := (L : ℝ)⁻¹ * staggeredCellC1Norm R dSu₁c dSu₂c
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hL)
  have hlog_nn : 0 ≤ Real.log (2 + (R : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
    linarith)
  have hMsc_nn : 0 ≤ M_sc := by positivity
  have hHsc_nn : 0 ≤ H_sc := by positivity
  have hGn_nn : 0 ≤ G_n := mul_nonneg (inv_nonneg.mpr hL_pos.le) (staggeredCellC1Norm_nonneg R dSu₁c dSu₂c)
  -- Helper: `staggeredCellC1Norm R` of a constant basis pair `basisPair T (finProdFinEquiv.symm i)` is `≤ 1`!
  have hbasis_norm : ∀ i : Fin (2 * M.dim),
      staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) ≤ 1 := by
    intro i
    unfold staggeredCellC1Norm basisPair
    set μ := (finProdFinEquiv.symm i).1
    set a := (finProdFinEquiv.symm i).2
    have hTa : Real.sqrt (frobNormSq (T a)) = 1 := by
      unfold frobNormSq; simp only [horth a a, ↓reduceIte, Real.sqrt_one]
    have h0 : Real.sqrt (frobNormSq (0 : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)) = 0 := by
      simp [frobNormSq, frobInner]
    have hdiff0 : ∀ (A : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (s : Finset LatticeSite),
        finsetSupNonneg s (fun _ => Real.sqrt (frobNormSq (A - A))) = 0 := fun A s => by
      simp_rw [sub_self, h0]; unfold finsetSupNonneg; split_ifs with h
      · exact max_eq_left (Finset.sup'_le h _ fun _ _ => le_rfl)
      · rfl
    rw [hdiff0, hdiff0, hdiff0, hdiff0]
    by_cases hμ : μ = 0
    · simp only [hμ, ↓reduceIte, hTa, h0]
      have h1 : finsetSupNonneg (cellHorizEdges R) (fun _ => (1 : ℝ)) ≤ 1 :=
        finsetSupNonneg_le_of_forall (by norm_num) fun _ _ => le_rfl
      have h2 : finsetSupNonneg (cellVertEdges R) (fun _ => (0 : ℝ)) ≤ 0 :=
        finsetSupNonneg_le_of_forall le_rfl fun _ _ => le_rfl
      linarith
    · simp only [hμ, ↓reduceIte, hTa, h0]
      have h1 : finsetSupNonneg (cellHorizEdges R) (fun _ => (0 : ℝ)) ≤ 0 :=
        finsetSupNonneg_le_of_forall le_rfl fun _ _ => le_rfl
      have h2 : finsetSupNonneg (cellVertEdges R) (fun _ => (1 : ℝ)) ≤ 1 :=
        finsetSupNonneg_le_of_forall (by norm_num) fun _ _ => le_rfl
      linarith
  have hbasis_lie : ∀ i : Fin (2 * M.dim),
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).1 ∧
      IsInLieAlg M (basisPair T (finProdFinEquiv.symm i)).2 := fun i => by
    unfold basisPair
    have hT : IsInLieAlg M (T (finProdFinEquiv.symm i).2) :=
      ⟨hskew _, hexp _⟩
    have h0 : IsInLieAlg M 0 := ⟨by simp, fun _ => ⟨1, by simp⟩⟩
    split_ifs <;> exact ⟨by assumption, by assumption⟩
  have hlie_sub : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X - Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.sub_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_add : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (X + Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.add_mem _ (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  have hlie_smul : ∀ (r : ℝ) X, IsInLieAlg M X → IsInLieAlg M ((r : ℂ) • X) := fun r X hX =>
    mem_span_isInLieAlg M T hskew horth hexp (Submodule.smul_mem _ r (hspan X hX.1 hX.2))
  have hlie_ad : ∀ X Y, IsInLieAlg M X → IsInLieAlg M Y → IsInLieAlg M (matAd X Y) := fun X Y hX hY =>
    mem_span_isInLieAlg M T hskew horth hexp (matAd_mem_span_of_closed T hclosed (hspan X hX.1 hX.2) (hspan Y hY.1 hY.2))
  -- Frobenius norm from entrywise bound `|A i j| ≤ B`: `√(realFrobNormSq A) ≤ (2 * M.dim) * B`
  have hfrob_entry : ∀ (A : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) (B : ℝ),
      0 ≤ B → (∀ i j, |A i j| ≤ B) → Real.sqrt (realFrobNormSq A) ≤ (2 * (M.dim : ℝ)) * B := by
    intro A B hB hent
    have hle : realFrobNormSq A ≤ ((2 * (M.dim : ℝ)) * B) ^ 2 := by
      unfold realFrobNormSq realFrobInner
      calc (∑ i : Fin (2 * M.dim), ∑ j : Fin (2 * M.dim), A i j * A i j)
          ≤ ∑ _i : Fin (2 * M.dim), ∑ _j : Fin (2 * M.dim), B ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := pow_le_pow_left₀ (abs_nonneg _) (hent i j) 2
            rw [sq_abs] at h1; linarith [show A i j * A i j = A i j ^ 2 by ring]
        _ = ((2 * (M.dim : ℝ)) * B) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hs := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (by positivity)] at hs
  -- Split on `interiorSubcell L c` vs boundary-touching subcell!
  by_cases hc : interiorSubcell L c
  · -- Case 1: Interior subcell (`w = u - U₀`)
    set U₀ := u (subcellShiftSite R c (0, 0))
    set w : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ := fun x => u x - U₀
    have hw : ∀ x, IsInLieAlg M (w x) := fun x => hlie_sub _ _ (hu x) (hu _)
    have hres := subcellSqrtResidual_interior_frob_le M hM hβ hh hR C T hskew horth hexp hspan hsup
      u hu c hc U₀ (hu _) hw ω_ring
    have h2E : 2 * Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T u hu ω_ring c -
        (adMatrix M T U₀ * subcellSqrtMat M C h T ω_ring c -
         subcellSqrtMat M C h T ω_ring c * adMatrix M T U₀))) ≤
        Real.sqrt (realFrobNormSq (subcellHessianDeriv M C T w hw ω_ring c)) := by
      have hs := Real.sqrt_le_sqrt hres
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4] at hs
    have hdSw_eq : discreteGradField (R * L) w = discreteGradField (R * L) u := by
      unfold discreteGradField; ext p i j <;> simp [w]
    have hent : ∀ i j : Fin (2 * M.dim),
        |subcellHessianDeriv M C T w hw ω_ring c i j| ≤ 96 * M_sc * (1 + M_sc ^ 2) * G_n := by
      intro i j
      have hmatch := subcell_hmatch_of_interior hR c hc w
      have hcell_eq : (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) =
          fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
        funext ω; simp only [cellHessianMat, Matrix.of_apply]
        exact (pinnedCellFieldHessianBilin_const M _ _ _ _ _).symm
      unfold subcellHessianDeriv
      change |ringDeriv M w hw (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring| ≤ _
      rw [hcell_eq]
      have hbd := hd1_bd β hβ R L hR hL C c w
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
        hw hmatch (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
        (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
        (fun e => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (fun e => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (fun e => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (fun e => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hw _) (hw _))))
        (fun e => hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _)))
        (fun e => hlie_smul _ _ (hlie_sub _ _ (hw _) (hw _))) ω_ring
      have hosc' : subcellSiteSup R L c w ≤ 2 * G_n := by
        have h := subcell_u_osc_le_grad hR hL c u
        dsimp only [G_n, w]; linarith only [h]
      have hbi := hbasis_norm i
      have hbj := hbasis_norm j
      have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
        have hmul := mul_le_mul hbi hbj
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) (by norm_num)
        linarith only [hmul]
      rw [hdSw_eq] at hbd
      have hsum3 : subcellSiteSup R L c w + G_n ≤ 3 * G_n := by linarith only [hosc']
      have hprod : 32 * M_sc * (1 + M_sc ^ 2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) *
          (subcellSiteSup R L c w + G_n) ≤ 96 * M_sc * (1 + M_sc ^ 2) * G_n := by
        have hpos1 : 0 ≤ 32 * M_sc * (1 + M_sc ^ 2) := by positivity
        have hm1 : 32 * M_sc * (1 + M_sc ^ 2) *
            (staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
             staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) ≤
            32 * M_sc * (1 + M_sc ^ 2) := by
          have := mul_le_mul_of_nonneg_left h1 hpos1; linarith only [this]
        have hm2 := mul_le_mul hm1 hsum3 (add_nonneg (subcellSiteSup_nonneg R L c w) hGn_nn) hpos1
        linarith only [hm2]
      exact le_trans hbd hprod
    have hfn := hfrob_entry (subcellHessianDeriv M C T w hw ω_ring c) (96 * M_sc * (1 + M_sc ^ 2) * G_n)
      (by positivity) hent
    have hcomm_nn : 0 ≤ (2 * (M.dim : ℝ)) * (8 * (2 * (M.dim : ℝ)) * H_sc) * G_n := by positivity
    change Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T u hu ω_ring c -
        (adMatrix M T U₀ * subcellSqrtMat M C h T ω_ring c -
         subcellSqrtMat M C h T ω_ring c * adMatrix M T U₀))) ≤
      (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc) * G_n
    linarith
  · -- Case 2: Boundary-touching subcell (`u = 0` on `cellBoundary (R * L)`)
    set U₀ := u (subcellShiftSite R c (0, 0))
    have hres := subcellSqrtResidual_frob_le M hM hβ hh hR C T hskew horth hexp hsup u hu
      (adMatrix M T U₀) ω_ring c
    have h2E : 2 * Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T u hu ω_ring c -
        (adMatrix M T U₀ * subcellSqrtMat M C h T ω_ring c -
         subcellSqrtMat M C h T ω_ring c * adMatrix M T U₀))) ≤
        Real.sqrt (realFrobNormSq (subcellHessianDeriv M C T u hu ω_ring c -
          (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T -
           cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀))) := by
      have hs := Real.sqrt_le_sqrt hres
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hs
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4] at hs
    have htri := sqrt_realFrobNormSq_sub_le (subcellHessianDeriv M C T u hu ω_ring c)
      (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T -
       cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀)
    have hbdry_u : subcellSiteSup R L c u ≤ 2 * G_n := by
      have h := subcell_u_bdry_le_grad hR hL c hc u hbdry
      dsimp only [G_n]; linarith only [h]
    -- Bound `‖∂_u H_c‖_HS` directly via `abs_subcellFieldHessianBilin_deriv_le_of_liu_5_1`
    have hent_dH : ∀ i j : Fin (2 * M.dim),
        |subcellHessianDeriv M C T u hu ω_ring c i j| ≤ 96 * M_sc * (1 + M_sc ^ 2) * G_n := by
      intro i j
      have hmatch := subcell_hmatch_of_bdry hR hL c u hbdry
      have hcell_eq : (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) =
          fun ω => pinnedCellFieldHessianBilin M (restrictSubcell C ω c)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) := by
        funext ω; simp only [cellHessianMat, Matrix.of_apply]
        exact (pinnedCellFieldHessianBilin_const M _ _ _ _ _).symm
      unfold subcellHessianDeriv
      change |ringDeriv M u hu (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring| ≤ _
      rw [hcell_eq]
      have hbd := hd1_bd β hβ R L hR hL C c u
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
        hu hmatch (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
        (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
        (fun e => hlie_ad _ _ (hbasis_lie i).1 (hlie_smul _ _ (hlie_add _ _ (hu _) (hu _))))
        (fun e => hlie_ad _ _ (hbasis_lie i).2 (hlie_smul _ _ (hlie_add _ _ (hu _) (hu _))))
        (fun e => hlie_ad _ _ (hbasis_lie j).1 (hlie_smul _ _ (hlie_add _ _ (hu _) (hu _))))
        (fun e => hlie_ad _ _ (hbasis_lie j).2 (hlie_smul _ _ (hlie_add _ _ (hu _) (hu _))))
        (fun e => hlie_smul _ _ (hlie_sub _ _ (hu _) (hu _)))
        (fun e => hlie_smul _ _ (hlie_sub _ _ (hu _) (hu _))) ω_ring
      have hbi := hbasis_norm i
      have hbj := hbasis_norm j
      have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
        have hmul := mul_le_mul hbi hbj
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) (by norm_num)
        linarith only [hmul]
      have hsum3 : subcellSiteSup R L c u + G_n ≤ 3 * G_n := by linarith only [hbdry_u]
      have hprod : 32 * M_sc * (1 + M_sc ^ 2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) *
          (subcellSiteSup R L c u + G_n) ≤ 96 * M_sc * (1 + M_sc ^ 2) * G_n := by
        have hpos1 : 0 ≤ 32 * M_sc * (1 + M_sc ^ 2) := by positivity
        have hm1 : 32 * M_sc * (1 + M_sc ^ 2) *
            (staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
             staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
              (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) ≤
            32 * M_sc * (1 + M_sc ^ 2) := by
          have := mul_le_mul_of_nonneg_left h1 hpos1; linarith only [this]
        have hm2 := mul_le_mul hm1 hsum3 (add_nonneg (subcellSiteSup_nonneg R L c u) hGn_nn) hpos1
        linarith only [hm2]
      exact le_trans hbd hprod
    have hnorm_dH := hfrob_entry (subcellHessianDeriv M C T u hu ω_ring c) (96 * M_sc * (1 + M_sc ^ 2) * G_n)
      (by positivity) hent_dH
    -- Bound `‖[adMatrix M T U₀, H_c]‖_HS ≤ 2 * ‖adMatrix M T U₀‖_HS * ‖H_c‖_HS`
    have hU0_le : Real.sqrt (frobNormSq U₀) ≤ 2 * G_n := by
      have h0 : (0, 0) ∈ cellSites R := by
        unfold cellSites
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      exact le_trans (le_subcellSiteSup (R := R) (L := L) (c := c) (u := u) h0) hbdry_u
    have hent_A : ∀ i j : Fin (2 * M.dim), |adMatrix M T U₀ i j| ≤ 4 * G_n := by
      intro i j
      simp only [adMatrix, Matrix.of_apply]
      split_ifs with hμ
      · have h1 := abs_frobInner_le_sqrt_mul (T (finProdFinEquiv.symm i).2) (matAd U₀ (T (finProdFinEquiv.symm j).2))
        have hTa : ∀ a, Real.sqrt (frobNormSq (T a)) = 1 := fun a => by
          unfold frobNormSq; simp only [horth a a, ↓reduceIte, Real.sqrt_one]
        have h2 := sqrt_frobNormSq_matAd_le U₀ (T (finProdFinEquiv.symm j).2)
        rw [hTa (finProdFinEquiv.symm i).2] at h1
        rw [hTa (finProdFinEquiv.symm j).2] at h2
        linarith only [h1, h2, hU0_le]
      · rw [abs_zero]; positivity
    have hnorm_A := hfrob_entry (adMatrix M T U₀) (4 * G_n) (by positivity) hent_A
    have hent_H : ∀ i j : Fin (2 * M.dim),
        |cellHessianMat M (restrictSubcell C ω_ring c) T i j| ≤ H_sc := by
      intro i j
      simp only [cellHessianMat, Matrix.of_apply]
      rw [← pinnedCellFieldHessianBilin_const]
      have hb := hH_bd β hβ R hR (restrictSubcell C ω_ring c)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm i)).2)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
        (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)
        (fun _ => (hbasis_lie i).1) (fun _ => (hbasis_lie i).2)
        (fun _ => (hbasis_lie j).1) (fun _ => (hbasis_lie j).2)
      have hbi := hbasis_norm i; have hbj := hbasis_norm j
      have h1 : staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm i)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm i)).2) *
          staggeredCellC1Norm R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2) ≤ 1 := by
        have hmul := mul_le_mul hbi hbj
          (staggeredCellC1Norm_nonneg R (fun _ => (basisPair T (finProdFinEquiv.symm j)).1)
            (fun _ => (basisPair T (finProdFinEquiv.symm j)).2)) (by norm_num)
        linarith only [hmul]
      have h2 := mul_le_mul_of_nonneg_left h1 hHsc_nn
      linarith only [hb, h2]
    have hnorm_H := hfrob_entry (cellHessianMat M (restrictSubcell C ω_ring c) T) H_sc hHsc_nn hent_H
    have hcomm_bd : Real.sqrt (realFrobNormSq (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T -
        cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀)) ≤
        2 * ((2 * (M.dim : ℝ)) * (4 * G_n)) * ((2 * (M.dim : ℝ)) * H_sc) := by
      have ht := sqrt_realFrobNormSq_sub_le
        (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T)
        (cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀)
      have hm1 : Real.sqrt (realFrobNormSq (adMatrix M T U₀ * cellHessianMat M (restrictSubcell C ω_ring c) T)) ≤
          Real.sqrt (realFrobNormSq (adMatrix M T U₀)) * Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω_ring c) T)) := by
        rw [← Real.sqrt_mul (realFrobNormSq_nonneg _)]; exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le _ _)
      have hm2 : Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω_ring c) T * adMatrix M T U₀)) ≤
          Real.sqrt (realFrobNormSq (adMatrix M T U₀)) * Real.sqrt (realFrobNormSq (cellHessianMat M (restrictSubcell C ω_ring c) T)) := by
        rw [mul_comm (Real.sqrt (realFrobNormSq (adMatrix M T U₀))), ← Real.sqrt_mul (realFrobNormSq_nonneg _)]
        exact Real.sqrt_le_sqrt (realFrobNormSq_mul_le _ _)
      have hprod := mul_le_mul hnorm_A hnorm_H (Real.sqrt_nonneg _) (by positivity)
      linarith only [ht, hm1, hm2, hprod]
    have halg : 2 * (M.dim : ℝ) * (96 * M_sc * (1 + M_sc ^ 2) * G_n) +
        2 * (2 * (M.dim : ℝ) * (4 * G_n)) * (2 * (M.dim : ℝ) * H_sc) ≤
        2 * ((2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc) * G_n) := by
      have hdiff : 2 * ((2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc) * G_n) -
          (2 * (M.dim : ℝ) * (96 * M_sc * (1 + M_sc ^ 2) * G_n) +
           2 * (2 * (M.dim : ℝ) * (4 * G_n)) * (2 * (M.dim : ℝ) * H_sc)) =
          32 * (M.dim : ℝ) ^ 2 * G_n * H_sc := by ring
      have hnn : 0 ≤ 32 * (M.dim : ℝ) ^ 2 * G_n * H_sc := by positivity
      linarith only [hdiff, hnn]
    change Real.sqrt (realFrobNormSq (subcellSqrtDeriv M C h T u hu ω_ring c -
        (adMatrix M T U₀ * subcellSqrtMat M C h T ω_ring c -
         subcellSqrtMat M C h T ω_ring c * adMatrix M T U₀))) ≤
      (2 * (M.dim : ℝ)) * (48 * M_sc * (1 + M_sc ^ 2) + 8 * (2 * (M.dim : ℝ)) * H_sc) * G_n
    linarith only [h2E, htri, hnorm_dH, hcomm_bd, halg]

end PCMMassGap
