-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import PCMMassGap.Defs.Core
public import PCMMassGap.Defs.ExternalInputs
public import PCMMassGap.Defs.ApprovedExternalInputs
public import PCMMassGap.Proofs.CellSubcellDecomp
public import PCMMassGap.Proofs.CellDisintegration
public import PCMMassGap.Proofs.RingGaussianBridge
public import PCMMassGap.Proofs.ConcreteScoreDeriv
public import PCMMassGap.Proofs.ConcreteJointScore
public import PCMMassGap.Proofs.ConcreteScoreAlgebra29
public import PCMMassGap.Proofs.ConcreteEqDerivAndCellBounds29
public import PCMMassGap.Proofs.ConcreteSmoothPoly29
public import PCMMassGap.Proofs.CellSqrtAndNoise
public import PCMMassGap.Proofs.ScreeningAnalysisV8
public import PCMMassGap.Proofs.HalfAnnulusAndCutoff
public import PCMMassGap.Proofs.OrderedScoreMomentBridge

/-!
# Section 2.2–2.3 Concrete `eq:deriv` on `concreteScoreDerivAlgebra`, Sylvester Square-Root Bounds & Physical Paired-Mode Directions

Connects `ConcreteSmoothPoly29.concreteScoreDerivAlgebra` directly to the concrete analytical
calculus of Sections 2.2–2.3 (`v1.tex:264–486`):
1. **Exact `jointDeriv_jointCurrentOfField_eq` (`eq:deriv` on `concreteScoreDerivAlgebra`):**
   computes `jointDeriv M C h T u hu u_anc dSu_anc (jointCurrentOfField M C h T F₁ F₂ F_anc)`
   directly with `dC := subcellSqrtDeriv` (the actual `ringDeriv` of `subcellSqrtMat`, NOT an
   arbitrary parameter), applying `hasDerivAt_ringFieldCurrent_ringRot`, `ringSmooth_subcellSqrtMat`,
   and `ConcreteEqDerivAndCellBounds29.joint_eq_deriv_exact_split`!
2. **Exact Sylvester square-root derivative equation & Frobenius bound (`subcellSqrtDeriv_sylvester_eq`,
   `subcellSqrtResidual_frob_le`):**
   differentiates `C_c(ω)² = (h + 1) I - H_c(ω)` along `ringRotFlow M u hu t ω_ring` to prove
   `C_c * dC_c + dC_c * C_c = -dH_c` and
   `4 * realFrobNormSq (dC_c - [A_c, C_c]) ≤ realFrobNormSq (dH_c - [A_c, H_c])`!
3. **Physical paired-mode potentials & `ConcreteRotDir` (`physModeF`, `physModeG`, `v1.tex:264–283`):**
   defines the real paired potentials (`f: √2 cos / sin`, `g: √2 sin / (-cos)`), proves exact boundary
   vanishing (`cutoffChiReal = 0` on `cellBoundary (R * L)`) and `IsInLieAlg`, constructs
   `physModeRotDirF` / `physModeRotDirG`, and defines the opposite-phase leading contact vectors
   `physContactU` (`(-sin) / cos`) and `physContactV` (`cos / sin`).
-/

@[expose] public section

namespace PCMMassGap

open scoped BigOperators Matrix
open MeasureTheory ProbabilityTheory

/-! ### 1. Actual `ringDeriv` of `subcellSqrtMat` & `cellHessianMat`, Exact `eq:deriv` Split -/

/-- Exact directional ring derivative `∂_u C_c` of `subcellSqrtMat M C h T` along `ringRotFlow`. -/
noncomputable def subcellSqrtDeriv (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L)) (h : ℝ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    ringDeriv M u hu (fun ω => subcellSqrtMat M C h T ω c i j) ω_ring

/-- Exact directional ring derivative `∂_u H_c` of `cellHessianMat M (restrictSubcell C · c) T`. -/
noncomputable def subcellHessianDeriv (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
  Matrix.of fun i j =>
    ringDeriv M u hu (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring

/-- `subcellSqrtDeriv` is symmetric (`(∂_u C_c)ᵀ = ∂_u C_c`) since `subcellSqrtMat` is symmetric. -/
public lemma subcellSqrtDeriv_symm (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L)
    (i j : Fin (2 * M.dim)) :
    subcellSqrtDeriv M C h T u hu ω_ring c i j =
      subcellSqrtDeriv M C h T u hu ω_ring c j i := by
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  unfold subcellSqrtDeriv ringDeriv
  simp only [Matrix.of_apply]
  congr 1; funext t
  have hsym := (hspec.1 (ringRotFlow M u hu t ω_ring)).eq
  have h1 := congrFun (congrFun hsym j) i
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-- `RingSmooth` holds for every entry of `cellHessianMat M (restrictSubcell C · c) T`. -/
public lemma ringSmooth_cellHessianMat (M : PCMGroupRep) {β : ℝ} {R L : ℕ}
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L) (i j : Fin (2 * M.dim)) :
    RingSmooth M R L (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) := by
  unfold cellHessianMat pinnedCellHessianBilin
  simp only [Matrix.of_apply]
  exact ringSmooth_mul M R L (ringSmooth_const M R L _)
    (ringSmooth_sub M R L
      (ringSmooth_subcellHessian M C c _ _)
      (ringSmooth_subcellHessian M C c _ _))

/-- Exact Sylvester equation for the actual directional derivative `∂_u C_c` (`v1.tex:430–440`):
`C_c * (∂_u C_c) + (∂_u C_c) * C_c = -(∂_u H_c)`! -/
public theorem subcellSqrtDeriv_sylvester_eq
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    subcellSqrtMat M C h T ω_ring c * subcellSqrtDeriv M C h T u hu ω_ring c +
      subcellSqrtDeriv M C h T u hu ω_ring c * subcellSqrtMat M C h T ω_ring c =
      -subcellHessianDeriv M C T u hu ω_ring c := by
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, subcellSqrtDeriv,
    subcellHessianDeriv, Matrix.of_apply]
  have hdC : ∀ a b : Fin (2 * M.dim),
      HasDerivAt (fun t : ℝ => subcellSqrtMat M C h T (ringRotFlow M u hu t ω_ring) c a b)
        (ringDeriv M u hu (fun ω => subcellSqrtMat M C h T ω c a b) ω_ring) 0 := fun a b => by
    have hsm := ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup c a b
    have h := ringSmooth_hasDerivAt_ringRot M u hu hsm ω_ring 0
    simpa [ringRotFlow_zero] using h
  have hdH : HasDerivAt
      (fun t : ℝ => cellHessianMat M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) T i j)
      (ringDeriv M u hu (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring) 0 := by
    have hsm := ringSmooth_cellHessianMat M C T c i j
    have h := ringSmooth_hasDerivAt_ringRot M u hu hsm ω_ring 0
    simpa [ringRotFlow_zero] using h
  have hLHS_deriv : HasDerivAt
      (fun t : ℝ => ∑ k : Fin (2 * M.dim),
        subcellSqrtMat M C h T (ringRotFlow M u hu t ω_ring) c i k *
        subcellSqrtMat M C h T (ringRotFlow M u hu t ω_ring) c k j)
      (∑ k : Fin (2 * M.dim),
        (ringDeriv M u hu (fun ω => subcellSqrtMat M C h T ω c i k) ω_ring *
          subcellSqrtMat M C h T ω_ring c k j +
         subcellSqrtMat M C h T ω_ring c i k *
          ringDeriv M u hu (fun ω => subcellSqrtMat M C h T ω c k j) ω_ring)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hm := (hdC i k).fun_mul (hdC k j)
    simpa [ringRotFlow_zero] using hm
  have hRHS_deriv : HasDerivAt
      (fun t : ℝ => ((h + 1) • (1 : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) -
        cellHessianMat M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) T) i j)
      (-ringDeriv M u hu (fun ω => cellHessianMat M (restrictSubcell C ω c) T i j) ω_ring) 0 := by
    simpa only [Matrix.sub_apply, zero_sub] using (hasDerivAt_const (0 : ℝ) _).fun_sub hdH
  have hfun_eq :
      (fun t : ℝ => ∑ k : Fin (2 * M.dim),
        subcellSqrtMat M C h T (ringRotFlow M u hu t ω_ring) c i k *
        subcellSqrtMat M C h T (ringRotFlow M u hu t ω_ring) c k j) =
      fun t : ℝ => ((h + 1) • (1 : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ) -
        cellHessianMat M (restrictSubcell C (ringRotFlow M u hu t ω_ring) c) T) i j := by
    funext t
    have hsq := hspec.2.1 (ringRotFlow M u hu t ω_ring)
    have h1 := congrFun (congrFun hsq i) j
    simpa only [Matrix.mul_apply, subcellCovMat] using h1
  rw [hfun_eq] at hLHS_deriv
  have heq := hLHS_deriv.unique hRHS_deriv
  rw [Finset.sum_add_distrib] at heq
  linarith

/-- Exact commutator-residual Frobenius bound for the actual `∂_u C_c` (`v1.tex:430–440`):
`4 * ‖∂_u C_c - [A_c, C_c]‖_HS² ≤ ‖∂_u H_c - [A_c, H_c]‖_HS²`! -/
public theorem subcellSqrtResidual_frob_le
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (A_c : Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ)
    (ω_ring : {x // x ∈ ringSites R L} → M.G) (c : Fin L × Fin L) :
    let Cc := subcellSqrtMat M C h T ω_ring c
    let Hc := cellHessianMat M (restrictSubcell C ω_ring c) T
    let dC := subcellSqrtDeriv M C h T u hu ω_ring c
    let dH := subcellHessianDeriv M C T u hu ω_ring c
    4 * realFrobNormSq (dC - (A_c * Cc - Cc * A_c)) ≤
      realFrobNormSq (dH - (A_c * Hc - Hc * A_c)) := by
  have hspec := subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  have hsylv := subcellSqrtDeriv_sylvester_eq M hM hβ hh hR C T hskew horth hexp hsup u hu ω_ring c
  have hCge : ∀ x : Fin (2 * M.dim) → ℝ,
      (∑ i : Fin (2 * M.dim), x i ^ 2) ≤
        ∑ i : Fin (2 * M.dim), x i * ((subcellSqrtMat M C h T ω_ring c).mulVec x i) := fun x => by
    have h1 := hspec.2.2.1 ω_ring x
    simpa only [dotProduct, sq] using h1
  exact (sqrt_deriv_comm_split (h + 1) (subcellSqrtMat M C h T ω_ring c)
    (cellHessianMat M (restrictSubcell C ω_ring c) T) A_c
    (subcellSqrtDeriv M C h T u hu ω_ring c)
    (subcellHessianDeriv M C T u hu ω_ring c)
    (hspec.1 ω_ring) hCge (hspec.2.1 ω_ring) hsylv).2

/-- **Exact concrete `eq:deriv` on `jointCurrentOfField` / `concreteScoreDerivAlgebra`** (`v1.tex:360`):
computes `jointDeriv M C h T u hu u_anc dSu_anc (jointCurrentOfField M C h T F₁ F₂ F_anc) p`
EXACTLY with `dC := subcellSqrtDeriv` (the actual `ringDeriv` of `subcellSqrtMat`)! -/
public theorem jointDeriv_jointCurrentOfField_eq
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    (u : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu : ∀ x, IsInLieAlg M (u x))
    (hbdry : ∀ x ∈ cellBoundary (R * L), u x = 0)
    (u_anc : Fin L × Fin L → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hu_anc_skew : ∀ c, (u_anc c)ᴴ = -u_anc c)
    (dSu_anc F_anc BuF_anc : Fin L × Fin L → Fin 2 × Fin M.dim → ℝ)
    (F₁ F₂ : LatticeSite → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (p : ({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ)) :
    let v_mat : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => subcellSqrtMat M C h T p.1 c
    let Ac : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => adMatrix M T (u_anc c)
    let Ec : Fin L × Fin L → Matrix (Fin (2 * M.dim)) (Fin (2 * M.dim)) ℝ :=
      fun c => subcellSqrtDeriv M C h T u hu p.1 c - (Ac c * v_mat c - v_mat c * Ac c)
    let n_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c i => p.2 (c, finProdFinEquiv.symm i)
    let f_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (F_anc c) ∘ finProdFinEquiv.symm
    let du_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (dSu_anc c) ∘ finProdFinEquiv.symm
    let bf_c : Fin L × Fin L → Fin (2 * M.dim) → ℝ :=
      fun c => (BuF_anc c) ∘ finProdFinEquiv.symm
    let Hc_full : Fin L × Fin L → ℝ := fun c =>
      pinnedCellFieldHessianBilin M (restrictSubcell C p.1 c)
        (fun q => (discreteGradField (R * L) u).1 (subcellShiftSite R c q))
        (fun q => (discreteGradField (R * L) u).2 (subcellShiftSite R c q))
        (fun q => F₁ (subcellShiftSite R c q))
        (fun q => F₂ (subcellShiftSite R c q))
    jointDeriv M C h T u hu u_anc dSu_anc (jointCurrentOfField M C h T F₁ F₂ F_anc) p =
      (h + 1) * (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (du_c c) (f_c c)) +
      jointCurrentOfField M C h T
        (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 BuF_anc p +
      (((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L,
        (Hc_full c - dotProduct (f_c c) ((cellHessianMat M (restrictSubcell C p.1 c) T).mulVec (du_c c)))) +
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        (dotProduct (f_c c) ((Ec c).mulVec (n_c c)) +
         dotProduct (-((Ac c).mulVec (f_c c)) - bf_c c) ((v_mat c).mulVec (n_c c)))) := by
  intro v_mat Ac Ec n_c f_c du_c bf_c Hc_full
  have hspec := fun c => subcellSqrtMat_spec M hM hβ hh hR C T hskew horth hexp hsup c
  -- Step 1: Compute the ring derivative of `jointCurrentOfField` at `t = 0`
  have hring_j := hasDerivAt_ringFieldCurrent_ringRot M hR hL C u F₁ F₂ hu hbdry p.1
  have hring_noise : HasDerivAt
      (fun t : ℝ => (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
        ((subcellSqrtMat M C h T (ringRotFlow M u hu t p.1) idx.1).mulVec
          ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx)
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((subcellSqrtDeriv M C h T u hu p.1 c).mulVec (n_c c))) 0 := by
    have hidx : ∀ idx : CellNoiseIdx M L,
        HasDerivAt
          (fun t : ℝ => ((subcellSqrtMat M C h T (ringRotFlow M u hu t p.1) idx.1).mulVec
            ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx)
          (((subcellSqrtDeriv M C h T u hu p.1 idx.1).mulVec
            ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx) 0 := by
      intro idx
      unfold Matrix.mulVec dotProduct
      refine (HasDerivAt.fun_sum fun k _ => ?_).mul_const (p.2 idx)
      have hsm := ringSmooth_subcellSqrtMat M hM hβ hh hR C T hskew horth hexp hsup idx.1
        (finProdFinEquiv idx.2) k
      have hd := ringSmooth_hasDerivAt_ringRot M u hu hsm p.1 0
      simp only [ringRotFlow_zero] at hd
      exact hd.mul_const _
    have hsum : HasDerivAt
        (fun t : ℝ => (L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
          ((subcellSqrtMat M C h T (ringRotFlow M u hu t p.1) idx.1).mulVec
            ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx)
        ((L : ℝ)⁻¹ * ∑ idx : CellNoiseIdx M L,
          ((subcellSqrtDeriv M C h T u hu p.1 idx.1).mulVec
            ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx) 0 :=
      (HasDerivAt.fun_sum (u := (Finset.univ : Finset (CellNoiseIdx M L)))
        fun idx _ => hidx idx).const_mul (L : ℝ)⁻¹
    have hval_eq :
        (∑ idx : CellNoiseIdx M L,
          ((subcellSqrtDeriv M C h T u hu p.1 idx.1).mulVec
            ((F_anc idx.1) ∘ finProdFinEquiv.symm) (finProdFinEquiv idx.2)) * p.2 idx) =
        ∑ c : Fin L × Fin L,
          dotProduct (f_c c) ((subcellSqrtDeriv M C h T u hu p.1 c).mulVec (n_c c)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv.symm]
      simp only [Equiv.apply_symm_apply, dotProduct, Matrix.mulVec, f_c, n_c, Function.comp_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [subcellSqrtDeriv_symm M hM hβ hh hR C T hskew horth hexp hsup u hu p.1 c i j]
      ring
    rwa [hval_eq] at hsum
  have hring_tot : deriv (fun t : ℝ => jointCurrentOfField M C h T F₁ F₂ F_anc
        (ringRotFlow M u hu t p.1, p.2)) 0 =
      (ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 p.1 +
        ((L : ℝ) ^ 2)⁻¹ * ∑ c : Fin L × Fin L, Hc_full c) +
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((subcellSqrtDeriv M C h T u hu p.1 c).mulVec (n_c c)) :=
    (hring_j.add hring_noise).deriv
  -- Step 2: Compute each noise partial derivative `∂_{n idx} J(F)`
  have hnoise_part : ∀ idx : CellNoiseIdx M L,
      deriv (fun s : ℝ => jointCurrentOfField M C h T F₁ F₂ F_anc (p.1, Function.update p.2 idx s))
        (p.2 idx) =
      (L : ℝ)⁻¹ * ((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2)) := by
    intro idx
    have hfun : (fun s : ℝ => jointCurrentOfField M C h T F₁ F₂ F_anc (p.1, Function.update p.2 idx s)) =
        fun s => ringFieldCurrent M C F₁ F₂ p.1 +
          (L : ℝ)⁻¹ * (((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2)) * s +
            ∑ j ∈ Finset.univ.erase idx,
              ((v_mat j.1).mulVec (f_c j.1) (finProdFinEquiv j.2)) * p.2 j) := by
      funext s; unfold jointCurrentOfField
      congr 2
      dsimp only
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hfun]
    have hd : HasDerivAt (fun s : ℝ => ringFieldCurrent M C F₁ F₂ p.1 +
        (L : ℝ)⁻¹ * (((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2)) * s +
          ∑ j ∈ Finset.univ.erase idx,
            ((v_mat j.1).mulVec (f_c j.1) (finProdFinEquiv j.2)) * p.2 j))
        ((L : ℝ)⁻¹ * ((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2))) (p.2 idx) := by
      have h1 := ((hasDerivAt_id' (p.2 idx)).const_mul
        ((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2))).add_const
        (∑ j ∈ Finset.univ.erase idx,
          ((v_mat j.1).mulVec (f_c j.1) (finProdFinEquiv j.2)) * p.2 j)
      have h2 := (h1.const_mul (L : ℝ)⁻¹).const_add (ringFieldCurrent M C F₁ F₂ p.1)
      simpa only [mul_one] using h2
    exact hd.deriv
  -- Step 3: Collapse the noise derivative sum using `v_mat` symmetry!
  have hnoise_sum :
      (∑ idx : CellNoiseIdx M L,
        ((∑ idx' : CellNoiseIdx M L, jointBlockSkewMat M L T u_anc idx idx' * p.2 idx') +
          (L : ℝ)⁻¹ * (v_mat idx.1).mulVec (du_c idx.1) (finProdFinEquiv idx.2)) *
        ((L : ℝ)⁻¹ * ((v_mat idx.1).mulVec (f_c idx.1) (finProdFinEquiv idx.2)))) =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((v_mat c).mulVec ((Ac c).mulVec (n_c c) +
          (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c))) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [Equiv.apply_symm_apply]
    have hblock : ∀ i : Fin (2 * M.dim),
        (∑ idx' : CellNoiseIdx M L,
          jointBlockSkewMat M L T u_anc (c, finProdFinEquiv.symm i) idx' * p.2 idx') =
        (Ac c).mulVec (n_c c) i := by
      intro i
      rw [Fintype.sum_prod_type]
      have hinner : ∀ c' : Fin L × Fin L,
          (∑ j : Fin 2 × Fin M.dim,
            jointBlockSkewMat M L T u_anc (c, finProdFinEquiv.symm i) (c', j) * p.2 (c', j)) =
          if c = c' then (Ac c).mulVec (n_c c) i else 0 := by
        intro c'
        by_cases hcc : c = c'
        · subst hcc; simp only [↓reduceIte, jointBlockSkewMat, Matrix.of_apply, Equiv.apply_symm_apply]
          rw [← Equiv.sum_comp finProdFinEquiv.symm]
          simp only [Equiv.apply_symm_apply, Matrix.mulVec, dotProduct, Ac, n_c]
        · simp only [hcc, ↓reduceIte, jointBlockSkewMat, Matrix.of_apply, zero_mul, Finset.sum_const_zero]
      simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp_rw [hblock]
    have hfactor :
        (∑ i : Fin (2 * M.dim),
          ((Ac c).mulVec (n_c c) i + (L : ℝ)⁻¹ * (v_mat c).mulVec (du_c c) i) *
          ((L : ℝ)⁻¹ * (v_mat c).mulVec (f_c c) i)) =
        (L : ℝ)⁻¹ * dotProduct ((v_mat c).mulVec (f_c c))
          ((Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c)) := by
      unfold dotProduct
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfactor]
    congr 1
    have hsym : ∀ i j, v_mat c i j = v_mat c j i := fun i j => by
      have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
      simpa [v_mat, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
    set w : Fin (2 * M.dim) → ℝ := (Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c)
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]; ring
  -- Step 4: Match `jointCurrentOfField ... BuF_anc p` and apply `joint_eq_deriv_exact_split`!
  have hJ_BuF_eq :
      jointCurrentOfField M C h T
        (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 BuF_anc p =
      ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 p.1 +
        (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L, dotProduct (bf_c c) ((v_mat c).mulVec (n_c c)) := by
    unfold jointCurrentOfField
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [Equiv.apply_symm_apply, dotProduct, Matrix.mulVec, bf_c, n_c, v_mat, Function.comp_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 := congrFun (congrFun ((hspec c).1 p.1).eq j) i
    have hsym : subcellSqrtMat M C h T p.1 c j i = subcellSqrtMat M C h T p.1 c i j := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h1.symm
    rw [hsym]; ring
  unfold jointDeriv
  rw [hring_tot]
  simp_rw [hnoise_part]
  rw [hnoise_sum, hJ_BuF_eq]
  have hadd_sum :
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((subcellSqrtDeriv M C h T u hu p.1 c).mulVec (n_c c))) +
      ((L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((v_mat c).mulVec ((Ac c).mulVec (n_c c) +
          (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c)))) =
      (L : ℝ)⁻¹ * ∑ c : Fin L × Fin L,
        dotProduct (f_c c) ((subcellSqrtDeriv M C h T u hu p.1 c).mulVec (n_c c) +
          (v_mat c).mulVec ((Ac c).mulVec (n_c c) + (L : ℝ)⁻¹ • (v_mat c).mulVec (du_c c))) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ => (dotProduct_add _ _ _).symm
  have hsplit := joint_eq_deriv_exact_split M hM hβ hh hR C T hskew horth hexp hsup p.1 p.2
    u_anc hu_anc_skew dSu_anc F_anc BuF_anc (subcellSqrtDeriv M C h T u hu p.1)
    (ringFieldCurrent M C (endpointAvgBracketField u F₁ F₂).1 (endpointAvgBracketField u F₁ F₂).2 p.1)
    Hc_full
  linarith only [hadd_sum, hsplit]

/-! ### 2. Physical Paired-Mode Potentials & Opposite-Phase Contact Vectors (`v1.tex:264–283`) -/

/-- Exact vanishing of `cutoffChiReal m z₁ z₂` on `cellBoundary S` (`z₁ ∈ {0, 1}` or `z₂ ∈ {0, 1}`),
for every `m ≥ 1` and `S ≥ 1`! -/
public lemma cutoffChiReal_eq_zero_on_boundary {S m : ℕ} (hS : 1 ≤ S) (_hm : 1 ≤ m)
    {x : LatticeSite} (hx : x ∈ cellBoundary S) :
    cutoffChiReal m ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ)) = 0 := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hS)
  have hbd : x.1 = 0 ∨ x.1 = (S : ℤ) ∨ x.2 = 0 ∨ x.2 = (S : ℤ) := by
    unfold cellBoundary cellSites at hx
    rcases Finset.mem_filter.mp hx with ⟨_, h4⟩
    exact h4
  have hcos_pow : ∀ (a : ℝ), (a = 0 ∨ a = 1) → 1 - (Real.cos (Real.pi * a)) ^ (2 * m) = 0 := by
    intro a ha
    rcases ha with rfl | rfl
    · simp
    · rw [mul_one, Real.cos_pi, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, sub_self]
  unfold cutoffChiReal
  rcases hbd with h1 | h1 | h2 | h2
  · have hz : (x.1 : ℝ) / (S : ℝ) = 0 := by rw [h1]; simp
    rw [hcos_pow _ (Or.inl hz)]; ring
  · have hz : (x.1 : ℝ) / (S : ℝ) = 1 := by rw [h1]; push_cast; exact div_self hSpos.ne'
    rw [hcos_pow _ (Or.inr hz)]; ring
  · have hz : (x.2 : ℝ) / (S : ℝ) = 0 := by rw [h2]; simp
    rw [hcos_pow _ (Or.inl hz)]; ring
  · have hz : (x.2 : ℝ) / (S : ℝ) = 1 := by rw [h2]; push_cast; exact div_self hSpos.ne'
    rw [hcos_pow _ (Or.inr hz)]; ring

/-- Real scalar phase for `f_i` (`false ↦ cos`, `true ↦ sin`). -/
noncomputable def modePhaseF (σ : Bool) (θ : ℝ) : ℝ :=
  if σ then Real.sin θ else Real.cos θ

/-- Opposite real scalar phase for `g_i` (`false ↦ sin`, `true ↦ -cos`), matching
`f_i = a χ e_k / p`, `g_i = i [A k̂, a] χ e_{-k} / p²` (`v1.tex:264–283`). -/
noncomputable def modePhaseG (σ : Bool) (θ : ℝ) : ℝ :=
  if σ then -Real.cos θ else Real.sin θ

/-- Derivative phase of `modePhaseF`: `false ↦ -sin`, `true ↦ cos` (for `U`!). -/
noncomputable def modePhaseFDeriv (σ : Bool) (θ : ℝ) : ℝ :=
  if σ then Real.cos θ else -Real.sin θ

/-- Derivative phase of `modePhaseG`: `false ↦ cos`, `true ↦ sin` (for `V`!). -/
noncomputable def modePhaseGDeriv (σ : Bool) (θ : ℝ) : ℝ :=
  if σ then Real.sin θ else Real.cos θ

public lemma hasDerivAt_modePhaseF (σ : Bool) (θ : ℝ) :
    HasDerivAt (modePhaseF σ) (modePhaseFDeriv σ θ) θ := by
  cases σ
  · change HasDerivAt (fun x => Real.cos x) (-Real.sin θ) θ
    exact Real.hasDerivAt_cos θ
  · change HasDerivAt (fun x => Real.sin x) (Real.cos θ) θ
    exact Real.hasDerivAt_sin θ

public lemma hasDerivAt_modePhaseG (σ : Bool) (θ : ℝ) :
    HasDerivAt (modePhaseG σ) (modePhaseGDeriv σ θ) θ := by
  cases σ
  · change HasDerivAt (fun x => Real.sin x) (Real.cos θ) θ
    exact Real.hasDerivAt_sin θ
  · change HasDerivAt (fun x => -Real.cos x) (Real.sin θ) θ
    simpa using (Real.hasDerivAt_cos θ).fun_neg

/-- Physical paired-mode colour vector `[A k̂, T a]` for an ordered mode `i = (a, σ, k)`. -/
noncomputable def physModeGColor (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (i : OrderedModeIdx M M_cut K_cut) :
    Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  let k := i.2.2.1
  let A_khat :=
    (((k.1 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₁ +
    (((k.2 : ℝ) / Real.sqrt (freqNormSq k) : ℝ) : ℂ) • A₂
  matAd A_khat (T i.1)

/-- Continuous `[0, 1]²` profile of `f_i(z) = √2 * (|2π k|⁻¹) * χ(z) * φ_f(2π k · z) * T_a`
(`v1.tex:540–545`), restricting to `physModeF` at grid points `z = (x₁/S, x₂/S)`. -/
noncomputable def physModeFCont (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (m : ℕ) (i : OrderedModeIdx M M_cut K_cut)
    (z₁ z₂ : ℝ) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  let k := i.2.2.1
  let p := norm2Pi k
  let amp : ℝ := Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ z₂ *
    modePhaseF i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
  ((amp : ℝ) : ℂ) • T i.1

/-- Continuous `[0, 1]²` profile of `g_i(z) = √2 * (|2π k|⁻²) * χ(z) * φ_g(2π k · z) * [A k̂, T_a]`
(`v1.tex:540–545`), restricting to `physModeG` at grid points `z = (x₁/S, x₂/S)`. -/
noncomputable def physModeGCont (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (m : ℕ) (i : OrderedModeIdx M M_cut K_cut)
    (z₁ z₂ : ℝ) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  let k := i.2.2.1
  let p := norm2Pi k
  let amp : ℝ := Real.sqrt 2 * (p ^ 2)⁻¹ * cutoffChiReal m z₁ z₂ *
    modePhaseG i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂))
  ((amp : ℝ) : ℂ) • physModeGColor M T A₁ A₂ i

/-- Physical mode potential `f_i(x) = physModeFCont(x₁/S, x₂/S)` vanishing on `cellBoundary S`. -/
noncomputable def physModeF (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (S m : ℕ) (i : OrderedModeIdx M M_cut K_cut)
    (x : LatticeSite) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  physModeFCont M T m i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))

/-- Physical mode potential `g_i(x) = physModeGCont(x₁/S, x₂/S)` vanishing on `cellBoundary S`. -/
noncomputable def physModeG (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (S m : ℕ) (i : OrderedModeIdx M M_cut K_cut)
    (x : LatticeSite) : Matrix (Fin M.repDim) (Fin M.repDim) ℂ :=
  physModeGCont M T A₁ A₂ m i ((x.1 : ℝ) / (S : ℝ)) ((x.2 : ℝ) / (S : ℝ))

public lemma physModeF_bdry (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} {S m : ℕ} (hS : 1 ≤ S) (hm : 1 ≤ m)
    (i : OrderedModeIdx M M_cut K_cut) {x : LatticeSite} (hx : x ∈ cellBoundary S) :
    physModeF M T S m i x = 0 := by
  unfold physModeF physModeFCont
  dsimp only
  rw [cutoffChiReal_eq_zero_on_boundary hS hm hx]
  simp

public lemma physModeG_bdry (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} {S m : ℕ} (hS : 1 ≤ S) (hm : 1 ≤ m)
    (i : OrderedModeIdx M M_cut K_cut) {x : LatticeSite} (hx : x ∈ cellBoundary S) :
    physModeG M T A₁ A₂ S m i x = 0 := by
  unfold physModeG physModeGCont
  dsimp only
  rw [cutoffChiReal_eq_zero_on_boundary hS hm hx]
  simp

/-- Exact centered half-step gradient at subcell corner `z_c = (c₁/L, c₂/L)` for a continuous
`[0, 1]²` profile `u_cont` on the `S × S` grid (`S = R * L`), projected onto the orthonormal Lie
basis `T`: `S * (u_cont(z_c + e_μ/(2S)) - u_cont(z_c - e_μ/(2S)))` (`v1.tex:264–283`). -/
noncomputable def centeredHalfStepCornerCoords (M : PCMGroupRep) (S L : ℕ)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (u_cont : ℝ → ℝ → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (c : Fin L × Fin L) (j : Fin 2 × Fin M.dim) : ℝ :=
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let δ : ℝ := (2 * (S : ℝ))⁻¹
  let dU :=
    if j.1 = 0 then ((S : ℝ) : ℂ) • (u_cont (z₁ + δ) z₂ - u_cont (z₁ - δ) z₂)
    else ((S : ℝ) : ℂ) • (u_cont z₁ (z₂ + δ) - u_cont z₁ (z₂ - δ))
  frobInner (T j.2) dU

/-- Exact symmetry verification (`v1.tex:264–283`): for any horizontal cosine mode (`k₂ = 0`,
`σ = false`) and even `L = 2 * L₀`, the centered half-step gradient of `physModeFCont` at the
center corner `(L₀, L₀)` (`z_c = (1/2, 1/2)`) vanishes IDENTICALLY! -/
public theorem centeredHalfStep_horiz_cos_midpoint_eq_zero (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    {M_cut K_cut : ℝ} (S L₀ m : ℕ) (hL₀ : 1 ≤ L₀)
    (i : OrderedModeIdx M M_cut K_cut) (hσ : i.2.1 = false) (hk2 : i.2.2.1.2 = 0)
    (a : Fin M.dim) :
    let c_mid : Fin (2 * L₀) × Fin (2 * L₀) :=
      (⟨L₀, by omega⟩, ⟨L₀, by omega⟩)
    centeredHalfStepCornerCoords M S (2 * L₀) T (physModeFCont M T m i) c_mid (0, a) = 0 := by
  intro c_mid
  have hL₀_ne : (L₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_half : ((L₀ : ℕ) : ℝ) / ((2 * L₀ : ℕ) : ℝ) = (1 / 2 : ℝ) := by
    push_cast; field_simp [hL₀_ne]
  have hdiff0 : ∀ δ : ℝ,
      physModeFCont M T m i ((1 / 2 : ℝ) + δ) (1 / 2 : ℝ) -
      physModeFCont M T m i ((1 / 2 : ℝ) - δ) (1 / 2 : ℝ) = 0 := by
    intro δ
    unfold physModeFCont
    dsimp only
    have hchi_eq : cutoffChiReal m ((1 / 2 : ℝ) + δ) (1 / 2 : ℝ) =
        cutoffChiReal m ((1 / 2 : ℝ) - δ) (1 / 2 : ℝ) := by
      unfold cutoffChiReal
      have hcos : Real.cos (Real.pi * ((1 / 2 : ℝ) + δ)) = -Real.cos (Real.pi * ((1 / 2 : ℝ) - δ)) := by
        have h1 : Real.pi * ((1 / 2 : ℝ) + δ) = Real.pi / 2 + Real.pi * δ := by ring
        have h2 : Real.pi * ((1 / 2 : ℝ) - δ) = Real.pi / 2 - Real.pi * δ := by ring
        rw [h1, h2, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [hcos, pow_mul, neg_sq, ← pow_mul]
    have hph_eq : modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((1 / 2 : ℝ) + δ) + (i.2.2.1.2 : ℝ) * (1 / 2 : ℝ))) =
        modePhaseF i.2.1 (2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((1 / 2 : ℝ) - δ) + (i.2.2.1.2 : ℝ) * (1 / 2 : ℝ))) := by
      rw [hσ, hk2]
      unfold modePhaseF
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
      have harg1 : 2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((1 / 2 : ℝ) + δ)) =
          (i.2.2.1.1 : ℝ) * Real.pi + 2 * Real.pi * (i.2.2.1.1 : ℝ) * δ := by ring
      have harg2 : 2 * Real.pi * ((i.2.2.1.1 : ℝ) * ((1 / 2 : ℝ) - δ)) =
          (i.2.2.1.1 : ℝ) * Real.pi - 2 * Real.pi * (i.2.2.1.1 : ℝ) * δ := by ring
      rw [harg1, harg2, Real.cos_add, Real.cos_sub]
      have hsin0 : Real.sin ((i.2.2.1.1 : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi i.2.2.1.1
      rw [hsin0]; ring
    rw [hchi_eq, hph_eq, sub_self]
  unfold centeredHalfStepCornerCoords
  dsimp only [c_mid]
  rw [hz_half, hdiff0]
  simp [frobInner]

/-- Concrete opposite-phase leading contact vector `U i` (`-sin` for `false`, `+cos` for `true`,
matching `d_S f_i ≈ √2 χ φ_f'(2π k·z) k̂ ⊗ T_a`) on `CellNoiseIdx M L` (`v1.tex:264–283`). -/
noncomputable def physContactU (M : PCMGroupRep) (L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  let k := i.2.2.1
  let c := idx.1
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let khat : ℝ := if idx.2.1 = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
                  else (k.2 : ℝ) / Real.sqrt (freqNormSq k)
  let delta_a : ℝ := if idx.2.2 = i.1 then 1 else 0
  (L : ℝ)⁻¹ * Real.sqrt 2 * cutoffChiReal m z₁ z₂ *
    modePhaseFDeriv i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)) *
    khat * delta_a

/-- Concrete opposite-phase leading contact vector `V i` (`+cos` for `false`, `+sin` for `true`,
matching `d_S g_i ≈ √2 p⁻¹ χ φ_g'(2π k·z) k̂ ⊗ [A k̂, T_a]`) on `CellNoiseIdx M L` (`v1.tex:264–283`). -/
noncomputable def physContactV (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (L m : ℕ) {M_cut K_cut : ℝ}
    (i : OrderedModeIdx M M_cut K_cut) (idx : CellNoiseIdx M L) : ℝ :=
  let k := i.2.2.1
  let p := norm2Pi k
  let c := idx.1
  let z₁ : ℝ := (c.1.1 : ℝ) / (L : ℝ)
  let z₂ : ℝ := (c.2.1 : ℝ) / (L : ℝ)
  let khat : ℝ := if idx.2.1 = 0 then (k.1 : ℝ) / Real.sqrt (freqNormSq k)
                  else (k.2 : ℝ) / Real.sqrt (freqNormSq k)
  (L : ℝ)⁻¹ * Real.sqrt 2 * p⁻¹ * cutoffChiReal m z₁ z₂ *
    modePhaseGDeriv i.2.1 (2 * Real.pi * ((k.1 : ℝ) * z₁ + (k.2 : ℝ) * z₂)) *
    khat * frobInner (T idx.2.2) (physModeGColor M T A₁ A₂ i)

/-- Lie-algebra membership of `matAd X Y` whenever `X, Y ∈ Submodule.span ℝ (Set.range T)` and
the orthonormal basis `T` is bracket-closed (`hclosed`). -/
public lemma matAd_mem_span_of_closed {M : PCMGroupRep}
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {X Y : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T))
    (hY : Y ∈ Submodule.span ℝ (Set.range T)) :
    matAd X Y ∈ Submodule.span ℝ (Set.range T) := by
  refine Submodule.span_induction
    (p := fun A _ => ∀ B ∈ Submodule.span ℝ (Set.range T), matAd A B ∈ Submodule.span ℝ (Set.range T))
    ?_ ?_ ?_ ?_ hX Y hY
  · rintro _ ⟨a, rfl⟩ B hB
    refine Submodule.span_induction
      (p := fun B' _ => matAd (T a) B' ∈ Submodule.span ℝ (Set.range T))
      ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨b, rfl⟩; exact hclosed a b
    · simp [matAd]
    · intro B₁ B₂ _ _ ih₁ ih₂
      have hadd : matAd (T a) (B₁ + B₂) = matAd (T a) B₁ + matAd (T a) B₂ := by
        unfold matAd; rw [Matrix.mul_add, Matrix.add_mul]; abel
      rw [hadd]; exact Submodule.add_mem _ ih₁ ih₂
    · intro r B' _ ih
      have hsm : matAd (T a) (r • B') = r • matAd (T a) B' := by
        unfold matAd
        change T a * ((r : ℂ) • B') - ((r : ℂ) • B') * T a = (r : ℂ) • (T a * B' - B' * T a)
        rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
      rw [hsm]; exact Submodule.smul_mem _ r ih
  · intro B _; simp [matAd]
  · intro A₁ A₂ _ _ ih₁ ih₂ B hB
    have hadd : matAd (A₁ + A₂) B = matAd A₁ B + matAd A₂ B := by
      unfold matAd; rw [Matrix.add_mul, Matrix.mul_add]; abel
    rw [hadd]; exact Submodule.add_mem _ (ih₁ B hB) (ih₂ B hB)
  · intro r A' _ ih B hB
    have hsm : matAd (r • A') B = r • matAd A' B := by
      unfold matAd
      change ((r : ℂ) • A') * B - B * ((r : ℂ) • A') = (r : ℂ) • (A' * B - B * A')
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [hsm]; exact Submodule.smul_mem _ r (ih B hB)

/-- Every element of `Submodule.span ℝ (Set.range T)` belongs to `IsInLieAlg M`. -/
public lemma mem_span_isInLieAlg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    {X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hX : X ∈ Submodule.span ℝ (Set.range T)) :
    IsInLieAlg M X := by
  refine ⟨?_, fun t => lie_exp_mem_range M T horth hexp ((t : ℂ) • X)
    (Submodule.smul_mem _ t hX)⟩
  refine Submodule.span_induction (p := fun A _ => Aᴴ = -A) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨a, rfl⟩; exact hskew a
  · simp
  · intro A₁ A₂ _ _ ih₁ ih₂; rw [Matrix.conjTranspose_add, ih₁, ih₂]; abel
  · intro r A' _ ih
    change (((r : ℂ) • A')ᴴ) = -((r : ℂ) • A')
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ih, smul_neg]

public lemma physModeF_isInLieAlg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    {M_cut K_cut : ℝ} (S m : ℕ) (i : OrderedModeIdx M M_cut K_cut) (x : LatticeSite) :
    IsInLieAlg M (physModeF M T S m i x) := by
  refine mem_span_isInLieAlg M T hskew horth hexp ?_
  unfold physModeF physModeFCont
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)

public lemma physModeG_isInLieAlg (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ} (S m : ℕ) (i : OrderedModeIdx M M_cut K_cut) (x : LatticeSite) :
    IsInLieAlg M (physModeG M T A₁ A₂ S m i x) := by
  refine mem_span_isInLieAlg M T hskew horth hexp ?_
  unfold physModeG physModeGCont physModeGColor
  refine Submodule.smul_mem _ _ (matAd_mem_span_of_closed T hclosed ?_ (Submodule.subset_span ⟨i.1, rfl⟩))
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hA₁) (Submodule.smul_mem _ _ hA₂)

/-- Concrete physical `ConcreteRotDir` for `f_i` (`σ = false/true` = `cos/sin`), binding BOTH
`u_anc c := f_i(R c)` and `dSu_anc c := centeredHalfStepCornerCoords(f_i)(c)` directly to the
actual physical mode potential `physModeF`! -/
public noncomputable def physModeRotDirF (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    {M_cut K_cut : ℝ} {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : OrderedModeIdx M M_cut K_cut) :
    ConcreteRotDir M R L where
  u := physModeF M T (R * L) m i
  hu := physModeF_isInLieAlg M T hskew horth hexp (R * L) m i
  hbdry := fun _ hx => physModeF_bdry M T (Nat.mul_pos hR hL) hm i hx
  u_anc := fun c => physModeF M T (R * L) m i (subcellShiftSite R c (0, 0))
  hu_anc_skew := fun _ => (physModeF_isInLieAlg M T hskew horth hexp (R * L) m i _).1
  dSu_anc := centeredHalfStepCornerCoords M (R * L) L T (physModeFCont M T m i)

/-- Concrete physical `ConcreteRotDir` for `g_i` (`σ = false/true` = `sin/(-cos)`), binding BOTH
`u_anc c := g_i(R c)` and `dSu_anc c := centeredHalfStepCornerCoords(g_i)(c)` directly to the
actual physical mode potential `physModeG`! -/
public noncomputable def physModeRotDirG (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ} {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : OrderedModeIdx M M_cut K_cut) :
    ConcreteRotDir M R L where
  u := physModeG M T A₁ A₂ (R * L) m i
  hu := physModeG_isInLieAlg M T hskew horth hexp hclosed hA₁ hA₂ (R * L) m i
  hbdry := fun _ hx => physModeG_bdry M T A₁ A₂ (Nat.mul_pos hR hL) hm i hx
  u_anc := fun c => physModeG M T A₁ A₂ (R * L) m i (subcellShiftSite R c (0, 0))
  hu_anc_skew := fun _ => (physModeG_isInLieAlg M T hskew horth hexp hclosed hA₁ hA₂ (R * L) m i _).1
  dSu_anc := centeredHalfStepCornerCoords M (R * L) L T (physModeGCont M T A₁ A₂ m i)

/-- Full physical paired-mode `ConcreteRotDir` family on `Bool × OrderedModeIdx M M_cut K_cut`
(`false ↦ f_i`, `true ↦ g_i`), binding every potential, corner anchor `u_anc`, and discrete-gradient
anchor `dSu_anc` directly to `physModeF` / `physModeG` (`v1.tex:264–283, 540–545`). -/
public noncomputable def physModeRotDir (M : PCMGroupRep)
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    {A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ} {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    Bool × OrderedModeIdx M M_cut K_cut → ConcreteRotDir M R L
  | (false, i) => physModeRotDirF M T hskew horth hexp hR hL hm i
  | (true, i) => physModeRotDirG M T hskew horth hexp hclosed hA₁ hA₂ hR hL hm i

/-- Full concrete `ScoreDerivAlgebra` on `jointCellMeasure M C` specialized to the ACTUAL physical
paired-mode directions `physModeF` (`false, i`) and `physModeG` (`true, i`) with corner anchors
(`v1.tex §2.2–2.3`). -/
public noncomputable def physModeScoreDerivAlgebra
    (M : PCMGroupRep) (hM : IsSimpleNonAbelianModel M)
    {β h : ℝ} (hβ : 0 < β) (hh : 0 ≤ h) {R L m : ℕ} (hR : 1 ≤ R) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (C : PinnedCellData M β (R * L))
    (T : Fin M.dim → Matrix (Fin M.repDim) (Fin M.repDim) ℂ)
    (hskew : ∀ a, (T a)ᴴ = -T a)
    (horth : ∀ a b, frobInner (T a) (T b) = if a = b then 1 else 0)
    (hexp : ∀ a, ∀ t : ℝ, ∃ g : M.G, M.ρ g = NormedSpace.exp ((t : ℂ) • T a))
    (hclosed : ∀ a b, matAd (T a) (T b) ∈ Submodule.span ℝ (Set.range T))
    (hsup : concretePinnedHessianSup M β R ≤ h)
    {A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ}
    (hA₁ : A₁ ∈ Submodule.span ℝ (Set.range T))
    (hA₂ : A₂ ∈ Submodule.span ℝ (Set.range T))
    {M_cut K_cut : ℝ}
    [IsProbabilityMeasure (jointCellMeasure M C)] :
    ScoreDerivAlgebra
      (({x // x ∈ ringSites R L} → M.G) × (CellNoiseIdx M L → ℝ))
      (jointCellMeasure M C)
      (Bool × OrderedModeIdx M M_cut K_cut) :=
  concreteScoreDerivAlgebra M hM hβ hh hR hL C T hskew horth hexp hsup
    (physModeRotDir M T hskew horth hexp hclosed hA₁ hA₂ hR hL hm)

/-! ### 3. Exact Constant-Rotation Conjugation Equivariance of `pinnedCellHessian` (`v1.tex:397–405`) -/

/-- Left-multiplying the boundary data of an `R × R` pinned cell `C₀` by a constant group element `g`. -/
def leftRotCellData {M : PCMGroupRep} {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (g : M.G) : PinnedCellData M β R where
  horizCoupling := C₀.horizCoupling
  vertCoupling := C₀.vertCoupling
  horiz_bound := C₀.horiz_bound
  vert_bound := C₀.vert_bound
  pinValues := fun x => g * C₀.pinValues x

/-- Exact global left-rotation equivariance of `pinnedCellHessian` (`v1.tex:401`):
left-multiplying all boundary spins of `C₀` by a constant `g : M.G` conjugates the test matrices
`(A₁, A₂)` to `(ρ(g)ᴴ A₁ ρ(g), ρ(g)ᴴ A₂ ρ(g))` identically! -/
public theorem pinnedCellHessian_leftRotCellData (M : PCMGroupRep) {β : ℝ} {R : ℕ}
    (C₀ : PinnedCellData M β R) (g : M.G)
    (A₁ A₂ : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) :
    pinnedCellHessian M (leftRotCellData C₀ g) A₁ A₂ =
      pinnedCellHessian M C₀
        ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g) := by
  let μI := M.productHaar {q // q ∈ cellInterior R}
  let e : ({q // q ∈ cellInterior R} → M.G) ≃ᵐ ({q // q ∈ cellInterior R} → M.G) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.mulLeft g
  have hmp : MeasurePreserving e μI μI :=
    MeasureTheory.measurePreserving_pi _ _ fun _ =>
      MeasureTheory.measurePreserving_mul_left M.haarProb g
  have hext : ∀ (η : {q // q ∈ cellInterior R} → M.G) (p : LatticeSite),
      (leftRotCellData C₀ g).extendConfig (e η) p = g * C₀.extendConfig η p := fun η p => by
    unfold PinnedCellData.extendConfig leftRotCellData
    by_cases hp : p ∈ cellInterior R
    · simp only [hp, ↓reduceDIte]; rfl
    · simp only [hp, ↓reduceDIte]
  have hU1 : (M.ρ g)ᴴ * M.ρ g = 1 := M.ρ_unitary g
  have hU2 : M.ρ g * (M.ρ g)ᴴ = 1 := by
    have hmem : M.ρ g ∈ Matrix.unitaryGroup (Fin M.repDim) ℂ :=
      Matrix.mem_unitaryGroup_iff'.mpr hU1
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hmem
  have hconj_edge : ∀ (X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ) (x y : M.G),
      (M.ρ (g * x))ᴴ * X * M.ρ (g * y) =
        (M.ρ x)ᴴ * ((M.ρ g)ᴴ * X * M.ρ g) * M.ρ y := fun X x y => by
    rw [map_mul, map_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hB_eq : ∀ η, pinnedCellBoltzmann M (leftRotCellData C₀ g) (e η) =
      pinnedCellBoltzmann M C₀ η := fun η => by
    unfold pinnedCellBoltzmann PCMGroupRep.interaction frobInner
    apply congrArg Real.exp
    apply congrArg₂ (· + ·)
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1 + 1, p.2), map_mul, map_mul, Matrix.conjTranspose_mul]
      have h1 : (M.ρ (C₀.extendConfig η p))ᴴ * (M.ρ g)ᴴ * (M.ρ g * M.ρ (C₀.extendConfig η (p.1 + 1, p.2))) =
          (M.ρ (C₀.extendConfig η p))ᴴ * M.ρ (C₀.extendConfig η (p.1 + 1, p.2)) := by
        calc _ = (M.ρ (C₀.extendConfig η p))ᴴ * ((M.ρ g)ᴴ * M.ρ g) * M.ρ (C₀.extendConfig η (p.1 + 1, p.2)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU1, Matrix.mul_one]
      rw [h1]; rfl
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1, p.2 + 1), map_mul, map_mul, Matrix.conjTranspose_mul]
      have h1 : (M.ρ (C₀.extendConfig η p))ᴴ * (M.ρ g)ᴴ * (M.ρ g * M.ρ (C₀.extendConfig η (p.1, p.2 + 1))) =
          (M.ρ (C₀.extendConfig η p))ᴴ * M.ρ (C₀.extendConfig η (p.1, p.2 + 1)) := by
        calc _ = (M.ρ (C₀.extendConfig η p))ᴴ * ((M.ρ g)ᴴ * M.ρ g) * M.ρ (C₀.extendConfig η (p.1, p.2 + 1)) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hU1, Matrix.mul_one]
      rw [h1]; rfl
  have hZ_eq : pinnedCellZ M (leftRotCellData C₀ g) = pinnedCellZ M C₀ := by
    unfold pinnedCellZ
    rw [← hmp.integral_comp' (g := pinnedCellBoltzmann M (leftRotCellData C₀ g))]
    exact integral_congr_ae (Filter.Eventually.of_forall hB_eq)
  have hX_eq : ∀ η, pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂
        ((leftRotCellData C₀ g).extendConfig (e η)) =
      pinnedCellCurrent M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g)
        (C₀.extendConfig η) := fun η => by
    unfold pinnedCellCurrent
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1 + 1, p.2), hconj_edge]; rfl
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1, p.2 + 1), hconj_edge]; rfl
  have hK_eq : ∀ η, pinnedCellContact M (leftRotCellData C₀ g) A₁ A₂
        ((leftRotCellData C₀ g).extendConfig (e η)) =
      pinnedCellContact M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g)
        (C₀.extendConfig η) := fun η => by
    have hsq : ∀ X : Matrix (Fin M.repDim) (Fin M.repDim) ℂ,
        ((M.ρ g)ᴴ * X * M.ρ g) * ((M.ρ g)ᴴ * X * M.ρ g) = (M.ρ g)ᴴ * (X * X) * M.ρ g := fun X => by
      calc _ = (M.ρ g)ᴴ * X * (M.ρ g * (M.ρ g)ᴴ) * X * M.ρ g := by simp only [Matrix.mul_assoc]
        _ = (M.ρ g)ᴴ * (X * X) * M.ρ g := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    unfold pinnedCellContact
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1 + 1, p.2), hconj_edge, hsq]; rfl
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hext η p, hext η (p.1, p.2 + 1), hconj_edge, hsq]; rfl
  have hEX : pinnedCellExpect M (leftRotCellData C₀ g)
        (pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂) =
      pinnedCellExpect M C₀ (pinnedCellCurrent M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g)) := by
    unfold pinnedCellExpect
    rw [hZ_eq, ← hmp.integral_comp' (g := fun η =>
      pinnedCellBoltzmann M (leftRotCellData C₀ g) η *
        pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂ ((leftRotCellData C₀ g).extendConfig η))]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB_eq η, hX_eq η])
  have hEK : pinnedCellExpect M (leftRotCellData C₀ g)
        (pinnedCellContact M (leftRotCellData C₀ g) A₁ A₂) =
      pinnedCellExpect M C₀ (pinnedCellContact M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g)) := by
    unfold pinnedCellExpect
    rw [hZ_eq, ← hmp.integral_comp' (g := fun η =>
      pinnedCellBoltzmann M (leftRotCellData C₀ g) η *
        pinnedCellContact M (leftRotCellData C₀ g) A₁ A₂ ((leftRotCellData C₀ g).extendConfig η))]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB_eq η, hK_eq η])
  have hEV : pinnedCellExpect M (leftRotCellData C₀ g) (fun ω =>
        (pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂ ω -
          pinnedCellExpect M (leftRotCellData C₀ g)
            (pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂)) ^ 2) =
      pinnedCellExpect M C₀ (fun ω =>
        (pinnedCellCurrent M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g) ω -
          pinnedCellExpect M C₀
            (pinnedCellCurrent M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g))) ^ 2) := by
    rw [hEX]
    set m0 := pinnedCellExpect M C₀
      (pinnedCellCurrent M C₀ ((M.ρ g)ᴴ * A₁ * M.ρ g) ((M.ρ g)ᴴ * A₂ * M.ρ g))
    unfold pinnedCellExpect
    rw [hZ_eq, ← hmp.integral_comp' (g := fun η =>
      pinnedCellBoltzmann M (leftRotCellData C₀ g) η *
        (pinnedCellCurrent M (leftRotCellData C₀ g) A₁ A₂ ((leftRotCellData C₀ g).extendConfig η) - m0) ^ 2)]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => by dsimp only; rw [hB_eq η, hX_eq η])
  unfold pinnedCellHessian
  dsimp only
  rw [hEK, hEV]

end PCMMassGap
